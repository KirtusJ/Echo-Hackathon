"""Regression for GitHub issue 18. Do not modify the files under test."""
import contextlib
import io
import verify
from unittest.mock import patch

real=verify.records


def check(mode,shared,expected):
    def altered(path):
        rows=real(path)
        if not shared and 'edition' not in path:
            return rows
        if mode=='swap':
            a,b=rows[72],rows[73]
            a['grid'],b['grid']=b['grid'],a['grid']
        elif mode=='power':
            rows[128]['rms_ppm']*=2
        elif mode=='sign':
            rows[128]['signed_probe_ppm'][0]*=-1
        else:
            raise ValueError(mode)
        return rows
    with patch.object(verify,'records',altered),contextlib.redirect_stdout(io.StringIO()):
        try:
            verify.check_edition()
        except AssertionError as e:
            assert str(e)==expected,(str(e),expected)
        else:
            raise RuntimeError('accepted corrupted log')
    print('Rejected',mode,'both logs' if shared else 'edition only',expected)


if __name__=='__main__':
    verify.check_edition()
    for m,reason in [('swap','grid order'),('power','prediction'),('sign','probe magnitude')]:
        check(m,True,reason)
    check('swap',False,'grid order')
    original=verify.report
    def reorder(path):
        obj=original(path)
        if path=='review/probes.json':
            obj['xyz'].reverse()
        return obj
    with patch.object(verify,'report',reorder),contextlib.redirect_stdout(io.StringIO()):
        try:
            verify.check_edition()
        except AssertionError as e:
            assert str(e)=='probe order'
        else:
            raise RuntimeError('accepted reversed probe coordinates')
    print('Rejected reversed reference coordinates')
