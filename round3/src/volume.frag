#version 430
in vec2 uv;
layout(location=0) out vec4 colour;
uniform sampler3D medium;
uniform float a;
uniform float dx;
uniform int count;
uniform vec2 viewport;

float hash(vec2 p) {
    vec3 r=fract(p.xyx*vec3(.1031,.1030,.0973));
    r+=dot(r,r.yzx+33.33);
    return fract((r.x+r.y)*r.z);
}
void main(){
    vec2 st=(uv-.5)*vec2(viewport.x/viewport.y,1.);
    float yaw=-.37+.88*a;
    vec3 eye=vec3(.50,.49,.478)+vec3(sin(yaw)*1.52,.07+.24*(a-.5),-1.52*cos(yaw));
    vec3 front=normalize(vec3(.5,.497,.48)-eye);
    vec3 horiz=normalize(cross(vec3(0,1,0),front));
    vec3 up=cross(front,horiz);
    vec3 ray=normalize(front*(1.34+.63*(1.-a)+3.66*exp(-12.*a))+horiz*st.x+up*st.y);
    float expand=1.-exp(-10.*a);
    float range=.217+.612*expand;
    float t0=1.50-range*.5;
    float dt=range/float(count);
    float noise=.5+.28*(hash(gl_FragCoord.xy)-.5);
    float t=t0+dt*noise;
    float tr=1.;
    float prior=0.;
    vec3 sum=vec3(0.);
    for (int k=0;k<count;k++,t+=dt) {
        vec3 p=eye+ray*t;
        vec3 m=textureLod(medium,p+.5*dx,0.).xyz;
        float d=abs(m.x);
        float g=m.z;
        float depth=(t-t0)/range;
        float ramp=smoothstep(0.,.405,depth)*(1.-smoothstep(.59,1.,depth));
        float y=d-2.02;
        float z=prior-2.02;
        prior=d;
        float thick=.053;
        float ty=y*inversesqrt(y*y+thick*thick);
        float tz=z*inversesqrt(z*z+thick*thick);
        float sheet=(abs(y-z)>.001)?(ty-tz)/(y-z):1./thick*pow(max(1.-ty*ty,0.),1.5);
        float tau=min(5.,(.046*sheet+.002*max(0.,d-1.45))*ramp*dt*112.);
        float alpha=1.-exp(-tau);
        float shade=m.y;
        float br=(.037+1.64*shade)*(.133+g*2.45);
        vec3 cold=vec3(.067,.49,1.25);
        vec3 warm=vec3(1.24,.76,.095);
        vec3 tint=m.x>0.?warm:cold;
        tint=mix(tint,vec3(1.),.48*smoothstep(.58,2.2,br));
        sum+=tr*tint*alpha*br;
        tr*=1.-alpha;
    }
    colour=vec4(sum,1.);
}
