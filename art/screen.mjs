import {spawnSync} from "node:child_process";
import {resolve,join} from "node:path";
import {mkdirSync,statSync,renameSync} from "node:fs";
import {fileURLToPath} from "node:url";
import assert from "node:assert/strict";
process.chdir(fileURLToPath(new URL("../",import.meta.url)));
const root=resolve(process.env.ECHO_DRIVE||"build");
const ff=process.env.FFMPEG||"ffmpeg", input=join(root,"ECHO.mp4");
mkdirSync("release",{recursive:true});
statSync(input);
for(const pass of [1,2]){
 const out=pass===1?["-f","null","-"]:["-movflags","+faststart","release/ECHO.part.mp4"];
 const args=["-hide_banner","-nostdin","-v","error","-stats_period","5",
  "-progress",join(root,"screen-"+pass+".txt"),"-y","-threads","2","-i",input,
  "-map","0:v:0","-map_metadata","0","-map_chapters","0","-an","-c:v","libx264",
  "-pix_fmt","yuv420p","-preset","veryfast","-threads","5","-b:v","5050k","-maxrate","16000k","-bufsize","23000k",
  "-color_primaries","bt709","-colorspace","bt709","-color_trc","bt709",
  "-g","90","-pass",String(pass),"-passlogfile",join(root,"print"),...out];
 const result=spawnSync(ff,args,{stdio:"inherit"});
 if(result.error)throw result.error;
 assert.equal(result.status,0,"FFmpeg pass "+pass);
 console.log("Finished encoding pass",pass);
}
const bytes=statSync("release/ECHO.part.mp4").size;
assert.ok(bytes<100000000);
renameSync("release/ECHO.part.mp4","release/ECHO.mp4");
console.log("4K repository copy",bytes,"bytes");
