/* ECHO / return plate. A decorative surface. Neither measured data nor an orbit.
   No textures. Each frame recomputes the parametric surface and its normals. */
(function(){
const vert=`#version 300 es
precision highp float;
layout(location=0) in vec2 uv;
uniform float phase;
uniform int view;
uniform float aspect;
out vec3 normal;
out vec3 xyz;
out vec2 st;
out float bend;
const float TAU=6.28318530718;
mat2 rot(float t){return mat2(cos(t),sin(t),-sin(t),cos(t));}
vec3 shape(vec2 q) {
 float t=q.x*TAU,v=q.y*TAU;
 float m=phase;

 float a=t+0.145*sin(2.*t+m);
 float k=3.*t-0.36*sin(m)+.45;
 float h=.15*sin(t*3.-m)+.055*sin(2.*t+.4);
 float r=.628+.061*cos(3.*t+.4)+.05*cos(t*2.+m);
 vec2 profile=rot(k*.5)*vec2(.312*cos(v),.110*sin(v));
 if(view==1){
   a=t+.17*cos(t*3.+m);
   h=.203*sin(2.*t-.2)+.11*sin(4.*t+m);
   r=.587+.084*cos(t*2.+m);
   profile=rot(2.*t+.28*sin(m))*vec2(.318*cos(v),.116*sin(v));
 }
 if(view==2){
   a=t+.11*sin(4.*t-m);
   h=.096*sin(4.*t+m);
   r=.578+.03*cos(4.*t+m);
   profile=rot(2.*t+.30*cos(m))*vec2(.344*cos(v),.129*sin(v));
 }
 if(view==3) {
    a=t+.21*sin(3.*t+m);
    h=.222*sin(3.*t-.7)+.022*cos(t);
    r=.603+.059*sin(3.*t+m);
    profile=rot(t+1.2+sin(m)*.38)*vec2(.285*cos(v),.156*sin(v));
 }
 float rho=r+profile.x;
 vec3 p=vec3(rho*cos(a),rho*sin(a),profile.y+h);
 p.yz=rot(.46+.17*sin(m))*p.yz;
 p.xz=rot(-.19+.13*cos(m))*p.xz;
 p.xy=rot(-.57+.12*cos(m))*p.xy;
 return p;
}
void main(){
 st=uv;
 vec3 p=shape(uv);
 vec3 ta=shape(uv+vec2(.0002,.0))-shape(uv-vec2(.0002,.0));
 vec3 tb=shape(uv+vec2(.0,.0002))-shape(uv-vec2(.0,.0002));
 normal=normalize(cross(ta,tb));xyz=p;bend=length(tb)*560.;
 gl_Position=vec4(0.92*vec2(p.x/aspect,p.y),-p.z,1.);
}`;
const frag=`#version 300 es
precision highp float;
in vec3 normal;in vec3 xyz;in vec2 st;in float bend;
uniform float phase;
uniform int view;
out vec4 color;
float line(float f,float wd){
 float d=abs(fract(f)-.5),aa=max(.0001,.6*fwidth(f));
 return mix(1.-smoothstep(wd-aa,wd+aa,d),2.*wd,smoothstep(.3,.95,aa));
}
void main(){
 vec3 n=normalize(normal);
 float facing=abs(n.z);
 if(n.z<0.)n=-n;
 float z=xyz.z;
 vec3 sun=normalize(vec3(-.52,.7,.5));
 float lit=dot(n,sun);
 float base=.33+.45*lit+.30*z+.16*facing;
 float occlusion=smoothstep(.22,.66,length(xyz.xy));
 base+=.16*occlusion;
 vec3 purple=vec3(.105,.037,.048),carmine=vec3(.585,.053,.048),verm=vec3(.935,.242,.099),apricot=vec3(1.,.68,.435);
 vec3 pigment=mix(purple,carmine,smoothstep(-.13,.48,base));
 pigment=mix(pigment,verm,smoothstep(.30,.83,base));
 pigment=mix(pigment,apricot,smoothstep(.77,1.14,base));
 float longlines=line(144.*st.y+4.*sin(st.x*12.56637+.2*sin(phase)),.124);
 float across=line(st.x*288.,.068);
 float hair=line(36.*st.y+sin(st.x*12.56637+.2*sin(phase)),.056);
 float rim=pow(1.-facing,2.7);
 float spec=pow(max(0.,dot(n,normalize(vec3(-.31,.48,.81)))),19.);
 vec3 paper=vec3(.9647,.95294,.92157);
 vec3 c=mix(pigment,vec3(.14,.012,.008),.48*across);
 c=mix(c,paper,(.22+.44*smoothstep(.07,.91,base))*longlines);
 c=mix(c,paper,.43*hair);
 c=mix(c,vec3(.97,.2,.045),.33*rim);
 c+=spec*vec3(.088,.068,.039);
 color=vec4(c,1.);
}`;
function plate(c){
 const gl=c.getContext('webgl2',{antialias:true,alpha:false,depth:true,preserveDrawingBuffer:true,powerPreference:'high-performance'});
 if(!gl)throw Error('WebGL 2 is unavailable');
 const debug=gl.getExtension('WEBGL_debug_renderer_info');
 const renderer=debug?gl.getParameter(debug.UNMASKED_RENDERER_WEBGL):'Driver information unavailable';
 const prog=gl.createProgram();
 for(const [t,s] of [[gl.VERTEX_SHADER,vert],[gl.FRAGMENT_SHADER,frag]]){
   const sh=gl.createShader(t);gl.shaderSource(sh,s);gl.compileShader(sh);
   if(!gl.getShaderParameter(sh,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(sh));
   gl.attachShader(prog,sh);
 }
 gl.linkProgram(prog);if(!gl.getProgramParameter(prog,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(prog));
 gl.useProgram(prog);
 const segments=288, rings=128, pos=[],ids=[];
 for(let i=0;i<=segments;i++)for(let j=0;j<=rings;j++){
   pos.push(i/segments,j/rings);
   if(i<segments&&j<rings){let a=i*(rings+1)+j,b=a+rings+1;ids.push(a,b,a+1,a+1,b,b+1)}
 }
 gl.bindBuffer(gl.ARRAY_BUFFER,gl.createBuffer());gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(pos),gl.STATIC_DRAW);
 gl.vertexAttribPointer(0,2,gl.FLOAT,false,0,0);gl.enableVertexAttribArray(0);
 gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,gl.createBuffer());gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,new Uint16Array(ids),gl.STATIC_DRAW);
 gl.enable(gl.DEPTH_TEST);gl.depthFunc(gl.LEQUAL);
 gl.clearColor(246/255,243/255,235/255,1);
 const phase=gl.getUniformLocation(prog,'phase'),mode=gl.getUniformLocation(prog,'view'),aspect=gl.getUniformLocation(prog,'aspect');
 function draw(time=0,view=0){
   gl.viewport(0,0,c.width,c.height);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
   gl.uniform1f(phase,Math.PI*2*(time%1));gl.uniform1i(mode,view);gl.uniform1f(aspect,c.width/c.height);
   gl.drawElements(gl.TRIANGLES,ids.length,gl.UNSIGNED_SHORT,0);
 }
 return {draw,renderer};
}
window.plate=plate;
})();
