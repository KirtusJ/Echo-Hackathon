#version 430
in vec2 uv;
layout(location=0) out vec4 frag;
uniform sampler2D raw;
uniform sampler2D overlay;
uniform float opacity;
uniform float brightness;
uniform vec2 viewport;
float hash(vec2 p) {return fract(52.982*fract(.06711*p.x+.005837*p.y));}
void main() {
    vec2 p=vec2(uv.x,1.-uv.y);
    vec3 col=textureLod(raw,p,0.).rgb;
    vec3 glow=textureLod(raw,p,3.).rgb*.06 + textureLod(raw,p,6.).rgb*.07;
    vec2 q=uv-.5;
    col=(col+glow)*brightness*max(.1,1.-dot(q,q)*1.38);
    col=max(col-vec3(.0035),vec3(0.));
    col=1.-exp(-col*1.23);
    col=pow(col,vec3(.54,.55,.55))*opacity;
    float vignette=smoothstep(.0,.17,uv.y)*(1.-smoothstep(.77,1.,uv.y));
    col*=.085+.915*pow(vignette,1.60);
    col+=(hash(gl_FragCoord.xy)-.5)/255.;
    vec4 layer=textureLod(overlay,uv,0.);
    frag=vec4(mix(col,layer.rgb,layer.a),1.);
}
