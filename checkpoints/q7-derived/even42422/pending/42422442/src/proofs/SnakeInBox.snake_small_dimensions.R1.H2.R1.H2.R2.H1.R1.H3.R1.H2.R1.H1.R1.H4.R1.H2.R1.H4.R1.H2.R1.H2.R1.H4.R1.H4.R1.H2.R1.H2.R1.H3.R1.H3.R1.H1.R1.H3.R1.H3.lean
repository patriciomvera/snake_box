import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s36424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 6493884492663606050824) (lf 57349)) (node (lf 15772000427) (lf 878297595452440606) (lf 7969885249331675054128) (lf 15772000427)) (node (lf 44535120453641) (lf 139646433083408) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 8855301942174068244526) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3440961) (lf 7305658327697637818380) (lf 11476770955)) (node (lf 35737416605713) (lf 1135014320159031342) (lf 9076843033735778336848) (lf 35737416605713)) (node (lf 1712209) (lf 105565196386356) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 9298122893429356281928) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801187861) (lf 3416479) (lf 7969786151448175050766) (lf 46732801187861)) (node (lf 65424633159703) (lf 1008918477656555596) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 6346391615862070296604) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057660081) (lf 828747552983023628) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 123158188507292) (lf 12885450816) (lf 7674638250666331865110) (lf 123158188507292)) (node (lf 12953559197) (lf 774704900767711248) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 1134993975838097438) (lf 6241820749) (lf 6241820749)) (node (lf 13872483031964266987576) (lf 1044926383417786406) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 1597587) (lf 3522845) (lf 90169080578056) (lf 1597587)) (node (lf 130304007577771) (lf 1134996726899245086) (lf 127555697705016) (lf 130304007577771)) (node (lf 119311039013001) (lf 112160655638556) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274567) (lf 8855446057362144362542) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 3359055) (lf 9002839847275296391180) (lf 95118293049477)) (node (lf 132504104607917) (lf 1135006073083625524) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192721) (lf 131953610063926) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855504637150434525356) (lf 9371954907919625748556) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 30238650327059) (lf 86865915133968) (lf 118756785979406) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 138546787237955) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 7896071240443822080028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566549) (lf 698140415144149006) (lf 8389566549) (lf 8389566549))) (node (node (lf 12148121765) (lf 15033983072) (lf 8707800033984021921814) (lf 12148121765)) (node (lf 8523341879) (lf 864785690750451728) (lf 8523341879) (lf 8523341879)) (node (lf 9298167940976408625308) (lf 7895990184446622285868) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9335178535360133824700) (lf 1098975076504469552) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543577607) (lf 3309863) (lf 134149546344456) (lf 1543577607)) (node (lf 26941189349415) (lf 94563235029036) (lf 130855172161606) (lf 26941189349415)) (node (lf 59928820162573) (lf 116558836432926) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 8265060179407863906358) (lf 16577781927) (lf 16577781927))) (node (node (lf 81605370723237347941498886) (lf 3539287) (lf 8560262104693537964044) (lf 81605370723237347941498886)) (node (lf 31339638579221) (lf 105558351306816) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 123158724870216) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 9371954913417183887446) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 221195) (lf 112163272884240) (lf 9002983963562884136974) (lf 221195)) (node (lf 516147) (lf 1080987063388209219) (lf 516147) (lf 516147)) (node (lf 123159866687688) (lf 9371909845535072895004) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023543) (lf 1107970730014720014) (lf 2023543) (lf 2023543))) (node (node (lf 15503581351) (lf 783715955829489692) (lf 7969786164642314584102) (lf 15503581351)) (node (lf 11806208975238779568176) (lf 864790088797028368) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 9371810775139363586092) (lf 14967038111) (lf 14967038111)) (node (lf 1040481) (lf 16846225512) (lf 1040481) (lf 1040481)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 7969633027961332547596) (lf 13355901063)) (node (lf 131403384971431) (lf 900815587817930787) (lf 134155988795496) (lf 131403384971431)) (node (lf 8707854109071898132620) (lf 131952938975276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 1080969471202017344) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 3211625) (lf 7305649321597894688782) (lf 44531361882121)) (node (lf 101716973625493) (lf 1144021520621748288) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098997070630109332) (lf 17046683726) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129856716849) (lf 891797947497889800) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10551816850382935736334) (lf 139646432993296) (lf 134150351650836) (lf 10551816850382935736334)) (node (lf 1400987) (lf 10469212176) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 8264952079822667284510) (lf 1810587) (lf 1810587)) (node (lf 974965) (lf 1130500274499485732) (lf 974965) (lf 974965))) (node (node (lf 15637880997) (lf 1008895937198424092) (lf 9076734924254977064998) (lf 15637880997)) (node (lf 47833655336967) (lf 1080969471201902608) (lf 47833655336967) (lf 47833655336967)) (node (lf 106994141370981130044981282) (lf 8855446056262632734764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 1107994370387132486) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 8559919828922833928200) (lf 1138821)) (node (lf 1417261) (lf 900806791725080606) (lf 8707800048277673082928) (lf 1417261)) (node (lf 57730333810761) (lf 1080981565829988368) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693605) (lf 8265042160611307880494) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3547567) (lf 96766418878476) (lf 13624500363)) (node (lf 11215908654132681342992) (lf 1144021519413788718) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535523155985) (lf 117659824472116) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091621) (lf 9298239987019668127816) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136283283) (lf 3359103) (lf 9002803819577788989454) (lf 117110136283283)) (node (lf 135802102669491) (lf 1080976073842098252) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 7527046286976412385308) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919390896) (lf 891797947766325260) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 303139) (lf 13423370312) (lf 7305739397988488773654) (lf 303139)) (node (lf 16980091061) (lf 918820090991050768) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 8265105202209998159902) (lf 6241755165) (lf 6241755165)) (node (lf 2072827) (lf 1098969578946330662) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 7674638242969750470664) (lf 1409359877)) (node (lf 97318390243469) (lf 1144001175226966046) (lf 9076689898154307928120) (lf 97318390243469)) (node (lf 972891882211819656) (lf 123155772080156) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7449927719) (lf 9372080992216517935150) (lf 7449927719) (lf 7449927719))) (node (node (lf 774704907278172292) (lf 3539279) (lf 127552744914956) (lf 774704907278172292)) (node (lf 3691421747) (lf 100060793167926) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 112163071557696) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 1144031961552699470) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 95660598910992) (lf 134149948997646) (lf 118208171532435)) (node (lf 35737953558581) (lf 963886874261880899) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 8265042150715703230492) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576213) (lf 792718756098211854) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15369412773) (lf 16107724912) (lf 7969786163542802956324) (lf 15369412773)) (node (lf 12953575607) (lf 1080958476085461008) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 9371729710346070769708) (lf 8523620447) (lf 8523620447)) (node (lf 140204310388959) (lf 891813891691561016) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4764852231) (lf 3457325) (lf 8707908112678497615880) (lf 4764852231)) (node (lf 61026184060943) (lf 1008900880973979692) (lf 127557308317776) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 138549069316126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161865) (lf 8855446061760190873654) (lf 7584161865) (lf 7584161865))) (node (node (lf 86871016292486) (lf 3473755) (lf 9076842996352382992396) (lf 86871016292486)) (node (lf 64325255864357) (lf 963875884313002048) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 13690847308) (lf 64327403610133) (lf 64327403610133)) (node (lf 1080995317913796782) (lf 9372081019704308629600) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269899) (lf 116553870237712) (lf 9003056021156922195982) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 1135030264486920288) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 9372080982320913285148) (lf 761931) (lf 761931)) (node (lf 140204310421719) (lf 1098963531162615828) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11879637157) (lf 864776894858919964) (lf 7305739406784581795878) (lf 11879637157)) (node (lf 12953559217) (lf 954862082686615568) (lf 12953559217) (lf 12953559217)) (node (lf 6510288977) (lf 7822338316140471222316) (lf 6510288977) (lf 6510288977)) (node (lf 8523620417) (lf 16846323828) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 40133315338247) (lf 3408183) (lf 6493920523659648335884) (lf 40133315338247)) (node (lf 8781505959783715651750) (lf 918829992434565166) (lf 8707800060372300988486) (lf 8781505959783715651750)) (node (lf 61028331806795) (lf 100067235512366) (lf 61028331806795) (lf 61028331806795)) (node (lf 15772246187) (lf 9298113881832055013440) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090457605750796) (lf 3244399) (lf 6789149494732342476814) (lf 10035389090457605750796)) (node (lf 6936804533563976614036) (lf 954873077803057219) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587207) (lf 138552693194836) (lf 48934106587207) (lf 48934106587207)) (node (lf 7584194609) (lf 1071941932593037320) (lf 7584194609) (lf 7584194609))) (node (node (lf 86441664369572064459407374) (lf 10940039198) (lf 6494001593950499291158) (lf 86441664369572064459407374)) (node (lf 4362575925) (lf 12080021520) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 864777995108745246) (lf 1826971) (lf 1826971)) (node (lf 7986815065) (lf 972867689868099620) (lf 7986815065) (lf 7986815065))) (node (node (lf 15637815433) (lf 1080949679992627228) (lf 7674674293757002055728) (lf 15637815433)) (node (lf 98531217821732469624815622) (lf 109956397858832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 9372026947921477763116) (lf 1876163) (lf 1876163)) (node (lf 3449251) (lf 1130534362313244752) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 78074452492296) (lf 1138823)) (node (lf 26941055082509) (lf 89620801503262) (lf 8707836077074692112432) (lf 26941055082509)) (node (lf 12101532535098593321030) (lf 1144052852273938448) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15638241445) (lf 963865983540903982) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 3342663) (lf 8560081960708442816524) (lf 24740957921293)) (node (lf 11879702701) (lf 918841538447507508) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412305) (lf 139650057355316) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091565) (lf 1008918473160114252) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136283269) (lf 3506559) (lf 7674674275065304383502) (lf 117110136283269)) (node (lf 135802102669479) (lf 1144026463994478659) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 8264925057125391384604) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896691) (lf 1044920335097200652) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 639043) (lf 9002839852772854530070) (lf 1400995)) (node (lf 9298023808193998979228) (lf 864777994168942608) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980386013) (lf 9298167906335885885470) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 16845766704) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 8781478916191355863048) (lf 9463472261)) (node (lf 130303739076749) (lf 810742501865848876) (lf 8781587028970692018232) (lf 130303739076749)) (node (lf 1663051) (lf 94568603549726) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 918833285265195060) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046286980775231620) (lf 3391829) (lf 8560181039900245147660) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 1144014371850010678) (lf 12148170899) (lf 12148170899)) (node (lf 131955422757064) (lf 123158187999296) (lf 131955422757064) (lf 131955422757064)) (node (lf 61030076637231) (lf 1144052852273938510) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 963857191810515078) (lf 100060054863888) (lf 7969930266636251168782) (lf 963857191810515078)) (node (lf 106115288719541) (lf 1135023665269669972) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973385289) (lf 9298077833243826683932) (lf 5973385289) (lf 5973385289)) (node (lf 139104664461493) (lf 1130512367651176462) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1368103) (lf 17046986878) (lf 118758262374436) (lf 1368103)) (node (lf 12819292335) (lf 900815587817930768) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 9297969755648862617644) (lf 6376054815) (lf 6376054815)) (node (lf 1148555360443547838) (lf 13288824902) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 9597689991) (lf 3440943) (lf 5534662810227242549260) (lf 9597689991)) (node (lf 91276186993368266130636814) (lf 1080971124496269356) (lf 135253889826896) (lf 91276186993368266130636814)) (node (lf 114912724082829) (lf 100067101294636) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257865) (lf 918839882334961728) (lf 15638257865) (lf 15638257865))) (node (node (lf 783713206178758790) (lf 3375457) (lf 6124994650483552600078) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 1080969474624847936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771155) (lf 131955086458956) (lf 134704738771155) (lf 134704738771155)) (node (lf 1974385) (lf 698134917183275016) (lf 1974385) (lf 1974385))) (node (node (lf 10478164998020038606868) (lf 131948911812624) (lf 9002803822876323872788) (lf 10478164998020038606868)) (node (lf 1548443) (lf 1135039055815114819) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 7084333437505344225310) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 891797948437413910) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12416589991) (lf 918820090991370268) (lf 118758396592166) (lf 12416589991)) (node (lf 614467) (lf 100060793061392) (lf 614467) (lf 614467)) (node (lf 15101321425) (lf 9298077842039919706156) (lf 15101321425) (lf 15101321425)) (node (lf 8389533793) (lf 936857584546742342) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1188989885118226438) (lf 3391803) (lf 6493929530858903093260) (lf 1188989885118226438)) (node (lf 8781505959233624260750) (lf 107214061289518) (lf 9002983994349209714758) (lf 8781505959233624260750)) (node (lf 61028331806735) (lf 11677581358) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 9298167925027583557696) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 3424627) (lf 7969741115451901263886) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 1135017065582231619) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 138552827412566) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192107241) (lf 698140415009931276) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14966579343) (lf 11678277678) (lf 7674593214670058078230) (lf 14966579343)) (node (lf 4094074925) (lf 13690830864) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 8855337962174994251806) (lf 2056395) (lf 2056395)) (node (lf 958553) (lf 792724804284579878) (lf 958553) (lf 958553))) (node (node (lf 1044931881714614408) (lf 1135014318951071772) (lf 114361021104176) (lf 1044931881714614408)) (node (lf 1035945575462789314) (lf 112155421147152) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892547) (lf 7379517380278345973806) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 1071975468972752984) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 8707502788712033533960) (lf 1204363)) (node (lf 90671650296583557193433100) (lf 963857187447791646) (lf 9003074054247129382960) (lf 90671650296583557193433100)) (node (lf 128107668906183) (lf 98966515908636) (lf 128107668906183) (lf 128107668906183)) (node (lf 1099008067021611172) (lf 1144009971320078382) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 81000834017446539126980612) (lf 3440973) (lf 101164465455116) (lf 81000834017446539126980612)) (node (lf 16174686383) (lf 1008905283517022260) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192781) (lf 12214452278) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307497500845) (lf 8265096220299510841420) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087049461892) (lf 1597456) (lf 9002839848374808018958) (lf 954862087049461892)) (node (lf 135801968320663) (lf 123158389325902) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 8264961085922410414108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 1071941932861472780) (lf 16577880243) (lf 16577880243))) (node (node (lf 55528894341157) (lf 14362001475) (lf 127553416003606) (lf 55528894341157)) (node (lf 4362592287) (lf 1144001175226662928) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 9372080983420424912926) (lf 14832803997) (lf 14832803997)) (node (lf 1139548161054703836) (lf 972874286937866288) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 114358336749576) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 900827139401121836) (lf 114362497499206) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 105563719991326) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 9371909858729212428340) (lf 16577847527) (lf 16577847527))) (node (node (lf 43432789811215) (lf 3359063) (lf 7969930265536739541004) (lf 43432789811215)) (node (lf 16308920467) (lf 918839888039215168) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 112163608428616) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 9371954912317672259668) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269787) (lf 109962102112272) (lf 9002947934765865107470) (lf 1269787)) (node (lf 105565532897460) (lf 1080981565829988419) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509769) (lf 1134992876326469660) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513980596) (lf 1044920335231418382) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10847144907794593103878) (lf 711654507528044572) (lf 8707836070477622345764) (lf 10847144907794593103878)) (node (lf 17114325167) (lf 1008901980485435408) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 7822284272944942678060) (lf 15101321431) (lf 15101321431)) (node (lf 8523849841) (lf 14496784472) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 10134610055) (lf 3178801) (lf 6789041407241773760524) (lf 10134610055)) (node (lf 105015240155303) (lf 1144008871808360492) (lf 134154915053656) (lf 105015240155303)) (node (lf 130306960629901) (lf 11543363628) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145161) (lf 9298077853035035983936) (lf 16175145161) (lf 16175145161))) (node (node (lf 26939175854089) (lf 3514795) (lf 7305586271203111387150) (lf 26939175854089)) (node (lf 134702322573461) (lf 1135012667535679552) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 14362001486) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211049) (lf 792718755695558664) (lf 7584211049) (lf 7584211049))) (node (node (lf 12684861581) (lf 138549404860432) (lf 114359142055956) (lf 12684861581)) (node (lf 1564827) (lf 1144046259834699888) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 9297942726354516951070) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 1071941933532561430) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 15637733513) (lf 954848888547205148) (lf 7969885243834116915238) (lf 15637733513)) (node (lf 1728707) (lf 918839882200645648) (lf 1728707) (lf 1728707)) (node (lf 15101272273) (lf 9298113870836938735660) (lf 15101272273) (lf 15101272273)) (node (lf 925761) (lf 1044943973456347206) (lf 925761) (lf 925761)))) (node (node (node (lf 109960357789828) (lf 3522875) (lf 8560027917512914272268) (lf 109960357789828)) (node (lf 62125695688749) (lf 1080959579020197934) (lf 8781623070961850581072) (lf 62125695688749)) (node (lf 100949364581849158054887438) (lf 131953073193006) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 68726792233005) (lf 9372081002112122585152) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 3187075) (lf 6789194530728616263694) (lf 14161207443)) (node (lf 31339772698647) (lf 112155421147203) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 139653010145376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074417) (lf 792710503452598284) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15101075615) (lf 12080144436) (lf 9076545764274534137878) (lf 15101075615)) (node (lf 8389107757) (lf 15033171984) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 9298077834343338311710) (lf 6510321749) (lf 6510321749)) (node (lf 860249) (lf 891803996086911014) (lf 860249) (lf 860249))) (node (node (lf 1400875) (lf 774708756708950046) (lf 130853695766576) (lf 1400875)) (node (lf 1035945575395639430) (lf 1144026463994478608) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 7379562416274619760686) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 1108013062084804712) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90119) (lf 3162383) (lf 76974940848136) (lf 90119)) (node (lf 11745452171) (lf 810734798842003486) (lf 9076689893756261417008) (lf 11745452171)) (node (lf 57730333745223) (lf 1080980466318344208) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 9298023799943902789678) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 3473729) (lf 7969741114352389636108) (lf 13624254603)) (node (lf 62126769446957) (lf 1144009971319816227) (lf 9076870055333542608976) (lf 62126769446957)) (node (lf 44535523156041) (lf 109963242962996) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639757) (lf 8855446071655795523656) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182981059645083369476) (lf 3473789) (lf 8560081961807954444302) (lf 10182981059645083369476)) (node (lf 93696104730989123407855654) (lf 1008918473160097859) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415315) (lf 7526983236581629083676) (lf 135804250415315) (lf 135804250415315)) (node (lf 132506789224625) (lf 828739305504964620) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 123158188507292) (lf 13087801408) (lf 7969786155846221561878) (lf 123158188507292)) (node (lf 16980123837) (lf 783712100156669968) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 1144001175227056158) (lf 8389369941) (lf 8389369941)) (node (lf 1024123) (lf 1130531060959739942) (lf 1024123) (lf 1024123)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 91268592222216) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1134993975838007326) (lf 129754720993336) (lf 95119232770189)) (node (lf 128107132035209) (lf 10469621788) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 9298167915131978907694) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093893) (lf 3408207) (lf 108861046964236) (lf 112710479093893)) (node (lf 16174817457) (lf 1144013272338382900) (lf 16174817457) (lf 16174817457)) (node (lf 101553901283135817486237712) (lf 138550679928886) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9298240007368015970476) (lf 1135023662652096590) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47830836371475) (lf 94568939094032) (lf 127552879132686) (lf 47830836371475)) (node (lf 9076653869361651826838) (lf 138551552344142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 9298023790048298139676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 675618017685717006) (lf 8389566517) (lf 8389566517))) (node (node (lf 11611185285) (lf 16107044899) (lf 8560262110191096102934) (lf 11611185285)) (node (lf 4228243487) (lf 900814488306286608) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 8264925065921484406828) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 1107982275759226928) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 135249057988616) (lf 2617319431)) (node (lf 34637904994343) (lf 107213927071788) (lf 134153707094086) (lf 34637904994343)) (node (lf 12249124504285802504266) (lf 117658348077086) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15503777959) (lf 1008906378532208694) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911371) (lf 3359067) (lf 8707836057283482812428) (lf 96217938911371)) (node (lf 29140480991253) (lf 107215269249088) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309182611) (lf 131954818023496) (lf 16309182611) (lf 16309182611)) (node (lf 140203773452463) (lf 9372026971011221946454) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286299) (lf 10939383824) (lf 9076770939857856561166) (lf 1286299)) (node (lf 516139) (lf 1080987068958376032) (lf 516139) (lf 516139)) (node (lf 123159866671304) (lf 8855446047466539712540) (lf 123159866671304) (lf 123159866671304)) (node (lf 8523800663) (lf 747682760227078164) (lf 8523800663) (lf 8523800663))) (node (node (lf 15503646887) (lf 810737553593761820) (lf 8560081975002093977638) (lf 15503646887)) (node (lf 12953575609) (lf 900818886352863248) (lf 12953575609) (lf 12953575609)) (node (lf 17114587295) (lf 7527172396562072010796) (lf 17114587295) (lf 17114587295)) (node (lf 1040449) (lf 15838961772) (lf 1040449) (lf 1040449)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 8559928838321111941132) (lf 13356032135)) (node (lf 131403384971407) (lf 900815593925050414) (lf 135255500439656) (lf 131403384971407)) (node (lf 1062970472097464460) (lf 138550008840236) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726059) (lf 1135012667535769664) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398541) (lf 3309929) (lf 7969732108252646506510) (lf 44533509398541)) (node (lf 134702591025317) (lf 918844288233209928) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364884) (lf 117661971955796) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7584194665) (lf 936833943771676680) (lf 7584194665) (lf 7584194665))) (node (node (lf 10551960965571011592206) (lf 139651063988240) (lf 8707800032884510294036) (lf 10551960965571011592206)) (node (lf 2056363) (lf 10603446288) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 9297969747952281223198) (lf 1827027) (lf 1827027)) (node (lf 974953) (lf 11007123492) (lf 974953) (lf 974953))) (node (node (lf 15637717129) (lf 1008892084880957468) (lf 9002983976757023670310) (lf 15637717129)) (node (lf 56630687948871) (lf 1135012667535654928) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 9298167914032467279916) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 1044949473161969744) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3408145) (lf 9076428662987640897544) (lf 1204357)) (node (lf 26941055131685) (lf 900827138461597726) (lf 9002947953457562779696) (lf 26941055131685)) (node (lf 48933703852041) (lf 1144037459110920208) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564517) (lf 8855337970971087274030) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 7305703363693911605260) (lf 7453250302387237781643)) (node (lf 11216124835161333678124) (lf 864790095440904244) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62127843434569) (lf 123157382692916) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823949) (lf 9372026963314640552008) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339626117) (lf 3383707) (lf 9076590795872761413646) (lf 99516339626117)) (node (lf 105015777091751) (lf 1135019264605519939) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 774704903049543708) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367650955440) (lf 936833944040112140) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 319523) (lf 13690830915) (lf 7674674279463350894614) (lf 319523)) (node (lf 12684992669) (lf 85767141687312) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 8855401012569777553438) (lf 8389369885) (lf 8389369885)) (node (lf 2089211) (lf 1107976778201088038) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 7969786148149640167432) (lf 2483101701)) (node (lf 103915728511117) (lf 1144021518340046878) (lf 7969930289725995352120) (lf 103915728511117)) (node (lf 1044949476249747592) (lf 131951865233436) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986798663) (lf 8264961099116549947444) (lf 7986798663) (lf 7986798663))) (node (node (lf 918820095354028164) (lf 3244369) (lf 129751768203276) (lf 918820095354028164)) (node (lf 3691405331) (lf 1008906378532118582) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353741) (lf 12885540928) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574799) (lf 1080987063388209230) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118208171532423) (lf 95668450738192) (lf 7674737325460087685134) (lf 118208171532423)) (node (lf 3825655861) (lf 1008922871206674499) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 7896125283639350624284) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576181) (lf 828747553117241358) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99517413499013) (lf 16912769148) (lf 9002803831672416895012) (lf 99517413499013)) (node (lf 12953575599) (lf 1135001672419213328) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 7527082324569524437036) (lf 6510338079) (lf 6510338079)) (node (lf 140204310388927) (lf 891813889544077368) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617434119) (lf 3506477) (lf 8781695088973470040072) (lf 2617434119)) (node (lf 25841409253391) (lf 1008913530458210348) (lf 129756331606096) (lf 25841409253391)) (node (lf 12249124504285601153036) (lf 139648580960286) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13282160193960349040712) (lf 9298167919530025418806) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95667109314694) (lf 3490139) (lf 8781713105571002810380) (lf 95667109314694)) (node (lf 64325255864341) (lf 963875879145463872) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262711230546) (lf 116561923440716) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1144046262788374702) (lf 96767426125872) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1286173) (lf 117653516083216) (lf 9076842997451894620174) (lf 1286173)) (node (lf 1564861) (lf 1144037461594194016) (lf 1564861) (lf 1564861)) (node (lf 1007709) (lf 7527046288075924013086) (lf 1007709) (lf 1007709)) (node (lf 140204310421687) (lf 747682760361295894) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12416508069) (lf 878307490923020316) (lf 7969822193439333613606) (lf 12416508069)) (node (lf 12953526449) (lf 1135006070465789968) (lf 12953526449) (lf 12953526449)) (node (lf 12986944728738600517712) (lf 7896125292435443646508) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1024113) (lf 16510050422) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1188959098322862084) (lf 3424567) (lf 6789068428839538032652) (lf 1188959098322862084)) (node (lf 8781442908838841073806) (lf 918841538044854318) (lf 8781587036667273412678) (lf 8781442908838841073806)) (node (lf 52232238784583) (lf 105564793733166) (lf 52232238784583) (lf 52232238784583)) (node (lf 9224444023324234301610) (lf 9371900858127027437632) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605750792) (lf 3285391) (lf 91268994875406) (lf 10035389090457605750792)) (node (lf 9002857885867424759972) (lf 963880277192015939) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 139652204838996) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161841) (lf 698136016963354636) (lf 7584161841) (lf 7584161841))) (node (node (lf 10671546511) (lf 10603749406) (lf 6789149499130388987926) (lf 10671546511)) (node (lf 4362575917) (lf 12214255632) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 7896071241543333707806) (lf 1728715) (lf 1728715)) (node (lf 7986815033) (lf 1062939682415673380) (lf 7986815033) (lf 7986815033))) (node (node (lf 15637880969) (lf 1080971123422527516) (lf 8707691961886615994416) (lf 15637880969)) (node (lf 98531217821735768159698950) (lf 954873077803057168) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876131) (lf 9372080991117006307372) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 1098992668690514000) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 7305550239107557474312) (lf 1204359)) (node (lf 59926672416805) (lf 86866653634590) (lf 9076770958549554233392) (lf 59926672416805)) (node (lf 119311039013063) (lf 86871887822876) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443613413) (lf 1008901980485697582) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143965709) (lf 3457353) (lf 8781442889593360089100) (lf 42333143965709)) (node (lf 106114751783085) (lf 98961281540148) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843434513) (lf 105565330604086) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057627309) (lf 1080976068271784012) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 810733704834072708) (lf 3244417) (lf 7969822180245194080270) (lf 810733704834072708)) (node (lf 135802102669463) (lf 1144026468625399884) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 9297942725255005323292) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662547) (lf 1130531059214909452) (lf 16443662547) (lf 16443662547))) (node (node (lf 1466531) (lf 1597518) (lf 108861718052886) (lf 1466531)) (node (lf 1564735) (lf 900806791724777488) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 9371954882630858309662) (lf 15101304989) (lf 15101304989)) (node (lf 8389566573) (lf 891809493645049904) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 9002839845076273135624) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 864785697394393132) (lf 9002947957855609290808) (lf 6936768500368374268044)) (node (lf 5302231115) (lf 95668115193886) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 8265060178308352278580) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828892453707908) (lf 3424597) (lf 8707754992490189996044) (lf 918828892453707908)) (node (lf 16308936883) (lf 1144014369366499382) (lf 16308936883) (lf 16308936883)) (node (lf 131956429430988) (lf 131954281152576) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826438094895) (lf 9371909876321398472788) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 963870386419851410) (lf 105564055535632) (lf 8560226076996030562318) (lf 963870386419851410)) (node (lf 12416639157) (lf 1135023662652096579) (lf 12416639157) (lf 12416639157)) (node (lf 6510288969) (lf 9371864809538799108124) (lf 6510288969) (lf 6510288969)) (node (lf 139104664330421) (lf 936833944174329870) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30239724199943) (lf 17046683715) (lf 127554355527716) (lf 30239724199943)) (node (lf 12819292319) (lf 918829986595848208) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 7527091331768779194412) (lf 8523604047) (lf 8523604047)) (node (lf 1148555359906676926) (lf 16845946950) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 6051171644292049518604) (lf 10134560903)) (node (lf 91277957880799342247591950) (lf 1135001675037114412) (lf 127557845188696) (lf 91277957880799342247591950)) (node (lf 130305886871693) (lf 105564659515436) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789388489) (lf 7822338327135587500096) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9346855575561) (lf 3408225) (lf 6493929531958414721038) (lf 9346855575561)) (node (lf 93091568025198314593337364) (lf 1080969471201927232) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530389) (lf 138552156323916) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584211053) (lf 698136016694919176) (lf 7584211053) (lf 7584211053))) (node (node (lf 10478164998020038606860) (lf 131952334995472) (lf 8560117993903508357140) (lf 10478164998020038606860)) (node (lf 2056381) (lf 1135039060579942512) (lf 2056381) (lf 2056381)) (node (lf 1007711) (lf 7895990176750040891422) (lf 1007711) (lf 1007711)) (node (lf 140204310192311) (lf 936833944711200790) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15637815463) (lf 918841536836894748) (lf 127554489745446) (lf 15637815463)) (node (lf 680003) (lf 1080963973643681808) (lf 680003) (lf 680003)) (node (lf 123709890961617) (lf 1008900880974069804) (lf 123709890961617) (lf 123709890961617)) (node (lf 8389533761) (lf 1130517868967493702) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1188989885118226436) (lf 3440955) (lf 6789140486433576091660) (lf 1188989885118226436)) (node (lf 1450033) (lf 1008901984982138926) (lf 9076770970644182138950) (lf 1450033)) (node (lf 61028197523471) (lf 116559910174766) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 9371954901322555981888) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 3252619) (lf 8560036925811680657422) (lf 12013707411)) (node (lf 1499191) (lf 1135017070347386952) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 139652339056726) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107217) (lf 738675560435449868) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8191210140077751713934) (lf 11677491246) (lf 7969741119849947774998) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 638992) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 9298059819944828796958) (lf 1663131) (lf 1663131)) (node (lf 958521) (lf 1130500274633703462) (lf 958521) (lf 958521))) (node (node (lf 1044936279761125512) (lf 1144003926019784732) (lf 118759067680816) (lf 1044936279761125512)) (node (lf 963880284776317062) (lf 954875276826345488) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892515) (lf 819750794927980590) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 1130533264412213352) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335435) (lf 3440925) (lf 9002650693891923230728) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 1008893184392585246) (lf 108863999754296) (lf 90673421238059478307651596)) (node (lf 119310502125705) (lf 100066027552796) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 8265096203806836424750) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 3457357) (lf 7305739392490930634764) (lf 95118293049483)) (node (lf 132504104607919) (lf 1008905279020490804) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750395921) (lf 116560447045686) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127393965) (lf 9371909871923351961676) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230220957683957892) (lf 85766403489808) (lf 9076626824669780443150) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 131948912164931) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 9297978754052024352796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16309182643) (lf 1130534357749841932) (lf 16309182643) (lf 16309182643))) (node (node (lf 10773348927599370608674) (lf 15033172003) (lf 129752439291926) (lf 10773348927599370608674)) (node (lf 8523358271) (lf 783720896249823248) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 7084333445201925619756) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703804) (lf 1044931880975925296) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 118756383326216) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 918828892922937388) (lf 118760544075846) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 109961766567966) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 8855446060660679245876) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863553039) (lf 3408215) (lf 8560226075896518934540) (lf 43433863553039)) (node (lf 8929043885775664726162) (lf 918839882200670272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 13422411848) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735783) (lf 9372081013107238862932) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 237595) (lf 109955995164688) (lf 9076734911060837531662) (lf 237595)) (node (lf 499763) (lf 1135024762163740739) (lf 499763) (lf 499763)) (node (lf 123709622493385) (lf 1144000075715428380) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041812513849524) (lf 1071941932995690510) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10847144912192639614982) (lf 878288799225069596) (lf 96768163708966) (lf 10847144912192639614982)) (node (lf 17114325151) (lf 1080959575597105168) (lf 17114325151) (lf 17114325151)) (node (lf 17114603743) (lf 7896071249239915102252) (lf 17114603743) (lf 17114603743)) (node (lf 8523849825) (lf 14496522328) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 11208351879) (lf 3211569) (lf 78074720927756) (lf 11208351879)) (node (lf 97318524477583) (lf 819750794189783086) (lf 135254426697816) (lf 97318524477583)) (node (lf 1062970472298815690) (lf 116559775957036) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1080992019110461640) (lf 9371864829330008408128) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361898505) (lf 3539297) (lf 7674521152677973508110) (lf 44531361898505)) (node (lf 103916265447589) (lf 1135014321366990912) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206549) (lf 15033172046) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856913489) (lf 828747552714588168) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14832345229) (lf 138546787147792) (lf 118757188632596) (lf 14832345229)) (node (lf 2056383) (lf 1144052854756982908) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 9371729702649489375262) (lf 1810643) (lf 1810643)) (node (lf 1144050111280234678) (lf 1098963531296833558) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 11879620745) (lf 954870333855924252) (lf 9076689888258703278118) (lf 11879620745)) (node (lf 1630279) (lf 105558351282192) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764496) (lf 8265105209906579554348) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 794689) (lf 1071965573368102982) (lf 794689) (lf 794689)))) (node (node (node (lf 1006739467) (lf 3350935) (lf 9002749775282748817420) (lf 1006739467)) (node (lf 35737416622097) (lf 1080959575597277230) (lf 9076770976141740277840) (lf 35737416622097)) (node (lf 100949364644900102929465358) (lf 138550143057966) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630956) (lf 1008916274136858696) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 96766553096206) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 112163272900684) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511405016791359471638) (lf 138554572243056) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507191877809) (lf 792718755963994124) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15101075613) (lf 12215148598) (lf 6789194535126662774806) (lf 15101075613)) (node (lf 8389107741) (lf 16107044880) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 963857187447881758) (lf 6510321741) (lf 6510321741)) (node (lf 860217) (lf 936839992360697894) (lf 860217) (lf 860217))) (node (node (lf 3154485291) (lf 878296495940796446) (lf 134152230699056) (lf 3154485291)) (node (lf 1646665) (lf 116553870327824) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 864786791201767470) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 1130534364192292972) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 7674476113383164837896) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 819741998096760862) (lf 7969930285327948841008) (lf 15772016811)) (node (lf 48933166964745) (lf 1135023662652096528) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 900815588220796974) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3506497) (lf 8707610877302113878028) (lf 11476787339)) (node (lf 62125695672337) (lf 1144009973803499566) (lf 9003056061838852423768) (lf 62125695672337)) (node (lf 53331750412365) (lf 112162266251316) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639725) (lf 9298167929425630068808) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626131) (lf 3506557) (lf 8707655914397899292686) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 1080976071694614604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 8264852999531353325596) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587536) (lf 10403020812) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15033958558) (lf 13423108168) (lf 8560081966206000955414) (lf 15033958558)) (node (lf 12685058221) (lf 864776894657298448) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 8265096195010743402526) (lf 6241820701) (lf 6241820701)) (node (lf 1040507) (lf 1071947981182058534) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1089541) (lf 3408159) (lf 6789194527430081380360) (lf 1089541)) (node (lf 130303739125925) (lf 1135014319085289502) (lf 7674737348549831868472) (lf 130303739125925)) (node (lf 128107668906121) (lf 116558702215196) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986864231) (lf 9371954891426951331886) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835717) (lf 3457359) (lf 114358605185036) (lf 112711552835717)) (node (lf 1080969475564880044) (lf 1144013269854871604) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 101553901350691461298487312) (lf 139650191573046) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9298226494919463764140) (lf 1008923970718318670) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47832447049751) (lf 94562496643088) (lf 129751902421006) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 139646433083459) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 9371810766343270563868) (lf 1777753) (lf 1777753)) (node (lf 7852433461) (lf 738675560569667598) (lf 7852433461) (lf 7852433461))) (node (node (lf 15369347237) (lf 16107462768) (lf 6789194542823244169252) (lf 15369347237)) (node (lf 8523341871) (lf 918828887084204048) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 8855220876281263800364) (lf 6510338135) (lf 6510338135)) (node (lf 8523800687) (lf 12349300792) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4764803079) (lf 3375405) (lf 9076689871766028861448) (lf 4764803079)) (node (lf 26941189316623) (lf 963864884029186092) (lf 135253218738246) (lf 26941189316623)) (node (lf 12249052440094493458444) (lf 123155906297886) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9076870068535266164902) (lf 8265105215404137693238) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911367) (lf 3391835) (lf 8707908114877520871436) (lf 96217938911367)) (node (lf 64324987412517) (lf 954868685058244672) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 138551887888456) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144046262788374758) (lf 9298240000213807661152) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1302683) (lf 5235040272) (lf 8707908115977032499214) (lf 1302683)) (node (lf 1007679) (lf 1135030262339436640) (lf 1007679) (lf 1007679)) (node (lf 778333) (lf 9298167905236374257692) (lf 778333) (lf 778333)) (node (lf 8523800631) (lf 10403086356) (lf 8523800631) (lf 8523800631))) (node (node (lf 15503515783) (lf 819740898585133084) (lf 9076590809066900946982) (lf 15503515783)) (node (lf 12953575601) (lf 918833285130780688) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 900814488709169196) (lf 1843297) (lf 1843297)) (node (lf 8523751521) (lf 15973179502) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 7305658333200028598407) (lf 3522869) (lf 8707502790911056789516) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 900815587818102830) (lf 134156257230956) (lf 131403384938639)) (node (lf 1062970472298815628) (lf 139649520484396) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16040943819) (lf 1144019866924728384) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398537) (lf 3342697) (lf 8781388847497343172622) (lf 44533509398537)) (node (lf 134702591025301) (lf 109956397858883) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269854716052) (lf 123159530176596) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129722695729) (lf 972862740790706184) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960982613777399830) (lf 10940022812) (lf 8781587009179482718228) (lf 10551960982613777399830)) (node (lf 9224227824150015983770) (lf 11543085072) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 8264961087021922041886) (lf 1827019) (lf 1827019)) (node (lf 974937) (lf 891802896575283236) (lf 974937) (lf 974937))) (node (node (lf 12416589961) (lf 1008913529384468508) (lf 101166881374256) (lf 12416589961)) (node (lf 47834057990151) (lf 1144019866924613648) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925349) (lf 9371954890327439704108) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 1130533262801600592) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 6493893499862860808200) (lf 1335429)) (node (lf 59926672416811) (lf 918821190502998046) (lf 9076734929752535203888) (lf 59926672416811)) (node (lf 57729796874249) (lf 1135039055815114768) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 9371846805035894243374) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3227975) (lf 7674638245168773726220) (lf 1155085)) (node (lf 11216124826914795126800) (lf 864790088998453300) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535523123217) (lf 131953475846196) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057823917) (lf 9372081006510169096264) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108525670533) (lf 3408255) (lf 101164599672846) (lf 117108525670533)) (node (lf 135802505339063) (lf 1135019269370642508) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164807) (lf 7895981168451274506268) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085497268139327664) (lf 1130517865075179532) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1351843) (lf 13691805772) (lf 7969822184643240591382) (lf 1351843)) (node (lf 16980091053) (lf 1080949679992307728) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 9371909846634584522782) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 1130538757541249062) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 101164197019656) (lf 2483134469)) (node (lf 130304007577741) (lf 783720904101576748) (lf 8560226100085774745656) (lf 130304007577741)) (node (lf 1044953874296258696) (lf 138548935098396) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986798631) (lf 7822284277342989189172) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828891447050372) (lf 3342673) (lf 7674737324360576057356) (lf 918828891447050372)) (node (lf 7717969971) (lf 1080963973643788342) (lf 7717969971) (lf 7717969971)) (node (lf 132506252353737) (lf 116561118134336) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574767) (lf 1135030259721961550) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782210711) (lf 95662008287248) (lf 7969885230639977381902) (lf 118209782210711)) (node (lf 4362543159) (lf 1008922877850550356) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 8265060165114212745244) (lf 5973401673) (lf 5973401673)) (node (lf 134706483601589) (lf 10403037198) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 125906229502117) (lf 16912449603) (lf 108862657576996) (lf 125906229502117)) (node (lf 12953575583) (lf 819750793317302288) (lf 12953575583) (lf 12953575583)) (node (lf 6376054863) (lf 8264952087519248678956) (lf 6376054863) (lf 6376054863)) (node (lf 1148555360443678942) (lf 936849887965347896) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4764917767) (lf 3359023) (lf 9076842994153359736840) (lf 4764917767)) (node (lf 34637770711055) (lf 1080958479508570156) (lf 130855843250256) (lf 34637770711055)) (node (lf 12249124504285802504204) (lf 95669054717996) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132506789404873) (lf 9371954895824997842998) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95668115988618) (lf 3539291) (lf 9003074034455920082956) (lf 95668115988618)) (node (lf 64324987297813) (lf 1008911880586788928) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544200349672429731860) (lf 117661435084876) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1144046262788341934) (lf 127553751703656) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10478020865789331144716) (lf 123156241842192) (lf 8781713106670514438158) (lf 10478020865789331144716)) (node (lf 1548467) (lf 1144037459110920259) (lf 1548467) (lf 1548467)) (node (lf 761883) (lf 8264916051025648255006) (lf 761883) (lf 761883)) (node (lf 135805995245751) (lf 792718756635082774) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11208532105) (lf 900805692213452828) (lf 108862791794726) (lf 11208532105)) (node (lf 869299194305118384) (lf 864791188308672528) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025179345) (lf 8265060173910305767468) (lf 123710025179345) (lf 123710025179345)) (node (lf 1024097) (lf 16509788278) (lf 1024097) (lf 1024097)))) (node (node (node (lf 9740205138888510980100) (lf 3522871) (lf 7305577262904345001996) (lf 9740205138888510980100)) (node (lf 8781505959783715651726) (lf 95668451000366) (lf 9002947965552190685254) (lf 8781505959783715651726)) (node (lf 61028331806791) (lf 109962840309806) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941613) (lf 9371909865326282195008) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605734408) (lf 3482023) (lf 7305658328797149446158) (lf 10035389090457605734408)) (node (lf 9002857885867424759956) (lf 1008916280780783688) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 123159664394326) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 698139315498287116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12819095703) (lf 11544059948) (lf 91269531746326) (lf 12819095703)) (node (lf 4362575901) (lf 12885426192) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 8855301933377975222302) (lf 2056403) (lf 2056403)) (node (lf 7986683961) (lf 1130533259848810532) (lf 7986683961) (lf 7986683961))) (node (node (lf 828759099600830600) (lf 1134996726765027356) (lf 9002839867066505691184) (lf 828759099600830600)) (node (lf 118210990497927) (lf 1080973869248479248) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 7379508373079091216430) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 1107999867945271376) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 7674485120582419595272) (lf 1335431)) (node (lf 59926672416781) (lf 107212987547678) (lf 9076843016143592292400) (lf 59926672416781)) (node (lf 128107132035271) (lf 94568469331996) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 1080959575597367342) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217707533) (lf 3375437) (lf 9002803818478277361676) (lf 42334217707533)) (node (lf 132503030849709) (lf 954862087988478004) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418185) (lf 109963377180726) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590605) (lf 1135019264605536332) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954848892909928580) (lf 1335312) (lf 8560117990604973473806) (lf 954848892909928580)) (node (lf 135801968418983) (lf 116553870327875) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976533143) (lf 8264952078723155656732) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662515) (lf 1062934733606715404) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 14228414548) (lf 114359276273686) (lf 1351717)) (node (lf 4362592311) (lf 1080950779503951888) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 9298239963929923944478) (lf 14832804045) (lf 14832804045)) (node (lf 114852565098911132447113276) (lf 936845489918836784) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 9076626821371245559816) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 864785690951942188) (lf 9076734934150581715000) (lf 8707709976289488486564)) (node (lf 7181295691) (lf 98966650126366) (lf 7181295691) (lf 7181295691)) (node (lf 15638257863) (lf 1008905279020580916) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3473749) (lf 9002902897670079692812) (lf 1171471)) (node (lf 12282388627) (lf 900825489529700416) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430984) (lf 138551351017536) (lf 131956429430984) (lf 131956429430984)) (node (lf 110621361578709332567834670) (lf 8855446078252865290324) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 963870385950048390) (lf 105557613084688) (lf 8707800029585975410702) (lf 963870385950048390)) (node (lf 12953526455) (lf 1144030862041055299) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509781) (lf 1008892084881047580) (lf 123709622509781) (lf 123709622509781)) (node (lf 134705544077493) (lf 1130517865209397262) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 56628540203047) (lf 17047249022) (lf 129753378816036) (lf 56628540203047)) (node (lf 17114325175) (lf 95662746484752) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 8264961094718503436332) (lf 6375989279) (lf 6375989279)) (node (lf 9408965512754617893054) (lf 13959913552) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208302727) (lf 3506479) (lf 6124958620587021942796) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 1135014320024813612) (lf 129756868477016) (lf 91277957943850287122169870)) (node (lf 121510062301325) (lf 109962706092076) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175145189) (lf 7896125303430559924288) (lf 16175145189) (lf 16175145189))) (node (node (lf 26939175854093) (lf 3473761) (lf 6789077437138304417806) (lf 26939175854093)) (node (lf 93091568025198314593222676) (lf 1080971125838446656) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007239381) (lf 139651667968076) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856946257) (lf 738675560167014408) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 85837127663780156267462668) (lf 131948912074768) (lf 9002839851673342902292) (lf 85837127663780156267462668)) (node (lf 1564851) (lf 1144046257687216240) (lf 1564851) (lf 1564851)) (node (lf 679963) (lf 8264925058224903012382) (lf 679963) (lf 679963)) (node (lf 135805189939383) (lf 972862741730230294) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12416508041) (lf 85767142006812) (lf 129753513033766) (lf 12416508041)) (node (lf 1630403) (lf 1144014369366392848) (lf 1630403) (lf 1630403)) (node (lf 15101305049) (lf 1135001672419491884) (lf 15101305049) (lf 15101305049)) (node (lf 8389402689) (lf 972886381565771846) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13490004103) (lf 3473723) (lf 90169349013516) (lf 13490004103)) (node (lf 35737416622125) (lf 1008901980485607470) (lf 9076843028238220197958) (lf 35737416622125)) (node (lf 100949364644900102929465414) (lf 117659421818926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722466349) (lf 9298239982621621616704) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161191059) (lf 3424633) (lf 9002758783581515202574) (lf 14161191059)) (node (lf 31339772796967) (lf 1144024264971190339) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 131956428636256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107185) (lf 1130493675819008012) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12953313437) (lf 13087653934) (lf 8560036930209727168534) (lf 12953313437)) (node (lf 8389107765) (lf 14227767312) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 918821190637289502) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7852597337) (lf 828753601303609382) (lf 7852597337) (lf 7852597337))) (node (node (lf 1044936280432230536) (lf 1144000075715338268) (lf 127555160834096) (lf 1044936280432230536)) (node (lf 1035937878814244998) (lf 1080976068271767568) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990891) (lf 8264961095818015064110) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 1071984265065775208) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597579) (lf 3473693) (lf 9076437670186895654920) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 1080950779504255006) (lf 114361557975096) (lf 90673421238057828838834188)) (node (lf 128106595147913) (lf 105563585773596) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 8265105211006091182126) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093899) (lf 3490125) (lf 7674674273965792755724) (lf 112710479093899)) (node (lf 12953460909) (lf 1008913530995081268) (lf 12953460909) (lf 12953460909)) (node (lf 62127843418129) (lf 117659958689846) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368016167116) (lf 8855446073854818779212) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954862087519248516) (lf 107212852920336) (lf 108861181181966) (lf 954862087519248516)) (node (lf 9076653869361651925158) (lf 131954482479182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 9371765730346996776988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 1098963530625744908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10773348923200854310916) (lf 15033720928) (lf 8560181045397803286550) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 810742494416699408) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 7379481350381815316524) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054572732) (lf 1130533260654116912) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1105927) (lf 3227943) (lf 127552476479496) (lf 1105927)) (node (lf 8707709976289488437388) (lf 918841537910636588) (lf 127556637229126) (lf 8707709976289488437388)) (node (lf 1053954476615417994) (lf 112160789856286) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 9298167918430513791028) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 3424599) (lf 8707800028486463782924) (lf 43433863667727)) (node (lf 1482805) (lf 918841539252813888) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 116561655005256) (lf 16309199059) (lf 16309199059)) (node (lf 132507192058031) (lf 8855446079352376918102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253979) (lf 109964249595920) (lf 8560262105793049591822) (lf 253979)) (node (lf 499755) (lf 1144031961552699459) (lf 499755) (lf 499755)) (node (lf 123159866687700) (lf 8265096193911231774748) (lf 123159866687700) (lf 123159866687700)) (node (lf 1103514964915290292) (lf 1130534357884059662) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282355879) (lf 774708756574732316) (lf 7305703377987562766374) (lf 12282355879)) (node (lf 1581121) (lf 1135002771930857488) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 8265006130714777223212) (lf 15101321375) (lf 15101321375)) (node (lf 8523849793) (lf 16846094424) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 13355835527) (lf 3244337) (lf 7305550241306580729868) (lf 13355835527)) (node (lf 131403519221927) (lf 864786796906020910) (lf 129757942218856) (lf 131403519221927)) (node (lf 990906280989769868) (lf 117659287601196) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7449976939) (lf 963875879145553984) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398543) (lf 3309923) (lf 7969669057857863204878) (lf 44533509398543)) (node (lf 103916265447573) (lf 1144019869408149568) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269854716114) (lf 16107044942) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129856913457) (lf 10402988040) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8117414155484147122316) (lf 138551552344080) (lf 127553281785876) (lf 8117414155484147122316)) (node (lf 1466539) (lf 1144052852273938499) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 7084360459103108497438) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 1107970730551590934) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15637815461) (lf 963856087936163868) (lf 8707800042780114944038) (lf 15637815461)) (node (lf 47834058006599) (lf 954868679756480528) (lf 47834058006599) (lf 47834058006599)) (node (lf 843877) (lf 8855401020266358947884) (lf 843877) (lf 843877)) (node (lf 7584096321) (lf 1130534361642156102) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 80396297311661228071944203) (lf 3375425) (lf 6494001588452941152268) (lf 80396297311661228071944203)) (node (lf 62126769446959) (lf 1135002774548742190) (lf 8781695128555888640080) (lf 62126769446959)) (node (lf 100949364644900102929432590) (lf 139649654702126) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091627) (lf 8855392028460266979400) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220629) (lf 3375485) (lf 7305703364793423233038) (lf 1220629)) (node (lf 65424767508503) (lf 954875276826345539) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215052822) (lf 139654083887216) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507057856721) (lf 792710508485935116) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12886196380) (lf 12214362166) (lf 96767089967126) (lf 12886196380)) (node (lf 12953559221) (lf 16912449552) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 1008893184392675358) (lf 8389402717) (lf 8389402717)) (node (lf 729145) (lf 1130517866820010022) (lf 729145) (lf 729145))) (node (node (lf 11745468587) (lf 783715955963707422) (lf 135251742343216) (lf 11745468587)) (node (lf 48933703852103) (lf 131948912164880) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990819) (lf 7896071250339426730030) (lf 1990819) (lf 1990819)) (node (lf 3358987) (lf 1108016360619688046) (lf 3358987) (lf 3358987)))))) (node (node (node (node (node (lf 1106053) (lf 3326223) (lf 7969624018563054534664) (lf 1106053)) (node (lf 8633859947400709554314) (lf 864777994370547742) (lf 8560226095687728234544) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 1144030862041055248) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 7822320302841473335342) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3522881) (lf 6789194529629104635916) (lf 13624270987)) (node (lf 62126769446929) (lf 1144009971319988270) (lf 9076843038133824847960) (lf 62126769446929)) (node (lf 62127843434573) (lf 12080234548) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307900154029) (lf 9371954905720602493000) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108525670547) (lf 3539325) (lf 8781442890692871716878) (lf 117108525670547)) (node (lf 101717107957927) (lf 1080976068271767619) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 7379472334386467536924) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919587504) (lf 16845471756) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15033958556) (lf 13422362691) (lf 9076590800270807924758) (lf 15033958556)) (node (lf 12685058205) (lf 900805692213133328) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 9298113863140357341214) (lf 8389369933) (lf 8389369933)) (node (lf 1007731) (lf 1130534359494672422) (lf 1007731) (lf 1007731)))) (node (node (node (lf 872488965) (lf 3440927) (lf 96766150443016) (lf 872488965)) (node (lf 130303739125901) (lf 1144003926154002462) (lf 8781541992974418231352) (lf 130303739125901)) (node (lf 1044953874766045382) (lf 117658213859356) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7449927751) (lf 9298239972726016966702) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552966797) (lf 3490127) (lf 118756651761676) (lf 112711552966797)) (node (lf 1466419) (lf 864791188510081078) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 109964048269376) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007367613317292) (lf 1080981565829988430) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10256777044238822162438) (lf 107213926793232) (lf 130851414065166) (lf 10256777044238822162438)) (node (lf 1515577) (lf 139651063988302) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 7527172387765978988572) (lf 5973401685) (lf 5973401685)) (node (lf 68727329169461) (lf 747682759824424974) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12148056197) (lf 16107044931) (lf 96768029491236) (lf 12148056197)) (node (lf 8523341855) (lf 954857684640038928) (lf 8523341855) (lf 8523341855)) (node (lf 6510338127) (lf 9297942734051098345516) (lf 6510338127) (lf 6510338127)) (node (lf 115457101795695841518534718) (lf 16845832248) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617368583) (lf 3391789) (lf 9076734907762302648328) (lf 2617368583)) (node (lf 61026184060967) (lf 1008900885470511148) (lf 118761215164496) (lf 61026184060967)) (node (lf 12249124497688531386380) (lf 131951999451166) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1908841) (lf 8855401025763917086774) (lf 1908841) (lf 1908841))) (node (node (lf 783713206178758790) (lf 3440987) (lf 8781695091172493295628) (lf 783713206178758790)) (node (lf 31339638464533) (lf 954868679756505152) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 139651399532616) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017710) (lf 9372026976508780085344) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269907) (lf 13086867472) (lf 8781695092272004923406) (lf 1269907)) (node (lf 417835) (lf 1135030259721961539) (lf 417835) (lf 417835)) (node (lf 761939) (lf 9371954881531346681884) (lf 761939) (lf 761939)) (node (lf 7986667575) (lf 1044920335634071572) (lf 7986667575) (lf 7986667575))) (node (node (lf 8486322024707295297670) (lf 864780749122306076) (lf 101166210285606) (lf 8486322024707295297670)) (node (lf 12953559225) (lf 98961281417232) (lf 12953559225) (lf 12953559225)) (node (lf 6510321745) (lf 8855337969871575646252) (lf 6510321745) (lf 6510321745)) (node (lf 8523751489) (lf 16375832692) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1122313) (lf 3359031) (lf 9076437672385918910476) (lf 1122313)) (node (lf 7010555477762724118670) (lf 900827139535339566) (lf 135255768875116) (lf 7010555477762724118670)) (node (lf 44535523139655) (lf 98967723868206) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943787) (lf 8855392024062220468288) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035244958226898321416) (lf 3244397) (lf 6494001589552452780046) (lf 10035244958226898321416)) (node (lf 134702322458773) (lf 109964249645128) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 131955623329876) (lf 1761367) (lf 1761367)) (node (lf 7584194641) (lf 1044920334828765192) (lf 7584194641) (lf 7584194641))) (node (node (lf 10551960982613777399822) (lf 10469531676) (lf 9002983966861419020308) (lf 10551960982613777399822)) (node (lf 1548349) (lf 11677319184) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 9297978755151535980574) (lf 2056415) (lf 2056415)) (node (lf 974905) (lf 1130512369127571492) (lf 974905) (lf 974905))) (node (node (lf 15637881009) (lf 1080953531236483100) (lf 7305739412282139934768) (lf 15637881009)) (node (lf 98531217785703672605851654) (lf 918844280247222288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990885) (lf 9298239971626505338924) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 1071971070926241872) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3490065) (lf 6789041405042750504968) (lf 1597573)) (node (lf 59926403964965) (lf 918841536971112478) (lf 8560262124484747264048) (lf 59926403964965)) (node (lf 57730333745161) (lf 1144046255204073488) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 8265060175009817395246) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957888523) (lf 3293511) (lf 7969786150348663422988) (lf 24740957888523)) (node (lf 11216124835161333678096) (lf 918833285130903604) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192783) (lf 138550545711156) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091597) (lf 963882476215320652) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136348821) (lf 3473791) (lf 7305739393590442262542) (lf 117110136348821)) (node (lf 101717107859607) (lf 1144026466477916236) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 8264916049926136627228) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395719213236274) (lf 972862741059141644) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1368227) (lf 1335374) (lf 8560117995003019984918) (lf 1368227)) (node (lf 16980091037) (lf 1134992876326060048) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 8855446048566051340318) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 11812429872) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 7674674271766769500168) (lf 2483200005)) (node (lf 130304812884133) (lf 878297596391964716) (lf 8707800052675719594040) (lf 130304812884133)) (node (lf 1044953874766045320) (lf 139648446742556) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 6912794663) (lf 9298023803242437673012) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828892453707914) (lf 3375445) (lf 7969885229540465754124) (lf 918828892453707914)) (node (lf 12282405043) (lf 1135007169977540662) (lf 12282405043) (lf 12282405043)) (node (lf 123159329734856) (lf 117660629778496) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856700463) (lf 1144037459110920270) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 819742003734659206) (lf 107214061027344) (lf 9076689875064563744782) (lf 819742003734659206)) (node (lf 4362543157) (lf 1080980466318344259) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 8855355975473992138780) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 891797947900542990) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412526040113556504708) (lf 16913031292) (lf 114360215797796) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 864786790262095888) (lf 17114341567) (lf 17114341567)) (node (lf 8523604055) (lf 8855247897879028072492) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443678910) (lf 1044936279022436408) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4765048839) (lf 3408175) (lf 8781713103371979554824) (lf 4765048839)) (node (lf 61026049777679) (lf 1080958476085649452) (lf 134154378182736) (lf 61026049777679)) (node (lf 130306155323595) (lf 98967589650476) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145191) (lf 8855337980866691924032) (lf 16175145191) (lf 16175145191))) (node (node (lf 95668115988614) (lf 3318163) (lf 7674512145478718750734) (lf 95668115988614)) (node (lf 93089501971846011145191444) (lf 1008911876090257472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 123158993305676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144045712696983726) (lf 134150821470324) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10478164980977407000588) (lf 123158389325840) (lf 7674638249566820237332) (lf 10478164980977407000588)) (node (lf 1548459) (lf 1135039058432458864) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 9297933719155262193694) (lf 778323) (lf 778323)) (node (lf 140204310323415) (lf 10403102742) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15637733541) (lf 918823944650850332) (lf 114360350015526) (lf 15637733541)) (node (lf 581699) (lf 918834384642424848) (lf 581699) (lf 581699)) (node (lf 15101321433) (lf 8855355984270085161004) (lf 15101321433) (lf 15101321433)) (node (lf 1024065) (lf 16846340214) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1188989884648439812) (lf 3359035) (lf 9002677717688710758412) (lf 1188989884648439812)) (node (lf 8781505959783715618958) (lf 95662746656814) (lf 9076734941847163109446) (lf 8781505959783715618958)) (node (lf 44535523106831) (lf 112161863598126) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792478765) (lf 8855446067257749012544) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1543675923) (lf 3359091) (lf 7674593210272011567118) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 1080973874818842696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 131955757547606) (lf 65426915254295) (lf 65426915254295)) (node (lf 7583965233) (lf 1130484879725854732) (lf 7583965233) (lf 7583965233))) (node (node (lf 12819095695) (lf 11543273516) (lf 7305658333195195957270) (lf 12819095695)) (node (lf 8389140541) (lf 13422362640) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 900806792127774750) (lf 1728667) (lf 1728667)) (node (lf 958569) (lf 1071946881670430756) (lf 958569) (lf 958569))) (node (node (lf 1044936280432230564) (lf 1134992876326379548) (lf 108863462883376) (lf 1044936280432230564)) (node (lf 127008023044231) (lf 1135017065582231568) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990887) (lf 8264952088618760306734) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 1044953871208480856) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 7969633025762309292040) (lf 1597575)) (node (lf 59926403915789) (lf 954849988058832926) (lf 8781713125362212110384) (lf 59926403915789)) (node (lf 114912455614601) (lf 95667980976156) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 1135002771931119662) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 3391821) (lf 9076590794773249785868) (lf 42334217805837)) (node (lf 12953460911) (lf 1008905279020367907) (lf 12953460911) (lf 12953460911)) (node (lf 44535388905489) (lf 112162400469046) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127590573) (lf 1144026463994495052) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087519248530) (lf 548880) (lf 8781478919489890746382) (lf 954862087519248530)) (node (lf 135801968418967) (lf 117653516173379) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 9371756723147742019612) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 1130533258238197772) (lf 16577880275) (lf 16577880275))) (node (node (lf 29140078338053) (lf 14227767363) (lf 118757322850326) (lf 29140078338053)) (node (lf 4362592303) (lf 1134993975837704208) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 9372026940224896368670) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527037) (lf 1130517867491098672) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 108860778528776) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 878307491996762156) (lf 9002983986652628320312) (lf 8707655931444491223180)) (node (lf 5302214667) (lf 100066161770526) (lf 5302214667) (lf 5302214667)) (node (lf 15638257831) (lf 8265096207105371308084) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 3539285) (lf 9076689873965052117004) (lf 25840603766799)) (node (lf 16308953267) (lf 900825483422752832) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 139650862661696) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 9298167936022699835476) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 963870386419851398) (lf 107215269134352) (lf 8781587005880947834894) (lf 963870386419851398)) (node (lf 12953526453) (lf 1008923970718318659) (lf 12953526453) (lf 12953526453)) (node (lf 119311441764553) (lf 1080949679992717340) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041812513980628) (lf 972862741193359374) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10846928735012479320070) (lf 734173611149213724) (lf 8781541981979301953572) (lf 10846928735012479320070)) (node (lf 12819226783) (lf 963865983540641808) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 7379562415175108132908) (lf 8523603999) (lf 8523603999)) (node (lf 1040509) (lf 16846028880) (lf 1040509) (lf 1040509)))) (node (node (node (lf 13355786375) (lf 3522863) (lf 6493893502061884063756) (lf 13355786375)) (node (lf 91277957943849737030778894) (lf 1144008874291871788) (lf 130856380121176) (lf 91277957943849737030778894)) (node (lf 130306155323533) (lf 112161729380396) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241481) (lf 8265060184905422045248) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361898509) (lf 3490145) (lf 82472901722126) (lf 44531361898509)) (node (lf 101716973740197) (lf 1135012670153392192) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237781) (lf 14227767374) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946225) (lf 747682759421771784) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10537312397) (lf 131954482479120) (lf 108861583835156) (lf 10537312397)) (node (lf 1564843) (lf 1144046255204073539) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 8855220868584682405918) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365782) (lf 1044920335768289302) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 15637880999) (lf 107212853329948) (lf 7674737338654227218470) (lf 15637880999)) (node (lf 1663171) (lf 900825483422728208) (lf 1663171) (lf 1663171)) (node (lf 15101305041) (lf 8265096202707324796972) (lf 15101305041) (lf 15101305041)) (node (lf 925793) (lf 1044943975603830854) (lf 925793) (lf 925793)))) (node (node (node (lf 13490004101) (lf 3506491) (lf 7969732107153134878732) (lf 13490004101)) (node (lf 26941189365777) (lf 1008913530592428078) (lf 8560262142076933308496) (lf 26941189365777)) (node (lf 100948774286038799349235726) (lf 123156980039726) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792429613) (lf 9372026958916594040896) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12013723795) (lf 3449251) (lf 9076545759876487626766) (lf 12013723795)) (node (lf 31339772796951) (lf 1144024269602144328) (lf 31339772796951) (lf 31339772796951)) (node (lf 103366625961301253300994070) (lf 138553498501216) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192074449) (lf 747682759690207244) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15100797085) (lf 12080930868) (lf 9002758787979561713686) (lf 15100797085)) (node (lf 4094009373) (lf 14362001424) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 8265060166213724373022) (lf 1810525) (lf 1810525)) (node (lf 7852597305) (lf 11141341222) (lf 7852597305) (lf 7852597305))) (node (node (lf 1044936280432214152) (lf 1144021518205829148) (lf 129754184122416) (lf 1044936280432214152)) (node (lf 8486466154191170060422) (lf 1135019264605519888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 9371765740242601426990) (lf 1925315) (lf 1925315)) (node (lf 3260681) (lf 1099005862830047336) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335443) (lf 3490077) (lf 81372987424776) (lf 1335443)) (node (lf 97318390292621) (lf 1080971123556745246) (lf 118759604551736) (lf 97318390292621)) (node (lf 128107668971721) (lf 109961632350236) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986815079) (lf 8855401021365870575662) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835723) (lf 3539277) (lf 8560117989505461846028) (lf 112711552835723)) (node (lf 16174686381) (lf 1080962874132160564) (lf 16174686381) (lf 16174686381)) (node (lf 62127843385361) (lf 123157516910646) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007368016167084) (lf 9298167931624653324364) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1237015) (lf 89620801110032) (lf 114358739402766) (lf 1237015)) (node (lf 9076653869361651925142) (lf 138549404860494) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 864776895597117468) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 1107970729880502284) (lf 2007157) (lf 2007157))) (node (node (lf 10773348927598900822020) (lf 15033172035) (lf 8560226081394077073430) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 819749693805658128) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 783720898397323308) (lf 16980353181) (lf 16980353181)) (node (lf 1139548160517701820) (lf 1071953478740197424) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 129751499767816) (lf 1006706695)) (node (lf 1433647) (lf 94568939372588) (lf 129755660517446) (lf 1433647)) (node (lf 1679437) (lf 10603839518) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 9371954894725486215220) (lf 16577781959) (lf 16577781959))) (node (node (lf 81604190059559036492267526) (lf 3473751) (lf 9076734909961325903884) (lf 81604190059559036492267526)) (node (lf 31339638579237) (lf 105564055650368) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309215443) (lf 117661166649416) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735727) (lf 9298167937122211463254) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 221203) (lf 112155286855696) (lf 8781623034677966864398) (lf 221203)) (node (lf 1007677) (lf 1080987066810892384) (lf 1007677) (lf 1007677)) (node (lf 119311374647496) (lf 8855401011470265925660) (lf 119311374647496) (lf 119311374647496)) (node (lf 1135041811574325428) (lf 1098963530759962638) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 11745419399) (lf 878296495806578716) (lf 7674638259462424887334) (lf 11745419399)) (node (lf 4362543153) (lf 1144009971319816208) (lf 4362543153) (lf 4362543153)) (node (lf 17114587351) (lf 8855301941074556616748) (lf 17114587351) (lf 17114587351)) (node (lf 1040497) (lf 15570526312) (lf 1040497) (lf 1040497)))) (node (node (node (lf 11208417415) (lf 3375413) (lf 7674485122781442850828) (lf 11208417415)) (node (lf 131403519221903) (lf 864786790463569966) (lf 130857453863016) (lf 131403519221903)) (node (lf 1062963875027697804) (lf 123156845821996) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040960235) (lf 1008911876090347584) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175837705) (lf 3178857) (lf 9076473702282449567758) (lf 26939175837705)) (node (lf 134702859493557) (lf 1144019866924638272) (lf 134702859493557) (lf 134702859493557)) (node (lf 990910679573217428) (lf 16912449614) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7584210993) (lf 16845438984) (lf 7584210993) (lf 7584210993))) (node (node (lf 1302559) (lf 139648916504592) (lf 129752305074196) (lf 1302559)) (node (lf 1466523) (lf 1144052856904466556) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 7822230222052832739358) (lf 2056413) (lf 2056413)) (node (lf 1144050110474928310) (lf 747687708499165220) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12416491657) (lf 1008892084880695324) (lf 8781587019075087368230) (lf 12416491657)) (node (lf 56630687899719) (lf 1008911876090232848) (lf 56630687899719) (lf 56630687899719)) (node (lf 843843) (lf 9371909854331165917228) (lf 843843) (lf 843843)) (node (lf 14167666970339222224960) (lf 1098987171132375110) (lf 14167666970339222224960) (lf 14167666970339222224960)))) (node (node (node (lf 9597722763) (lf 3408193) (lf 91268860657676) (lf 9597722763)) (node (lf 62125695688721) (lf 1135002771931029550) (lf 9003056057440805912656) (lf 62125695688721)) (node (lf 100949364644899552838074382) (lf 100067638165556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873101) (lf 9298113886230101524552) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46731190509573) (lf 3391869) (lf 7674638246268285353998) (lf 46731190509573)) (node (lf 30239992635415) (lf 963882476215304259) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 139654889193596) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057856689) (lf 1130500272888872972) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15033680028) (lf 12886237248) (lf 7305703369191469744150) (lf 15033680028)) (node (lf 12953559213) (lf 17046683664) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 1080950779504345118) (lf 6510321693) (lf 6510321693)) (node (lf 7047159865) (lf 972868789379727398) (lf 7047159865) (lf 7047159865))) (node (node (lf 11611234443) (lf 783713201077731358) (lf 7674737344151785357360) (lf 11611234443)) (node (lf 57729796874311) (lf 138546787237904) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 8265006131814288850990) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 5239505895649074839560) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p36424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7443bd918884b70ed43d7406984b2037c0708041008601a48c0917103a6467c0e8877b2315033e26c853c80d3010c12d8259008200f401f90d1268645d406f916900d21dac067816f0a2a0f2c3bc91730bb2104c65387db19811dae021825b04b2010401e934322ea037c8b48779263514560218041007a4d0c8ba916b0a2a1dfc3bb876b22e645dc8bc85070c7e4d1a3b4c7a50d6914560218041007a0f54191916b0c7e0fe4283934f22e5096e3218259008200f412d81d303a24ccc2098515231e1df48d145158ef61de48c6425b84b2037c0208043008a00f498b9343082646143bc918284b3037c0708043008a00fc01e82590a2a44ac8ff91d702d6096a28ac2590086011401f851521da05ac06f91bd007a1da4067816b1f1a47643be91c906261d948ed4f8d8bb20a5c0c24f7d8b8a060a3b4c2590086011401f851526a643b228ac259008a00fc88e803d0a29096e12d80ce8a2b4d240de932284b3037c0708043007e00f412c8769237e43bc28a816b02623dce00c80c88a2b3df47bd850f0a2a05ac9a493370aea0a5c3b6c1850b2605f23b4c25901be010c01f803d1ee6439c3b6914321e61da487885d9082615023b4c7690efe1dd487b90e921ea3e1e31f8f838e220c4c3ae476d8a12145c87890f70eda1da487481e721e53dce12c80df008600f40b5934926864b6c1f980c9266e006409885150a2e143c7b985750bae061414b91c123861da48e24f738f163dcc7c18f8d04be3e1c3d286d9053233f28a5c2b706c9450e1ea84150c6a0fda875c2af06390966070803f007a0964875914b061e0c648be81d322da14248a1911122761dac899514382d6450c063516da1d6074c8a58319061e0964070916ca2fb06f48a5516da2da48ac9168769246945b68b692770eda4a028b6c77f0ed649ea8a5c25921d600f497d864307aa4d1428483f8a287006409850eb81c200fc06f825921fe4d240de825901be038401f803d26a9096632183d5007a0fe428b85090a2a45b48be803f007a4d0c12c92fb061e43ac8a1913d0ed6444a8a1c76d0ed24452875d14b2672450a12cd0eb04ba09643da81bd052e0a646508c930f8e32923dac78b0f6945f612d9348a2db00fc06f916d0c860f5401e933326420fe28b6d349037a4cea1f9c3d507e543ae06f8041008a43ac8c982f30082010c8be916ca6374cbc8b9517d808200fc01e92fb263645f29abc4bb0ae943ae8758045007e44741799353807a4c8a875c043007e00f49a982f325f64d24875535385e6010c01f803d26a64c8c875535385e6037c070803f007a4d4c9aa825b223d4d5699190fea6a70bcc01e80df007e4c8c87d81d322460bcc01e803f01be4c8c87d81d1265e44843bf910ca6a33cf479d8574a69f010c020803d01c245c49a1877f22e94d360b5812f0032031a9a5c8fb10614d260b580cca68f1c443ae534581c200fc12d913103a60744899877f22214cbe2ec8413265d0fce284841307e54d0e20a93418c6a4cca99fc50908260fda99ec0f306c94cee06f80e10086011401f803d264643f487383d50c864ccc1fc8517221643fc209841522021da4881532382d64c8a045c14901154ce63bf911aa66f021c064533587aa0fca999c3d507e94c5e8bf83d5262d4cc63218268a62b0f5498a532f853212d2996d2db1e514cae2d585b51ba54ca63e68deaa6130eac1e64823a612208a993c477264b1fac41453238192006409753218826105488091030a2e1da4885531f8f161eca98ec65f0d894c6e12d90d6a6331e2c0e3863d0c821ed298bd17f22d24c5632183f4a627063c0e3531186fa0f32987c0f1025d4c3661c817718394c2e0a5818691432284984c90b11a1041e086810700454c1e2fa8738a60b165426f530398c61f44630530187aa0fe297fc17902f6304a97ec3d50c860fe297dc18f0c86071a97cc29d07994bde2c784a708b94bd625d84e2a5c34b84625480191e62002979c90b1141204e475881291cf23cc47352f18e221cda432c58f08b91fbe3f78864922723cc48952ef8b224bb61c492eb8f121e7a974c8d11173242c45c48a5901e234a3f5c7eb1149211e4808846a5cf1fa445e52e5852e0f32971cc4b196e4b860ba8c2ea5bf0a5c1bf92bea5bb218c47b881a8f5f1e2c3d752db828a052406452d98cbe1a7a96bc44f0ae94b560fe8268a5a718cc32d52d183fa1a640d28234a59f183c39c85ef0cb54b362f18758a59717bc2fa86c4a593178c2f286c4a58f08cc1b28195054e0b42482d29112094b1631c8758a58706440c98364a5831524408847b0fde22a295fc1fd04714af621d8574a5770d3c13452b980b2032295bc395253d4ad605a92b38fd62034074481990fe203e48088188fdb1fb440752b183420e14119486192022182957c3d707b215d2956c4510ae94aae29384b9099d4aa61bc858b251d4a9e339821aa54b07f41c28364a54704ec2c58150a52b151494a4b9397d202f45c952a1834208ea6f8c397072a37c294fc2a906094a7641786cd91f220e2365c6cb0bda1b32066c0cd0022033a443c7ef110d215e3f7885690a723b4429484d9216213247fc90111fd4a6e02880c8a53321f494bc90b104520ae46c882a9213242c48452958a9211ea949c38504694a463f6881ea51f04ec0488153251b03a4945c8191202202a944c43908b5) (ReplayFast.packedGroup 6 0xf541fb42bb83260aea262c3d9098905ce0a281728f431e243d052fb8c7e4faa8b9c3b522e502ce3c580b29087018c97d43eb879e18bc9d7884310f6224499d852d07d53e1e1ae83570639145e25d8518847b145c7c34237846e0d3c11e48cb8aae0d24a0888caa83f18fc999541d80ae4ccaa0dc1572833044c00c80a8a82f015ca0ac63b2665504e0af8184903f207c1a4941191b221daa07c87b10855036019919ea8170c1c1b2540980a201e2a03c0090195475e8eb864aa80b1bac32554038c72197c2ff5397a72e192a2afc63f0abd22c648088b0a803063c0f953ff90320f029fac3cf27e94ff63208311268d4fee0c5824f037106ee0c581baa7f30e241b253a783164f8412793a68633034c03641c780be063c18c81c6a7ef00a403753f589da0fa29cac18b272922f627a8557117a23dc46352fd8c464eb2472c06325f91fee3fd88e50c954fce47287faa7e3180c372864aa7df4c5c035538980c24e22269c4d30ae90fd631a83d507e94fb606c806aa7d70f54030851707ed1cfe025873e87eb0fec1fa53e9877a05f2401c8f9100523a647988e88e770114077873a91d720e4146473b860213cc39d93ae90df0fec03c48598316216240ac90b10de0d223fbc81511d61fda9f3c5e70cb54eb60c593aca7cb1c443ab488f89da223a9f1c60d0cbe1bc435053e18c4e11cc1f353df8bea1b22447c3cf111d4f761c482e8911f18bc44782f9275d139626c854289c313842ad84e4a7b700cc03c53a5809e4e929ecc37f0465223e44783e8911b0304402888ca7af1794364485983720a3c41cc85910714f561a78266a7a700c403c53d18a160c4c09953cf85ca136439e53a5a74a223c9a2c18b2689049e0778126a79b055c0be53898c6a0f549c453cb8baa135c2a1538988324e229e4c16b01914f1e2f885f300454e761e783010ff24ebc447d39d111d4f163f9806ea78708fc065417182e203229e0c04527494efe38a8364a3131bc49dd47978d3a1a843cb9188a77b01fc06553458c5a4d12039c65f0d4101c6038800100e54eee32f86c8a7731bc431886c8a76f1bc436453b5901e20929d9c20506c94ec631a83d508320fd29d7c18b0c5e06ea9d4c18b05f206ec9d48838a75b09140dc53ab879e062c31781bb07d20bcc273875ca75323e43f88070a74f223c9ce81b8a74b0f3c31584eb07d14e8e115821f06c94e8626c82e502314e7e3ad875d0c7245b29cec8cf10814e6e2b2845aa73317d43675397a382237a9cac247037114863ac86c10bfd147e28f85630a414e4e0319314a7230c0441f538f879605f29c6c4ed197d1fe631584f307d10c8e46787f886430c841aa8322a6cb00c49b251818312460241fc18b107d4e2e41e880591e620129c4c50907ed4e1e0058007025d4e160038130907f188c02581ba87e30f541f8473f831603bc17c81bb0e77049c41f88eb10290bc602e83f485df0bc41a682ee8abf141c1f8436f86de0da41b58db0826f157c2ac83b50f6104ce09b801302651a9e39f85e70e751a8e35385e50d451ece1a9834b0f654e0e253858f08c94e06481884991da21229bfc7230e4a39a29bed37d19ba1224668537d893a124c664537b83f609529bcc319062607ba9bbc07f01514dd63888738861b0c341848364a6e719d424e809521794dc61d8831aa6db124c9b6536f8ef644f29b6c0bb0d5e44da748c49309421274748536b812a34b2472c87b11c906760c4802d042e0672078c0f102314da608782eca6cf197c352536580fe02b23afc7110e791d6e3ad85ef0ebd4d8e0c781c78c82071a226c3ab08994d8606581ff00fe08ea43cc349111221e2435c8f710d54d7e3a3874319494d7611a823d03fe02aa9adc7590eae0c6428d535980fe02aa9aac149028602aa25ec4bd0e394d4e03f80c8a69f06440ff8022a6930114915534585f606ea99fc0150bfd4cee31783e7879e0f9a99cc3cf009e0fa28a9c33922a54cbe1578364a6430d441b08232a637063c31e85fea62f1b343f851c38802470a93bc24517692f2e0ef8232979349dc5e58721179149de3918725180948b60368831906223ec3f9485d91e621728ebc6cd11bd216647c8858a387470c8eb806ca4570f3c1f391d980da222e44591d791f21fc27b9c0131ee547260fe8266916723dc45951c58bfe1e3438b8574a3870f3c0c58839111606ec3a383e898133af460484911d4d23d61968ca28fd31fa447a51c191f2222a8dec5610ae611728d1c1890339467e0298078a33b099c364518f96ee2dac0928b62a31b18c432d51858f1a46128c5c6c903fa0d928c4c22106c946163898574a3030b1c303802f033d45f6399879ca2f310cc2bd84448167170c1dd87b2815f02bc00480b2a2ef126c07451758b2a11728b9c78b0b7e1d4c3d85171827a0e8c05e8166a2df1cbc39485fe8f3f1e2c1d785bb0f6218e41c185910f3e197c7c6516d8b7645aa226c1fd052609b2223c4470a9211328b5c78b075e1eca8b4c4f922874b9c41350f599ea33dc3dc8cf8a1e733d467b87d3196143b62cd879e9f1b1e243ce879f0e22184c2ff411d85361c1a08bc117001604723f2c7f30fc700143f287e28eef199421e476b82b6115405943f980c20f5428b863f07f114561dc87b484b3181c0ce41d187aa4cfa034c0df0082010c022825900d245fc8b781d3233a)) (q (ReplayFast.packedGroup 6 0x53c638b84c4a9171c64a4554ef817a05a2a76d4e904a953ae3c287831d1953a64158854a9cf0d1c16854e5909a0952a71c1fb04f2086aa70c6790b0e1e52a6fc38f25d553761a3820b05a1536e2198448a9b3184c03954d7811a09a413781f926ca0874a6ac19503e1534e3f385e0a9a31d2c3a894cf8d1a1a042ff54cd8c8e1c1aa61c591071a16ec1da92eb0f624c7c34294c2a98b0e34a6254cb8aca11823f7c7ef116d53262c8879c82d30e7c2d881250e8e05a418294c790d6209aa62c591297544260669108a98718e47c654c1904222daa5fc4bb0a3552f6219847aa9771a4497554b985ca1a9aa5bd32508f552d631c8756a96718fc1f854b186ae08d22a8c55108914f7e9cf863927bd52be45984caa95b13442ba54ab85522052162c2c5043952a6a518444a94f04040aa54a5a946055242bc8571151528e44d881ca94318fca0e549f887a15d2a4ec90311361122a4dc1bd04cd52663f58476a92f018499a5177812a02dc13b816722ee525640688289117010c202862f00de222c1f4549396e62d9c05e8b62a923183c93253ed807e4fb2a41c05b2905523e36485e50cb5523631781b8a7f31cf439b82af27f148b601680df2459522e07982baa913517c1b2548780b64fd2a42c02b01be48b4a33548384ca032a034c06900dd52063118043236606ec154839d0ffb095442987fca8ff188c30386ed0c9551f61dd85c30f6151ee2dd87b0a8f30174a0a54778bea1cf23f1c07b036e093605f81210fc5092e303802b0c4600fc3f987f126961b340c4819f11b246cc0dd82a906e2092c1269475902a51ce422821aa8e317bc9ef48318c160b340358831033d51be1b2946d8e2a0aeaa35ccdd090a33d2a34c8bb09e9519e303802ca8cb020c3bb54638c42101c01594618c0e5162a2fc667040d51762fa85e50e79516e303861d0dba50f40164319804e00fc18c406980d201c2a2cc7fb00d9141628285010ae9040e081819ea55b1154956545785c2044a1f3c61d0db611b41f353c980b24f22a2ac44928a7226c43b54518c1600b29cac6292729513e3f8806aa8970b24a25544d80c24d02a21c6352885512e305819e902710e433541039026040aa24c5d90969511e0b5805926a5511603693170371510e20a82f0a457189c022802708da038491554418b8a061aa03d40700f14e5e37683ff0c950f9e9cb83e6900f011c403402d805a08448d1480780f60354403543f8ab21472a1ed34b11c2192aa1dc15702fd50e62428b72a86f0e2c11a543580a24f4aa19c03500f120d601a82369027204c41a53bd80320462232c25f2779117e22f855d08c92246317804f048e11b444853c38c5e013c36693c303714fd613284d78c7a4c4a269c4d709a5013602693f4a847198ca11543187520f32a17c8490ff9223602493e104922232a16c2af05d150ae15b84bca85308142ff542784922ed2a12c6672847020410354218a5633ba604c5c509423022a0dc5bd0bb5503e1da8364a7cb052c9d6c5c502fd4eae2c88798a74f18ec98052b785ca1372947c58d09bd439602392b6915b163c22d44a5a1ca46ba060c4a50181201e122928e894b129440388aca73b0ac407d538d8ac6176a9c5c63327c94d6e2b5845ca69b20b42ab533b80ae4cd2991c5c302e54c662dd85daa61b10ec0454f679eca3d9c2ba50e5a1ca46b297ec52b197d4b4631083e6a36f011c97e51b38c4606e2872c3ff23652246448933aa1c343948708471236d4adea08862f048a2242953d2c923194396237846d21c94a3e060938b03712246448940f0371470e1798132a2fb190c1fb5179809e4eaa3cbc6130f2d242e31691c28a4318e429049018c824d6a47dc377251d0fae02783ea91f300dca0d48f78c4e4e9a479c4052719223e027888e91e301649a648ef80b24c8a476c18f263123761bc92a691b300fc97e48d780864eb23fcc04f273909661e787f88313062412c48cf8f1245f23cfc79f22d92336242917891934bfc9864151827605420b0c13d02c1059e09e81668f2b1e0c3ca419b8312066a0cfc189033d054e09d815282ab04ec0aa414d827605320a7c13b029d231e19492b682d304f40b44165827a05920b1c13d02c506de0c581b687d30f3c1f441b9831606e23d3c7850f4d222614892d090db2224436482d911220b2410c889104120464448810914f236446b489d91b2229a43dc8d91139201e43d88068fcf233c3f3489b91da226a449c8ed11252036476880c918b23dc462486391ee218a439c90110e51f8648087e0912f240444b470f92161c3a43ac90b10e901f6485807c90cf242c43348ab91e622aa3ffc8fb0ffd001647c80048e1f23bc38748c591e21c3a2f0c8dd0bc1155e46685569187231c2ab48779192155a43ac8c30aad21ce4628556869321dc1a4487190e60d223fec87506911f86438834880fb1ff403e40058fc200123f3c7e700095046317804f08de0f9a9f5c63b07e14f8602493e0a75f013c9d753c1880a4f02178c3d505e112f63c684bc833b18240ce533b809e4cea3d9c5bb0f651dde1eb8776a1db1e2487651718b6a45c21f9c06107e5074603081d081f7051c07d471d8f1a1c72103c191040d1eb63c587ac8f631e2c3d8443d87ae10f20aec14302b906be0c681ae8cd71e3c335479d8f121e723cdc7890f351e663c4879887ef) (q (ReplayFast.packedGroup 6 0x3e3c76e956b1f1e04c47da86ed0292051c0c683d5004615cc2b0845d27ea050c6688c2b0346025c63041319f1e3b74aae8779061e01047b1946728b6559c41b955f06461bb40988fe6861f009c31080452692521418753f59f1e3b74aad8f052ac655aa187d1af08de4b6c79240418c8e15cc2b485610ade3d9ca42945b008600fc0208fdb1ef23cbc7a893f5061e07daab7cfb12adb45f47b1556b804e55747d88fb50c424d24ab4c46f1001558e3bc95631f71559ea42945b008600fc7f88f7f2a763cdaab1c0031f1e3b74aad8f050c8e558c385408f811e0012ab2c5f50d49558e368955d2abe0f5432f863b1ec6063430a85ff2ac31d8c3b78fcb0e223f1a098c027063201b4021804102623d2ca9d8f20aabf0844a339485106600fc020885d051a08fc0988a6b1e41557607280df1e15556e3bc94591f71518e7798f0922fb0114a3141d1a5b6104c7c7836106a20d641af826d2aae2ec45408643262645f40e88507063e072c19a823317ae556613a8ba2aaaf036406f8eea911b01ec06a8473111955563d886c49f17555431e86391f1555567fe86411f09554e02283e8aaa3197c98d554f86a2050c1ac81452a9b0f340be52b7828e050c2b0856f022a4adc089554b81263332098c147028a1424098554982860514070877f1f290b2e165879caa8f1bf432d53c7828e05249e355458bda1a929f8c60d0dfa107c32d53458de2196a4fcc147028a04c2001cf8f00063f0a3fdcba31a0e024c6e146e588265052034c04100d5000e4fc835106c208e42b9856100d2000c7828215268a551c231954527e23ee43fd8423082e3efc3728fb0aa8b15842b984631e0a08549f88fb90ff650547d886e51f7e1bdc25846e58c121b9431084032a89026603d80d50131551e0018edcaa8b50f40ce534586a20d8411c8f050ae61584231934528b3050c0a2877ea68b08543fdc9fb1f6a038c5d2477f8bb205fa165c60f0cb5000e782806913f2009406f800305961dfc3fd8db11e934b6c79c4db1808a1b9430184070c4251623fdcfbf0dca180c20386210ff60c623bfc0251f6218ec99983fb08261dfc400d2db1e591dfe01f8fbf0efe09148d9931706311dfe01f8fbf1eee3ee4301922d1ec6072c3bf8fa4859727ec7a4402d87f61034a3c8fd68007037c03489f9004a0b2c304802d106e0c8caa293450c1200b441b83231066200406f8215004a551c1fd806b000600fc04c84411b61551e304802d1066200406f8215245a000c4fd8098aa8b0b2c4fc93432a894fce79793f31ef15516304802d106e0c8c06f80251f624d16022806a9e93037c10a835106c208e42b9856108c22e926d8cf3328f23f426d7c3bf1b7d0b2e034863101be08544fc802506a20d8411c85730ac215bcaa28f63007618440d381e108c60b2c62b89fb1f4a3ddc37b804300d61fc436693451f961c4439e865b083e137a165c5610ae6118c1a881430ade1e8427182cb1b5634246e88dc90e4e04047a442cb93f63e947e38f450dee0b2c6d786711b6155160e78f62aa7705240a293f384ca034242dd34b10b54fc676e80351ec501a61b0835900d23dae96d826c9e2b0c3c9c346d780864e52093c041024d01a64fc80691f8a3c547b58ef30c121b5c0128143028a468c419885d14d63bac12493e905153dae0348fc50dae3c540a481451ec60674419885d1ed6031c7964f6b84920354146483981a24d42034cfc513f21b5c01a80251e0a085476e80df00d23ddc123862900860a3441c81b880d3072c0e78fbf0c3a3dac9f893f300d13dae1ac835f07f6101c206840f1f623ed47dc884322fa190c0e88507063d3c567b5953b1e2954f62b9856108c53dae10882151ed52a065408249048a3e12540c5730ad215842b78f27048e4d42535c149028a03424fcc9f91f1d28fe7bb82451e5927e67e1835106c208e4a9e8147029227e410982151de6063451f8022948719642154a3f842a15842b984631dee0d841ac92db04ce3bac51f82450cf229aa51fcef706c20d441ac856104ce3bac12292eb150128be98b806c93f30d441b082392a7a4b6c4fc49fb9f6a110478249f986c2051c1ac8149028a099c51789fb004628fcaa289f893f7051452189fb2a8b02f479655438d92550696d8266aa7b051c0a4818f00463f0c2b0857308c654f2a9fd43d031154f60a18f05042a28f44df89278126249a517c147029228bc5168022aa77084c77948cf8b2e0e244675539812e054aa9bc67f0d1617faa9ac4850af6025c0a994a32a4954ce30984dc8c8b0704322488190d62202a98c78f2a5f19942ba552d8322063c133552b825204ac011451f8a3e148c25d8542aa5312ec29b84de85cf0b9ca87552787ae116aa92c57b29b5548e344867d0bfd548639587310bfd547e2f785e30e79236e2bf951a9023204446d551d81460572a8bc2992a2d546e1bb809102a5546625a845e80e71bcc0395517837a09aaa8ac6610879544e1c7879caa2351942ba549d8b0e5274a7054df8b3e537aa86c36b04ea5432a87c617035d09be2df87b084d709bc1ab826aaa1b07ec10d550b8cda4baaa84c68f08b5541e25c8874aa0b1afca8055038b7654061dc931ea9ff226c41454fd855205a2a7dc59125d553e61c192eaa9ef218c16854f58b7e45aa42bc25510ae11eaa79c79d25d651de30994770d41) (ReplayFast.packedGroup 6 0x1047c78361028e0d441ac814904ce3ccc122892f1256008c01a8233235e08445cd404181a201047da4419839e08ca1fac62f2691010676e873b07ea010404cd5691f61010676e83f508323c242008f8f01a2557404c843f000601047df860d06a215849a4861b0c4e18bc3158f191dee3c7c32f86f1031e1a744a38f8c88333e3c02080d107ea3efc20c8edd1f621004aae800317fa1bc470644198dde3e3a04ccedd07ea02642008fb081333c1402080d107ea3efc001857306c20d442b08099032a08cc22e8fb127c6383204cc0d100820fd47df80030ae60d841a885690ac215bc04c82331ece48ac76b40998832009c7c780d12aba000c02083f51f7e15cc2b0845d1522073c0f08f791f52010c03687f30fe21fd43ff86cd10ba02649ca8838952303440138f8f2aba01148ec80450ae603442b0845d0832009c7c7955d00823efc0018daf00da48ac3f987f50ffe217404c8839839e06340a381491072197c378863127c61b240d181a1047e008c548832f051120e62b983610ad20d642b0856f0292051413488389c1b48ac7e24daf839e07847ba941125b63caa20cc4190fe21b347c7821101a2000c02083f51f7e36bc76a8e0c9daf3dbc8de93e29dab48ac10485730ac211749f18fc49c1b084410485730ac23d9422e93e31fb64e540e78f789b5f01041fa8fbf008a010c7bc81cf1ec910667c780d12aba01c21fac0411f7e0fd40eb84188dcb3ee42058fb4883303449a0841906a20d641e685610ad2176c0c0c143028a06021fac3f51db9104e036931727290fd678286e507ea104a543c04327de4e52209cf8f01a2557437280030c1a0f542b98361028e0d442b0814908ba190c32f86f10d4208cc0c684128c873ddc013804300da1fc436693951f890b2e0a381430076515a068c0411f7e03447c7800306c20d441ac86fd059608cc5438ee9039e3b5c134824703c2190a5d0cef71f0a3de44468f26950f034496d8f8f2aae0d841ac826d0292051c1a882cb046606340d181cf00462a044974a6b84d229aa39dc0271e090b2e7c78149028a0b2c39d80c92aad1cee068836106b23dac068800305961cec54386fd1f1e29ac5d08daf15022ec49a0944913f136be1a883591b5d2e8600186fd15063e3a543c0030dfa3e3c2b9836106b24bdc96d826d2aae2a1c541ca831c122e8413c8be09c1309d413e8ba895072e6c5418bba950f3e3caab836106b209b400186fd06a22a1c5408daf83ae0f325c1d3070d3d2a1e5dc87d717751cee00186fd06a21584351873b0f392a0e1418bae8e7705240a280c90e75240631393488e771cec20a841f01a20d642b480030dfa4c7c0a481470c1a1a842fb85f9004617b42fa85610ade2a0c3ac938b1202146c18981ed0076069ca94873c95071cec20a856f083e15a428c80d11f1e0b2caab836106b209b498f81432a9e075c5408bb7177e2e6c5c18bb30e86025c78f473b80061bf430686a10bda196a165cf8f01a2000c7688ee906c20d6416581cf04d2078437e81cf1dae091c321cedb06a20d641e686df077e3802165cee90dfa0b2c37e8ed50422075c76d835106b20f3436f8dae85973b541088ee906c20d6476b8269048e1b7c6d240d181a21b9476e80030cbe1bcc306869f0c86073c31887e50e760fec16549f99f6210147dc42cb86a2158416547e58056009c779473b82920514001860d00e6197c37986430192073c21f8f8f0e7601147b18f0501be08440368f2d0fe61ffc04c473ba6863ec2372c0411f7d0fce01d82e681a3000c0208f8f06c20d4411983f30fca3c44104865f0de6185406886e501be009c0c6836106b21cec31c89f91fae2a0c70492db04ce072c1df8fae93f318e41ea93010bfe1d24362473b9fde1bcc32f856906b23fe439d8fd70c76555239dc04523b24f02372c0df004e1b947eb8045150e186c9e386390c7a00ec7fc8f811e8e1cec0368f570fe227e48e084e72aa52a1e3728fd7150e382602280df004e01b454187f5047e21741444a87828605141de85d903012a0e37993ba8fcb000c1a883610466073c379865f0c8718c41b083592a850fce020800306a20d8411983f31dcd104e0d1802287e70fcc77281e10efa3b6a1f9c63127e103461fd918d1f7d010602080d107e63b7420784071ed10fce098804081a3010406881319dba10347da40d180820fec0688edd080e3ec4323830e81a3010476e8149028e06341fd8f8f06c215a41ac840f080e3ee47828fc51f62009c06f83d5004600ec7a280d104da3cb403d803f04924c7c1ea855f07e63f2c7a787a500d203bc5438a830fc903461b0835902920514068933105e101067c78edd1e0a009c06f804102623ec4022806d0fe2470496d8fc503a34f84796413180821de409893f51f720f547c783610ad20d640a481450826157c99987b50c8609a40688a810bb2383470487c51c1501063bc81310082074400193f50cbe18540c6856906b251647ea83d50c7617fc98086c50e921ec27b4cfb90dca3ec20e8cedd1f1e3c1406f80270c42011403687f106461b348e088e32aa6139c0e886051f8e55843bd87631f4a3f2c31c917927fa3dda0e8c621280901067c786eb02623e3c76e87790c8e074406f956d00824c54ab38f68a62b104c187d31503e107467c78f0f03a2518c96d955683a31b940e841319e0a)))) (q (q (ReplayFast.packedGroup 6 0x494465cc131892162c1bd88ca9e7f3f5c7848f791ea23f44013840d00da1fc436693911fc21dbc3888fde838b00140e28fb09743197c00a801717270d442b0888d9f1a15a41ac87b083a32e4c0df8bb0838b07140028003007a010444684070c422e84782802700da4d243f883232382238c7b28f3f03a23cea79fc03d00be3c8412c8f411e5218847e18615002e1aa432f8f6b26363cfc9cb4f658006017c7e1846f08e63dac7a98f590cbe18f47b24f6b807a09647da81b11f163f0c7e2865f1ec92e8639d8067000601943108407007a01040a2806d0fe21b348e083e909ce2e847b58f269743101c3108003007a010403687f123820fa427386cd06b20d84133806700ca05145d08f711ed7470c9d74ba18c42101c9a4846f1f8615a41ac91b717423dec32f86f326892236001803d00823e6c7888f39004e3dbc03687f10d9a22347ab805f1f0218bc46b488d9f863e6c79c8f1100063dbc4468ff50cbe010401e802700da1fc48e081c50c2a001400b8067023e09640328ff926361c447fb81cb0ee63eba7b2c6f3152306fc36441c5800a000c01e804106c20d643f2940500da1fcc9a58a91038a06fc1334a919fae3e4c51f81891ec90716001806703e20714020803d0fca0014a02806d0fe247047df862126922a44792917d1ed6521436e8f1895233f0c32f86c90da21bcc8be8a91235d50167d88f6f880e3efa792cf2527c23dba7b5cf6b1f263ca47cd8f9f0c3a4fd62399348a62b18a49ca81b9049e3ca2002c00300ba018c030803d008200147c7462b8cbe18ec37986c8800b1cec79680051eee3d3c46c8841064601a2002cf2d1e223d5c7c0862b004e01ec00243199e663d4c7858f7b0632009c03d824526293cfe30287111e7d0c6603683191aa54fbe5d08f7084bb1bd412e53c1828605249e0425d8c7a09749dd53c1845a02a29c7c0b91de53d5622b93548fff15a41b0835904e215bc28d8f551e423d2c7a88f591eba13ac12787fe9f471bfc30686a09e9b051c0a485f70bf2008a708c569023e15bc291835906c2099c7ca8f291f263dc47cf8fa31e9a093c2798e10a68b1b2c3d893438c721b22998c03302294c5e11f93168207182c1668102800b0014a2753178d9a06e298ac0050fe14c1e0a28143271d06de12282f927da4c5c0db52f7a53a468a95bc36106a2050c0a480ab015e00e411a5277806202a22efc1470292063c0318022831700c4055412184be033205fc5730286158422d80ae800b062c40186cd037206dc05f85df02420012915c40d0c4651828ecc5b702cd00b6200802ca31b180c3254c0b80a24b6a5efd18d17be1f0c605518d8f821f6c5f2517980b609a40664fd59f2a3f9c9ca8f7a9f5315a47ccc359263d3dae7cd84071f253da679c83ff1e5d3d9e7798f4d88e211bc7ed4f4790fe0f02787c3c11dc721244414ed388e23c62768ced31da2034c06b8ee29da33b4406d8f0a9da73b4c77580e11e653bce2b985690ac215bc799935108da3cba776c46f0c5631c2774c1431db305140be4ed7828605140bf485ba8ce216c14648eb848e23ac9ca4bcb8c1a223e318934491174fa442c47ff88e63842020c0410ffe222c06a80d91da1222e3ff80410006001c5e58ed11dd6557402e805b00b23c2477b8ef10efe3c04a2c8f0f080a223a3bfc143028a354c445877f1e1d222e276888a9aa7051c0a180290fca515c7764bcb8ffe010406f8edc91e708fc06647ff8082000c029805700a223cc5e594590ffe3c2406a8f2e97972f2c77580e31e652f2e06a80dd1e1523ce77880d51e411ffe020800300a223cc0a1814502fa0d641a884ed079a000c02985690ade015c28d87fe91e73c3c06a8f368fff0d64001805106c20154133804106a231d413b8bcb18b9010600183610ad20d642b781451df6010479480d301ae3b647ca805300aa015ca2c8f4d04ce3e4c7cc851b09da03460688d53017635ea068c0b718e90106028805d00b23b640708f951e9a3e4c0a185690ade05140bf95491f32146c27688f3184e129caa5400381a201043ff8421000601dc2b9836106a2050c1ac85610ade05140be817f095a4bdc1e681df256e0cdc11984df1dad1ffe020835106c21ffc11981a300f11ffe02094331f1e1ffc7828f8f01aa200276dcb9317613b5ea7986a29dab3ec47df84031f7138360498daf81723baa6cfc09316111ffe3ff8b649767519c303943c94d70ffc7d84a6988de251a068c04101a20d440a18359028a0754aa647ff8ffe3c12068d2db01a128fe2b985690ac215bc78482111ecd03467c78a3f01a118ae79c82451f01186e32f93b881a3367c1ac836104ce0d4431582330286034451689c1012e46f453440d181a23e3c6cf80e306b20d841338a6b0082051c0a4861b1766008a6cfc35906c2099c53580d100823e3c7848ef71dd6037412283d5028e05245d9892b00452ece2b9856108ba2ecc5da848300ee2ec2535c0d11f1e0d841ac92db04ce29ac77b8eeb01ba11bc93b4a6b86b20d8496d826706a218ac11980d114d63e3a548c46f1e4929ae7b18f2d1eee084423782451b3d24be5f38b87012e2e8a41cc36106b229aa3ffc2111ec518ae06880411f1e0d840a383590292063401a80230c364b6c1338a3f14e211bc796461b87aa3ec2068cf0b1f1e034406a92db1e65034696d8f7b1e16) (ReplayFast.packedGroup 6 0x3f54a088fda80e3001c001841f00e10a36003800307f601c409ccfb108023ed2038c6fd08ae12c2002c007000600047e18071000a4ec431a8039006e00940068007001e3f0c306813884874e540dc862d1ff9090634e80a50d3d04e637280431f863d147b18fb501ca4fdc54388310fe23f147e386cd0cbe17fc3888fcb0c5a235c400407180023ddc03881d71f721df47d2413196d204045b04071800e4ec2002c6350c1a1bf420a865a8003019c002800107f63efc20381311f620a340038039061d00067df800500ce3f0c00083d5048201c400080051f860b84121828f05c23f0c0e283d50bbe54ec01b80391e5a3ed47c78f451ec600fc06c806d0fe620c49a581391f8d090e002800100e20b841ea82430bbe00dc01c8f8f1f8a1b7416580d91001090e002807105c23ddc96d80431f1e3cb406c806d1f1e2a0412142e19f8607140039354851f0a3c7bd804305c20b9c96d8f3301b228bc46c42e79f860a3e1b08359051d0b867e1836106b23e54147d5410c550a367aa8fc284871fc436691b31eed062606c8f3282730624309820900e501c6000800504860a340038037007201c409c8f8f0dda0a3ca9d82cb828a3d8c7a286071f8a187432588e111c64d2c191918100d23e9478a8f4e851f1bb40038139007200dc1ea8fc31ec63d147968607007e01b43f983232696238c0cf864b059a187c30e8fc71f963f1432f87110c264c6a125c14526a504e60a280e501b64d4c7944071851a001c03880e501b64cb2038c071000a0a3401c8243011a3d8c7bb80430c0e1fcc9a5819f03120dc419188e30fe21b3409c947f245646cc76586db03f6092ca40428d848600041ea81470292177c146828f059601b43f886cd1f1e3d8c7bb818d11b2008c02e8f2c8597051c0a4803d0086008c0c68f5e851f00041ea85df00ce5352146c0e51f1d090e00083d5000a019c7e18241804a00ac01485df1ec63d1430a8231035e0b840fa4001800a3f0c0a1814900023e3c121802504820394376828c848309047e142439f86050c0a48243051e0714055428f84861bb40728fc302860524146d56f04b308c405442439f8600e412c82431f6207147b180e50dda45f212cc039000e082412c934b03123d8a12cd3c5029205140228043007e4fca121c143015d000600280011f1e3f0c2b985690ac215bc06c80e51f62090c9a88fe7005a3d52121c6211f86050c36e81c526aa02bc012803904123d8c303953e800300147c780011f6218849a48fc51f861b742368241007255ba120d355038b115c7da40019f86050c0a48001004a00a47e286dd1f6255bc7a2823105ce02c47e384570c0a0f9c7da408f846202c2016c00725b5001600181c500b63ddc00181c500b600b40029405011e1cec001803d008201b43f886cd236609041238f8e8483000c01e8623008201b43f886cd03760bcc8e0835900b215a47ed8f590ff20fa47fe84e7263e1d6a047c003007a01047cd8f111f023fd40138412805b0014a0281c504823f0c32f800300b2016c002803d0082023c0168f091ef23d44013806d0fe21b348d99391047e4d0c7f0402d8082000c01e8005038a016c02c8fc30cbe0904016808f000e18841218ef11dee4ea43bf8f0084870514013806d0fe21b348e082431e9623cc8d942439f86197c12c8f77236608fc9a18fca811f3f5c7888f811eae009c31787f900da3fe43f89317268500b61208fc30cbe000c0e2805900b60014016808f04863f5c7c08f570ff24d0c7fc4243800a07140168003007a0104121884106461cec0364243800a0714120802d011e3f0c32f800300b2016c9a182431ef23d449c88fe08487000c0e2805900b600f40208466811f000c02c805b007a08fc0478fd71ef23f4414791b2811f000c01e8041079e023c7888f81004e18bca22408f800600f402080670286090c14791b31ee23bdc7a594850dda009c7af8951171a01b40fa87f10fea0b2c42e8f43051a03bc047428f800600f40208143028a20f4420885d064601b40138efb02fa1bb41de828e84873c2c7bd8027145e46ca016c02d1fc6101c7e842419f86197c00181c500b2016c002803d00821bcc23584f11e7e090411f8f6f0082000c01e8005038a016c02c86d11e7e20fc7888ef7048618848d987110d9a3c7446f86050c9520fe3688003038a016c002803d0082019c2b981430ac2009c03687f10fea1b3442e845d08562f9c5c38097051a3e6c8d98f7089e3000c0e2805b002a005c0338fc30bfe18540f8446b9f861bcc31c84671fae3c247bc8f511fa23f84013840d145e4e42233c243004e119c7b78f811eae1fe47fc4467880e01b43f891c108ce3d2c7a9890b1eb9119e12c8fca84873c447788ef71e3e101c3fc42419f861bcc00181c500b2016c002803d000e010479f8241004e3c447788ef7080e18849d48d531e0109060208003007a00140e2805b00b23f0c3798f3f0bde197c00a801702720d440a18561028a20fc7cd8ecd1ede3e047ab8fe300da0fd431787f908ce11ac3f88ff90d9a47047c681b9275e0fa4120824305fe049427888ca907f17bc7e186f30da2197c001805900b600f40208139028615a41ac8145080e188403693490fe20c8c36691c111c61b3c1f4864b17421ec42d686050e223b3c7d08f891eb63fac8d9883f09e2119c120824305fe)) (q (ReplayFast.packedGroup 6 0x3b9c7cd824b06c20d647f1824d00aa01441468f6904ce3bb2126d3d30005092e02c814702920fec12581b708420a241268f9b1fae3f8c146828f1f02063c01192db1e720374534428f851a43947a4428d80aa01447c090e51e710a2600380310005093612683fb1f86050c0a480a901561a1c7c7808f00aa014412ccfb11f6a3ddc8728f2c811f05240a393c7011e008c7da86ed12ae4b6c0e2408fa5b6063c1ac81452a5a02640478a6d1286284454080b71e51023e7b38ef3011e3f447f3804f11ed092e0008edd0496093603a800284973f0c0188070848701041b083511736078c119406d9f8a2a041b0835904d201b40e2cfb501ba3cb20dbc0011db906267c98f9f00a23ca4239824f18e101c60a18149015201be34980aa80b3000476e835906a2050c0a281eb2a99000602c800113f201640009459027101b60a280cd176a3d9c779800588e63f42000c05907f63e3c00280011f860d841ac83d50c6a177c0368003008200f4030805d04ce0624540806f07e22ed40478071036e3f9c2058ff0836f0d641b08267000600f4020835f262a210419181b706362eb40e284711ea60be47d641c59e420be479541b7800600f402081e10fca01aa038ca810ad22ed40478929125a0d641af85070f6a0c945df8bad048620ec41e8805036e15cc2b485610ade3c649a88f59004e01c20dbcbb50286051431486ab1115023e7bd8f2708e23e12037cfc3000218d402c83fb0c1a551a036c06d00ba092a036cfc307aa00142ef800106c20d64133818900b20fec000944d07aa00142ef8f8f15020d641b0826700b20fec2b4835f00da3ddc3728fc50abe1ed4192806f1e5a3d3c7e58471060237ca037cf531fda0c043d28df680db3f0c0028f5480b33e3c0028fc300020d840a38359029201bc37e808f00b20f542ef84152886099c3158a8114c6382c011803d00c23d541ac836104ce2a045308a65008201b43f987f10d9a200c36f85730ad215842b78f191f0a4d443f18f5880df01bc02cc0591f6102661b08359233901be03781b704960f5400285df0132010c01f8f2681330d641ea80050bbe0d841338f8f036e3d3403780011f8618d49db8098836f01bc0008fc307aa00142ef8f8f06c20d6401e805d04ce02640c4c635231102660c48fc51f6a050c0a486e101320824058843f1eee4e5441e88ab094611c4796409991d63dda037c0591f1e00147e1800106c20d640018041002e02648de806f0bbe01740db826726424f8c5408643176a3b4c775406f800a3e3c02c8003008202648de803d002a005c7e180010c1a3c24013806d0fe21b34037805b1ef24e547ed865f0de218c40e2406f80820d841ac8f2f00de3f6c7b3826d284d06de0028f8f000600f400b80010bbe018402e873b03c23ddc7d28f4f036e3cb204cc03d002e3f4478585df00c201740138f7b1ea60c6479981b71f59016602c873b00b200ac04c8f62838b1b14126869c81333f0c002814302920962047c02b0286052439d8f6308ae023a02cc0051f8601647aa809900b201141ed8f8f038a0a240c4806d0fe247041468ef31ece4f847f3428da692189c7e24289828a074602d9352838b0d841ac814504d203340e883db03124d247798f67051e3dea04cc0591f1e3f0c000860d0cbe1bc4144869d0d3e08241188f631f86115c31886f10cbe1b2411f81c504ca06240df8098831303940c441c59f860a3407281c4851b011403687f11eee1b34a4642899f86016400282888133011403687f326960f6c8d185dd1f6a02649a4428982860524055869b0151090600b933e80b33f0c0008003002e005402c865f0de218c41708240849b197c5c9424180063f0c000805900de016c30686310cbe1bc4022804100da1fd442e87f10d9a3e3c1b083510d3e082411986c9047e0a24a4681e1077e3dd2037c6310cbe1bc41b0835900de4672038c07b049901be31886f10cbe2a44001405980e20114020806d0fe2470436680031f1e000402c828d00be01bc2ee86271e3248b40e78f2480df011403687f1238215cc2b485610ade4d241f4806f26a23d6423784ed1fce107c7f8406f88da11cc7998f21083e13b479b4059808a010403687f123821b34001805b00b201bc0e883e9048211b49ca8f7b1e96107c2768f7e84830104001805b0c863c620e8c6270c5e3e12038c045008201b43f886cd00063e3c0008fc3179601c40e8805b00b23f5412091c10d9a01140a28f851eb218bc9d783e9024a30ea0e8c3db0082000c0a2828d03a23bcc5f440719f8600045e58045008201b43f886cd1f1e183437e8071051a18dc32d428d87b64fbc540948c80e3000c1b08359028a45e2037c3f52692189c7c240059f1e00940008fc3000a01bc14682cb1f623f14796862700e10b2e003824b00050906236890080df00040378637000e000c7e1860d0cbe1bc4120406f80de3dda038c0d927e901be002800700023f0c0d8804300e227e416582e710722a0403787f10d9a4e540dc862f1fb501be012806e85cf1bf400380030c1a197c17342cb800a01c44fc8fc30002183403382cb0852223a038c005000e000c7e180010c1a0a3403882cb0cbe1bc4173c6310483090432f800d001e0b861a88561111a1b12165c1b1004a001c41c828f1e5e3ccc4488f3a851f010c0d880d900da1fc436691c1272a) (q (ReplayFast.packedGroup 6 0x3fde33a8e9e9feb19b410d48d79c46378c0fd884d0aa6364405986a911ad3fc634982369fdb124c7564f459aaa3d146c74feb89263f827f1c4891d553f865318fdf81723de27edc5dd1dc73b8ca864f018d22537a2a9d297016e3c042a981669faf02e420a4fd5a76a0a227e8d2af1f193d061dc86c304d2190451f4eb59bc213c475a48ed91da3d0451f4fcb8fb23b1a7e3c7d91d893f1624980e89f5f1a3c8764fad8d2608d27d2c36d0511235e7118de31d5a07ec46b4fa18732298a7cfc497088d3e4e406888307813e2e2ad856b08c53e260ca82ee9e3f064c78f4f8586aa0ba27c0c78f04020d92780c13d252e213478088149eff2ed48ec4d6f8b6e35ba7a5cf4b1c413bee0538efa9ef7341405b8d109ef34acc4144f2b8fda212a358c3dd08ed19de0fc823488d30e8c0b342ad828e0ac495242ab818a3caa085c10b2a3901f605d839d03f609dc1bc87830276162c04888fb1122205c40e884d102a2034424825104aa0aac15680e70436086431481b30d6211a433b802b00fa534a7bbc0b7074623aa7bac05b01953dc6a868f6f909220727b5c0b504953da668c82891c813d9e9ae800726c13c9679285ff03f629da7b2d1eb0f2647b27b1c48901d13d7e0ad80a72a213d7639b82ec9eb7032c1254f59909a205a7abc66d08b53d5644d89009ea7165422d4f51870e4da2485c5870cf2242a7a7c65f04693d2e05b8d8e9e93165495748ed838e23b402d824a9e8b1abc6be4f438bc64f5a7a0d48711da017c0b94f3f81763aaa79dc1fb1e2a3aaa79cc35d069e0d8476a4f3799da04946224f2f86ba0d3c1754f2b8186008a794cdd301723532793c2b30e393c965238a4b0bfd2d0e59f8b430bfd3c863398dcc9e3f0ac40114f1d870a4a9496182b30bfd3c568b883a329d93c26a7288169e03094417f81609df716740ae4ef7901e2242494c75112513bc60df80c504d5060e05981829ddb10e421d82069dcf15842b980bf08c13b56961942906c93b4e1cc80b901d53b3e72180b91ac93b3613d82811b453b2e72180bb1be938261cb8e089c2306840f84e09872a37d26fbc2b306c937ce1ea84269adf02dc0b34d53824a058269ecd3d05123a625dbc5e70bc61d72530c38514c12ed65da8e13017235520d6c1ad046d2ed605b80bb1af92eb694c83c09743006409a4b9ba53a067a5c9c7170bfd2a4622b84b2950f01441254a81885e109c02b930094d74a740cd4a69810a081a531c0b90b6a059a530c23505af0b5c1b24a3f8b860eec3da4a2f821e05724a8c6c30bfd24a63a585fe92170254480c48929b5223633c888c91ef025407448f38402204a475c5b102cd238e1c580a704712366360881287cf0a7c0d083e705d1235e05d825491970494462c5b102c922ae2b5845a9123162ca8d488f83fa4a4a446c0950435222e240806701d921ee43d884a90830954426887c907f0e1414a81ad107307f411a48318d721af42ff4805874645da209c3ab0825200e311918c90030ddca9a47ff86e25372235c29508d5023e305808e8ff309ec70447f589023d9a146c28d1f7d1f96242952480d300a403447878a664bf2387c7870e1d1f8e3c388c480fb050403e46438522190a3bfc3770c550c661bd8318809f013ca46473b8c1a5242372c37929c1157e1ea855e838b18540e2409985b20262370c38329f51b762cf95128db70ebc8b594030f61190e1dc86c303824b5231bd4e7043118ae2c495388c4f16249ff95388c3f01440f8410d821a057230ec1bd26e118162dd83b50f61177e2c784ab0bb517761b58281078113c62c2951a8513162414444a388d617fc3c682b3254911ae0e086bd25a9119e35f80b2883745a40b240eb82ce52540754415850a23ea209c29b07eb4aec1e643e98762526a1f3c35d069a068411a43198b16054a187c3af194d0b9e24e80e885c3016c9b142cb8d3643b2147c5c503090a26049815284b30ee435f87ae849b16d43d887ad07261aa4a5b816684970eec9914231868e0e5411883c084870e5413a81fb07820d24118c2f504a1071601c8231035d06de0b783b9019906262da932702c50266079946c811f0b340cf4071854605f2036d1d7037101663a485fe8003000476e82891f86051c0a4806d00063d5402c818f00460f540ec808e80b301b4001814526a601641fd8fc3051201b40018f5502923e3c0e28071028e06dc1ea841d1f7e3ed401186ed12a501b603a805980b201b400180410132015c76a8b6e813301b400180570ad215bc02c80530a363f0c5e5818903c602620c4c35900aa0d84028826700ae06247b840998006015c028835900aa0d8413380411502090c5d88bb7176a0f7451f406d851201647e18f5501324f1c02b805500a2014c0db8ed50c6218cc0368e110ffd06de12c8f8e81330a2404c8078811f4d547e18149028602a4343807100b23b547c7808f1f7d026614493551f8605240a180a90d0e01c47aa805700aa014404c806d1f1d01660db805900ae106c1264059836e092c02c824c851b29ac7da4059a8b20164125836106b2051402a805104ce0a341478fd11e5e03745358eda851f0144796824b00b25164146835900aa0d840288267028a0a3c76d80dd1f690a3e1ff8fb4851b0d6402a836100a2099c0a28f931f2a3ca41ff846f1c0a35bc05b8be880b3516402c8fd70002) (ReplayFast.packedGroup 6 0x3614523cf6f0435237607381b507121e742bb879b0cda3ebc4678fcb1b46383c0488d85103a226c4808e12836b30a446e8186836706d40d994d291bb31dc1be813b01ce3f2c75c8de322d20ddc13b81fb1d8e0a9c52388dd1bc607ec13b839d102a1e1446b8ec8948f0ddc40b8845029a291c10c4ec786ee0bac176819501fa3b1a75ccc7706fa039c1bd8d29012209dc0fd8891103a212410c819505d60abc75c4f0983f60862763d3f702993ae609d878306f634a404881fb1122205c40e88490432065417582a7102a374e1ce8c9e948f03f47c449e58b8205ca129cfcb1b7a1f0c6f240e7830e3f2c1be82530f121cac39880e7075e05fc76b80b328fa170c9618639148e279468786db2a4243b435b80af1a5a12cc9b98d42948f039c129817f016651f431c86a906fa0ebc1e682730f123b5c96185c30e621cac3998fcb1ba63ae462f81fb148e213466d80bb26860954333839d27f2327a75cc17f016651f431c878906fa0ebc76b92c30d6e2684a904dd38e621cac399837d1f9629dc6d18e1b0db65484048858509e2384c87686b7103a383c710889b0cea2402073c0e718510c7e157831e81cf094c07383ad0e660df47e58c77262e317c17a81fb04ee339467c8cf509e20e943568f0884a730a47e58c771d72500c694809104a63b148d98fed25e63ab424986af252a105246ec2af1c95094e0bf8c771ba63ae4694809106ee07ec7e59403028a0df41d6878b1122205c40e80b328fa213442486a90e2218e446e8219032a3cfc98a825504a6019c1ce81b103e6392430782af1686199c1b24eb986fa41546e9d0f50546374a75ac7b719f1375e2e0812d02e5374e0bf83ad262134a67e58c5e9a0b0e741d28e4c94971abc78a4a47908a205c1bb80911b0a086c33690ec8dab0e8c94b884d02ce09542d1929c85c3122447d40e785c2292c399837d1f964fbc0739349148e02dc0fd827706ee02446828ec71d72161427888fb102e2074426884904aa1b5410d4d059ade209440787bf1d69291e6a382f78f7e350a073cfaf01ce0bd615183cc81cf4fbc0fd827705ea351c6828f7b1a5a35bc04a8829101a214c07480e704a2125c03381b1054607d432c8d2885eb0ea405793ef03f609dc09d83770122291c17b8d85102e213412885531b2635943c282f51029154e94b85531ade39326c2c37709e234f217bc13b27de02dc6c98d651b0a1e143a28817102a0a8c17a82f720fa425c0e3907094970b84399837d1a22386c04884f1103a203452583af079a09cc6e98e21176a3f147094dd39f5e2ed47098f631c1d292e68884f1102e4a5c6aa8e25074e3dfa523c3c5210d0b86398872b0e661e241be8fcb1a1e292c5238d4d1b46375c05b83a30b0a0b846f094030f7e37941d7932b02ce20944148827101e214c97390670ad216fc6ed8dd309f21abc78a8db503f24fe2833c3af263e1b6c35490ed04aa0cf48c444f98e8e12e4293812509f10b867e58d0f06fa3ebc05782e120ab0a8c9fa42e19f960df47d78dcd01261ccc6eb85851b4635341d180b70e5637942db8d6f104a209c415880f10d6244414492b1067603f415183cd06aa0ea41748db50e8a1e9c170824721110b866f28db50e8a024c181877b20aa4d1417081cf2191415683390550c821d627f6c8091fda03a2a01c27f04ee37829fbcf6f04314c8e4109322a7eb0ebc1e653ef87460e946c953b18c26183c38251699bc602446a250d18d6e45a27e5d0d127de167c0a191d70f120e149fb86851f9606141dd92c3276d3f2e9d893f50f863f2a9ffc5c3255d4ec68eb93f51cde434456693ef0b3e050c1c2818527ee1a149d853f7a1a2537c9f753218c624c829fad0d11e024fba9f9c489017603a29f7d1d7030d4f8e3a393e18972106e2d8841aa7af07f41488234a78f0e7c07553c580a2015413353b1a7624ede3c4947d0166170c31c8fd0a7631efc73951d7870a0a7419b83cd03420cdc14e838506aa0d5c1d691d6a75f1a449d4d4b107994e5e172815ca37b0eac14983cc83570e140d591bca72317c42fb86c4a6e3003c0108114a6d333e49b1c7bf19e94d861c287310d2e1e6a9a4cd930f7e363a959c6910e0d4ac6049814ea5470dec14450e986f64a8a868d2b125650bf687482fd21a14d16049907ea5634ac41e192b1268a0eb41ab8355070a06848eb5345878a4ac299fc5bf2a0139163a18e44a65b0cdc1e652b1a36e4ac46584a8780a62a1a958c33725614c8e483879480df01bc11952b1a36e32c49588385079940a63a390dea01b02ec69a40e1a01a415c07090fea003403480080d720514c8631987b49e97203c18c45718f963d2a045c3650ae2022a98bc0bb19b54c5618c928b01cd4bf667b901b8f9633d280cd01b0f26406295dc6f901654ace8db8cb0a56346dc14e829f1cde4a963e58cf6a53b1aa498f522d80a604d2915c0310465475e174943b256140ae847902b01a6440226bc05509ad470e01982ee9e3b0ee478e483f8d1a20fa8dec0a1046546de3e78cf6a36702ec756431f825a0c7a7fec0a71ff928be2cc8a2e9f8f1f3c7e348ed8b860eec476519d8ea61ed28c6c6ad29d94626144951b1b9946063848659095d45e61c48fae9b0b35342788d84a2ef02340a651698cfe204a872c7410d521e9a7fec1a1053e08da7fcc6c30a293c7636186c11e39))))) (q (q (q (ReplayFast.packedGroup 6 0x5143c492c321ea235c428ccf5199e19d4523862a85eb317c03e8383075a039c9b48faf20fa02bc17a8d151a22351c151837104ee07ec3c283a5079a3be419a8d191a1e0aa484b94750cda53e43cd85970e22547c3ac42f580fa0e0c9b48faf015e0bd44288c7701ce322c83e827703f63bf41bb813b066a19bc64f8ccf0552207c315491186ee0534834881d022e21242cb950b0435222e2cb94f890a30f2c17a484f8b2e1cf217ac07d07064da41d682f48fc719b433a90ed1a5919be6828df5074238922aac2a9193d1536336867521da38ca105c2c3043106ce1d385b7052e0eac0de8335036620ac48883cd069a0d3c18e90e504d106ce19a8297074e16dc7418165016a047c1f4835d0c3901f603e817e806f00dca0c407d80fa061a0ccc3950bb90216131808480fb01f467b4197859e082c40a413f902e207440a8849036501f603e8c2918be04fc0cc901b054631dc448881d10922034048837901ce065c32a8c8b03f6224440e884906f2024413b821b0cda08640738d2928fa1d2c39c8f6505920b1c84a88f922a10afe08f8f6b04a906661d6819883670d1c15f8218832f09dc0fd8219032e086a0ccc297079a0d341a7861d02d60fa203ed40500fa30a20cbc66d032a1c3444581f682830cac64f413f81ce0cd4a028a97280a0c9c19a8c5f1d6a01f468889df13c634643918d3504ee02ec1ce82a903f60de43c180b328fa1aa43a08255109e214443088ff0fc221ac16885550a9a04fc0a08303032e06643f187950cde06ca03ecc5f193e266c4cf8c7700fa336aa08c2d305aa0d1c1a082a9042637d476582549707184c5c154059d6a119c80d540383f61b529fbcf7914c54fbe30784e2918f184411b48819102231a9e3c195046d220644083c082a30dcc2c2810102a14ece0ca866d0469232e1cf88caa72f178c39c5381817238d29b9c1250b620c14a638164a613039c6454a9b85364c2254bce3d152e2a6c68a8e2b1bde36b403e8e34a6d7183c39c53578632023422f5323a5ba0b4a972c58b06f64c8c18c4e6f803600340554e459cde39147264e6f8e8a1d1c76049518d822542073d357028639bc1c4878901ce4b940c283b725864dac8c68dfea6d74b946585357830e4b9619b92e4a6934d4c02e805108554d160038114a5cb039c1d58e6f07124b9298dc26704da4e4498d4fe389664234748ce911fc63a72995c011000e02b298bc3ab25c94c5600e800f015147662db83a702c93a0e1d391d8822304449824e7b9d063aac24f8e7a9d07124c74150c999ca14c4660481990321772738c6791d3939be67b8e71030a039c73790c89f8f080c04e930c9ce70e541e04e7181ce0a5c739818501ce4c54737cfc71cde39c298ac2531ce70cdc7395311988a327c66d8cf50b6a02e424993c6a53b06c435480b504d546ce2fa85ed0eb93f1e2338fc69ce746cc73990f29d0712347415295aa021ebc2df86410eb946ce73991b3030a119c07351b39ce6094a8b4c191031e09a2833d1eb234a085c84341d184da07441345001819254b27edc05126a53f2e0e0826a9cdf1f2c86484671cdd3b263c793b29ce7039c72fc37d2611395e1cf8a629bef1e346fb4dcd806e00e41774d0f9a321d146a34a738b2a4d5a46bd07d1a1e024c6e64085810a517a129d0c91d91039e46b8789071245a48338143030a039c1dd81b5a5864632073d169030a235c83381431f960e243c480e7036a0abc1d9825306c9038680080e101a6036c84642538b3e0e24a6f86dd28464e5a0daca7304a607ec682916911ae419c2cf838901ce0c9c7e594df0dba19b4172815d011a3f6c7398e5f1f5e06d472b8e729bff1f0c67c4253a2d2094a539d169030a235c833838914e637fc8c6c59f0286537c9db865f016537fe8b48dff0f8638928b4c33701cd43d62cd90ed0d064eda83ec09126d5235e073833320ce41f40ba90f522d2039c7e581b51bc639c41b583271c120f04725887d1bc60dac46b51698f9e419c8b4907ca3132a1c03c410b8b3a0e1c085516982ea32c2764cec90f8639c287accf720ce41f40ba90c999621ef467c507d81ce0cdc0c2506781ce0cdc0c34f638e224b3439b4f51898215d2763c7331ea1361604a82e681cf039c1c381431b0a1e2c7b1859f29be3b1c1dd80b32586197c9db4feda9fe24027b1d1b71fd936f6174861705d9361667c8f630f8636146de8e5f8f7e39ba6decd851f96039c0da8dff1b7a07ec1c38faf1caf395c7c48e5e9fdb36146584f6399f23d8c67b4f89874a02ec35985b3091210cc42b4f639b0a1ef46584ecd86f2086c9c08794836b3b340da8dfe9d8f06146c2c0e702ea3114073838702ea36141d78bb51f960f3476382731ec631da7bfce491496390a7b1cf6318bd3dee0fd8a4a91ef122447b4f3f816e3cfa7b1c1fb19ea292c66d4f3fa31a35ba763c0e7070e41546c24eb992221e9a02ac1ef03ee01549894d8581ce361463b4da38d5253b26c2cfcb02ea317c13b8fcb18be33e462281fb016e336c3598f149a533ad467b40e781ce30a246ec3cd075a05fa0dac27b04ee36f2073c8dd036a0e2407388cf0f361e74336859b1a5123767e58da311ba388404881b50712039c467879b0f3a386c336859b09e2383c40e849d1136111a46ec1b50712039c467879b1f5e19b446e8d299a520ddc048827703f6) (ReplayFast.packedGroup 6 0x162c1bd8059068e361440d882110c6241c39182a70f2a06543368236868f05041bd878302763d240fc901b0e460d1a2aac39d29550a9e2aa82d080b30a9c13f837f075e1e2c0a292c311da0a742e180e719ea45ac35d947d0d6e343c68a81ff044602ac0c5800f0016001c0f88f5b0caa016409a4d158b8645ac35b947d0d760dfc1d7878b028a4b0c14e83651d56213c3468f649a1f0dfc14e82a704fe023471d8cf528fa170c8b586b70d76205c1bd8783075e1e2c0a2813b01ce1a4c75581f91ba6155440a42a781ce0a9c7118def1a2a38cc687881d101a4fcc71a4e23854e361440e880d1df2388c74f809327e63ab277cc37f053a0a9c6c28821120e206c431814106e6170c0a283af0f16162c63b8f3f1eaa07e4391916b0f2a1aa433693c71df13d561b98723258d3cfe1538d8518ee205c42692910b863d540fc8f3f22d53d56046837f053a170c0a283af0f16039c391901b25ca45ac35d866d1eaa51f2153c0e7054e322a7aac6b71d550a9e14e82a71eaa33da7b2c5c328fa1c6436d4f5598ee1e0c1bf81411e9207e439183730276406c1a3c693046e065464f839d05520d1a77cc373102e206c42688631ba60b4477c82549e9308e4349901a854f023471d881710362084948884d10c6241c67b8c77054e07e40598f3f8d523cfa153c58b02820dcc0a283af06fe1e2c1b282a70e461e549d982d09e7f1e0c1b9813b1ba609541a48ef985523b2a755d2c306ca08d44278719034a17fa721c1a50d3208da71fcbb522112cb67a48b2c814b02941194dd78e36130415d42cf859e33e26a3c2b7063935161198fdb03e1350e261871c9a2b34540498e329a1f345418c8e3c859f0b3c0c3490f8f1a0ae41b2484f8bf6008415d42f78032002c05542cf82fe01f41bf890f075607f40738145059e1edc6a2878906ca213c17b42cf921e01f41bf8145075607f40738d290f120d944278d0f01ce01f44878d2906fe05141d581fd0f120d944278d4306e60b3c1448d46859f039c03e890f1a52350c167484f86fe1a4442742cf9036218c148837f075638ac0a0814503fa1e241b282a7109e19b43428697059e1a440ca82331c8638fa167c37305a20b3c38f8dd70a99390e40d8863103a226c0a08373054e0234721879d0aee165c480854d0fc63a62721c71528da4c6c0059358909f4f5c3cd92eb034a1c544274e3f8f7e3aaa6c2c3731b0938ee18c8cf69c570dfc148899a85cf09fc1734d478f7e3a72428c27f10a134f61b981511a7934d61c682ca921f243c0c34d2d831a063c0f74d198bca1b3a688c2010d9d243e48793089a1f1efc71d490f80fa0dfc69488f70cde34646888d471a1e34d405d86b30b661e9c48787eb1c1e0b2c6964e0f8866122423d4d1980fa23dc6948e0f19f205041bf93630d2253e43cd85970e3e3462707c07d1a870dfc1654d1986e6327c6678ce505520a24682c101264524460d180a5046d23de03e888b853a0dfc4cd48718d1e1e6203ec07d18bd18ae7aa881c868f53dc43842d58036003405442bf895208f632c870c80fb061c03e8c28832f1c443ac411d908e3fd203ec17f01220ddc03e8383057e039c68c846705363ebc11e81971c6638fc4cd862b0b1238ac40b881d0e8a0e84484889b1c6a16cc48087a70cda1aa48c0811c832f0e0c2338d0508ce065c3c28cf8832f0a6c1c1899b06ee02447d78d851036218c40e889b102e2a6c1938ef901220ddc09d82d5068e0aa40cb43479c82390c2c4890085ab19b4109879b0e3e0b5211ec07d070634647d780af057e2a6c14d846701220ddc1d580e7068e38cc71f899b0c5616247158817103a1d141d08909101a226c84b875b0b8238d42d9890111ee1e9c33680b508e61e6c0b9823d21150d1e1c18faf053602441bb80e71b0a20741a388490686244410d81010cda222c672434787062a6c1938faf053602441bb80e7103a206c44d88631a860d1c7078ef98202333c6728cdb0b12165c480866d29f1383e16990690e3e045c6ebc5970f39350e40e8849102e3bf41bb813b1222082c40a4d199a8601f415f8d19015e024414b8fe29b0b0a246674d43850a33d268cc383028a0eac3c492c321ea4da2682ccf907420a5c4cd8c9e952f0e0c3ce49df876a467215fc2bf02fd266e1d488d7866a0f32428c3a31e7d1fb608087e38e4a0b4a17ac00701950afe15f818685830ecc6eb4219858e0b04a178218827f0dc409f42bf98be01f41c182f5028a1e241d692c321ea02bc46b80b328fa18e42e180e7057e1adc7e885770fc634546f78e331c6a09dc170c0bb05c11f8e6148371070605143c483ad258643d4059947d0c72170c35b8fd10b2e415419385770d52546c40b881d1036213444d88630fc6383c7098e1b066a2404080872528211f8e3c48383016651f431c8145075a4b0c2e186b71fa2039c2cb905504ee07ec1e589110a9b040467242bf98ee039c03e838305ea05143c483ad258643d446b854d0fda0c9c1b8947d0e8202cc354827703f621446a187e3066a538c68c884505520e744268867057e0c12428c1fb04ee039c1c188d70a9a0dc4428454d9a2a38ec6f7854d1c660ddc425d4e31ede18aa3f6cc7706e20eb403e82f507060f3413981450f124b0c87a88d703f6266c6a18d2d0fc6086c42587ed201a36124cdc1fb06e20eb41c183cd04e6)) (q (ReplayFast.packedGroup 6 0x154c1d783cd066e1a8c2b8861f016a3f1c3c5814325861c4420f937517064dac53b85e909764c140ab81072a3201d41f6842c94ef14dc25a8e7b23e1187e765807d00b20e044cd8553075e0f3419b86a3064e187c52580590b3a154c3c5838102860ebc76585bf097645ac2ba84dd14ee14dc79d4a77810a4cdc1b280131c99292e67a87cb1bca392a30fcecb00fa01641c0899b0aa60ebc1e683370b3a050c3c58711083e4dac71e85bf097645ac2ba843b0c3e3cec88185370ef2440230fd4870c3e03222b8c553075e01641c083cd1d9603345da8f3b1aca0ad471f877122024f448698f370a6e050215ac41f26ea16fc3a785e50d9245aa12ec60d25b101f60738e9d00b201f436e94df0c26167c1c78ecb0286154c3c583af053a0a5c96183cb0ae21ebc3d8865f0b7e1b2435093b9019a2ed412e85f11eaa1504067815d038a508c051809d03e60d94033807500460ad498845718ae218cc765855300b2050c2cf94df0dba184c3c5838f075e4b0c3888d8f176a03343d48a4b0efa33d466d8c7726da1abc9f8913e949701641c78553075e3b2c0a1859f29be1b74309878b25861c446c78bb5019a1ea475091170d063d147c68f25168629dc5258b188ae33b2c5da80cd0ae23da26c7c78b255e1b6a03ecec521e601f414e8ecb0aa60ebc5da8d8f0f5d01f603e8ec5852e43ca6b0d3811ac138f630b87389bcb38f475f94fd1b21107e38887390bc64d1a0a0c41f028238f220fc7231bc901f6765818507960a74762807d083e3d247658bb49e933b2c6c7c6a9254a363a20fc55301ce45ac2b185590aca16fc7a4865726ea3b2c5da80591eca14f420f84e302ae11747488ea10ee644e27a4cecb176a3d227b4cbb522193d2688685718ef6448a03ec0590aa6039c7628ecb1ed63d243d486390ae201f47b48ecb176a3d5203ec1430a06150c2cc807c8ae31d749f385709e93154c8b585bf1e913dae2a991731e913da69678bb51ecb3d943b9877d22813d968898771223115c62a08ecb1eaa15c467b4f559eaa44543bc91129eab1df49b74f498a823b2c5da84b51cf644443be91309e830cd419b82ba84830d1c12085fe9e7f18540d74f3b896a39ec87f4f2b81ee0d92762cecb01993a7676581849acb35946da8df503f63dfc6fa4e21a28e1b8c8a64de18db21b4c8a24d9380320ad4a444d8f9bc2388479d8d8e8d47364c3518e9d1d2212cc7628de10cf24822790c59909bd1ff615481fb0ff906d61dd81430f160e3c0da4ecb80b205d4765805902ea154c3c583bb02864b0c8c690f29b271a8c6c984b31d22482277cc2a71c990c5e189833881ef0c5c07b4ecb871e43ca440c39511010bd600482f49d6f002400380c89d5b006400980c697274abc5c985748ebf1d7c3d84eab8ab216fc9a3879c8483090400e80c69d432ed42598e91222139c60a2878b258643d207bc0f71c9b1c6415d4e41855238ee1cf93729c6f16cc05d8e7084330dcc2c294a6827f04ec09f821902a938ae1c58efa821b16641c580a1021935be1d28d6e9c4b4c947074de58e4238da6f1c36905a5154e2a98cf89b2738ac7fb8de28aa7154c3e38cf49aef065c38893969a5312fc2ba4d198c7e47123f0c74d0a45154e9b48553196119be2f18d188aa7039c645805907020a8c4cd81751a523ebc36e94df0c2619b4348855315360c9c3c4814307564b0c33e871f0b3e311409e8e4d193e0aa467c89a118be1e143a283710cde211c43087e105a607e407e836502ba1c542ff88310c9e0704a6b466f8b6e243441288690f4e3a0c94e83028aa7039c6458d771b26154c1548785027a19bc71d8c7718be3a7c41245538cde379471285531d41364e3378db51bea39042a9c1fb04ee0dc404a855328e535de6c98d551aee35340fd82771f1235f2726c39f074e393274fc1fb06e21f8274cc69311c539c63598e0e9c930dd43ca4e3b8cde35bc63b4d458bde4e625a4c29d0c26050c1d581fd25862d241b28715013217fc0ae81c1038a4b5413386311a8938d6795821a9c6700249de4e2b9c5619c47904e2b9ce23782711c71512a1386e0e58232814b068c0524dd39faa298a5d6c3291759361600d801520012d265a4884f1a7b0e341b24d15a5164fca687c1a5046d341621c934291030ca444048f78b2a118a3f1c3731a0a05422a6d3b51eed0d1e00d8015018d0c16043843c859f1a1434b892885970eec3c58145258623dc97542a78032004c065405980b2061a03ed531268501660bf807d00b20b3c1d7837f0f1607f40a2836525860a4c0738e2b109e07f47a080b328fa1b0438c85ff057622240d28019001602ac119405982fe0164167807d1852039c645837f075e0a741e68327133623b468785970596039c1b98d3d0a9a206c43182a7060a37d470d82a90fc50a9e1b9837f075e0a741e683271336343c2cb947d05961a4468a879b03fe1c7c38882a70e7a065432a8237031607c2182cd0f0b2e0dfc14e854d059634f41d783cd064e266c1a3830519e9343e1bf83af0f16051496194f911ef1a149db430585520e741b9947d0e82205c40e881b10ce2034431830505a6047c38f872504961e7405a85971d32024c173434786e63da47208e49103a024c24e827f101a3b2c0744059859e01f447b8059185105063928eb680b305fc67b80e7191631dc1bf829d0282) (q (ReplayFast.packedGroup 6 0x3dfc8418603100601b446f82772382371483a900497872084951493989561bdc3bbc0af21511dd620390088d7312ac05786f7095a1ae43ba863b282a0fc400887772152103c85385d31e0e3c142824775a162176420790ae8d7307dc03384ab015e1bdc37986fb095a12043688775127224f45d18be917ce2e1c2198ec50cf22fbc2c892eb0dc21e641a5834f07122f5c5e18275176207c435c86bd04ce0fcc8b7947920da04045f54ec58b1211246dbc89f10421dfa3bac0d90eea42cca3c90648eeb0364033877528f2418c2ec87791d891dd606c908121624174021860300da08fc13b827b019a05e46db41f7895602bc37b86f30df612b49c981f70eea37e62ec8779215d1dd625586fb015e422425684ab0df61bcc37b80af0da207dc2038621008a1204354877501b242ac301864b11be4704968955320ea0a0413b905b095a099406681791bf141d62d68dc31a0e10cc2c48e0f1146292e44b84448eeb101c368917d17462fa45f384330eea072c83a4775880e2f9c3ba8bd7077e42623bac4070dc22fbc33c8a4b0eea3dfa0fbd393218a4244858900903ee072c84f83bf20f22e8c5f38bd70cf21b845f7507981b2418c13280cd02f2329a0fbd09100ce07dc83c821317460364831948704ca0cd46ce827b1b6d402620285d92181401e25580af0dee17648048779200d41a68348c0d0cf22fd2834c6750ce62fda815c6310c7a07c2814c59526b6138a036c62300d93ae62db83a522e21acc4158eb8a0371a4c3844f7b817a3dea78ec78b1e3940361d787b08a27144ca5950058c5e4ce2175c37d05d60f32800ccd118c2025c6154fff8b2a13727fbc01326893fd61bf93a89fc70d5c1e64fdba4b21e4c92a4fd5914a172a7e8c58f2736176a3b4c3830f35189631287689eff430c2ec90bc9edf164c0ae4f6b87063eba7b4c3b90f5d3d7631a83f090271a0c4094f49817a52da27cc5b109f13d1615092b29e7716249584d53873e354a46cc20511b1023e017808e9a870ae46a14f3786c20004336835104713cae01591ae84872154121463786e218da313c3770c4d243e0a3890e87ef14241fb4f2986ee054a234c0b708d13c9607080d901aa03748024efb81ca038c7ff43f780c20fda767c011000e02a2766d02b1d8b3b1480b80df20c13b2e729903a9d8b035406c90069d7f0e243d042eb86aa0d2c1754eab8032002c05640f581ea045273dc18d1cf53a862cf87a0945f0e1c5174ddb8566376a74ec57f11f53a461b681529ca7394c9294e7b832208d2729c4072475392e2bd85791ca538fe33680009c470e24a9087a09c3b179cab24df5831a50026dac18d1b6934060498d00945b28b44958275124528b6140827b145937be2f1954481f704cc07d4de58afa15fc2bd8d309bb71cb425e44d589aa52b26dac18f03d936b6407877e93f727ec7e14d91904605926c7c0950122340a16dc52b0a5e338a16bc2db05ad36263c582af281d35960b580fa9ac309dc6fe4d4d8cf23b3267ad08f042e46a25dac52f19592e862958c5c97070bb43888b499b7a3d725a1c32d16d52cb613d828118992c662d284f494ef00445d04a4b8cf20de4a4e48d78bf617c43ae484f8bf617a439e484b812e19d442546a3828a3cac0b9461f8dba5364a6f45718b2e45bc3ce45538e4a1f8a183c2a91d3d0ad61b2830704cd01f60a1857080b33a7430f807d04e63b2c02c81430aa61e2c1c083af079a0c9c19b92fd0f22167c36e94df0c261a8c3d887af056a16fc32f8133109e33d4142827f11ae2d247948db52052376a46bcdf51c3a1d1c46b46a380b24bf436e94df0c26167c03e82730aa60ebc1c083cd066e0c9c3c581432586187c76587410e2233d46c7828504fe1ea42df93fd11ae1a8c13548d79bde35546fa8e411c391a8e3a083af0f163dcc726836504c607f48b58db51b5a35342df82a91c76376a30fc553076a016403e82731d3a0fb61c088d6856b1e2c06683b91b0a1a8c3d7407d9d3a01f476580590286154c3c58381075e0f344cd92c3066e0ad43d787b10b7e04cc30f83ed0dba537c309884f21a60334351c2630d460d92427cf37193d1a8e4278e228c3f04cc7678f37230e1d1c75280b91b110fb62a983af00b20e0476582b50f6201f44cd83cd0b7e0cdc1938a4a856b01f402c83810aa60ebc1e6833713363b2c3c583ed0c3e0ad43c8859f0dba537c69a868516923a4425980cd21fd187e19b83af0702050c3c580b5176a113432181fd0f520d9413387191c9a072c3ae84c11ebe08ca15ac553075e01641c08ecb02861e2c15a81fd06ca393400c801301e6032477d8e91096643fa15acecb0aa60ebc02c8381079a0c9c06682b51e7638fc52581410ee214dc88045718b3e3f421f6c07d00b20e042a983af079a0cdc3c581432586266c76583ed0b3e1b74a6f87110c26363c3d485bf1d564ff4319861f176a15c230fc26b04d2080c064800700a2543c0f845719d9604cc0668d651e6e434a1f6c07d0aa60ebc02c8381079a0cdc1f686a7028247ea1f6cecb00fa01641c0899b0aa60ebc1e683370ae21a8c30f8d611d9e0aa41f684c71d96154c1d7805907021d042ce83cd064e1e2c0a192c314ee16fc3a484bb22d62cb429084dd09c614dc0ab84b51cf65464905860d0ede481a53bccf50f96364471d8ebe87db01f402c83811336) (ReplayFast.packedGroup 6 0x18847e149bb8bee17a43b585bb0bb6163c34e895d129e251c4a08621090e492a4aec00f0ed620f400e80450bae253c4ae85bb0bb6163c05587cb164627c45868493012642924aec83d0b761e2c2fb85f10bd2005c6e2835925b64c7c364895d15ce2c8c253869d15f619c47e1495d8be217a432d81450bee17a400b800f003a129c34e80ab1f86000c4ae8a25161a02e4775809313e125763398671052625724a7c76b107a1e2c0228017001e00745778b1d13d6255c4a784a71b8a2c24055814525b6024c6d78a1e929f255c41e89eb0b76003c00e85db0b1e2c2405580930912429241ec1430b262fa23b5c83d0f7e1dac5af483d8ed62d4a35ac0b9226d175e2fb85f10bd20f544748427094e20f42eb894f0d6a251c48e8957028637145f487890d8a258c34e86210d563fea35ac3d511d2109c21684a7107a253c4dd85d717d21ad40bc8177139627ac3e389f68d6b23a441e83d5084e129c216894f137637143c485d717d2005c00e80c90ed617dc2f4869d0be21b1435a49bb802e003c0a2814318164d5400189bb13ae4c1c05c8f54929f0f5447484270bae10b441e84a70bee17a400b801d0296062c4a787891b8a05141a8800325d61a8414e817c929f0f544748427094e10b400e814b0316175c41e85f70be217a434e894f13f237145f4835306c60124362823b0ce63fcc7fd8f170db2367c4ab49f987aa23a421384a7107a10b400e814b0316253c2fb85e90d3a005c1a8836100063f0c33981db0475257655e87d31611253e2fb85e90d3a2d4c586895d0126253c6e28fc30dc63c424a7cf170dc63c4a474c045131121762c8931885170514145485995c2258c51582871da520f61ea84ad084d1dae3e587b716b11ad65af8a2516a62c8c35580b91c4119ce3398b090cf22942339c6710ce628f2312c4a7127913ce279920089b70eac8e4406d8c1201b21dfc5910b72176a145c5bd0ae905c600b801d02e1011602283fb1b61066e10890c2808b3b841ea8f051ca627e45eb819b0be2005c00783d70bf60f6477286d10dfa1c0c37b8fcf09b640140f081cf1f920efc51b804523a2495492b862f048e4e5432e8859107a037c06c885d11d2429c890828b0d6a189410487a324b61dac3ab93530b8215d226dc3d51e0a394c7d981d71f92136c5eb8ee50e063f3c01586f70dfa1b447708df90bd217ec92a92570c12084c32e819f1066239c33d87911fb61ce4798894e9f673c140158bd707aa394c77287031f9e1bdc37e8ee1146e01148e892551f66495a51bc3d52475136e15e8bd707aa3c147298ee50e063f3c37e8ee1077e0b2416385e90bf649648ad92550e7a136c39c821329f24bac1c68a36a00b3b848d84fcf9dc247ca79ec021001e0f6479e81189f93487c770c3fb1f923b845eb4fc99e0a10141ea8e5317ae1bf438186f7247e47bc920877d24360f540eb81e1239a46b4021802b1f67182410992f72729394e7298405081e48f27d3c5bf0ae93dfe201903c9e0b3c146fc89a09e7b13742cc81129e631f343ed87c115b62d7c19b8ec586fa4fd25ebcbd71d893c16299903a9dcb37e41fd8ee5096a3b12772c3fb17ae3b8625a8df987aa066c6fc8bd71dc2101476e8dc49dc337e45eb83d503363b947708dc49dcb37e45eb83d5033627e46e24df987aa066c6fc8dc51d893b7e58e8b270f8e2b0a6e2c3d707b23712762d03b07aa491c200923a9bf30f544fc8ee49be7163ca934dc58bae17442ba4bd797ae0f5481b83fd2071370e5f792a29b63005c00780789a3302e47414d0787aa12b432c842697df024ca544a9d89122c724a7c94f01ce2a725f5c5d517d31e2c2dd92ae97af0f54205840524712bb657987cd15d92e8e2548df2970f16ec2ef44f3a42613cc8c1430b8616502a49cc5e30bda1a82035c0d300d523862c88a9691bf11bc2368f3c900711c47984777a5d2172a35cc78d0f16190418887588c4325743388940839b073476f404980921ae4310876f1f911ae63c6878905c638f2310c04903c23f02024c0491f823e9c31086330d711dd664a832d194d1ae63b38fce8c430634308878f0f1a18842ff464b8f722bda310c7890c0f1e2c4da87b7135d180e1ea8d18839b101c7d9419b9f7a3b7c2028fb282ab1424a4b40498ef63e9a014c6f7005212ac3bb40298052401c25580af0de612b43689417039a01248558603015e1ae43ba86230c96237c85180512786002403c406d8426468a024c1cd095a505c25580af02aa1bcc35c8048809b004421e4049895602bc25684810da20124303806d0c460134325906511c2084c9a5819a80db181c842908104261884a1e819a809342ac36886030092420482e804d808e01b2024c603095a1b44310804920a600d432588df238217648cf9061009a4142024c6030da2012403687758bb21de4841406d848a01b20e6c4ad282e12ac05781550de61b440e686b91bf21dd42ec877920ed1dd631080af0902181c32588e12696066c10990aa8337370c6838dc50336468c219858906e600bca5284448d731ae420190a28d73176485341f7842641da0aac6fb0bb20552014c4ab015e1bec014908882ab1de4847402983ee12ac05786f70de612b424086a90da21ae43ba89390bb202bc4018ba317d22f9c5c3843306ee162422290ab113e36c4410802902a9200e3bc80d9008a)))) (q (q (ReplayFast.packedGroup 6 0x10a45f4865b0bb20a3247bc3d711ed2fae50089a095c74e442e185bb143f05fc2fdd391107a13922ebc2970d9100862eb8a1f07164e441d785f70be21b24149878b028607f41b280210bf63d041e64a1fa722175c4fcc83d1429175e2fb85f10d924e44007801d0bae02ac50f8ae317d627e44d04beb9b3e4e445f589a89b3f175c2fb85f11b3e1b22571d3910bee17c436485d715c62b546cfc2910ddd2b8e9c885f70be21b242eb801d001e02ac50f8a1495ab16445f44a1f83fa0ee43c585f70bd200842fd837f05261bbc11c83650d3a3d045764a15941e26822ebca151a6a17dc2f886c9272226a42eb829315c60f5c2c78be9000217647ab45d793f226842c785d702f928564d485250bee17c44f58a1f134215fc3e68b53071a1b2458e85a70b96234c40788971a6a07f44ab89eb001e00740558b0901260a24480836d0cda285456a4a1fa72226a458e8017003a255c2ea85d70192175c5f48a1f01721764799494f8baa175a269c04904690f661eb83d909a613544a741cd839a3f02425c37710952e8e024836306a60a4c11a4aed87060f324d4c9a906b22b8e3eb89a095b73de40b34a398fae2c2226dc29309b528962fb85e907ae4c5422e845f0b361a7a50ac2930471283e3ed87d715a9280650089a893f327e456a87d516a527e63e889f894031f444d74621808a188424784a1128d27e63ee8ada93b70e7c09293e092eb15fc2bc89da91af101c81c48d58b96226c46a40458fb601122ebc1451b3d01563f588d50b95011602282a31305011651c8919008a17140c381851dae367c2cf8a24808b17142f48017001e007402a837f07020df40d785d711ae032c022865902fe51f49bc824a808b01541c185c5008a17142eb91730a8101160228aec91af0cd435f81bd0825175e00b85f111ae1afc989805506fa17a41bf800f035e0f1c00b800f03de07b4270c65900f101561d7878b0b8a00842fd93f513363d0476b836511ae1afc46b86a9066e17a42fd85c500aa1ce42fb8021002e0074065820709c205d42eb812f140228544ba8525141e3cf44fc4a158afa15ec58648d7875e45ac3d785bf11ad283e1ea83d90a4a0b6c2df851a9403169c2d58a1492eb172c46892f312ea28545078a01146f02ec70744e18bd217ec39c8ed7146e05fc6cf947d0496235c285804509c22bb42d086591745015676b85f7003a01540bf8d9f08ce165c103884f16bd208e41185ca94cf16542714a399326124448c4a258f9a2b6a4c6c3311d8925d62d5898d12ea264c4c4d171086602f424294b689cb26843eb89a882e34a5c23440739f0a0f3202ac2a30dba537c348838f0b3e28940ae83f302ea3dac2f8807315360f341d481710cb201520b8c8590b4626840b884e5008905c649e8a3915c6282c4028a6680e71b74a6f8691071e167c512815d1ed621640a187890786266c2f485fb279e01142fb83d5003a02641b2820713121964213842d00e605c40ea826a9b3f1e2c9ff4d078d1e537a605c70309692f5e2c2872525552d7e1c686910f352d661c694ba95ef0544a6084ce8baf0f5c34985d695e709d4577c1fb151302f478a4a718b2e28f634894f890731a4441c4a378042003c0894a2b82261382512c00f003a3dac78080ac93f30f6479049d7871e05724ddc33128611dae1be876a929f165c27148e985520cac3a38e3a90b31e240a1859f255d1dae157833105d91ad6157833107520c6a325c6fb0165189670792f3102d18864ab84911639175e2ce80a708c50d664748d0706b110a65718aef0bee17a4579869d0ce23f0c5f4864a86b30d6402284290c4a255c31085910bae17dc2f486b506a21bbc97586a105220a7430d89371f521f1c4b146b58852216431043598852188414585d70d6a108c1ac876a851716443c483d707b20a2a3b5c4290d6a129c5848b1d0c421e2400b800f003a032450f80b91b8a050c9aa8eeb012627aa1acc62108521ad425385910bee17c42f4801707ae0f641ac87a30d8a1dac42c856906a24b6c37792eb0d423b744a7935101a63c624a7c7a30d561ab453882931dbd0d6621486b5094e18842eb876b0b2217dc00b885906b215a41a892db0dde4bac7d1894f0f623ea41489342929f050c0a28b27162628ac70689f690b31e246e2476b8f12003c9aa8dc48d6b175c2f885e90cb510a63108591008a0f5400783d7003a217435a8df308ba1a6c04680a902ee26a43b5842915ce2bdc49e8a0b14720e9c1428fea8ed718844d4885d0ed61efc4b1476b8c4216441eb86b508ba00740078df30d3602a40bd85d703b20f643c481430aea16e42fd885d0be21d5c0f585f70d8a019c4d48edf10ba01141ea849310b2275c4a746ef802e003c9aa80028d6b17dc2f8862110ba1b142c880450bb616f40b886ef15de2b9c57b8ae3127a282c35584870d691bbe31085910bb605c42fb85f110ba1b142eb83d508521dac0bd81e903b209ac4dd86ef164e1f0c56146ef90ba1bba4ebd26b24f24a0c9d291de93772d643e18ad48ddf1bbc35586af15111bbe8fc86ef24991dae007801d01560f5421486210b22176c2de85d70bee17a43b586a1071a05f40f481eb03c63f8c119495d8926121c4a0494fa46221662de85a30d5621623b5c6210b22176c2de86e102f918864a7876b0f1601142fb85e912ba26ec3128dc50d3a) (q (ReplayFast.packedGroup 6 0xa1c5264ba5801a007c0bd811296a70ec46c24b4981723f12593c14b1647057c0be4b1d8b1a2c4e25d84de961b17cc00a84ad26652c2699190e895f71c7c1694af7801a006ca628faf01592bb64de8095139d2b9e25385da95c712b42ed4ae1801a006c0548d351cdd2b562c885df09561a3ca654839852a20e2561c1430f120e3c9614abd92ee1c8c4d54a9d8b76541252ac3b514a31f0c52b4a398cfa28e498f85590aca4bac1a7866a94730d2c1ab92eb0aba19aa12dc91904b528963a78974943f121ca5e4a15837a43aa070c0e11e4a3bec80a80df20bd283e8348ba5175219c45d54a0b941612842478b7294172dec2488cdc94031714500946b19a1280624784991991237e13688df04cd27e67bf903693ef09b48b482aa93e3004400380aa93d704941958747073e4a7a4e9c52727c5272e1ee852d24e5204e3c1858310e51896312828888fb16b424683dd08f908161028812937f298c2488fde9377183c97849b592a21ec24d7c74f0e9217fa4d4d22d0016467a4d0c5ab08d1264e0488a4711b5260e2dd900c92eb16fc3d6496387121e724aec5bb0b221ec44a8931e845f3d248b841bb8b0a040457b40438056010c97b81ba844b0894117836492af01644a649518c724bac32f86ee80d7017499a403f8cbe18ec2ff4027807e009c03545178b72145a4a7c5ab1b22172a4a3c75d1b121d5a041c661010610f2002c0051c4524f60028f1e8ae300142b842cf800a0b3a49bc00512a10aae00282aa9253001478e4927800a3b5248ec0051e712466002892891ef0014a6844a3800a128a46fc0052aa1226600294ce9063001441846db800a1b6a42dc0052a5521660029522909f0014a9b483d800a5482083c005020d200e00294c28a43001429047f5800a4d3a3cfc00522dd1cfe002879e8ddf00147c645ff800a17fa011c005004501ce1be80728d4b1e3c3c4860d0d3919ce02486731ec23bfc10b8f9c859b0b34777401d803a3f92339c0490d4a19cc7b646a58426084478b4673842a3bd2310c4bb0a6a1372303c35d069e0ba2214c21110b50d66005938485171f043ed8e5a808b1c446a3402191662262002c005008a2682002c02105160d6400285cf10b205f2010c60706b217542ec85cf255e00840a28428808b0014022402180423e645f445f78b761eb2022c045141d17c61da931e8bd3170c8b545d3866243aa2e6c3af15d90f661d5829325a90f56151899a800b00141ea83d91341139614b899a89a70ebc3d743d785461c2a1eac00509c9007602491af04263e5a00bc36309a500161ac85d506b2173c002400f87fe103481b40058ba60074370866d11c20e0c145878902f60d6400b800f255e0d7c1eb800125b64c1c29d93c1000a4dc4427894705d2076c768401d86b21764010817922da0d6400b801d0b9e032421492af13260f5446f8fe908e63cd21eac02107aa3f744018fd28853007400b80c9000a2c9c3db8b22800b00841ea87f51de600147f343d7803a005c064802107aa36c41eb8a0b15ce4e3c49e43d787aa04e476e40218be22684010817b13060f5c2f889a1004220f43de89b487af00842f889a106b226bc2e78858804317c44d0802107ae10a4255858f1be6117434993148853008421482a30ce617a42e68b0d0be226841ac86ef0baa2fa43db8b128bd317c44d085d38bb20d622e6c5cd0ce610a42f889a106b200842fb85e9001e00742ea85cf0156188435289fb255e3c1c04b89268b9b19cc21485f113420d64010800f003a17342ea85cf015624742e9862185421cfa2e9c9f10bee17a435289bf13f619e404a8f17255d17362f889a106b20084007801d0ba6173437d80ab123a1cfc4df8095005110a6007801d0c422af44e580ab126e024c2f889a115861224214473f802e000c957835306c6012411946738be226841ac85cf0baa008400b800f003a1e24a6292af01620d4400186f525d518862f889a1001e007405587c30c4210a439f85f1134219cc0be473f962627dc04989628ce7253c1ac462192321f3c3108b0d09122c8a310c5f113420a2c0be442986b217641ac8f0b1e1a17542e792ae808b011421445f18f8217c22fdc355169117c601080451369175e1be89ba88531f6c3e08ae087b301143e089b480434e4401083d90c4226821ecc02109024e441ec800f07ae163c6f98be908ba19b49e0800087b300841ec8b09153a255a1ecc95d15f612744a3428da68e1ec2010c42900424e444d4800f003a0a3441e85d701520f622ebc59115aa0d44975428d851a2852214d391051a27e401085f70bd21a844d485d7085226822ebca0f051b17ec0109391135217dc2f485d7051a1b8447b86a0851b287c2f89391135200842fd828d0bae0e0c1d785f70bd20f542e18e7128fa1a849b8853d0ed2139c8b9850b109e05cc25991a1290e458c93491dd066e18bc39f922e8be326a49c880210bf60a342eb83830cda43b44d089750a4a28e433985f10cea203c4698b1d1283169c2e546738fae29422f8c5f111b61dfc4a045f193d619d44e945d7a62a2fac1ecc78b0b7617542fb85e90d3e0f5c95784631f8619cc5a98a550cea2c32146cae327221e2c4d485f70be20a341ec859729f219b42eb800091ef26a4214c5d914490a362fd8021272226a42fb85f10bd20f5434f931511ee28044d0858d0a76) (ReplayFast.packedGroup 6 0x6141d983bb0eae25fc4bd85dc8eaf1d5c51946f982361be404a8ac3078a061451983bb0eaf1f2452b46fb82362c0406386fb0fae2c1237dc11b16020a8c0c38ab9030a2b0c1dd87c9161d0c4e06381e500ce09cc08d8313042e1be437d80ed100a2c043ab8a94900b126c24e8b3f0eaf0a8c0c346fb8df2046c405880f0eae1bec54c8a3111b6270a3abcb01139e28ec2bf8f288df7202c407811b063626f40c389e10ba30e0c5589317136e2704211c5ab10090c6e1b982888627064c0c693dc8237046c1c7831b1f5e1644a6294df0dba2bdc0ae831302861e240c7800d003e063420e85bb018e1bfc380885d168a4e840f9431b88460c4e08d817b12fd046e189897f02362b8458f8977063617cc2f5800d002a2cc4253865b00f237d218dc1910f120e0c0c98ae1163e0f141b285730236164422e8b3082372b8408d82a3163d046ea628ae10df60c6c37c83130bd6003400f85fd138e2a2c2e8873d02362b14080872520dd174652683510626271c570831b15725314519877f103a226c40685890df216443c485f90be617f400d89f3157e10f452e8b0d095a17440148ab50aea1ecc25d8add0eae2b243a18a2c94bb12240c691af042642349f9829914b9293618989c715c20c6c55c94c514661dfc40e889b0b121be42c892eb0cda27ca37dd4c506262b842c88193031a0e2446792eb1f5e19b437c86fb05d225dc51989c7157216243bf881d113627ce4808abe92ef0f2c58f46fb801a007c08a46f9949a2bb218dc68f0956117a189cb4b071225dc1de817d084653145a5834b07120c4c1de8ae10b2216f419c831b05321bec3e1801f001a044c37c906b13e6024452b46fb8b7a17cc00a85fd00364c7c3d880cb0df61d740b9850b10b91be62f985fd0eb226c498f87b10df619cc3ae431b8846531406343139696108ca6283bd018e0a640be83130b7a0e241a585910be617ac0c7800d0bfa064c0c6831d063604b43ab931f0dea1be437d879903e6217439e853b23112d2e3c483bd1db24b0c9f483bb08392d162fc800d002a007c2fe801b00f214e429d84c5293d25de1978976966317e42f586e1053a1a82379c6f30e0209aa58fc191031a0e0c11980b0956305143c48d8495471f0c3ec8b54952b126c2508b0494ab268405b8f7892f70cb44bd46218b1a1882528c23b0e0208ca526c091012628ea2a6c54d1121285625c81ba90330ccc50a4395872a20644484a2d87ba42da4ebc275078125060a2894093a704944e94995902e1dfa4c2c7c913e525c6063891490e3166c438486f84ea189a339c5b90a6a176a1b7c24f049246fa16ac7dd0f922d52063c0c706de21bc339897101620b540be82e50dba0b763e789aa85ab261416e8d9f1282294416a836b02ee0b744a080fd064e066443f880f0f8627cc4c7c091029926163ed80e692e325c443783890ce6003400d89850b3e057405683890fb23ebc4d249859b3e02c40be8941083925c64d587cf0ce525b63e787d9169d25a62f985eb031e003400a818d00f2196c0f84965870e3dba4a0c78b07764b0a437c36f018e02c419c436f86de19ce058897e86df031c199836f0ce60c4a3acc96513290c4e3e189b1002a006ca3e83131eb519ce063833306de0ecc0c7819104d2107435f84238fb2269220ec7c313610fae248894086df0dbc5a98a2c86df02c40be832707d62b0c1b7841d07320f0443e929714c61f3c58f441d95861f3c51043eb864e0e4c1da83b114aa177443e929712d226c46b78970818f02c44bf86731b6a34b405889850cb2109420e8423122a031c4d291e5065a1d648f991f123de124c1f54759831e46fc249898e8ce736d4006801510dd13861e087db1c110b563e18ab0842f167c4eb40c7818e2934491828312a5031e4998ad1050a28ca058c0b1075a25a40588217003e02c41d48015075a04bc1d5801b018e0ebc2f985fd0eb225ec0c78915016e0b5413b896c85ab439c885830121a5085e1d589708163085c058878b05aa0f1e3e687b716950b5605882170f121e2c166cb5b0f822d1210bc21705aa02c43c5800d00362e940bd80a90ce619b41e382cd0f6e257a166c78b059a1edc55142cd831a138404892e5059a3bd2270c78b0f6e27ca1e3c7891355085e0588789042d0b5605883532659085e3c58a530f6e295a058c00d032200540c9801b042e0e0c56183650002000c33690ed0161085e10b8191002a064c1e382d4842f25b410b8a9485ab0d940a182d50005085e1c0837d09c20b542f585fd031a1ce455082171662084c3b99072966319b40c6877320cd085e0c68217042a1dcc8d24aa19542085c10a91aa954341ec1099094952b06440c98d9f06c91a7e34f8aa10e4a2cc234fc7230e422a52270c91500024b0c6e284e1078e34b2270cdaf09c20e040c6869f01c646bc108896c8d3f003400d80a90bf217ac00a80790cb21a7c8554daf801a00541e38daf1a5913866d884e11b8b0f1c6da44e1878e17e42f5869f001a00542708d2c9b630df42f585fd078e47ac39c8773243136be21180789b3f003400a801b028602a40014d918322064c1bf8e7b1c7e0d9234dc69b071a39ea6c2c3ad07064b0a4b2c977020225926a3c5f90bd606440c68e6f0d3a08ea037c37f001a06440c6801b054201bc73d4beb93da279c3dc89f297d31a7473d4a4d8502))) (q (ReplayFast.packedGroup 6 0xfa271c00d135d128e0068950884b00344ae4005801a001220ec00d17250f26006857080fb003403e43c7801a180a167c00d059d0ece0068936855700341554313801a2462175c00d11ed0b7600684a2859b003444c4241801a20c20c9c00d0db50646006885a831f003442c418d801a213a0c0c00d1079041e006810681db003440140c7801a1482058c00d0f3d02b6006873e81570034377406f801a17fa011c00d0045007e9df879c803706d40c240158d662bba006c00d01da257a006c01512e206440c6800d015a06041c68233059a05ec570400d802a25c4006894102f601ba006c01512e217ac0c7800d003e17f40c680b1032602ac0f680c70e72006a063c18f031a005405581ed05ba0902055c01512e202c40c982dd018e02ac120c3370839064e00a85f90bd60e2c0538be8815717ac2fe8739002a02c4063800d003e006e00d80ab05ba044c2c7841d07860ecc2b684e30791031e00a85f30bd6063c0c681ef0cb6109406380b18162248a063c5eb002a06344b885f90322031c0c98e6f0d3a50da0c9c5eb0bfa1ce400a8971001a007c0538a2b0791031e2f985eb002a064c2fc85fd05ba10740bc8e5f0482031c87d42cd92a624ca0c9c01512e20c4c058837f1cf60b340768ae100de351c4b4845908ae064c1d983cd0ace0cdc2ed853b0791064e00a897106260dfc73d80b1059a2b84037866d0002064c5f5808d031a0eac1e1869b100a4b9438f82eb157903b600a897106fe39ec3368001032603b2166c01512e20dfc73d866d0002064c0bd80ed81da0f1c16640ed802a02b40c080ed12990c4e00a897112821e240568181071a39ec336800125860c4c1dc87dd12650c4e5518312818f031c4a1891f017a24aa20ec933015a248a1e4c5eb0bfa1ce4006801f02261d6434f9160816300540c8818d27b202c21a3c3890e790c4e1a38ad084e30da418940c9812e3dc43bf40158192005420e40c987921b1c14d897e802b0f243638191031e1afc1dc8271002a006c23380c88d8f0f2414b891487930f2414e86c7122b2454491c96d15a21f2c56b46c7853e0f2648a892312be271c1e4817b054601645198b5b0f8a2d3a1e4c91512be0f244e389ed078a248c2fc85f3001a006c0548a2117d61b1c4d592c31362294c5ad8b4f01221ab478d4a338fa228ca4d5c9150bd617e4006801b0152248c2f985fd028a09044d889aa94671eec5aa4a218546257a4d8c9c70f6e26c24f6ca7d0f6e2a124e3c95f0792064c2b4916b0bf217cc15186c8935729f452989ed1442024405b8eea92bf24544a0c941135525662c689c692831f3c4bf4923922a256449187cf1265248e495892303f624544ac8273078a0f243db895f032625042b4891f263e1aa4544894294630e146c44a2d897614d428e49538fb2254a48ac0ad1229289e0d293d694231c2c32f870c85c707d401a81ee838b0b8c0e249fd8b7a05f24f9c295257d279e2538f5293c3165c4e749d3871e3a824e7c60f0c1a1e624e3c53b15c504d60058007026924764a0891c8df7124437d4225809208924e1c39f13a527060808bd6937b10147bf48f384f23dea339c58d0ce50976378825c8a2f14d428b45d386fe46f21b1c3a90ba50d4e1ab83628107114c041401786a6005a442c68711e5105e20b9416827f0ddc09f44a3907e128a121c885048501f63c4807c856b0ec415a433b82863d7a118c33b046126de0a38d92936b0ee494a491d828a4eda440c369110122361bc888c85af012416b43ed87520fb2165c38d05950d8e1b1891c840b16fc28a8205135d26962df89af0f6126762df898587060ebc4bb497b856e1c724bbc9b522d5255e0fe8e98907309dc52a4181871a06020c9c19103261e2c1d78364900b01bc4ac827f169d1f76495827b04fa254a3abc7891a791be61dc83648d3729f453c87b915090ece6c880b0868f1efc56e431387322eb446542d586520aa46f141818d2239ea0a7c38d1071046e1948626818f031c05d80b913f9031e53680b7142102b608d8789015a0e3406392c303020a746c840c7818e02b41c6811b031a053c55883c3078a4ebc58f869b00b22a5404682d5134a1f1413f8a55144d0b561d58a850f8a29e20a7c0c7015a0e3408d8191031a0b54348823b29be2b82063c0ad071a250408d80c7075e0612063c0ad071a250408d814e815b046c006801b018e02a40ac8ac3062602b44a08184815b003400d80c701522b0c18980ad02b2046c7d782d585aa0162189c3c50161031e18980c702360d1c1d98956868f1be41a38757100a0edc5618985068e0edc56186f908ce1f744f34805868e0c4c063811b100a0ece1d98fae900b17e42f986c901660b523abc11b06264c2a37cc11b06261be40c346fb84ee02ec74e46f982360c4c5668347018e0e3c0da8faf05a91746296908e868f046c0c2831382362ac458f83c5029f2b0c0bf40ed8fae1f045aa40c78f1217e42f580c701da053c1c18ab1078a4b0c2b094f90d421c0414d83471da1053e0a7831287670e3c0c34313823606120a7c0ed018e17e40c7818d06262b0c10b83b3029e07cc36e82e506710c4e08d818685ab0b5456e87c515a1053e7d194de81db031c08d806703ca0c4c07e86fb133a09cc08d857b09361be4076880b101a203c441814f0eae061c2e889bc8eaf046c5618393078a) (q (ReplayFast.packedGroup 6 0x27b448b49b18f86132451d8177136123e647c858d12d2506a51dc48113fa25824d8c9b115e916ce2db85b294671ef45114a21944225aa515ca2313da2c824feca29164a271e1cc89ec933b271c4b0495f899205dc48b898712fe259a47cc9fd12d20ef42648177133a2bd449d89cd11f212044af85910f7a2bc24fec9b3073627f43c283d107a625ac09e85810b6e21cc4128917144334644c849ff8a62261a4feca1709922ba44a48497162a27b605c88a8938f1ef44ad491b892e246a4d8c9b113e925a63e18969136526c64bf89609357245c4d5896692d325a44d58916935f0e5c1cc89fe935713244bf898692d325a44b349a58176215a4cec96712fe245a4c2c73928d125fe24b88f892ef1aec2fb4969828616ec3c589690f9e26b436e94df12e3136426a8083042d25a64b484c90a7d25be97988ae92d31f0c21f84c90a6a24944d98987122e125c3e788f9135a259c4a8c593028616e436e94df0c2619f427185f70d76063c0c09185010610f47198216924b1f644d3491f892e261a010c4430042132a48cca6510622b9247ec15f27d120c605e88a8892b12542438ae4900b0ee421244c9900a132425688fd1062120448c84a7160e23e40bb89e891fb201426484ad094e120441883bd123e24fc47e8961124a1f4c4ad49258b220b2c0bb89251236025c33a8589088e227c4108e90923f20144a888310992120447c84c9094e262a264c4c9123e25aa4a9cfaf1439247e2de895312d2247c4d6496d891223e24b4c5910bb5257e4fe85da92a7247c41885250a76254c3e184c907a626b44d9899712d60eec212838912f2257639281ba92a713244b5895182ee259a4a6c66d0e09250698c941b1451247e3e7883091ef162c2c28b3290ef1ce445d84f68897226c22548598b160f4c39084ca906326040bc8805899225aa2d9c5b31425200e09d87948ac705e40bd89b8899304f4264856310ee228c4028481094e12b441880ad15762b042da88030172297c45483b9068a109447b838f139120c640284a7090213242b18877114604f44188adf1622247c1a286e10cda1e5442c48058992158c402885d1365228e49a80ad12c121de2648805079e0f4443b885d0902129c4a0894d127e25142da8803125a0ee4a8184250d520e3c1c68475123624946d688a2929b02e405b8af914de23e41dc89d512870e3c2124941873222a44c848f987a23e942c48bee91530f3c1e885b5264e059a43bc563164a0e642b189610b6a20c42b184c9100a0f3c1e880b914c62094414880f0fd622a423b8b1109262d5c2ef8faf0d1e2b542b2838f07123d4c04689f5154a086459a48318ac60f3c1e88481123e2c944b080b9264e298a2b1c8310b6e0f3c1e885630902129c57c893f017221da2b1c8311316158c48b84c910f734d42db83a7079e0f444c8896f0172298c4128829101e1fac278847712ce124c1c7887a8ac713242c888050bb615942b1894111f2265a4a0c831131524de7b589339f5e0e3c0be48f99a6a233c98288f922e920c64188916923312b44aa48fd926a1f1c4aa48f787a60f442c4809310ea205c44a8fa5088a12745694831906216dc74188290fd62644454c3cf07a2122423b487788ee22a44168e82906302e44c84813a8a611123cac3d307a216240499454831302e40c444c9935a20c43e78877130205ec48b896712320dec2c18783027a0f4c1e8881310ea209440b88fd08d243a4a8d831912e613244b7808d0f2a19b496f4877932e16344028933123221dc47b4933874e16dc4c08783027a0f4c1e8893290ef129c2568876926705ec4b389171322162c9a68a6290ef21dc4998937160e124c49f49378912121c4aa493395f22c6c24e894490ef262c3c1813d07a60f442c38875112a110c3388ad302f621da495c58f15cd248e09e83d307a2155c416882102ce035c0a9491f8b6a16dc592487790ee24562c5858713a121de3c1813d07a60f442ab887710421fac48a8af9128a4a8c4ea4915879e0f4423a84770d5202e48b689550d56258242dd49910ed20c642d813d133226b448a8997106224662da8990922b16e44ac87cb134d23de98c89b291870f4c1e78899824a13dc460882d1195216e1e9885b08371d1c1cf81250835216e4be89ad10b6162c4b3817b0f9e260242dc13d0b621e0c1e983cf07a221cc45d885b09e9201609e85250a7214ec4cc89970b62270c4be8805135a20c62c18830900b16c409e83d3079e216c27a88bb100a16042c2898b12ce0e3c41e89b30f7e21ee7d789a690b71d043a18605136521660bd89f4909f1c842c184ca907b0ed4212483187a60f443c18721295e230a402c3d107a6204c4d685911162132c38f872512c625e2401c5b5017a0f3c1e8848108ee22a441691708fbb0df4997479f8f3e02ec05b8d7e8f3f385405c8d568eb30c04021425384a61f6c12987cd0f8239e2111c22305ad1cfe3e68be28e730f441e988728ddf10cc0b38a4b10491b6e196832b19011b1e2c887a087d30a441f4469f84ca01fc7ba469d8dfa4b4a34dc69325bd180e0fd82771f1117fe2c488fa8bfb09dc0fd890b10f622322fcc3af0706166c00645f38be63a1c3e88e8c8be71f143dc8e848bd7320c60f81011979003600689768ae300344c24567801a2672290c00d13490816006820484b7003412d403f801a) (ReplayFast.packedGroup 6 0x13d2010c8f9130211e4030802113161edc3df89ad1ed6269a010c13b0b120624010813b0b1205e420841898992062429689868823000c47c84c9156e2b2c29681898f0a0f4c1e783d10b5e1d0c45e40218f0a000c2648aeb143206244a54003922e10444c580030a6a265c20b806100061494010858109ba22d40bd845710b2125222bc45713dd137620b806107a2226c222809308f305ec4b340218b020184001852507a60f4437088e10cda1c7c01044178992261c2088497131510460018535099210445748417091a2c5220bc0030a6a10440308417165e11e459980ad0f7e2cd223cc0030a6a104420b87cb165d105e0018535082201847b5817902f6285c4ec813d11ee0c8458a441180c2000c29284c9079e0f4420b84dd10b2261c45788b50f6e4bcc44989b3082245b454e86a912e6264405d848d08f1137620b8495135a22d44498061000614942648f6b08230f3c4c389a7093e104224ac58500c2000c29283d309961c7c47089ac882f105c4b3445787a6213a20bc17b00c11046324841086bf0e8c418432187a60f3c1e889ed017216d41a2885a8313125c2db85890641000e001806191f22602001c0030b7213240c4817b00c212042ed85770b2205e41af8917092e28245788af529d616dc1d3837b12450d7e48d89cc80c3245c0c4800302f20182190c3d307a204ec049881280c30c8421f835f10ee105c4fa806116b9105e21f887707a60f443c284170276024c2228895113e21d441085b70632288a1afc6e10cda0d7c3c285b31006105e2b183a714950d7e1e889f516ae1624a6284431b6e2962190c9b306421b8433689670f0a04ec2d98794864310fc1e983d110ee0c844f78b5d144604ec04987850b6e204a190c7b900c227d20c4c00309921e8c056917302f205ec0c4849511461f2c5118a2b073e2aba0c4c4c90312247c49d848312890626056843f10ee06245a8895500c227a20c4c0ad087e21dc54e818912b6288c51583a314fd06261e881891372370c4904189831224c41cf89b0831301844ea8925138901861e88dc28007262c0bc85b90b1e177c2ed84810642269c00180610a36047c26e858f079e1e24370844f1f6215d2030c4c9097627fc4cb400382f216e42ef8003097614344c1896b122e265c48c887b1365000e264939302f216e42ef858f0bb612044d380610006105c02b94a122d64f6c99980790a3a4c142f785e3270e047c1d4833503120c747c3878911c20d7c9fc4061899205e42dc85df0b1e176c24089a7028e004c99994150c7e45ac28e811f03121e2496b86e0800713242dc85df0b1e176c19089a7000610e422784510dc224648b68983075e1d3c29094790d9227fc22b829700c1115e81f91250a1e42aa030c6e30dd247d487d90272112183c0698fff1291000e264939302f216e42ef858f0bb612044d3892d023e018497d812f13060ea40c487890dc215d422b835f00060f2c18e492d89924e4c2dc85df0b1e0c8428e863f05e24ccc496895f12321d240c989ff2a6625a4574495f87061a0c055492d8992269c2c7817b0dc2118c76784db123216e43c5916d0aea1b247e185e50dc6196c7df44dd8f961372287c0d3122d06261e783d109ba1ee4514896103122c9226ec3cf07a2256c590818914450c862dc858f0bbe05ec2648321097625dc26e89830a3a0184a26941524b6494c92b87a50a1d137625d89770c7e4ccc00980071f7a137c7dc84dd022615d439a8711087201ba48ac1f3079607c2287c6d916ad0c862dc858f0bb612040bd817909920c844bb850f07f224b44af450f899205ec2878977272612040bc898306c624b448a450f822e143c8ad4977879e48ea4afc51d0a3618fc9c993330026001c08a915b0a1e1ad44be450f92ce265c0808978864316e42c785db090205e426483cf24764e4c287850d23a2465c4c1925b0602245419a8320922b2acc5548931122a2812496c96b122e2644492c39f13d924664d389b30f7226b248ac3a713d9228e47c88a30f96256a43bc91513de162458544f787a60f3c43b416589ee059247ed3210cb523e6264898711f223f42de89190a4a262c3ec85df134d2466492892d1322246424689169233257c47c898b0bb223f40bb89190a6a13241e794c50d1e117c91c8ecf2669257e47e817711f20f4c4c5858f124a24647d7868f0712257c3cc49198f9e26b247ec8fd11f20f4c50689190f861f3c5148a23170e3ebc4388525069e0e3c1c487b30e3e43444dc8a030d7602c40dd8a16923323f43ec8a1c91fb25dc48c88fd13aa1f3c59094df0d1e1f6458d49199232245a47ec14b11f925fe2dc8a2c92ef23e457c8919127d25a6298899689ef450c27b495f8e3e265c4bc81bb12cd25064128a20925b24b42c784ab170e177c2b285bd2a1226742648941130e0e644af8a2b091a2c824afc95f0f7a27f24afc48d132125065198940925b23e44c54919891a271a47cc4c9087e25a447c8919135612c42c993189233257c26488f90b7654144b4892d135e164c2ed848112ee2462496c8f90b765414264892c92ef25ac4c88a3b12e525b61f894b312ed24b64d7896d125a25fc24b89b9149727b44ea492d935e24844a2892d1477120c418496d95ca24ec4b689cc9233246450449b1928a20c449648f989921f0c57a89b111f228a41cc8b250906)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21dc3e688f910ee2164248895a88ff21dc2d383cf07a211fa42cc44308ae216c1d7852110ee23e42d380030afe04ec1e983d110b216cc2e586a911a2134c43a87410f061ddc59d485b90ee21ec3e08b5c90b321dc2218457075e14843e687d48887115c43b85e30bca1f3422189ad099b0e0c1e4444390ee158c45b8443099a0d7e43b88f90b4e000c2bf83d3079e1f043e68b5d10b2288c1af85cb14fe234412c950511721d042df8b191675216643b87cd0f822d742d380030afe02cc35485b2899b110c45b85e50bc6115c00188770afe0e0c3448495079253e438f81810ab21f042668b3522d62c5435488318b4e16ca266c8770f82115c001857f07a60f3c1e884cb115e4bcc2668aa522d62a4c3548858888723dc22b88b7000621dc2bf83d10f821f5c5ab8831122e2a5c3b485590cda45ac22186a9112a4bcc42d49178bca23dc2f1845707060f2443b87d7165e06042668a9e91ef21dc3e687d716a122de47b88b710ee1f5c58d48f7916e21dc47b849b128923e643d8b2091ef22dc43d802108ad22de43b848f090a124441888b70f9a256a329c6530e1922f643b87cd161522de2f285e308ae000c1e983831ed612541e4871f03022bf40dd8a8e9063115c43b8b070f9a2d441c1859b0d2a4baa24ac6890ed1115e43b849508ae22dc3e087cd15be2b6456085a710624c7c05987af147216fc5038741159614ac3bb8411090212145538abb06264ec44384831916e21dc24a87c115be2b043e68ad900061aec35b88310b2e02c444c8b5910e219b451a8801157520c643b8495116e1aa456087cd15b22b1c41888770b4e000c2bf84cd0b662a3424283891f5e2aea45bc7db10ed22662cb80b10f31115e43b87db069621dc24a87c10f9a2b7c56c83bb0772281c52f88771f5e2aec22b835f15811dde00188770afe0f4c1e787771631224e98083f900ba092a208c8770b4a0f4c1e7841088ff45c405e847e899b21dc00181510202206c45984cc8897296404b877f0896207225ec5970f3a1e641a686950d060c4c12d84bd0765204e25f8f268f2b0aa419585528e731adc51c4321947e12ec2e1824b11321472001c0030642267a23fd32508fd13fe2e0819102e5104609288cb228613fa190c9670f2a0c8448b873912d605d42084739932e15e42d4878502be04f439c894088231f244c043219366104419087951126204a45ac4e30a4225d41dc863b0d91224e287859f0ace000c00d4887813a028c01148318a5e2b1a409c52f16651e5620883210f821e523eac52b16751e564d689b30a56204c4cc45638a5e265a190c4110faa15f42e48917027a0c844c8450f8a5614bc59444e19ed60612266c3d30af21332208c41108f31f0443b4457893624d2208c8310ac6000c43d8411168e2cdc5a680030b3e159c56784570fb22d0222bc0030b3e159c56785bf071e0f4c7d78f01115254143ca8a490dba45cc5958a7506d61c7c555827509960cb445b888709c11046449883110f61f6c3eb841108ae16fc409847916a25414590895b0a1e29fa409c5990ace22a424a44578b322d7456f8b5729be1b740ba8f6b147a19b45148b1114b204f42d589610af60f4c1e8849b012a115ca2a84d91f7510463eb87db106221ec1e983d110262d7456f8b3516ae537c36e85791ed619b438f8b11099622d444d84110885204e3ed889310f616fc45e8b3315b215e48b586a91642256c2d38812917b224c2df87db10620f4c2cf86dd0ace06d438f8495158e281ca8285790996297c457929722e22b02454d4df0dba19f405888a38d76289244cc5230a6e51e2449c56310f62cf459d8831071e158c0da8a19162e252c09e8491064215ec57f8faf0fae2ce243dc7cd10ed0c7e1dd8753063d21de001899e90db169c24285b290b72c6c1e783d110b3169c23a484f898204a4082939c9063000c4f188310fb62722418c00313c627542d3856313ba0f4c1e783d1109e27d42df916b10620ebc35487b10f9a1f5c3a7874913de27a40c783830bf214343cd89d113b21c7c24284cb12de11d2427c0030f82278a418c00313c615dc2be857113dd204e24885b288af15ec1e88457042d1e5600187951656160458147958af215ec57e44958fb612522b1c9670006267c2b1857b131615f44d68003133e341c3eb89a68ac7000c4cf85a507a60f3c1e885630e822c6445d8795135a1e0c439813d0fab25ac3ea817513011e563ca89b30006267c1e783d30ac61d0458c88c110da22ec45881b529be1b744b5871f0e22132c4cb88cf12f21f5c4f589a712fa1d440c747958006267c1e783d30ac61d0458c88bb0b4a0f443c287c910e6260409e817512d5158e2b189ad0006267c3ca88038f8226ca3cac003133e16941e983cf036a25ac3ca83b5113225f23cac38f0006267c3d786a9132216cc001899f091e12144d38faf131516ce1e783d100aa11d22b1c003133e1eec3e889b3134e51f412c896b12e6264448b850f874602ec24888a88a1b165c2b844dd8b8617e2264c7d716ad12563eb8ad288f3288c0ba8ad888af023446a8444882f000c50d84851425104624d896080432c847b58af8800723e44c0802102f626cc0bc800312d501861e983cf1309000e05689ad000601844cc41898526175a030c783027a260c3a084c907a60f3c2d8898712ce162c39c88bb0a5a) (ReplayFast.packedGroup 6 0x2a741e9859128fa02cc03086bb0d6e00a4251885d071222dc47b879911321c4429f806f139e1c3421581e5213123de35b86890dea0c4c19c908685c30f4c72a8dbb1a4237f472e858905c11ea64018877117a53145bb88f702ee245c3d482810f86377a3d4c7a90f863a6c7548d8d1bbe02542448fe0922f2ddc4018877117a531454e83d302ee0344066838f107a16ec47b94df0cfa1b740a18789122e22dc19c90f90dea1c043d6885d00fa25c4a8f491796ee200c43b88bd298a2a741e9817729be19b436e8733199a31746718cd9188631d404a858109120ab247bc80310ee22f4a6f866d071e53145bb8e551b76025472e848902ee35ac47b83d3100a39b447ccd19104a225c22348f7817216d424484c915b60e4c2128e6c917b22f46774553865e13c42a9880f06823d1a461c0911fd5230629d885c917b1f6465748bb8f86350245bc32f1911046e6138c89193a046c62e4895817216d468c86ab1c4908b6116821690ef21dc67648938b4e10cc4d2488d812621ee68a8fa490ef1f6c657420b908e0da41cb81fb04163a7a050c0a1004521b62498ea481f31c5c07c84c490b31a5c342806e87a70f4c42c485b90b6387c1428da090b709fc13b8ddc90b3368413d8dba908302e420a483186e6054a2f4c5ab1061000e2f48002907f3d2c41248318b4e35ea416c82d012a024c686482d9b9602446954803900633c220ac41525822d2236ac337034201ca264c4890172132219ec80910161b54407833d0511200e3e783d08fcf1e348a547d583fa0a4447147a987360e646c645e1862651f2001c0030bc117a600187e687a30f445bb8caf0bd21ea43ea817b153a05e46138cf31886336468c8825101e0c64448808d0d3631723d4c5e9195e0f445bb8ccd0f5205ec613837b153a33cc0bc8c43074e200a3d4cccd195e0f445bb8cef0ce205ec61380930b0e33644808bc3113d17a665783d10faa17a43db8cf28bd331d45bb87a902f2310c05b83a302f6309c2558983170e3364066874114c62094413880f0fd222442f48c5c8f532ddc63a817b184e33343d4837b0746200e6e98cd88fab1f2c67747a982f2310a3bbc29b06fe1a4c2e981fd0e1a078411a4715866a266c1a6861c8cd702e431246418b061c9c72445e98a4a0dfc150869327ea1c3419381eb0c8e1e0438f8793203244d407291048b6707ec13b821a8ac70a849fa455d886211822a8c29f0479143e13b81fb111913de946831889933de474142b1884e18fc54042ad816e03a4404880b252e225c2a8846883570a544ab4105852a07f41c583b7028a20fc6fb81ab048209b44fb8105055a0ac42b68d6488ff029c7f84479811a28ba22bc27b072e07ec42085dc8897169c66c44438922126c74744179bee251a208c6a912990f4e1408d6087a333b43e68cf0879f1c04a6f435f8b3e28f21a2c5b50d5e02f48b89325143d0cfe2d48485059f10cc8b880bd0d6652da0b2c1fd07721afc14a825925aa074438c8641059a27ca030c63f112500862df84bb0b2e1e243cc92eb0e5e0d2c1a885212a5e4c7a001c8770f820b3c354835f08ae000c2bf802108f23dac58883d129f2165c42c886d1649008643b87d7059e0d7c221845707a60f3c1d780610b861374a3e850d0e8218e419f8165068a14840378711162e2c6445d880f00422c1c4aa85a50936112a010c35f0f22115c0018b5f14821dfc01043458d6e2c6a0b2c35f08ae170c286833f059e1aa400188770afe169c0b285b2867f158c43b416586be115c26e8877090a124449f406180c2115c1d788770fae0b3c354835f0706110c001857f143a254c35d86b7141a13342908a13082e143c418406188ae0ebc43b87d7059e1aa422180610a421adc3608b1b08fe29ea030c8770b561f5c16786a906be115c001857f00c22ce47b586bb0d6e2bfc2668b17090a143c2d9406190ee16ac3eb82cf0d5214ac46180610e821d8c0b28aad15521afc23f8a5a82cb0b3c1af8457075e1ec42ac8a970ad221dc29585ab07061e2422180030afe04ec0b284f7023e0cfc00f83b308210cfe167835d099105961af845729f221dc29582cf07061e2422183cf068a0cfc00f871502ca047c264c32504c2104616786a912e611fc4c8416590ee16ac1e983cf02c90cfe32f806f007e18c47ec406190ee16ac29588c308ae0ebc167835f07061e2422180030afe04ec1e983cf0896018458c8345067e22ec460880f105a054c0b380d712623f343d483130e96128c28681930cce15849fc8768859f110c22b8877059e132423c83af0bd2134c290825b0e821f5c50e8b3908222ab2264c4570992134c167835f070645ac2ac80ab0c7e18cca7c866d147a1d042d18443075e14847b5800310ee15fc09d83cf0aba14ac030844b1fb212043bd870b07963eaa2aec8770006291457f8801162d112e43b852b0eed0f4600188770afe0f443368691089513264018876859f0d7c22b88770aba11e48b584d30ab216fc8d994f9059e19b434187d710ee000c5838b1b1002293a23cc479099221da2aec5ed0bea0d7c22b8f6b031e28e43b494f90e3e15742cb866b04021f5442cc8770f8214bc59a47d590ee1f0400188770afe0f4c5888b3514b2132ca60877e86bf21dc3e6885b08ae23dc42c86b722d616fc2ac88f910ee1f541af8481090a22f433f928890b3)) (q (ReplayFast.packedGroup 6 0x4d72498c20121a10f9e1c283e6925b2fe42428c00924b138c4ba49238e6a3ffa002c59b0009233604988cc92430ecc102491f816e37ea315c38d0ab612fc3ce862b25d5246e308865a910b141c442491980724d62375c1471ea1027e375809f004512660988b74891f1264247848517e912665fe849917e1245e9a193bb11ef080411c46f98f1607f437c48d78db60ce491b48bd96862db245dc5bf0f1651f40598503067522de3a4878b116e0aec7c084e2916f178c2f385e50576462a442ca3f28f2092a43bc3bb0b7e05ac0438305064210f44ef948b1f0121b6342945d13a51f4613d828718f10c1633283048db71f4436d408b8496022ca3e46db8db6324a42dd343263d1f4636d87d0905b068414f92928fcb385c05c8d588fa30cbc63f47a9a6fe38bc3908e2c8f2f50e45b847878ab650fa3bccb910f9e2e5a38ec52f16e91c0634c868700dd1bae3758022852307f414882328dfb12fc3888522899f1c8426744a18942124424d8e9282db492446b92388137124424d8e9681170e2c0a18129025605b40b5819101ee1fd404d808a8de754c444246eb8fea4c32350d39328f24b52328c4bf0e39190e00c84c1293d00260048119042d028604d80a08c571a5c39e45a38d2227ca2b2c52f19d5116e24d8cc8852b07f414a82328887124424d8e5087e71f5c5c643d38f9a1f5c60643c38f9a1f5c6ca439b8f821f34608430b8f821f346cc42d98fea0d92156c2ad18221f4460742ad8f761f1460640cf819e0714079880302360e0c15083ad079a2d7c3488d35001a119ca3e80b30c723e0c35b934704960c4c30b8f66844f0a7419b88dc838b1f5c67740cf8b8a00340bf409995b61514156408186161f9c1208268801b033c1398803001a046c2cf94f90dba28f47b5817b02860e0c3c4899b044e2a6c04c8eab038a020204cc11b001a200c1c182270756033c139899b0b3e1b7451e817b02861e2410b83f301320d9410182d8844f200c08d800d019e167c51e8b7718ba09dc63a40cf819e200c006811b1ed605ec5bb844319d9033e401811b001a1b742cf94f9019e0e0c1138a9b038a0a6c7b58a3d1d5605ec0a1878913360206172808105b30b640798cec85b3046c40183831536167ca7c867d0dba116c12c82d90c6602aa113c45b0236033c046817b044e2dda172c3c3066e51ba113cced1886295463a40d186260962067c803042e046c00686dd02f6033c1c180d105360eac2cf8a3d07e653e422d81430f12266c04c8365040633b4401811b07060a6c54d822701e60b6614d82590d7e4ff438586f325362452079c7c119e50346401811b001a085c079817b0dba167c22d94f9019e0342113c6590dfa1e1c90240d196ee0344066910121fe1bf43bc910281e7046c151800d823605ec5bb839b02362ddc0bd80590f2e2ddc401811b08b605ec172859f29f219b41c1899b00b203cc10b808d075e00342d1862b05b21a8405c8643044e0f4c2b28e5710524a5c3f588d10b96152423d86df19dd190e5bb88030f52216c4128d35112e1f9466642278dba184c2cf81430f121a143218227003e01ba16cc2d900b118ae16c86a1137e0e7c2b2c7d71c8d0f4ea10828517410b9608d8297100603cc10b8b7702f60164139808d08b60e6c16c87d714aa387a079c0f3023605ec31540f3823619441d5815702f6200c2cf8383001a2a5ca7c85650c261c041f980f30d060a5c1728729099a0ecc22e84d304b626d425a863304d207c403a8203020d0b96401859f02362a5c2e682e50e0203cc1f980cf29f2184c5bb80590756116c0a183830f120f4ca8f873d12be007c7b4826304c23b340198119002607ac980807907f61a8416c80b92202438c830913d21e244b4375862f17651a863eb8ea685b31f5c6c540f39006167c08d8a97075653e4309814307061a843608ec909a60b64079946d0f670c2498b47018b3e0eac0a183830f1207f42e98757003e03cc3804651823605ec5bb8651075e1e5c02c47a9934231d2328c11b02f61944315c7970c5519463d9845b019a2ddc0688157023605ec401859f0706003454b8d3500b21594067885b105a117425a86510f524402328c3cb0ca23d52416d4f912be4eec3d747b388b603345bb80d1023605ec1cd88030b3e12cc54b8059019e44c43d4c7d728411e5e3eb87c11d851c060a18f410ead18ae76087bf1d7908862cf814307061e24a7c86dd0c261a141108797003e0b6439e445b82ea046a1e9c2db19d90e6e604886d1d790b8612087088237200c45e811b1266200c43b88bd02360b8465787c319e50b862c884ab0b7a176ca62868f1a0e1e647d7834f06961ecc3d890d10d76018438880b100de14fc4e7845b08be10ac21d80770151046e08d87a902f9046e4018877117a2ddc08d94c5195e0a0462e411b90ee16f417088bd0f5232bc5bb8803298a20b42c8811b0bb60e6c4ac83d30c5619b49758367071231743e18d411c72154c759462b8f8635047548fa50b1218aa1cdcccd0a7e22ec46788b718ba189c1cd8cf282372ddc40194c5105a164424084ad00521c0408d83d28e032ddc41680af10060e2446792eb0a7e1c0437e908f0ef2424208dcc5d184e17fc05a8cf30736336408d86032a2e31d21e9c7c31d350b865bb880310ee22f4a6287a9105a02bc54e82e102fa2ddc4018877298a) (q (ReplayFast.packedGroup 6 0x18c01085c50966075414983ab0d420dfc4cd88ef0ba60cdc4b781fd07b23dcc28f86f906ca1d5c0e68ba28a3f393448c85bf0a3d0f66010837f00c607f414985c50966266c2e981d511de0eac350896f0b8205d428f81bf018e1be41b28757039b1a940e685f2818f0cdc14981fd06fe1c6472682f7052210840e580c707b107561bf829312de266c0fe83ab0ba60cdc145844d09b618f40ea81cb01c22604362878b0b7e064419d82f681171adc16c406380c6008414e808b05760afe34982be83231ec445b931e8117018c3fa808b004217140bf829d1a6a3a6423f8201034a251a045c02106fe0a744cd80630b8a05142e083ad02ea0f3411381910fea1a4c00b87070e12195432781e101164ab411b47f580c60aee69a897083230dfc0ba8227075a002c2e08145053a266c3d486cb1322351434982bb002e24447c083650d9e07fc31d81910a3d1ea614e837f075a002c2e0814513361ec43a4874f11da393445b87011f02244416c91890caa069448a407780ee10aa031c0210fea018ca7a87a90cb23d1449f47a9804217143d4806329ea12bc3848691127d1fd6010806329ea18ae3e087d719f9186e17a935886171f5c6cb41a38b4e52f2031c02100c603341d682f5054e0dfc14e8175079a4d640d1805103be1fd411941a380c60bd401080cd053a05d49ac85c506fe089c1d6899b11de0f342e08145054e068ca3e8d451e823e04367863b0a4612ec315893e83470dfc14e899b0c72264448b874902b61adc050c65500dd018e3d4802106fe266c03186310c361ea435480210b8a028418586cf0402068a250c01706fe29841e641a380420dfc11a85c503c20f3446e83ad03450c2e1d786b70caa1482050c01712de0dfc36586c9075e128410083cd130a298405040638f5200841bf899b00c5068e1af830a80c71ea4010837f0b8a018c46e81a3094224cc32f868d0d22251e16c893f8f9a1f0467f42d9875e14820d1c0210b8a0dfc03182270f5223744b780a102b635140bf837f0b820eb400581731e8204ac4a3804903460b620adc3af0d6e05fc49f8520814325bc1bf86cb096616fc1d787b101c20bdc45b40638f5225bc35480210b8a05d403184a106be0c2c1bf878b0b7e0ebc9fa87b10d761adc0ef8749059a1c3411b84af02b601d432180a089430dfc36583af079a25dc0ef898080c700843d481750b8a26141af806309412646962863927311286354830b861616ac250897d0d2e268441487eb1c1e262e3e08ce080c700842e287a9130a1e2c2df83af0f621aec35b874909c60b340d2870d128e07c411b84af00c60cec281842c930f1f34669498592de0dfc36584b30f1616fc1d780e1079a25dc19d83371bae3e024c0c2011e9d24fe476893e928b00c44a2497d99a61edc66a497b8f8215924bcc7cd18f525de365934304dd25d6975879b0b2e547a4b9c79519cd25c63eb87cd19f524661d5829303fa0dfc15d92cb07b2074470d41bf852607f41bf8918813f136c0df809e92df0004020896b8cda4ada4b4c7251b0d1aae3558c7092cf1e2c7d348c78c1a231a47bd3bb11ed258688880d52139257e043951492b7179c96649579f163ffa4aad11123d203648174953834648aa02bc4bb12a6015c03c49538066137a47bc8f70d91015e0298057297d25364188c8e8e9b12fc3a6494b838e146a4a4c491093638c23a6c74d12f5246e0fa891b03d9251e0f8902b262524ce0ef8933046d25160ef935c927f06940f84919a5be246411a48cd816e2332086c93f016e043249fcd830176356a49dce53202e26f4809400b8032002c15384fe926b07fc21e45f38b8a17cc74487bb1d15235e3c68701002d15be2b7828a919b02e470b48bb828e4cf243bc051280d1ea614e80208e7f1c2c50886ce8d2f02dc05d8c3e8adb16ac41189a0894331f43dd8c7a884308e430a8232851715b46eb8364821b02e470c408b897e375c7c0806e80431714250808b17be45cc08686911e02008449a87db170a2f345ee8795178104363ed873e8117022c69a81828117128404587db03061a445af8b5926c2233ca6f872b0aee0434145849b0f8234947358e650a5e169c2e588d3112e23320c1c7db02bb1f3465a405580aa383a086c73909c601bc35d89748117128434b84a10b8a094c2df95050fb624ec49f810d011602ec210815d0d52060a210c37506e6348a0aec5a70f9a39643128d22811717140458184821b1f34731408b8716050c2e282530b7e1e2c059842109761664086833b0aea057443b808a88431714129917306721b6c25087db08861a9c3d48bb52466235c257864b117610848f690a101be40ca49fc7cd1c0524ee3e68e2e916b169c51b486d881e40e234bcf012881128625087db0fae2f82126c433017a0932250c4a11a6a14563ed89468943171425087db1282251c2cb82cb030912862e287db0d2e061c4a389411c9612840a181b529be14543eb893a8d2f1f6c4a089470b8a061c315838d22e616fc3c58143036a167ca6f886d0aea1a5c45a84e3087a020c2918011261e057249dc93b1ada251449f49478fae1f3473a49458b56208a4a0c7c10fae39da49fce01134235b249dc52f1ccd247e49d891f1ad124ee05c80bb1aa124a62df95048a2b16fc34286971252138c28a48ab8ab622aa49acb5f0e72228c0c049338062) (ReplayFast.packedGroup 6 0x45ac35483af0f621d3c8b98021044a159c286859f0f3a08841f9884b16f508862df850d0e3a159c2cf826f0442169c24285cb11a6203c3bf8b608f3b45cc0108b9f174e2e043eb8795175209bc5ce422590b222143ce822502ea21bc400867916f922163e68bfe90df1f345c748598f9a2eaa40fc7c119aa1f040ad881f055a108c42c92e088ab126c2d3845490b3207c37d8ce0903f008463248198fae34ba40ac7d719a10d163eb8c6085ff0d14670425785fe095a408c77f012e291a162c3790cf21e0c3bf8097102e2074972881510920b123fcc7cd18911fd62428fd48fbb1f346a747c58f9a359a3d4c7cd19bd1e762d589888f371f3463147878f9a346a3bbc7cd1a911d6609d881f2a350b3e62c82cf18610c1e1d28785060d1d4e1c187890b820eb40a284bb119e165c975879d0aea19f421e808701120b04a3746eb82be05fa36fc59f0acd1b162bf85771bca159c69946b984de36aa352c52f18b51a8604a8d00835b1a340d645338a6630ea1b7c7cd1d61091e1b790ff048e43ba316c62d08791a766439171186919c6338867518c514664a585188c9b1934385469b81260254685466999c231f48b88c4a8c5b19a41b245ff8a6614bc65e42ff85fe0d222f9cc87116a2da20e6c2810bfd053e0a781cc857f0a7c15f41a3890a068a284c50911090f463c883d08b470ea43ee45a18c1a1a7228ac51521e514de1c685a2819f008406743e983fa0fa21d8c3b110310b761498e5e84870dac121410385320b72017c02f020513061bb8992888715fc2e5407d871e01f2137c73907120cfc0c0855b0f361a240c784e31e4d026e04d892c82b71f6c137844302b50cfe1c481810f3909be3ed8c6b0fb609bc0ae8c391952130465b833f1955130661c8f7d0dba537c30984c11966147e1a28caa898316fc39c84e3049a32aa250c397185e33544378c64891f09d4630446b8f8232da137c7db04dd11562e5881107891136626877f182d0f660da8186879f142c12543c5812a09dc9f9433b8402148215dc3890e621e6a137c15d04de052c6558c6b1952057c0da92e300422db43018c5284df3074655826f18d50a2e60e87d722e651f40598cb319261d3c3a486b7031e2264656879519020e240c0879a84df00845b686fb18a507561e781868037006c0c341cd839a38041428d9a839b09fc13b8dbe835f0cb4634415b97b212145ed414f850e1fe41408da4818f2cb4629827718d500e60d7803b0072085a031c1ef286607d2010c0211a6a056c03180c712520e6a063c0211a6a0732010c15b018e24a401080630b8a0aec010815b00c60a4c1bf83ab079a031c494814f02ea06fc348839a829f136c0e5814f0735031e03180c722e60752063c02102b60a2c2e28ed706fe018c0638f7304de1be40ea40c78042056c03185c102ea0754149837f07560f343d880c70df10a2e010815b0b8a3b5c031829306fe0eac0fe844d09b618f414584a11bee21641e9428b89b6113431e829306fe0eac1e681fd0516072c14889810d8a1e2c2df87b10df20cec06343218516259a116c12d0ea60c820c5c00112d63cda0adc15b0042062c1168a710976018c2e2839b05421e2c2df916b011605fc34681a5067608da0adc0630b8a00840c5822d14e2056c1cd42bb82fe0d7c1cd422d80c608b4156c7c116fd0a9e31a8518845b00840c585bf22d6022c34685c523ae19540d2815b02fe0d7c3538618844b1f345cb415b854216fc8b5808b0d1a069411b865523ae45cc1bf93f502ea056c4a282bf0f5108865fd8bd117161e545e341d58f8208920e6c06307a5064669a83c529be0884116418b80c600841bf85c5053a062c17a82a7019a05142e083ad02ea0f348eb819102261b2c0e684bb03aa0f4a0e6c5c507a612640e68d350966123c8b286df229d07363e08c0e831717140c5817f0b8a00840c58191053a0dfc46e91d700c605142e083ad0016073425d82ad03ab34d40ea41cd8d96171408b8499055a34d4259848f229e459486786df04922eea0c8d1d706fe0a744cd85bf075e1ec498f817f1dae002c45b418b8b8a00848eb837f053a266c03181750316073469a82ac8317050c1bf878b0b7e0ebc3d8931f0e9e0644260818a844b1f5c60741d586fe0a744cd87890b2e15d4a7c879d0cc224d417241cd844a07540e687c517fa0cfc5fa4225972a1f145cc41d597761f145df41cd981e30045cc834517f1062e19d88f6814b18b43ac40638316008403185d307560a4c0fe837f0b8a11ac0e681ab0d36029404f88d702fe1ddc15585c108a2115437541cd8042018c2e2818b125207340bf835f127d0736010837f00c6174c19b8293133607f41d585c51dae0a2c0c5846b0b8205d40e680c302d606fc3488681059a10f43c683650aea031c2d087870a4614dc35041cd8ba624a426d81cb029e24fa0c5c2bb0315027e1bf829303fa029444483ab089a136c04f863d0396243c4c0806e83171714259802100c60a4c4b785d306fe07540e683d9018605d4112818b03be0a421ecc3ab03fa0dfc7b9826f06ca01245d186a526920a42137c5d3066e0dfc149899b075639341378918844b00841bf806303fa0a4c2e284b31336174c0ea896f075605d40df83d9018e0d9411286a50d7207c21ecd47d0c550736010837f00c60eac14981fd039a4f144a98078839b)))) (q (q (ReplayFast.packedGroup 6 0x22143bf438d8fb22db4654838f02ee201461c8cb7112a32aa165c11f11064ad4125428785060a1c5b242318f8e0b9c28f8c7919660b2c48c8b7b071a16442dd80ed0dba06d465092eb0c26311c34280b7065a09ec6688cdd26fa45c41268829252e138c429887d19de08c40b442cb99660b2c48c451f8a3e1f6465447c785ce1f1c4968cb2926b207444d893392023372496c38d100a24663e18cfc922f02e466e491599fa243e3e18cb28f8f0b9c1c688050a3e32a43e38cd491ef01ac45b46ad96da1f0c5bf46ab8d5a1aac63e4487890e12745b948dd9d96394c4fc48d7983a32b40808c80916f18ec9c9826a8a3f147c45a46af99320cb465546ad8d5e1ab467041af835e31aa45ac7d90f7e32da165c591059605f228fc51f05cd207e40f8c6b0fa22d9a40fc27d04fe2db228fc59105960e34402881f0fb2147a40fc7d918d5147e28f8c388843240466d42e785ce0f9602c8b7885cf1ee417384210f720f9417387cb18c22dec0bd8787103a226c40f4097812e224e04a80931829025e5b0809716c90f9617383e5084122260bc8c3c88431f2c66843e582f62224210888916f60b9c61592a3102e4a5c1f287b719f910860bc8c4687cb10841f28c7891131f2c173486f82f2312a338c17916c514be0bc8c4b084305ec2e98293031607f41bf916d13061be436086c30e3201bc21082f71e810b9e1738cff19f6334c5be81791892225466f42e799f6334c5be817b185a16241738c630ce20a14a8d83771022205c1a18179252e14bc62442e799a62df40bd8c2d093a0ebc4378c7b05ce0cf60bc8c4885cf02dc13f8093067a0b9a437c37f16fa45b435489830f16334c2e9829303fa05e40c5830d19be31244378ca28f731ee43e787cb1965221640e889b120232aa437c4331cae16d405c94b6903f242c66e47b999f61f6465a4099816e0262297ca6319bd0f968b88cdc81a3034465b8cfd0fa633fa068c0d10f721f1c65a40d199661ef467d4009a9be1a24780859f0e720e3c0a1878b076a0f8c0688008840f51f4103875c87c71ce419f82958bc60f8a0c8c52f052a06442e642bb8e960c4c0c782ba87c71aec12d400387c60f940014815909a4dea3e4d2990f770dac1cb89d68eef1e7c5dd46a58b8a006a103c0b30d6e119ca3e83bb028a1e2c388871916be0d941038a690d490f261bf85628013096c35d89b70792063c3f394250012081a040c0810f761dda1a7c34f07991e7613e827b18191d4e0a78a8281a31ce4068868925d51b2604282070d4b29dc125463da6861b2431e83628c871c6437c4565866250b20b2c1650df114be15783331d8d0a5636e873129be050c1be8d890bae198c14a86f504b506065af8a3d0e7206042ac86bb22d50a2e31c841682b716942d38ea880ab056c40a8055125208840adc15b14020154494815b01371f0404d415b8d4a15944b8852f02b606d40ad87db051514be2b286a50b8200844b881750c56143440f880f11a61f5c66e8c2b19ce169c29784428acb015449485650c861f6c65b46438aca1f2402a892908d51596010805512521a940ba87530c861f046708c65185e169c3bf880f11a615942214753925224fa321c7890b8205142cb875329f219f432146a58d4a01543ce88598f82312a3cec9290d8b1f5c62346a580aa171436285bf07721e7499f87b10d4a25c240fc7d70f0d1e7602a89290d8b18ac2e281850f822dfc0108c65012a126c2d5857b0b8a24fc0bf94df0cda1e742b286c50b951e7649f94df0cfa1b743098055119e00e4083478798c21dfc61546c591a6225c35cc90119c11a9636086c300fa05fa185c7c106151a6e19b93168c9b0a6435e8fca8c971f043ed8dc083471fac0d1410785360eac05881c10d7a193c0f8826b04d201449b28203020e085a266c7c12651068e05c81a28383070426645f38d7a193214ac59f29be24e419f415b8fb62502040c7c11a9101260fe82951e6e1084024808080ab01540ad83458fae31e20adc5f3068a056c2b3859f0b7e14341d787b10e9e45cc02a826f18d231cc60b879518cd17ce02a897887e71f346ac434580aa08963e08c7c80ab056c02a85490aee15142bd857d0b8e207c3d185bf22d6159c36286a902ea35e41178e9484431f0466a405582b6008440f85bf075e1ec48b5874f0d52015411082250ace14342cf83450ace167c61086fb19910d168b98db31a1237243eb87950d72373a112c22504ee07ec1a28a890df60fcc0ba87cd1af10fce3e68d30868b1f3474a42258f9a3742110c5bf075e1ec43a7916b22e62f3c3eb87cd17ea2fdc35b826f0a1a01f45e28bf30f2a2e2202ac15b103e008411082250ace167c0578055068a0fcc260c7d7185512563eb8d3687e7212c37d8cdc868b159c2cf85bf0a1a45ac35483af0f621d3c8b9826f068a308c612852f08a90d163bf86fb102e4bcc64c8cd70f2a17ca02ac5bf22d60ebc3d8917300420d142df850d00421a942b3859f0ac20e0c24d86a90e9e0ebc2e286b7011609bc24a83f300aa1a6a1f9c78b02fe23b4005946d06ca29a4125850b2172420c830864b048a423a112c15b103e0884010879b04ee108c0fd849b0b7e45ac3549173044a0fcc0ba87c5073a224c242c7cd1b010fce24d8787073a224c3e68d38844b09dc0fd86fb098219e466f40558b4e02ec02a42218b7e) (ReplayFast.packedGroup 6 0x16442c480c90c4e1e14336813f25d60e245b4401582ee06bc00a8c6518622d946b788290fd638dc62c4015835e07ec13a8015041e312c7c48c3e841f025413a81fb036e537c336950d108a4a5c6b78668836f33fc7c48cde802b09d40d78b7f16c600545b941af835e32a463787cf1952315c5b88cd30b221ce40db817d0166247466486a9071202ec22b832f190906de66981b50012093c61e8c97001a083c94b887d065a1eea0d7c1af036e1f3c63541b7835e06dc6298b6d0bfa32aa121c5fd184506de3e781af835e314c6358b6d036e30743bf881d101a0f1465541b796da09dc04a8cb50b7606d4004838f049e30e46498425001a0e8c05b85b115b6125c4e1830f12b232b20d7c1b718f631345b385910e720dac5968095035e113460b881d0b12226c0be80b3123a31c435d83891202319c33688990aa631ca0d7cb67036a00241278c3318d200341cc88cb252e21f40d785dc836f06dc05986a90d761adc0bb824304e3025c5b28c59182a09ec43d4243848609245be8c2d19be1dfc94583c48493164419f424384ea0e5c1248243078a02ec40a88088487308c1218c8684932d845b48243865e189a0dbc1b718c630c45b2827b02fa00241278c51001a09c44e18c4f119e316a0dbc17d04ea0e5c12181b7090212b4124811b049e2df466f8095016e4fda127c8a912a109261078829252e20343f5887d0f7609240048b7d078a337a124c5b10d5e1dd421980bd0d6106de121859304ea0dac1cb85bb0bb606dc8b986730a7225445be8cc51946025405b8497065a3e4c074424384ea0dac1cb8c4916c60024a6f8095186e19b41968f0f2a1906de0068275072e16ec10785b1252e21f43dd81b712b2090c5be8cc5012a02dc24b8ada8487002446786da836f0034107929710fa1eec41288b1108e20ac2c985bb0bb614940db8ce90ee6160425c84ca836f04f4004838f29be04cc212866d036e54343578095017a463c5b58f230485083e4658f7716d600245be420d8f7a31920c5c7b7196d059612487a680731f0c632401f81320e4c00f8039037e33dc0b284671d69059604c8393003e00e40df8cf70542062c75a837f02c906fe0fe82a106fe1e241af8a3d0d2214dc5af8a9b0ac206fc17b82b505c900e61c98ccf007233dc1068b790b0e05d466d8c29086612246e1420d999e00e467b8c770726026400f8c4516f2083467c8d6f10521fac71b8cda841b2de40738c8b18ee311405b813d0b0e1e0c150837f0ac60c9c66d84330b6a45c424488251052209c11788ff10e61fac3f486a908ee53d42698ced0e8213a43918e490f0219b4a664181811653d2083c4411c9100e663b83930132007c150837f06be29c46148b5f19ca1c7c01c83ad079a2de419380e719161f8c15483d5193d00e662282a10072322c0c085d719f20c0c64f403994e233941af8c2902a20bfc40b401f87ca333c00f8c5f19ee2de439186e51206226c4858cda803f317c1b880990726093c667838315360c9c00f846702ea33e45bc8c29012e1e142c4877f103a206c424889b10c60f5464f82a907421d6466d89010cda083410787690e3e18da00fcc45027a093c1c9809907061e2462f8371057a0eac6678b791dae05fc04a859f29be1b7433686890cfa00e41838c9f073e0b9c154810719f2339439e87850b02007c0fc8879113e1082127c3e5049e311462f8c7703f60e4c66783710a3e33dc33c81751852204413b8b788a3f317c63b81fb049e31141c98b7904ee0c1c64f82a9073a333c04a837102ea0cac61480af0b121d6477e83cb1e050c1e1c9849d0131093e63b8c5f199e093c67b83e518be1c8c37289031092143c5bc424f8726333c04c824f07c90c0e3a28eb919b5093e63b83a3027a0dc424e8c9f065623a41548ced0a3e33e43a285b7060e243441288690f4e3a0c12783028a3f31dc1d186df16f2336c6e98c28893b0e0c1ea43e59916039c5bc439387ca32c404c839303090f9665891b71962333c5bc80e719160da463b8397065e09ec1e0887f101e0c6c614887d252e0f9462281b51bfd0f96658839714c6336a1c9c4671bfd0b9e49482e719d90bfe94b917119b50b9e47489c31916233c672409981320f92118c3130f690266173809905fe0e4c0bd823119a230ac63c80ad19fa1624370866d02f2311c5bd8d6f0126209444b8932871b35bc4444231815a0e3417f8393015a05e4118448791d22dda1c9c8e10dc2184c1c185910f120eac14981fd0ba6062c3ab801f02f2237c7b98f4085ff0bfc6308cd10dc219b45bd809502f630ac3c3858912690bfe05682ff071b1efc66a42ff815a05e417f8c6518622d9444a8c5885ff02b40bc82ff015a05ec24387bf185e2dfc67085891fad08c611882ff8f7e312a118c7bf05fe31f204cc2e704620264659838d18c233442c8839318f209d41cb849d18560324313866d065e4bac1c48c8c893b0e4c63c8c6119a20e3ca6f883d0cda328419687bb10fe211ca86809516f50e4e630836b19a22014a818389071e337436086c3191a30ac3c390010b12207444d8b7b050224042a9866d1132339a1c6c91501330e343ec8ca918d6314c13c884b0cea30741c7851f036a109461c839316da127404a80988a3f32a4635884b183a07ec65b8177187221445b6438d8fb232a4629867516da02541c68c1d0b12)) (q (ReplayFast.packedGroup 6 0xe8c64c88030d52058416c82570d1a069433b410796fe041c19b83c882a7175c083837b02be4a8c40b92970cd245b48b986a9100616c47bb866b18e1041e1bd858716ce2dfc5b48b7322da1c8c21985b522e21aa4412822f101e23fc08381528383305c6178c23056a45b421985b50491020e66f85b5010505969da846881072df46168c7b08d22094407831b1e76323c07e86d480cf005400f809900ce2a74041897d18ae019c0bd8c2106ee2dc4048813b153a33543c2829b07561b8447081790cda1a2433e8c3d074e332468c88251056203c42384f1029a332c467872903823214120826903f20d24161821c8107005400f809900ce2a740418c6502ca1edc631416582f630542c48b65153a319404b86e102f219b46188c591fda3462041c015003e0264033817b012e020c0b28243049b05e4123c7b71891090e033817b012e05940dd83a7041a0ddc6e9821b8f6e337a106c7b7185905960bd86e102f219b40b28b63182616243bf881d1136240461f416587062a6c19b83a70dc219b41c18a9b0b2205942c483770efe205c40e8821252e2424433889b1d06476408f820d1ba6090c10d8c8684871b843368481088d086e10d85b90bb614e47cf8cba843733644f58335193108361d385b7027a1e145b984330aae112425b848308e22dbc3d387410e862ddc2dc85390a3905961d3813d07062a6c19388e10e3e1e140bd8b6118320dc46118d190992209441588610ffe06cc1a482a91835020e00a801f0132019c0bd8097153a2dfc61783770512207444d820d02f62a74617858916fe1b8433686b880cf019c62b8c6f03f62dc413b817b1842020c66a8165104a0e320b2c3770122203c42388910436334c33686e0810709dc0fd916d0d523324544888880cf019c0bd80af010605940bc8c3082cb020c1de824302ca1b8433683bd03f623241bb881104ee19c2121c1bb1192091c1bb81fb04ee204433c833c82cb05e4619408382be16dc04185b7048609343c483830dc22384336867d02ca113440b929705ed05961d385b702be025c0fd82a30002059405b827708d2415c41288291d5a23c4534880f10a60b94838877f04a2421c17c8c1a82cb07ec1d385b716c22dac3bf83770e8a205c408929712120594741424d8b6e057c04185b7093a090e0dd8243048f1edc63d424388d2209440788470efe143c61641bb8f6e2df2041cc4d18b20b14167406780ce09340bd82470106025c1d7824303760c6440b881d252e212417b917105ce316217bcc7118d2395c5b342e7a2e2143c5b94243982a305c5b082431859019e033824c8107319463e8b7f185e33fc1bb867901050b162448b6481d703ac5be42b585ce2d82126c3bd02f205ec4648c3118662d8c123837704ee07ec62486791021019e03383d48377318c0dd8994848f02b43708c6518fa2dfc617866d06ee020e0fd82771021019e0bd809707520ef41b3838306fa020c2c48153102e208494b89070376019c8b983d10b62091c626824d0dc9091e234824716c909363918c66848f04f40af83a303f60b1434e41bb96fa33fc63d8c6304ee02dca014083812e305460b8b61183230b40fd82770e46161c6a64067827a319463e8c9103f60e8c1624015803e026400a806701062a7465b94c50569020e54e94c5036d019e00f8099002a53140338cd30f9e32a2033c01f0132005403394c5196a020c61c8cab16da1224219858702ee370c60e4083a98a32d40c58b6d18d602dc1d1813d02be531465a85870f061e2c2dd8cab019a10cc24485b514c608bc126882510521aa440788730fd63ea498f92a3096e11dc1a58357183a0f6c2c98575010612b465383dd0dde046c0468a250e923dbc52882cd0bb200ec11c851b233e1c0c49d40838d5231ac14f87090e16091c0418418835f1c9c0dd4067803e0264033801481d7122466f4067a98a03ac03394c50f9e06ba173c489184506be5be8c4904f605dc616888d19bd019ea62806701d71f3c63d406782be0a7ca6281af095a03343e7848107322df466f8cc504f602dc21985b51f4203ac56d88290bb2019c04687eb1d9a101423b42498d5208ba0d7d4c5053e1f3c0af8b7d04f602dc0668cdf091243fa01cc3130c09005600f8099002a06bc01c8a9d196e092415ac7b71969092601c8c5316da02541248c1d0b121dfc40e889b195609c621984890889093e256823c84932a7465b817729be30e43368cab091223e2106ccff185e33843bf94a31215073675b9408807300e454e81b78f861f3c67f4039953a00e43e1820d153a2dfc04a8281049202bc6178b2318960a640db81cd211a02d425680290c9a33847789093266611cc8454249953a05dca6f8c4b0cfa0e6454e824f0bba0cb41978ca519220ec43aa8248849f2a7443e92971f423382106ca9d041a00e2107c72b031d083608d87c3153a2dfc04a8281041a02bc14c81b7211a12b42ec85d1198d08361408095153a05dc62583990b6206dc56d80b919c106de2448ce0835f2a7466a87c31951032647b83f0802b007c04c8015195206bc3e18cd4802b06bc00a8c6b0f8631f200ac1af002a32dc5b68c530c0632aa00ac1af002a08343de8b7f0bfa338200ac01504e2005404b81af03f609d410781b7035e16443e18c2f09420324197866d25da3242107c27503f60e5c5be8b6116fe) (q (ReplayFast.packedGroup 6 0xeb61cc839f1925026e1bb8a471e5102062e2809b030a0af40c88080868b1bb421442e18b4a17a20eac3ad0885056e22884530e0904de2d4815a820707f441686810205041699882ee81e7069c8e1409b857a020409b84670136233c49f409b857a020409b84670fb611ac14d85d701e60af4040813708ce0b849af84e70eb624fc16d85c50a7a026c93d810524260a6c0ea4105857a020409b8467055a0d14082817508d60a043254345857a02042e28191030d0b8615e8081026e119c8bc893e855712a42f9818d06d60b820e2c79708b612443cb4137857a02040c8830a81e70af404081c508ce03cc09b81c500aa3dac15e808108ce24fa0e2c2ab00aa0712155c2ab12e1018e9c98062855704dc26e862a83230df434d4137857a02042e2811b00aa042c0c3411189760442085c3b7109e042c1558fc709fd0206040813700360d140c888590c5624fc4678f6b06fa026c1ea84e705b616941e2882309ce0b6c2a3857b0836325a0c8c3b103210d263e68ca2832317140bf8971119e0f0c1a481908787282c36284e705b6171429e81330786463c092856d0af2326a083c107292506461988190878b232c4d08b6a8787033486e87d707a10d261d7878b06fa166c12894f906920984269439b995a270c649436f9872232c649430b8fb61f5c6594081819e0c2c0408345026e006c4018f6b199a310c62e842316ed0c2e0e2808181020c2a19fc68b0e1902061a2813707a604dc00d80551ed6171419f83c3073601547b58021078a0dbc2bf85c7010213321e2c0551ed600842e484cd13161bec040c83908f202021e1c5bf22d60f0c045433f80aa3dac01083b1073601547b5897b06de15f42bc83c51bb20cfc75d436f8b5611a494b88d11ed60fac3e0836e883309dc9bd43d38c5601542df85f900420e8c2d583d3260653d423480b703f609dc6d1433f874a1acc19f430b868a006c185801b00aa3dac3fc43c38b2a1cd497a810f02fd0ec61be83b086170f0c02a859b0ace0c2a20bc8430a310f9605e80b717fd0f8e36786310e190f463cf80bd17f90f162be85791d4504de09b8c66868b006c147413780360d1461987cd0f8231ec63e88cf026e090c6398c69138631d21d8c33720a90a0e1418c4c8743247c5d7401b80360e841a243ad914a236a1d0c3a10036319c10389788743006c11243938bde4e5a1c6c7cd191d006e00d8b69075a006c3ed83930742033c2d280b30d52320460c857f0a561f3464784dd190e3214219838c875b006c5b487db00360e846278c190df6321a1d0c17519010e4e00d831f8f823242171c1ef05c63cfa113ca6905ad05762b58a6680370c7c00d822702b90e361c688a107d50e3624880bb08f505760ae805506fa0eec0a280b328fa18e420b86670d920f549a1415d8b8617e40ae83898f9a2df20aec1750b8617e43e6815c86e30e7419f436b8952194a1b3c7cd1ba90d2631e86670b45089e2e2837d02ea089a0aecc63185a1bec66f401b863e1f6c0ae85c5003614520aec20702b90cfe13b81fb0b4e02ec248937b10ae21542a488a707d50cf63a38bd4863f0c7c192817506771f0461743258fb611aa18fc7db13160ab43e086fb0b8a32dc8eb8c64862718c4367430f8b4a112a183c333063d09d61b582751e110c0e018937685ff1fd43bf42f787d6228423e42e78d263ff2129c46704a50b963a8874b05ab063422f42cf858640ea162c6f501650b0e161886d24910b0e204840b20790aee1ab833a856b18e403742518ac215a41288fa88227001c0894295846e08e430b83570ebd081e09b83890166090c35d820685131a3c39c8faf11320d2c35d87af0c661c1213ec8b7266509e62c28219138212e404688af0aba21d20d2c739052a0692138d47926821c2a10ec4bb12cd081610284bd0d061a5439483b304b5082e4e087ef0439081646c84bd11321cbc361825a829b203c794814d0a96082a002c0050d061a5449084e30e56204a002c59b1d7e236400287310d860812137d4e926f5098634186950625095e1b282610649094625187b0849313e48a18d52834b1ce444c80b10d1206940c742478f9245c2121c8a304dd04de39c83e3026e1d4415d421d86e61fb210cc21929822702106c20d25ba0862106c1010e4a0b520e0c4e310250696189942a82c312e4293895c820f1a5c63880b9186503ae60981251835026625c84ce812716b4a8340838106123c659408384fa09e462940678f4622d44874049a63e1ec4a38863926861d742819530803f0e2421240158132007c00a8067298a020c54e897d02f2020ca628049048e14ba024d4c506fe0a840bc8a9d075605ec2e98049037608343db80930b1253141bf82a102f22a741d5817b0ba601241d385b719be03ac05c86ee809307f45bf8ce119fe30bc2da80b906f618946e986a9073e07440248ca481075314041897d01060dfc6378179187a0a845b880b722da1aa4664917110520f5464b817b184253146698825101e0c6404687eb0d6e16ec0838ccd05b2054e3468d0e820f270c23e8ccb12b232e2041c2a102f253140bd8107048e1edc041410782f2041c0a992ff0ce2161c9518093103a226c1388c3e82a7531419e41078542531404181c1020e5314150815306f61e0c09e815f06fe4a8c40b9291252e213433482f722e23ddc8b686b7016e) (ReplayFast.packedGroup 6 0xc7a113c4e30d6e02ca093ce11044e07c2034c0690fee049a0a0c0b70746546c7ac8418801300240a040c1801203021a4c00918890d160048c5e867b00246aa433b801231da194c0090fbd0c960048ce486430024658431f8012322a18dc00919d90c3e0048c9e8617002467c42ff801230a217bc00919ed0b860048cc085b700245bc42cf8012384a163c00919b50b0e0048d7c856f0ddc4c742ad8176106214ad07f2376474c0718344851f0a3c69187b71a490a3e3e187cf1a910a3628d941f0a3909b63a78ff8848309041a9826c850f1e343c7806e802b002400a4261877251ea12dc29f0d26244212cc46705e9095e12b8d5f0e42358a12bc72312d1094616782c324a61034923423781b643e2112d0d10a41088677187ba842f255406e80e5201d085605c816881cf002407341c58e860cf20dfc0091c890266293809880b3002402c8bb88347002402c4183816e092209bc0091d5d03c6616815119d1025e60387c317b9006e5cb801b1ab1020646680f080ab0a1c5bd828118c100863f2801b817602dc6c0400980360024185401b810201543ed80090036025c01080811ab9025e0af828f0013020401084490102002402ac021063d0026010801b00aa020409b8f010dbe537c00682e10cda002404b8c351ed625241a48c85073e04942bd852b129d04de010838c812f00845b44055a75a006e01084670035008602a80210c55015602a80210649015601081a3030605d442c94df0cda3dac02a800d055a088424d8137012e094419381bf05360fb49af8e410691060e01081a31ed608842bd82ad0936015409b8097037e0cec18d880f11a6172c5d082db0b2e53e433688011315033e194845a812f008419280970042089204bc1a3012e29c41af8b5f0e3e033c0108446812f068c0e281830042025c0ba80550429025e1c183d50546008405780550676088409d8373012e0c6c40b82170f82319210bc75b04ee07ec77e90970aaa4d7c64e42158442216424d857b08462e842b641d59d9e4f4a0e2cf6b0347008449f418380420ab20a5cd071ed6061a078c3e5177902ae77c86a2812b07ec3ac4021804202542e2851507b20a3c04ac0ab0b8605d4010809509ba1434500805509820b6c18780f1029607540678c5c82971f5c22540f1846e2dda055c0210d8a02549d680ab0306052c067802101e207120c1c0ab03064eb2055c0210d8a02ac9f28259012a03c601087d7194223a40788d3f092a159ca7a8e570b361aa441481a3103103c636f800c8157008436280ab04b200843eb93ad19ba00848b99421012a1b74a6f8613057a0ebc10a83830f16171424880b901e2187ca3b893909a61ca43d9892681e31b74a6f861322e608543c582050d06098439e853d04b60adc3f38257010a0d6407891311522085a055c0210d8a45cc06693e504b2025401087d70f3e02ac0068d3e81571f5c1d78215070600843c582bd0b8a14ac14686a922d6134c2ac8751152e53e4055826128ba198c50084b3061a44c42e6911109b21dec8679133058e07748d7428d99ba12441468549045e31e2146c56d18f1096601087d716f508de3eb8161180507163eb88e917a5060e14e83ec812b25c4010c09508ce060c0ba82bd046e3dac01081c504b100862e1850d1ed60e0c059947d0c72119c0ba802105420f245af86911f060a5430d824a838b170c2b885770a1a071402a830f05b6172c469880f051a308c60a8c2108aa305a146c1d50636315a12cc095046e060c7b585c30a1a05d412c80cf16ea05845b042598b8614345b28b7300aa1c741878b7105fe2d8211bc09508ce25e412c8183012a0e2405986a902ea11041b9857f019e16943d480bb0c4a08dc21082bf0f9a331212cc09508ce25e40c1809502ea11043cd83890df61ea204ac18304b23dac1b3809500aa310a04ac367057a060c12c82f7051a0c847b585a506e2537c33681c5187e30c404a8c3c86e33dac60983c507a21694418880f11a60dc46ba852b0936110a1b8c52b07d50d9e15e818304b20bdc14683211ed616ac9d694df0dbe003433681c511d20d266288c9719320256295857b012a2354480428d80420a32190c2f7030609647b58b6b16c6015424342f784b21714004817e84b30e249d6818307020bdc12c892907aa2a6c19388030e821fe4720834885ef060c1c083d508d6060c1c0814305ee53d402a86a901161674151836b06ce25e40c183af29ea1aa415e832104ee1e6a1b3c4850fba14cc3e2837107e50c862d58469074602dc414885304aa4dec0fc836706421244218822e85ef0bdc401446b83060e041ea80cf05ef0d2447487f883071a940c142378a520bda0e7c1cf046d116e1b48e72867f195419f444d8d2a1a0c271444b82c2339a17fc57f05fd11263eb8c8c888f139c16d87c1185e111650a8cea88831f346164433919632648b88c68835f12e40d7406180c251f2146c3af070628f43488b5f0ab225d41464429927a0ba2129c2530a2902662c18098884b1b4440f422f8b6a08ba210c98700290dae345836a8383179c0e041c5838a005220dc5ff219109461c18a9a842b0d4412841bf9ed606fa0fbc36d0aa5066e0cd8cf5042a07da0cdd1b9033648421e9c0911b7105a6154832b02d10f462bf857b1a05082e154832b04150f163508d8f1a950f0e1d3839f1949))))) (q (q (q (ReplayFast.packedGroup 6 0x35e06b896101ba038c82c40d7a3d2421c06b8482855f085c15742e185c20ce420ac1790793119c24742e1876e279409583fb04fa0cdc02c8a9d09560b8435643a38956003a170c3b713ca04ac1fd82e100f200c40f583a3079247c406b90888793035406e90a4874711ac88f42e185c20db61b680d901ca447a1b6d1f101b643ea170d011204e037481c42afa3d2409420091e68543105428b8d770c4108360a28575010e05ca007c42b001e02da0d6c8dd016d05c60a5813882a313f42a784fa829b0b9430240b7829a0b840bc80b682430ddc048951b0b6615140b88844816f0b8461d80b71906083460f836d02a232f40908cc7015a331418c808d16de224462a8485130602b400a8a9d09560f24083867305ca0c9c40194fd1929048600a87bf19863dac24e40b7816e0db4090820d183e005465e8b6f1a6a13c462a4121816e30ec1068c1f06da331487480fd06fa0b840908c95055e0cc43db8b831306331a090ccc50f6e083460f836d198a0c6404682e1198e32f45b7916d09e2270c62a8cbf0f96330c04582a1035902de4678cc50746175c19882af06fa0db41068c1f21d20c6407e876b090e36f439687b7016e068422040b7841a307c1b68319011a0b8461d8cc70b7645b40c983b303ba048422f85d9016e3d521d1c20d183e0db41d180fd21d2233c66243a38746233c663849d8f6e331224ac53516390e8e170858d074614d458943a393060df49cf872d05660cdc176436d85c205e461d8817252e0e8c40b929716de0db46418495197e45cc64a8e57197512565b7837d11963ddc64a84e518d90db61708495198a02b4663836d0f7e330a24ac36d090b1f2c66143a39876331c1d18b6e86e71efc5bd436d85c20db41b985b90a6a12721b9c3730f220b8440b9297100605e461d8b6f1eee31b454e8cc70747346465d436d86e60b841b6820d183e005465e8cbf09561c9c2428a150cda14947e8436d86da45cc1b987b7198d0dce1b38cc486db0db464a82a9041a307c1b982bd1036218c170832b0f2a0e8c25984a31cfd0e8e1b68c9505c2205c43380151ed612ac0bc86731ae627ac740436d992a0b8440b8867041a307c3c88795002a32f425581790ce630ec4f58802841b05340bd82e0829b329c3ec87cf1986053400a8d07198905360a687cf1989053660f84bd002a130417083bd1a6a083408d836d072e12541d18bed1b8e0534412887f1eee17746b8832f0776007c6464495802a0b8425e8b8709560a2429f436d897a005426082e11c1612ac8bc82891bda0584703420d802a0b8425e8d35183e13048b98c9506da2ec47058d9d095645e414480911bda0834703436d802a34d424a84bd22e6325419684c11be2307c1b683c110fe203c2648bed029b005469a8dc7101e05342788c8d119e39f2264c2e1097a307c1b68015095645e434782890bd645dc22f41a5834a14fa260c7c3198e0b8454e87d9198512f63e18cc6896f1a4c1c444b382f617aa251cafb11c112862ad938c893b177c00a44998932456224dc68f002902de76d80b701723812080c2ff063e04041924499a2ba0ffc8ab445b88b6465224bc4ab0029110622087fa830f537c3b493ab030d125613d95588923138ca3e4241876e1934120448f86161edc3df833c89130dcc584448786fa1592242c151120a190202ec05d274d0cf60d182f70297052c00a42c3859e0cf405d82c285970c0486a40cf819e0b2c4404483a1f205ac8bd408981120d9223cd19f01c1057607e815c815702ac1b242cf816e02e4167414d82760da4048814c8347068c5bd41378f6e04da235d12307fe447222dd19907fe464a22ac7cb19fd11263db830a88830824220892f0122349a118c7890461111e31493fa88871b8c36c904e8883224c497442396f61f643df8be488434f4c41a40a18c9e0282203c421080e0ffc8234421a50210048264419a48a498c1ff9250882b1a9c08b8499179245521f9c7d90f9632d21f5cc470fb230e2118c78b01a105b61da8230801f0fac007816c87d705b481e840124790f963e58d6c87b3157c9f585f687a316ec1ab81fd0402216ca3d43c5842242d21d3c59112c50e8e5f68e0b04f6393a1c6d16d27be260a137c26f1bce1edc6f4426f8f7e1f2c6f542698e324e7a09cc1a305b5016607382da80830a5c1518059052e05e4619826902720a7414b8273071a09bc0bd8e29074e2ef40208feb1c2d09be14b8269071a09bc09c829d04e645b40bd86a90082344c5de8e170102124c2da8414871b0a5c5b3829704de04e4139838d02f6305a1c6c6e10cda02b41bb8091071a38647f58b49068638d21c6c091074e3fac638426f84d204e414e82971b4e02b43df8da884d31f2c09c4147919e323209cc297054631e2020cbbd1a2602446d3402d874602dc1378f76805305240a38297005a008c02d805d00a20e3476e8f3700820eac1b08269000219b40a18561028a53e40bf83c5141e093c01486f713f604e45f34029800219b412781430e1a00a4a2c88dd125d0f16000866d2a790e361d58297005a051c0a1814900463b3c000866d06c20d4411a89f1011a0f34000866d028605140bf86e1066a07841c483710dd21b8c7cd437186e233ea1c4c4ab0e190dc65bd8cdd1942311c615883f1cad0d9e7b5801486bf0dfc1508fac86a70c8416d832f01ce) (ReplayFast.packedGroup 6 0x30bc1bb84930172024414284f71fd62d2467f834310160474370436d82f20c2a1a9c0151a6a33fc0c4872319210a5614a91f4868f30740488b6c86070d2c9ea42fd84f20a0c5b942fb88da11bc88b42f9819212ba10bc6b70bc106de1bf83d4819312a400a40c1836e030202ac0c900aa2db41428c52841f029c00a419f841e085a0cec0390d6e17c2013c02703d6011e813826523dd009e0f5902703ae09c48d3802b0c6a1dc43b291bb23e247ec8fe8f911f1e510c30787110b42144c96990fb23ee1bdc30491f9004e011c844883b2696067c8d182bd04121cf4a59933301ca4caa013c0270fe61fc49a586cd033a011c90b42e182f203320abc1571fed0b2e25682ca81d704940758ca318d21534628420d816e23ea065c20d01950b7e02c831e85af012c05b912a859714e41df42b58e220ad2157c4ab26ad0aae34a86170f310a2e145931e8543096c9274295a3e6098c8f740b7891a02da141c48b016d09f629880b684f3127c05b4271881602da136c52d016d099620280b684c7100c05b425d880202da12dc3ff016d094e1fe80b684a3103c05b4241881a02da11ec409016d08de32480b6805b09dc0164047808e111a0a9c29f02a507062fa81c081f3144407c4217874e01620fbc5bf04d9007e00f8058838b04ec13c41bf850207da0dcc2870839069e3db8e64832f1f0c3e78eb082274cec7ae80628027004c089418b823602b44014081870e029c1e892a08037020400d4137826e062c86f82f92235062e17d82ca826f0bf487b412b8f7e1152094d2eb068e1e62085c4f309da13ac8c34103a2fe13cc2779202820307f41bf83ab06c9034e08081030da6378482480d32189040e825914701a6431a080c4430db21b8c8a680d3219503ce316857481cf11f405b40e588a229ca06ec0830505032602a8cb2818b085c4aa82372049030e3188591139e173c29d865b0de21e6444c84d12a61023e07980b680c7094421780b680970f7405b40358d1e117a012c6d1082a00942de812a804b018c20a804b0d26009405b84a90da2023c09583b702ee3b3c01a930102e60c0c521408f853217ca031c04b08a611643458025016e05142e0829900c500f6345803d0319018e25485f3007a0aaa025c025016e12a414c823c807b0a1c694403594ee04d4054402587f600d4062803d07922a742c784ab02f20ce40318025266a1d6c29f8ddb0096063422f93d3001e4a24050404b8d7a193c322402580c60f2401e84ab02f20ce48bc85bd153a0a6401a80c507f614d40858271009619540f081d703d60ce415e83b7028a040c061823f0192023c06e80e50802409c81090230c16013c41d934b033e514401280a92005039681c91af1e56473c3058b9b009d03760f591ef206e48e4072807a81933d8c39b871311de148a047d24320821004927404b876e0fec01a80c505320f242558271007a05e419c810b028a040c11f80c90d7a099413182d703e20c0c9ed849908be12940c68df702d60b7c22d804b2486493c1ff92608097023c41786cd01ba012c0dc804f0c4648f206ec295239d032614c83c909561c2a031c3c90b7a177a01ec03d006a02d41db814507922a740bc86db020645e40bb88bd0d5e12340318c2d0f6e30ba031c0c1065a328c0318c508183062c65a406385024aa202fc41b0a861a9c08b80090202459a01ec6d101820cf43c882db00be00f414c8035018a0fec03c93d304b6117c03191e50192076412e84130255032690e80e3213e0ffc84d4063a682018a060c03d02f2017c14c8035018a0fec03c93d304b6117c34791e5153a01ec06087b70f9e32da060ccb505021f0c6f5407b80f630443e18be280f71edc3e78be480bf00d40628299007a0fec0799341272607d201ec6d10956119c0944035806a0fec368803d02f23dac14d8467067a200c06481bf0eb604dc1fd8541139500f601a83fb076e051414c803d06a61b6c45e8103034d00f601a83fb0532032408d86d1087e0edc0a2823f01ce0b6c54e85bd095605dc3ad81c502e629dc09a803d00f203740cb8339020602a402f80c100f60f8402391da8183075c20c405fa4de483420381d704a500f601a83b701ce0b6c2de8173026a0a6453b811b153a07143ad817709560fec06486d1087e08fc01e805300be099c0fe80a9032e01ec129920c80f70904822900b08de01ec0604253a4de478485f83dd07be201a120c4012489065e897913b08024072073c03507f60a641db8145032e0ce408180e7034f16f4255817702e629dc09a80a908f1065e01a83fb053203241db81970b7a12ac0b989a9055d065e368812b867a1e44129412988920cf206ec03507f60edc16d8a9d0b7a12ac3ad81c502e648d481a9497080248a201ac299006a05dc0ba8d0704a500d617083b713ca04ac1fd827d07922a740bc84ab01ba22f4094940d00f24f4c12d803508be1a3c150860704ce07645b291e5094a084484c412989560edc4f2812b07f609f4079d21d205a100490d40dd876e17044f2811f079212ac2c78179153a0b84326812b07f609f4094814508821b6c07980e1074619541208287097e15d421d836d004640446e68197204e03743b3904681e70edc4f2811f079205e409583fb04fa0b8425584410db62a74326940d00f2069c0798607032e099c0ec8767083111061fd82af27a6)) (q (ReplayFast.packedGroup 6 0x3122024c7bf0f9603a40568b7c8007000c65981a3002a337404c85bd00ca03a402483bb1a6a51ec98f8943003e31843a086a9185632345bd805501220cbc0df8ce701ba033c650820518f202ec22b40dd8902230405b409999ba311c04c8065000632cc0d1801501d2012469a8c6122e63284196824718f20ee40fb933f04c21b040028943089a22646468973185502666238cdd000633bc03280e90092026465089c311d2051c6734099802a068c00180491a6a31842dd8cb3076a17c44a1801f0d5230ac6468af30896081463c4065921e000e001816719de068c0bd8c2b039e311c66e8b7b023234646308825104e0244407886b063213c467d8ce711c21b84399866d191a27ac0908ca1036631e2001c1a302f2068c0bd8c2b01d202b467d858b0f06260c3a0916d0d5200545bd85bb02ce33bc09d89a3188e046406e85b118c21d2c2a6889118f2205c40d83b3252e4bcc45c88b319ba019430088eb02c60d0409180e7125614ec2928ce70972024c390809909ea1c3c21a843701fe000a0b3c1a30312068c0bd8c2b0f46073c0b38b7b013e311c07e8c6103ba0ada0b3c16719ce072c0d1817b185616145bd81cf188e0464630951b03bb205c94b80651d05073e0bc81a28397068c0c4c0e922e605e406ec1a316f602b40bd8c2b023203746304167892a068a06ec09106e1020e04180dd18d5046604f85bb0f1600542c7817d22da260c31c811902ce24ac29c818b031234142ba81cb0e2e1c020e5c4a71159062600a85bb125614e429d8525094e260c3a0837f075e0a741e682211856062422583311919059e08c809f02fa45b44c186390f464eec01d4119813e05f48b689830c720dfc3d180150526046401d866d0e020004321411982fa0a4c2e9809f130616ec00a8d35094e24ac29c81190052136c1888f37011a08841b8411983fa0dfc4c1878b0df20c34134409f802a34d4040c0e90f7e1edc67d4065988e245c5bd404999f61f3c659403b802a03a4024803b111605f201dc6050e960ed469a878b028638ac1c580a708be12ac2ec83d1146208ec45d8e3d0076255c08c4049802a027c024817d014e0334083845f002a029c1c580e90956176404083d1067208e411d81dd1ea9012607483af06fe4be419b83cb01d245b44c1837f075e027c2dd80150b1e0124255838d019a041c1e893430ade3cb43794049864e03a44c1874106fe45b41d785bb002a163c2ed93d100ca08d44c08361019a041c024855f096e02843a4818b039e435c16b816680cb03a44c180150b1e16ec2ed93d1122245b41d781e103be072c25b80cd0092157c9a180651e99027e07480151a6a1e2c1dc8a9d04c207f43ea817d0ba60a4c1bf92df046a02341b882010bb2088408082231c9a3dcc04f422180021ba43738f9484034b7c2e995030d86236413085bb0b1e176c228837f013e289c01481b8839f2d8c5b58e4116d106be10081cf1192310462481af1869073e1cf8125039d080660d8c9b194606bc63f41cf918a4f844128b7518b6309477b8ce8831332846238cef13b6339a0b3cc99024a30fa0aac0eb231d04ae2128b7b0fa232ca08ec05d25f6092a055c145072202aa074c11d018204ac0c48c4b19c2059c0aa811d196e2dfc1858177185e02d400a87d91a6a33f463284ab0502024447d80e90a9215142c2880919d64bcc3398477009633ca0b3c11d196e059c0c48c4b061605dc61785bd039e00520aacb7f0312312c1858177185e16f400a815519c2124c67e81cfa2f20b2c2ef887112b2324467985250e3e11120aacb7f016e3382095c12b04fe33f2095c155025608020aac30b0312312c2de811d002a05dc617827f19fa177c0aa89590a7233ac6798161192245e406041558616062462585bd002a09fc67e85df16fe338405b8221017631f41db817302aa073c14c8b7f016e0c2c00a84ab0312312c08e91e923fe012c679812d018245e419c41cf8312312c1db827f19fa2dfc08e8cb706160054139828118ca0fa40fe8693096e00940e7826684430c2c00a827f19fa12ac5bf811d196e088487f828118ca34d406042218616005413f8cfd095644440c48c4b02ee30bc5bf811d196e0a7c0f3829918ca31f422b80910822088213fc11d0fb232da0c4c18918ca047465b815f0616005469a8cff0fa633f413f829f03561a4c255901b096e18c468888e284ff04740be41898312080608e80c08313338408e8cb707322dfc7d0929710fa177409581678fb233f2095c11d196e00548bc832f1921047600a8ce1025631941b68c4b02ce33fc7b5811d19f9059e670816706da312c2da8c7d02563194185817b185e162c5bf816582ca546a0b3c12b18ca33840b38cfd06da04746254167861605ec617812b18ca338400a829b02f23dac6258cff16fe16d42c5951b0172205c94b816702c60f0c08f871482570c2c4378201052604ac1bf81fd046a065496f808d06162dfc0bd8c2f002a34d467f837b19c216d405c8319102e206c2e9929710c60c9c0b38341078606241a982d11921080614e8ce106da312c2da8c7d025600541858d3519fe0dfc0bd8c2f16fe11a4412880f0632023411c820104fe12ac80d8313071109fe3658cfd18fa338405e815f0d562dfc066827f220d04ae00a869319fa33841b68c4b002a04746328d35025504765bf830b02f6) (q (ReplayFast.packedGroup 6 0x9c3748b7a803b195409c801703d6183c015801d24861dc42ec923a805741043b885d92075007632b860d002e099400e85d924a9007632b82650caa183c3068611004e005c00e862f275618042ec91b124b23f6c374802b042601b4021882f10661d8417986cd1226496c027895b0f3a1e8c194401d83ae07ac81191cd04ca068c8e840178caa058c0f581d7004e18448d78017023a183400e401782ce005c3088163235e009c0eb81eb0c1a183c32b86012712492c81c91cf249e45648ca821301de02940179251098e141c29f41678c22058c0f5811d235e009c0eb860d0cae059c9259039239e01b441788370d9a0c8c36b924d28f24fb488f4167a48e40e41329238802f005c308816303d604748d7802703ae183432a801da072473c00e883b0dae49347a1823f009e48e200ed34b00da492a00bc65727964e2430686550cae178c00b845f1eba4ccc2af813912fe055a00bc6550c1a058c0f380170312059a00bc78b0f12005c00e826e831318440f3860d0c1e19541a8836112de00043d08235141d059e32b85e50bc60622013c1e702c647c40f381670c22009a0d1c5d90271059e2ec8166804f195c01391f282d305a45bd41998606289a0c4cf5d2666013428241698fb22f8a0b3c6550271058e306860f0caa195c09c93ab02c609e414187cb17fd058e32a800282bb48fc12e903e80bb1c2c02e800e82ab1a54155872f13c218620a9c8f318d5045608a924e828f4faca5987b4824f4954128925c811302242ba4123a07e4954132923e824309c492a411d9e5640e208ad24304ba410207fc33305dd03f6818923104ba489a078c28b0f6103ae3e18eba81cf1ad497d836281cb0d1c629409581d6017e09c80bb0f06170c3c58145002a0b6c0738059063e0dd402f8723097629cc1168439061e0aa419580f102ea0a8c23382d905fe0cec2f3868b0b160e7404a8489068a03f4533936b02a60394386405f80b2039c00a80f10b8605d4151916b00be0dac04540f181c602ea073c0bb006e038e3e7832081772df40718c8f05ee005466f80ff000605e45c38a9d196a05dc63d80b306d20cbc1cb827b01761aa41e0887d10fe4bcc40780f10a6a14ec0738cf081ff03ac17b40e396fa045417b812119d214ec0718c6301fe00dc65a828102ee30b40488cf1002a0fcca3e80b3000604742558a9d19be31ec05b804b017647fc856912b1d9e1192090c2f702ee30b407f8037196a038c63184f1102e21341f980b300061aa454e8cdf18f60e5c156411581fe00dc17b8015170e1ee207fc0e318c60bdc0bb8c2d060e328c5be8179196a0cb40cc887f101e13c415b8ce901fa1252071c2f701c6000c075c17907e5038e00a80e328fa1d3c3a48701060e0bdc0bb83bb028a24a45c3893111da002c29a85390a1614844f282f510ee045414f8655024e0f9a071c38505ee170c1dd8145002a00dc6788cb507e651f4059800316fa0a2c35486bf09561a4c0fc8cdf18f602ec1cb827b04aa215444e855101cd033e01b804998720fac00a893700771f3c6244037802a026c0bd804902f20a8c7b5812103162a740838037187e304c6248b631866162c01d8c31019e09dc106403b802a05e43d1803a806f012400a809b024205e454e810722da1aa40c58f6b054603fc00a809b0092048454e817b006e2dcc5b08b6722e2209440780e30d260aba071c01501360124090817b006e2d845b98a9d16ce45c4412880f0632023441392e7170e14944c1874103163dac15181790956033c02582e502aa054201bc015013601240908b870b1e062c4c185bb054612ac0bd8123019e14fc071819d131a0b943458037071222ac9f740e38092048404d82a3002a062c09180cf12da05e454e80cd020e3dac255817b026610cc075882521b2436c869880f0096038c18c8c22819f00542c784ab019e2e1c29289830e8245b435d86b7153a0ebc2dd8f6b02f205ec1de836b12b2067403781b9035e3bb41be8df6824700540bc87a3054600ee349824f007503fe00a8a9d0b761e8c5be80ff0d2600ec1b58959033a33a41248ca2824300540248f6b01d2048409188030e86051c5be8eb91a3231ec413886b032206cc64789eb1945051e3db80e8824703a400a80491ed6093404d412181d2012400a80dd9ed6086a024c09b0092000c06e80e9015a04663e58cde81bb1efc0014049813605e4001817b0242012408c8c63015a0262024c09b02f20484001804901ba16b404c8285092605ec056916d185a31243548091108104863e58002813704e409182f7028e0cec22482df0f1604841a281fb01360c3c09182f706f21e0c163831b002a0af41548723065653bc1a4814502ea170ca3e80b305fe2edc9ba86bb0276082c3ae8555064a1c5c42f85950aea0574169414781360c3c163831b07920d2402c831f042a0b6a04dc12305ee048416381390546026c19d844908ce0fb40bf409b868a07ec16d827701760fb416d8139002a0bfc0bf80910b1623ec04d8481016e19b41b58709042e1122091c0151ed604e2090c01502420bdc2cd8a3d0271048609c81b7002a04e4224812106760c3c3c882c70636005416d805901760c7c0b48723057e0d24025854104da51f4030841f24e104860d5846702fd03fe6248c7b005a318a06ec18b0131033e71f8ee681331efc07440658f96) (ReplayFast.packedGroup 6 0x9520dbc14302c606240eb81b70d1e098e01b80c0821b05dc0864253a4420f6c131423d84a608f41354253a492094c91e426f8312058a131d21f04c6486a135c25504c648e2134c1a9002e07ca0a4c14302924af2132c18901c6036415342618c264bc2127c4bb049d0956923923b04b6494a004d2ef001105360a68008833b0674004424fa51e0022126c2e10011030e0618008849321940044245915a002211dd4c9001100e601c8008845f24ac004422d896e00220c5c18b0011088e250800884430f64004421b87a2002210bc9430011084e1308008841b093c004420b8bee0022104c96d0011080e4028008840325fc00441f993ce00220fbc959001107b6a3d800883bf259400441dd953a00220ebcb870011074e4c18008839f188400441cb90ba00220dbcfd1001106c64708008835f177c00441ad8c0a00220d5c6e10011068ea62800881db03b4004419ba7060022056c0ad001106668b68008831b232400441898b7200220c2c535001105fe29d800882f714e400441798b1a00220bbc5bb001105d62de800882e305e40044169895600220b3c4a70011058e2ed800882bb1754004414f8b2600220a5c5910011050e2c78008827b47cc12890268273002400a86d10f721efc34a8683007203a209ac36f195d04763398008821b0ee4062410ba4c6410c120925082071a9c0998bc9231e464207ec5d9001103ce21681ac81df05ec00440e3802e196a023c04723e5026e1f18708810311b48fc400980120b6a02fc43d09a9016639a82b4807f1c2c01f800e801304e4368800906920cf40a5805f0891002600a813901de0024040828905ee038c0af801500b20d1409c80ef12620a8c04d817f075e029c721852080b303bc00a81390012020414482f70f0604f41bc82c701721f3c190809b22e624a402c94f5061e0cec18f86a9073e09dc3fe40ef81de112417b40ef82be0054270813881b3005c96940d19fee4f6a021c0c5002e0ee496980430f59031600b88fc81130eec00f408181022a740af81851252026a043c7cf1779020624b815f030a0be40408693018a09cc375838127ea11fc0f087070d520024240833b0b32050c04384310111020604080c5a8260b6c0af82a3059e033487d4089843a026a043c22f058d020616d833b04ee0d1203fd14302a1016e0c681c305c5002603f80370da20cf402c87910b7e01fc8b595050116005415186a700120dac02d82db019a106c2a182c3228101fe02d818480db21dc8c481350495016e0a5805e808718c4a47402f811203ca015c17702ea05c419082f700be1ef407440278216040a00ec15d2495005e3088163003a46bc00b860d0c1e195432b860102724eac01581d303b24e4c0138115249620cc473879323e21ba41098b7b0cf6379c3b9865d118e031434f80fc8057183430786552756020401786550085009e8d7811d022a512c90e401d803a00ac0ec802705b5013e1a594b08057195409c85d90cae00ac9c980170c1e013c3b88773243d00ae00e86550bc6005c32b891b1816009e32a8b7b0f96183430793ab0caa2dec0b487bf005e304200ec0170c1e195432b84b5003a009c02d802b010e17648e5877323c500ae25a81d3272601b401591ef206e036488e406d8bb2487c3b9925880b7195432b84b50c1e007400b81d9010e016c2ec91e280b7005c32a8657096a00740ec80870ee617648e5402780da195c00e8655096a183430780270bb24742013c4b5275612c42c7807f2906016c01380b3010101b62f1865705e2007432a80170c1e12d4036802b03b2021e3be91c680570994015406d8efa486a027c06d24b100760d886550cae12d400b804f254e007406882e1052e0eac1fa407f810e01fc23140d18cae195402784b50c1a183c9d580d0803b195c32a804f096a183430793ab003a06c400b85e301de246c0688297096a05e49d580210bb23d92010c10d0f6e0082077c4b50c1a183c9d5861103d203447fa826f0bb205ec8f281d50efa066a05ac359233d029601087cf123d01b682082652485013e32a8657096a06c401780438c1a183c9d587b8805f005c30886550cae45b47a18297262e07b41818179039900760d886550cae12d400b86110c1a183c13981ed003a00bc02183af22da05e41e68f43039a0c0a021c6550cae12d4306860f002e184413981ed0bb23d9425a82730962163c02880272312108402a402f896a4eac0d8827303da034425a85d902f207347b24027a6a64cdc231401d8362091400e8027016a195c00b82730caa12d4306860f275600bc7a1819906064c5c3748de70f9e36fa017c245016a09cc0d886110c1a09ac3748da51c4e3fd43e78e00804f02d400b861104e607b432a8657096a18343078285050200bc135830325921b1c1dc82671e5e080c6468209262e39d4730872301722a841f2817724ed007612285e30cae06c400b861104e607b4a0e8655096a18343078601003a19540178281050a03541398026805f0a14104877702f2053a013c60d0c1e4eac05a80170c2207b432a865704d60c0c9649317077239d4730826701723cbc1f28c8d150e1c8c9e990cc803b0914932923f244646d402782c914d5005e00b860d0caa04e42ec801d24aa1dc439d401d802e1954013801d288604e42ec860f03d600ac01780d922421dc4894402f8caa)))) (q (q (ReplayFast.packedGroup 6 0x1f0c655409f802a341c3d18282813b01f4048c1b70029021e808911f04ba4472042c357069d01f60b4801480ef061412a407189760994011405d806e027c343869905b1016e39287231d4500be0a5813d25d500b668380c08033006403a80c9005e017402d8339005a05dc0ce806f8d16005202ec76d0535016e016805b0dea082c0bb85f1053e00bc00c807503ee46cc0be805d03ba021a02ec6dd2a3e01f202dc659003200b402d81cf05c5016e0ee81770192016c0bd91730446105a02dc65901921c2c0ee88e500b6135c215405b8cb2006401681ad05d61d2c02d801480af11c4887403388da11cc888402f805a02cc37882c5077651f40158145003201d40bb81f70f16032401983f901f203dc02b836b0d121a341c8802f084d015e0bb81f728fa00cc07c81dd038e006403a8317005a02cc37886b7058a03240ce84e314ee0ac402b869305c500ce01680b30de21aec35b82c5077651f400c807502ee07743c580c902e600cc03784e30e2e0ac402e815d150e032a019c0b30de20b141dd947d005605140ee81770f161a243468391010a0d940558309062a0b8a00cc02d02ee07dc06481a902f60244059947d058a081c03086f104c201c40ce836b0c2a003c07f80b30d6e00ac019933101ea006402b4071813a05dc0fb802d0122081ca3e80b30de21aec0d4817b058a00ac0a2807503ba1e2c4768bb70eba01dc38b81430aea062c21881d1117a07bc0ca815f017601c4357409d82ee00b4048947d01661aec35b81a902f60eec0a28693070a0b34078871703fe015a048c1a902f601d4016817703ee077400a868b0d261a3c0ce80878316021c0678433252e21f4048839b01271f3c47a4091875a02442ee839a812307846314087917a2d943bc8b6d16ce091c5b9401b8f9e006a03bc177033a38746f793670eba082a03ac015006e05ec0eb402d8cb200b2038c07500e231441968c5280eb06341968c1a80e31e0c09d80910b16224440b881d01262124656827518e5015e0a281770f1610f402b402d802a066c0d4817b01921c34382817703ee1e2c0fe802d00e23b3c057947d00c2119403b824b015203e40a4402d81921c3415181dd03fa1c1405f81ed035205ec13986bb0d6e1aa40bb81f7029e537c01580cd279a0564100809d00ea179c01c813301460acc5c182e90392021c09b8b6b0316033c634802d18a1021e00d80a50f9e2d94043877915de2f6a051c0cd0d4e1b6c08180a5014501d603a81dd019a0324037842b11ca07cc1348e3d020e028c3b9877b2291028e88a876f22310276051809d02b200aca6f93a7110e03ec037842b03b6186421486a681f7179c26182b9007203ea100c1dd019a05dc3c594651d5615d4a7884c5035a461438d82ed0db6040c05291190ec2446a0fec20f01921c34151817d01921c3410f822b0452068c0d4817b0e0a1aec35b817703ee1e2c0a2947d07764e8c14087190d4e186403741ed835205ec064870d03da01840f2842a83db032438681ed29be01c20f6c0c90e0a1c340ee80cd03da06a40bd818b054605dc00a8107019e05f49838159014e50940fe8339026603c43d5823121be049410042318e8e080664987cf194507f63c5830d035907b60cd801483a302ec0f081ed03a21f3c60e41ed8f9e324a0e8c1d1051507863e78c5283a3162c09d878311220e5440b8cab012632b2017c15d005d06a60eb8014820b06a40828268839f1a4c00a419f828611820b6c189051904f61a581ec8223003c04787730ece005c08a92f104fd04260cf800882031e4c5be40d382ea05ca02bc15d0ae9008e0c2806302ce0404079824f004605a40e784bb02f2062402b84390876113c22880d300260fbc07780b1024d039e15287530279034e0c2824f01e64ccc31f8201039e0e4c0d59415031205b49e4842301a6000a02bc5750f1208c4077839300264cca011c1cf0e5a12ec0c281790212248c088818902ce05a402b826501e64e4c01181010aea1e3c143823102e20f1c1f780e7261e0802080cedd1f7e09447dc4023887210ec03783ef004500a60668029066e0b72014c029075608cc14981fd03a218c400b828702023dcc75b80ef26b2174c0f083351e820d7c72681d3259508ce1bf80cd052607f411981e10ba50a6e0c4817b02c5065e03d80b7032d0a5e5be828b8f9e2db2141c0ef0181069e0d39158801b00346a0428182ee03c2120c2412439099e87e847123f10906910825b24350896353811482471f0c074406982fa124403d401d80d2007403480fd0245055e5b681ab16f9049e00a81690f71010e02180e8824300dc3dc40db80de061414f870901b61a9c328835506ba0894133809a81b70a7c41681a1111e0aec3674069802a049c81f925d02ae457c31a82f1224a51348cd8f5d09ce4e4c8ea80e302d2492c09080db0abe01a4180926682af049c92e8635002a055c0b480e282af049c92e93411eba005481f924b08be04840c28156824f40fc1208647024e03f492541a7a2ba096c8ab4197832e069c731427fa4a2410c12e9244825f350c3a6812e81d71f3c075427b823a3d7213cc63101c505b62f685e3147e05b4987427782964baa138d15d0482407a135c26b2486096c9304087810e2eba135d27f054249b2129c253243504f609e91f483df0c9c0f74255831205e402b423d847a) (q (ReplayFast.packedGroup 6 0x37404f800e81bb35140cb866f0161031e01980170196007c0be80b300c700543478196809b01f40314033805a005c263807d00c6003c0ae853f0a0202f42b9939300665054a3c9531000e013407d8ecf08be1bd4347868b01c207d40f88069066e3cfa019c02d00fa003c03184c70a7e141c08587ad0ec600cc93e40bd801e018c7db8fb50a0902d603e873e80ff1efc03f40b1829604a2004c07d0011029e03e82d4814b01f419f40a383ba043204fc17b0a11026e03e8a10812701f4384408b82864a22042c07d0e19020e03e870a80ff016c66e405980b634da01dc02d003245cc0ce8655076a051c010401781de005468380c101de077400a807f1a0e00ac08380cd00b6005c8b9808305ce021406380b700b20234045803b1871022e2da83ad15b50216077802b16c62db445e8b65048e2d9a02cc01500fa053c077807f1a0e00ac0ee8107019a016c00b91730106117421c80b7000a0054683807d222201640e0913901421dbc899408380fa1a9c36d83392232444405b8bc880ff01f408e801780b6005468380ef002e02dc14b4017802a341c07780c1009603bc015807d03ba0824066912b014a005a00dc07d036d005e02d80ef005601f403d81dd019a44ac00d801680d739ac3db8e68805b062401b802c80af0a14461402d80ae05d40bb8015005a05f202cd4b903be1a9a02bc17701a900f6a4b806b01a500ce3d280e8805f43848d7401f80fa1c1200bcb91017a0e82009c0cf00290006000803c8017428c07c90a48013016c0049225006648c2004c2fb00ae489a002c00b003e005c0c48005030a002401780748013005c002801f0ece1df40c2877b250e1dcc94281791fde087425d91730312137c00480ef033205c4332805900264c3c0b6802f845e0052004c4bb02f245cc0c486db0e6a043c271817d2a6202ca002c00b002e007c8b987670ef6000c00a87cb019e01d401786db0f7200140048d35010611341529214805f45cc19380ad01de06641d78ca316fa33a405d8c2d0d520cac6248585191e06441be8c7b079a050414e8c628017005400f8017031206bc02d9173005e1b6c121807d023a077400c87730ece1dec19388bd016e01fc015947d11da0eec284800b0072142c082860f014501fe05280cd226644ec4dd91388073089ca3e402f80fa0a8c0cc808b067e005200fc0e9002e007c03e811d0f6e00bc0778039064e0a8c0428171002a3dac6518b7d189233a4616832b0b6e1614647819118f6059463181a106bd00e6193817105460ea41e6837f07062df46248ce9185a318c2db81b30b0a059463d402f8f6e1e1400b801f00fa04740918327196a005465681a322f21a3c4388d071f5e314c36d8c8128ba30742c2845f011a00bc635809b074a07ec139813e805f0d3414c861d037a511c181401f8132000a00bc0170006026401b8039002e007c19687d91941007e01c86db005e007c1dc88cf0112005c1f58caf195a31ac6498183117900e601c8037076a00bc10b817c8073005c01c8089024100e60a2803702ee17c40d68751076a1e2c00b877d0ef600bc0768217023600e4197801500aa000c0728c1d027208640c38cad0162081433282a503f21354071920e807300dc00b8c8d0fb23202017c121002f00dc04f87730efa00bc01c8767002e024c00c804b195e324c0538c39026a049403f40a7976e46cc00c804b00fa02cc5b686af04120ad405b926c802f0064104802102ee005c0ce409f805e098c01cc09f035606c405680392716032a04fc01500fa45e434788710db6027c00c81a50395027e388807d296a4e2c382402f80fa0c9c04f814b006e00548bc868f10e2341c7d786db005e0d341a580e9063a1e143e181c3183a32bc64085af038a32b494480b0813f00dc04f80150182075c00c853e813f00dc00a87670ef603040bb80190f5a06b40eb86b700961b6c1108ddb014249d2013c0370042078c0f480b50236036400a817d004e0154095838b014e0a4201cc65f013d008601b8021007201f402a80151a6a049a01cc03901ba00dc08d826d01e60794129877b24a5037607e802081ab22d40014039804203f414a4021802a08f40078021000600dc29f817902421efc0aa88cf01d2035409c80388043008406e802b01ff075407dc29f04590376025802127a6014488e803702fa03740ee810681bb341c1314021806e01f411e853f0096117c851868f01ba00ac51781cd01f6053401040fb80fa035636d83390481008603e819700f644ac01080d5053247fa06ec07d08be1a2c3478249087200dc0be80c103ba1784036404b802a0374025805a81f311b412d925e81ef11b42379126819f059c06740f5877a1f2c3df815716fa03a434a819281e32f2405c825681bb046c7b5880280734a2401c40818102099a067c143053500fe01f870c819701f41eb40c9a966157c1374029a6a600a476740bf82e20732055c63502ee00641dd944d05e205ca051c00f03ba006402d8877016e092c052911e813f184c15a407581b209e4105405b813e03a405580a3013a01f403a819903a602b429f808b0abe0ec400b80bf0d4e016c13540bf81460ec464340ab814601f408e8036814732ac00a807d01462dcc3e78cdf1a0e0a240d191791846335c62c81bf190d028e074809f813e05c4051409f813e005406e817c8147) (ReplayFast.packedGroup 6 0x266c68b951f1a3a00c40148009001901163e58043015a30b2021c00316460fcc00a8d35071e1efc3ec803f01d2314c1018152807f000c01f804301de1f64655404380b21f643df87cb1a3e34ec07780ad1a7100fe0018119164e02b403f80e8805305fc014403d879e51f2003c057000d000600080668077000406a403980020172016c001005a010a01ac00104f100ce00080748063085400340038002000a017c00100a900a6016822e804f000410d402580024c72011ce57000d00869b68006803f02e4003401d80020a9200dc493000d006600086ca802f00b40b14007800e0052007c00f00ee005a007c019001e004e000802d002603ca00cc00100ea008a00bc02d00024cec01080c500020eec0134013828e0ee4073400f9eba00441098001001d004600080d8801f1d4c1528046800f000400387d916f5002e000817f030a018403a8020801300040c2807700e1001e0038b6d01d200dc000802d16f6074c3a480f4800f0dcc000c0150012000410680070d1e00dc000801901810026000801905460a6400a80c1005a00040fb8659003221c48bc945d0035001e00980018012001c00a80a5001e060403e811d0016000407487b719d1003e01b800880170d9c004c009000e021424d80090022005c0be8001001e008403e811d0072002a007c007001201bc0424009805a004404e815d0a4a005c0be8ee900fa19543278009023a012c08d800f003e009402d85ad018251f4059824b0d6e1d0415a81b90d521bc408f8431003a054445f87eb08ea02dc0808114804b002404e8ee9000e009200fc009013a3ba4003801f004b009400a401f805a01f4004811d002e05f40609505007601b2007c07d00120474025864f0022027400b817d1dd2001c0b78015004a007c0ec81eb001e4f4c03c93db014e096481481970e5a011436d9224804b030c3478092803f1954008807d002e05f4060947d01661adc15a86f1003a02ec3c98114801300b43278655050e004404e815d002e05f47748007000214fc01c800b001205ac00f8025031e257c6944025805a02c40c38093060a461200fc02d0d1e21c437e80b08013193c0008655002e05f404e853f0072002c0848011000e01f416083390db60024378827701620d2c2fa84bf01a6047c00a802501ae00ba008c02d013a005c0be80010022193c9c480ab05e205cc1a5801f00163ebc00a401f802201f413d4011805a027400b817d000e020c31d947907ee092c0b983b70169003e028805301a5001e1518007002e05f2005c0eb00d5001e01682a3000e3ba404e853f0016003c1f88221266a4fac01e85ed0022007c1a5835b00521a3c02f823a80530a8c060400f8016001c010400b805a001c151809d0a7e0574774807d0caa193c37f92bb050e00544558575087222640604007805a00ac151829f00fa001c0578ecf03aa050c0d7800b2682505404f801f02b6018c05e400b80fa00a4007400780fa0474003802b0546000404e809f012e02742af805b000201f405b801508be013437f800b21761d8c85f4007800e016a017c07d17ba1f3c01a8c0480170a64005801b8d1e21c48bc801f2a3e1b3a005c2a3053e0a3c07583d2800f00ac151829f000201f400a801b08be061437f868f0dea0b1403d828f01d60f4c005400180660004003807d03d200a60f38005011d000604580070066193c32a8017098e01f404e815d002a00042b5843900b60284017845f012600c4012817d1ed60b6401486cf010e06440788224804b00b401c86cf004a04b43f04031802a01f4017845f0066193c045809d02ba000421d801703d6078c0ea8031286a3fd402784ff02f900be01680150066193c045809d02ba000402d84390ad6001c32a84c700fa1bc4347869308a6249401f80b716ca018c034852325e201cc0f581e3017e002401780f701021dcc1e24073805a005434780330caa131c327808b013a0574000856b000e01a429192f1007e10e4378892500c6016c05b807d022a2f2419b811080d300fc04e80150066193c045815d000210e432a86f1124a018c0b8805b0876001c03e92b901ee01a40438471248101a6045809d0a1600fc00a80330c9e057400084390caa1bc4492806302e21a3c0508017098e03440f581e300a601cc034403f813a0054019864f0116057400084390caa1bc449284530d261a3c02d800700fa48e48f8924d214a11cc88f803f2072037c5b2807b042205c41268191235e3adc79f403f811600cc32a8017017e00fa000c02d00fa091433680008117131c03e853f0121001e263807d000e14fc0894007802a00cc00b807d2682001c22f808b1d9e00b40d1864f05e24e4c0a1865500fa06bc06480da800f005c0199341000e004432782f1283a195403e86ff179619fc3478693124a02a407081bb01d101a6353812e809b01f421c867f033d00ce00a8017006601f407f845f0d1e0134a0e94a10c76082c06580c0809b01f400b803301fe117c345868f0492198402d84c701a200840d3803f019605c416c81cd009a04c435380b704d603c488f404d85460cdc0c8837d079a35142fd403f82fa00e40604033802e131c01980c700b6013405b80150a7e0374042809b014a1a3c03482d9007e064408b813104e100fe03e8d45007d0376263804d0a7e00cc063801700fa0a8c14c86f502fa))) (q (ReplayFast.packedGroup 3 0x44903800b003a34d41f9400b801602cc29f825f0079007e00d83f30005004600d8015000600bc69a8094800f001c00d8048801b001c0018011006a007c00c8a3f187e0334006401f8036028c01d401b82e200640038003015a019200cc099000500360108c328013033c8b982370066454a003c04300061efc00380e90d520662003c03f0006006c00a80370012007c2da87bf0f9603a4056917319460e7c0118007104a20a4631880f0fd6009c01c837f053a11ec11c82350a9202340d0894c8013010c077800300861efc004819901d1002600a87cb0f7e010c01f80451a9200640d581b1070608fc01280410322) (q (ReplayFast.packedGroup 2 0x44006800b02ce00ac69a800303aa08dc3df87d9005a039486040118036002c0b3826d04fa046c03b80030fb232b2006c01b024e002e003801b001600340bd811b02fe000c00c8011003e02243ec8c1d195a058464040118056001a005c00b002a00360a180168017006c001801505fa08dc00680070032) (ReplayFast.packedGroup 1 0x2a002c07e800700360044006800b02ce000c00080e91a6a06d40448033001e004c00287d9022e235c004400180360002008c0070036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36424 : (runProg 6 (evenMask 217) (s36424,get4 s36424 0) p36424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h12 h34 h60 h64 h72 h76 h80 h84 h98 h103
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,Z6719,(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),Z4200,Z7653,(R u93 Z1077 93)⟩,⟨Z1825,(R (R Z4882 u72 72) u103 103),Z1825,Z1825⟩,⟨Z2522,Z5538,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z226 65),Z3616,Z6962,(R u65 Z226 65)⟩,⟨Z1215,Z4416,Z7806,Z1215⟩,⟨Z2030,(R (R Z4980 u12 12) u76 76),Z2030,Z2030⟩,⟨Z2764,Z5777,Z2764,Z2764⟩⟩,⟨⟨Z478,Z3875,Z7111,Z478⟩,⟨Z1380,Z4602,Z1380,Z1380⟩,⟨Z2217,Z5058,Z2217,Z2217⟩,⟨Z2882,Z6058,Z2882,Z2882⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4079 u12 12) u76 76),Z7335,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1529 93),(R Z4753 u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),(R Z5290 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u60 Z3076 60),Z6426,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R (R Z6796 u34 34) u98 98),(R u65 Z32 65)⟩,⟨Z1125,Z4246,(R (R Z7691 u34 34) u98 98),Z1125⟩,⟨Z1862,(R (R Z4912 u12 12) u76 76),Z1862,Z1862⟩,⟨(R u49 Z2578 49),Z5577,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z3680,Z6989,Z290⟩,⟨Z1242,Z4462,Z1242,Z1242⟩,⟨Z2050,(R (R Z4998 u12 12) u76 76),Z2050,Z2050⟩,⟨Z2783,Z5810,Z2783,Z2783⟩⟩,⟨⟨Z524,(R Z3983 u72 72),(R (R Z7130 u34 34) u98 98),Z524⟩,⟨Z1410,(R Z4643 u103 103),Z1410,Z1410⟩,⟨Z2240,Z5142,Z2240,Z2240⟩,⟨(R u60 Z2958 60),Z6106,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4104 u12 12) u76 76),Z7372,(R u84 Z920 84)⟩,⟨(R u29 Z1566 29),(R Z4802 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2381,Z5425,Z2381,Z2381⟩,⟨Z3209,Z6482,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,(R (R Z6845 u34 34) u98 98),(R u1 Z90 1)⟩,⟨Z1149,(R Z4339 u103 103),(R (R Z7737 u34 34) u98 98),Z1149⟩,⟨Z1940,(R (R Z4930 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u113 Z2616 113),Z5675,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z323,Z3724,Z7016,Z323⟩,⟨Z1310,(R Z4523 u103 103),Z1310,Z1310⟩,⟨(R u109 Z2122 109),(R (R Z5016 u12 12) u76 76),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2828,Z5856,Z2828,Z2828⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4016 u72 72),Z7155,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1473 29),Z4695,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5182,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2999,Z6162,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z969 84),Z4134,Z7571,(R u84 Z969 84)⟩,⟨(R Z1627 u16 16),(R Z4827 u72 72),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2421 109),Z5463,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R (R Z6548 u34 34) u98 98),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,Z6894,(R u65 Z129 65)⟩,⟨Z1187,Z4381,(R (R Z7756 u34 34) u98 98),Z1187⟩,⟨Z1974,(R (R Z4962 u12 12) u76 76),Z1974,Z1974⟩,⟨(R u113 Z2713 113),(R Z5728 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z366,Z3794,Z7086,Z366⟩,⟨Z1347,Z4552,Z1347,Z1347⟩,⟨(R Z2186 u98 98),(R (R (R Z5035 u12 12) u76 76) u103 103),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2850,Z5994,Z2850,Z2850⟩⟩,⟨⟨(R Z745 u16 16),(R Z4047 u72 72),(R (R Z7254 u34 34) u98 98),(R Z745 u16 16)⟩,⟨(R u93 Z1496 93),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),Z5242,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6356,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u84 Z1030 84),Z4170,Z7610,(R u84 Z1030 84)⟩,⟨Z1774,(R Z4855 u72 72),Z1774,Z1774⟩,⟨(R u49 Z2505 49),Z5499,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,Z6594,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,Z6725,(R u65 Z20 65)⟩,⟨Z1095,Z4215,Z7662,Z1095⟩,⟨Z1835,(R Z4890 u72 72),Z1835,Z1835⟩,⟨(R u49 Z2529 49),Z5546,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3620,(R (R Z6972 u34 34) u98 98),(R u65 Z239 65)⟩,⟨(R Z1222 u20 20),Z4420,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2034,(R (R Z4985 u12 12) u76 76),Z2034,Z2034⟩,⟨Z2771,Z5784,Z2771,Z2771⟩⟩,⟨⟨Z495,Z3880,Z7115,Z495⟩,⟨Z1390,Z4608,Z1390,Z1390⟩,⟨Z2224,Z5093,Z2224,Z2224⟩,⟨(R Z2890 u128 128),Z6066,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4084 u12 12) u76 76),Z7344,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),(R Z4759 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z5298,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6438,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,Z6821,(R u1 Z37 1)⟩,⟨Z1133,Z4251,Z7703,Z1133⟩,⟨(R Z1866 u98 98),(R (R Z4916 u12 12) u76 76),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2588 49),Z5586,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3688,(R (R Z6995 u34 34) u98 98),(R Z294 u72 72)⟩,⟨(R u29 Z1255 29),(R Z4483 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2068,(R (R Z5003 u12 12) u76 76),Z2068,Z2068⟩,⟨Z2787,(R Z5827 u103 103),Z2787,Z2787⟩⟩,⟨⟨Z551,(R Z3993 u72 72),(R (R Z7134 u34 34) u98 98),Z551⟩,⟨Z1414,Z4651,Z1414,Z1414⟩,⟨Z2247,Z5152,Z2247,Z2247⟩,⟨Z2978,Z6122,Z2978,Z2978⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4108 u12 12) u76 76),Z7505,(R u84 Z924 84)⟩,⟨(R u93 Z1580 93),(R Z4809 u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),Z5430,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3254,Z6498,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3531,Z6869,(R u1 Z101 1)⟩,⟨Z1158,Z4351,(R (R Z7742 u34 34) u98 98),Z1158⟩,⟨Z1948,(R (R Z4935 u12 12) u76 76),Z1948,Z1948⟩,⟨(R u60 Z2645 60),Z5698,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3738,Z7025,(R (R Z348 u72 72) u103 103)⟩,⟨Z1322,Z4530,Z1322,Z1322⟩,⟨Z2152,(R (R (R Z5021 u12 12) u76 76) u103 103),Z2152,Z2152⟩,⟨(R Z2836 u103 103),Z5868,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4023 u72 72),Z7160,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),Z4704,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),Z5192,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3037,Z6222,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z1016 84),Z4147,Z7579,(R u84 Z1016 84)⟩,⟨(R u80 Z1646 80),(R Z4831 u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u64 Z2452 64),Z5474,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3274 64),(R (R Z6560 u34 34) u98 98),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨Z148,Z3574,Z6905,Z148⟩,⟨Z1196,Z4386,Z7771,Z1196⟩,⟨Z1980,(R (R Z4967 u12 12) u76 76),Z1980,Z1980⟩,⟨(R u113 Z2726 113),Z5736,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3821,Z7096,(R Z377 u16 16)⟩,⟨Z1354,Z4563,Z1354,Z1354⟩,⟨Z2191,(R (R Z5040 u12 12) u76 76),Z2191,Z2191⟩,⟨(R u64 Z2855 64),Z6014,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z750,(R (R Z4054 u12 12) u76 76),Z7320,Z750⟩,⟨(R u29 Z1501 29),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),(R Z5260 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3060 60),Z6374,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u84 Z1034 84),Z4175,Z7635,(R u84 Z1034 84)⟩,⟨Z1789,(R (R Z4860 u72 72) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2509 113),Z5505,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3333,Z6616,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,(R (R Z6738 u34 34) u98 98),(R u65 Z24 65)⟩,⟨Z1107,(R Z4222 u103 103),Z7668,Z1107⟩,⟨(R Z1839 u34 34),(R Z4903 u72 72),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2552 113),(R Z5560 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z261,Z3651,Z6976,Z261⟩,⟨(R u84 Z1228 84),Z4436,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2039,(R (R Z4990 u12 12) u76 76),Z2039,Z2039⟩,⟨Z2775,(R Z5791 u103 103),Z2775,Z2775⟩⟩,⟨⟨Z505,Z3885,Z7120,Z505⟩,⟨Z1395,Z4619,Z1395,Z1395⟩,⟨Z2231,Z5110,Z2231,Z2231⟩,⟨(R u113 Z2921 113),Z6078,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4091 u12 12) u76 76) u103 103),Z7350,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1552,(R Z4773 u72 72),Z1552,Z1552⟩,⟨(R u109 Z2358 109),Z5305,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,(R (R Z6456 u34 34) u98 98),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,Z6835,(R u65 Z62 65)⟩,⟨Z1140,Z4318,Z7708,Z1140⟩,⟨Z1871,(R (R Z4922 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u113 Z2602 113),(R Z5617 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z298,Z3708,Z7003,Z298⟩,⟨(R u93 Z1286 93),Z4510,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5007 u12 12) u76 76),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2803,(R Z5837 u103 103),Z2803,Z2803⟩⟩,⟨⟨(R Z560 u76 76),(R Z4003 u72 72),Z7145,(R Z560 u76 76)⟩,⟨Z1440,Z4666,Z1440,Z1440⟩,⟨(R u60 Z2256 60),Z5163,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z2990,Z6136,Z2990,Z2990⟩⟩,⟨⟨Z936,(R (R Z4118 u12 12) u76 76),(R (R Z7524 u34 34) u98 98),Z936⟩,⟨(R u93 Z1590 93),(R Z4816 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),Z5441,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3260 u128 128),(R (R Z6534 u34 34) u98 98),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3539,Z6885,(R u65 Z115 65)⟩,⟨Z1169,Z4356,(R (R Z7746 u34 34) u98 98),Z1169⟩,⟨Z1954,(R (R Z4954 u12 12) u76 76),Z1954,Z1954⟩,⟨(R u84 Z2664 84),(R Z5717 u103 103),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z352 u103 103),Z3758,Z7055,(R Z352 u103 103)⟩,⟨Z1329,Z4538,Z1329,Z1329⟩,⟨Z2165,(R (R Z5025 u12 12) u76 76),Z2165,Z2165⟩,⟨Z2840,Z5954,Z2840,Z2840⟩⟩,⟨⟨(R Z694 u16 16),(R Z4033 u72 72),Z7235,(R Z694 u16 16)⟩,⟨(R u93 Z1487 93),Z4715,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),Z5224,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,Z6258,Z3043,Z3043⟩⟩,⟨⟨(R u84 Z1020 84),Z4155,(R (R Z7590 u34 34) u98 98),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4841 u72 72) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2470 80),Z5479,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3278 64),Z6570,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3591,Z6920,(R (R Z166 u12 12) u20 20)⟩,⟨Z1200,(R Z4392 u103 103),Z7779,Z1200⟩,⟨Z1987,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1987,Z1987⟩,⟨Z2748,Z5745,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),Z3837,Z7100,(R u65 Z434 65)⟩,⟨Z1359,Z4583,Z1359,Z1359⟩,⟨Z2204,(R (R Z5045 u12 12) u76 76),Z2204,Z2204⟩,⟨Z2867,Z6038,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4066 u12 12) u76 76),Z7324,(R u80 Z759 80)⟩,⟨(R u29 Z1505 29),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z5273,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6402,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u84 Z1038 84),Z4184,(R (R Z7644 u34 34) u98 98),(R u84 Z1038 84)⟩,⟨(R Z1812 u103 103),(R (R Z4868 u72 72) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2513 113),Z5522,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3351,Z6638,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,Z6743,(R u65 Z28 65)⟩,⟨Z1116,Z4231,Z7679,Z1116⟩,⟨Z1852,(R (R Z4908 u12 12) u76 76),Z1852,Z1852⟩,⟨(R Z2574 u98 98),(R Z5565 u103 103),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z270,Z3674,(R (R Z6982 u34 34) u98 98),Z270⟩,⟨(R u84 Z1234 84),Z4450,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2044,(R (R (R Z4994 u12 12) u76 76) u103 103),Z2044,Z2044⟩,⟨Z2779,Z5797,Z2779,Z2779⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z3976 u12 12) u72 72) u76 76),Z7125,(R Z509 u76 76)⟩,⟨Z1406,(R Z4632 u103 103),Z1406,Z1406⟩,⟨Z2236,Z5133,Z2236,Z2236⟩,⟨(R u113 Z2934 113),Z6086,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z901,(R (R Z4099 u12 12) u76 76),(R (R Z7356 u34 34) u98 98),Z901⟩,⟨(R u29 Z1556 29),(R Z4783 u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2362 109),Z5312,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3205 u128 128),Z6466,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,(R (R Z6840 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z1145,Z4332,(R (R Z7733 u34 34) u98 98),Z1145⟩,⟨(R u109 Z1905 109),(R (R Z4926 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),Z5642,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z309,Z3716,Z7009,Z309⟩,⟨(R u93 Z1299 93),Z4518,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),(R (R Z5012 u12 12) u76 76),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2817,Z5846,Z2817,Z2817⟩⟩,⟨⟨Z618,(R Z4010 u72 72),Z7149,Z618⟩,⟨(R (R Z1462 u76 76) u124 124),Z4679,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2273,(R Z5170 u103 103),Z2273,Z2273⟩,⟨(R Z2994 u124 124),Z6146,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4123,Z7547,(R Z959 u20 20)⟩,⟨(R u93 Z1594 93),(R Z4821 u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2409 109),Z5457,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3266 64),(R (R Z6542 u34 34) u98 98),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3545,Z6890,(R u65 Z125 65)⟩,⟨Z1179,Z4367,(R (R Z7751 u34 34) u98 98),Z1179⟩,⟨Z1970,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1970,Z1970⟩,⟨(R u84 Z2673 84),Z5723,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z359,Z3763,Z7059,Z359⟩,⟨Z1343,Z4547,Z1343,Z1343⟩,⟨Z2178,(R (R (R Z5030 u12 12) u76 76) u103 103),Z2178,Z2178⟩,⟨(R u64 Z2845 64),Z5982,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4042 u72 72),(R (R Z7249 u34 34) u98 98),(R u80 Z711 80)⟩,⟨(R u93 Z1491 93),Z4720,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z5233,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),Z6278,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u84 Z1025 84),Z4163,Z7598,(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4850 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2479 80),Z5492,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z6579,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3596,Z6953,(R (R Z189 u72 72) u76 76)⟩,⟨Z1205,Z4406,Z7799,Z1205⟩,⟨Z2000,(R (R Z4975 u12 12) u76 76),Z2000,Z2000⟩,⟨Z2754,Z5752,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z3866,Z7107,(R u65 Z447 65)⟩,⟨Z1368,(R Z4591 u103 103),Z1368,Z1368⟩,⟨Z2212,(R (R Z5050 u12 12) u76 76),Z2212,Z2212⟩,⟨Z2873,Z6053,Z2873,Z2873⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4071 u12 12) u76 76),Z7330,(R u80 Z813 80)⟩,⟨(R u29 Z1509 29),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z5283,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6414,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z1042,Z4194,(R (R Z7648 u34 34) u98 98),Z1042⟩,⟨(R Z1817 u103 103),(R Z4875 u72 72),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2517 113),Z5532,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,Z6666,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3382,(R (R Z6721 u34 34) u98 98),(R u1 Z8 1)⟩,⟨(R u93 Z1082 93),Z4203,Z7658,(R u93 Z1082 93)⟩,⟨Z1826,(R Z4885 u72 72),Z1826,Z1826⟩,⟨(R u49 Z2523 49),Z5540,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3617,Z6964,(R u65 Z227 65)⟩,⟨Z1216,Z4417,Z7813,Z1216⟩,⟨Z2031,(R (R Z4981 u12 12) u76 76),Z2031,Z2031⟩,⟨Z2768,Z5779,Z2768,Z2768⟩⟩,⟨⟨(R Z483 u12 12),Z3877,Z7112,(R Z483 u12 12)⟩,⟨Z1382,Z4603,Z1382,Z1382⟩,⟨Z2218,Z5064,Z2218,Z2218⟩,⟨Z2885,Z6059,Z2885,Z2885⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4080 u12 12) u76 76),Z7336,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1530 93),(R Z4754 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),(R Z5291 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6428,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R (R Z6808 u34 34) u98 98),(R u65 Z34 65)⟩,⟨Z1127,Z4247,(R (R Z7692 u34 34) u98 98),Z1127⟩,⟨Z1863,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1863,Z1863⟩,⟨(R u49 Z2579 49),Z5579,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z291,Z3682,(R (R Z6992 u34 34) u98 98),Z291⟩,⟨(R u84 Z1245 84),Z4466,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2053,(R (R Z5000 u12 12) u76 76),Z2053,Z2053⟩,⟨Z2784,(R Z5821 u103 103),Z2784,Z2784⟩⟩,⟨⟨Z525,(R Z3990 u72 72),(R (R Z7131 u34 34) u98 98),Z525⟩,⟨Z1411,(R Z4644 u103 103),Z1411,Z1411⟩,⟨Z2241,Z5146,Z2241,Z2241⟩,⟨(R u60 Z2959 60),Z6107,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4105 u12 12) u76 76),Z7377,(R u84 Z921 84)⟩,⟨(R u29 Z1567 29),(R Z4803 u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,Z5426,Z2382,Z2382⟩,⟨Z3211,Z6486,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,(R (R Z6846 u34 34) u98 98),(R u1 Z91 1)⟩,⟨Z1153,(R Z4340 u103 103),(R (R Z7738 u34 34) u98 98),Z1153⟩,⟨(R Z1945 u34 34),(R (R Z4931 u12 12) u76 76),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2617 113),(R Z5682 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z340,Z3733,Z7017,Z340⟩,⟨Z1315,(R Z4524 u103 103),Z1315,Z1315⟩,⟨(R u109 Z2128 109),(R (R Z5017 u12 12) u76 76),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2831,Z5859,Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4018 u72 72) u103 103),Z7156,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),Z4696,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5183,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3005 60),Z6182,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u84 Z971 84),Z4138,Z7572,(R u84 Z971 84)⟩,⟨(R u80 Z1638 80),(R Z4828 u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2424 109),Z5464,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R (R Z6550 u34 34) u98 98),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,Z6895,(R u65 Z130 65)⟩,⟨Z1190,Z4382,(R (R Z7757 u34 34) u98 98),Z1190⟩,⟨(R Z1975 u98 98),(R (R Z4964 u12 12) u76 76),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2714 113),(R Z5730 u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z369,Z3799,Z7088,Z369⟩,⟨Z1348,Z4556,Z1348,Z1348⟩,⟨(R Z2187 u98 98),(R (R Z5036 u12 12) u76 76),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u64 Z2851 64),Z5998,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4048 u72 72),Z7267,(R Z746 u16 16)⟩,⟨(R u93 Z1497 93),(R (R (R Z4734 u12 12) u72 72) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z5245,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R (R Z6362 u34 34) u98 98),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u84 Z1031 84),Z4171,Z7615,(R u84 Z1031 84)⟩,⟨Z1782,(R Z4857 u72 72),Z1782,Z1782⟩,⟨(R u113 Z2506 113),Z5501,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3319,Z6606,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3393,Z6729,(R u65 Z21 65)⟩,⟨Z1096,Z4216,Z7664,Z1096⟩,⟨Z1836,(R Z4897 u72 72),Z1836,Z1836⟩,⟨(R u49 Z2531 49),Z5547,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3642,Z6973,Z244⟩,⟨(R Z1223 u20 20),Z4426,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2036,(R (R Z4986 u12 12) u76 76),Z2036,Z2036⟩,⟨Z2772,Z5785,Z2772,Z2772⟩⟩,⟨⟨Z502,Z3881,Z7116,Z502⟩,⟨Z1391,Z4615,Z1391,Z1391⟩,⟨Z2225,(R Z5094 u103 103),Z2225,Z2225⟩,⟨(R Z2891 u128 128),Z6070,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4087 u12 12) u76 76),Z7345,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z4760 u72 72) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),Z5299,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6442,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,Z6822,(R u1 Z38 1)⟩,⟨Z1135,Z4252,Z7705,Z1135⟩,⟨(R Z1867 u98 98),(R (R Z4917 u12 12) u76 76),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u49 Z2589 49),Z5593,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3691,(R (R Z6996 u34 34) u98 98),(R Z295 u72 72)⟩,⟨(R u29 Z1266 29),Z4495,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2070,(R (R (R Z5004 u12 12) u76 76) u103 103),Z2070,Z2070⟩,⟨Z2795,(R Z5828 u103 103),Z2795,Z2795⟩⟩,⟨⟨Z556,(R Z3994 u72 72),Z7137,Z556⟩,⟨(R u60 Z1417 60),Z4655,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2248 60),Z5159,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2979,Z6126,Z2979,Z2979⟩⟩,⟨⟨Z926,(R (R Z4114 u12 12) u76 76),Z7509,Z926⟩,⟨(R u93 Z1581 93),(R Z4811 u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),Z5434,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3255,Z6499,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3533,Z6870,(R u1 Z102 1)⟩,⟨Z1160,Z4352,(R (R Z7743 u34 34) u98 98),Z1160⟩,⟨(R Z1949 u34 34),(R (R Z4936 u12 12) u76 76),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R Z2651 u20 20),Z5700,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3739,Z7027,(R (R Z349 u72 72) u103 103)⟩,⟨Z1323,Z4531,Z1323,Z1323⟩,⟨(R Z2157 u34 34),(R (R Z5022 u12 12) u76 76),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z2837 u103 103),Z5907,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z671,(R Z4027 u72 72),Z7161,Z671⟩,⟨(R u93 Z1484 93),Z4706,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2300 45),Z5213,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3038,Z6242,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1017 84),Z4148,Z7581,(R u84 Z1017 84)⟩,⟨(R u80 Z1649 80),(R Z4836 u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2457 u16 16),Z5475,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R (R Z6562 u34 34) u98 98),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3575,Z6906,(R (R Z162 u12 12) u20 20)⟩,⟨Z1197,Z4388,Z7772,Z1197⟩,⟨Z1982,(R (R Z4968 u12 12) u76 76),Z1982,Z1982⟩,⟨Z2731,Z5737,Z2731,Z2731⟩⟩,⟨⟨(R Z378 u16 16),Z3823,(R (R Z7097 u34 34) u98 98),(R Z378 u16 16)⟩,⟨Z1355,Z4567,Z1355,Z1355⟩,⟨Z2197,(R (R Z5041 u12 12) u76 76),Z2197,Z2197⟩,⟨(R u64 Z2858 64),Z6030,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4055 u12 12) u76 76),Z7321,(R u80 Z755 80)⟩,⟨(R u29 Z1502 29),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z5262,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3061 60),Z6382,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u84 Z1035 84),Z4176,Z7638,(R u84 Z1035 84)⟩,⟨Z1791,(R Z4861 u72 72),Z1791,Z1791⟩,⟨(R u113 Z2510 113),Z5508,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3335,Z6618,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,Z6739,(R u65 Z25 65)⟩,⟨Z1108,(R Z4223 u103 103),Z7671,Z1108⟩,⟨Z1849,(R (R Z4904 u12 12) u76 76),Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R Z5561 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z262,Z3656,Z6978,Z262⟩,⟨Z1229,(R Z4439 u103 103),Z1229,Z1229⟩,⟨Z2040,(R (R Z4991 u12 12) u76 76),Z2040,Z2040⟩,⟨Z2776,(R Z5792 u103 103),Z2776,Z2776⟩⟩,⟨⟨(R Z506 u76 76),Z3889,Z7121,(R Z506 u76 76)⟩,⟨Z1396,Z4620,Z1396,Z1396⟩,⟨Z2232,Z5113,Z2232,Z2232⟩,⟨(R u113 Z2927 113),Z6080,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4092 u12 12) u76 76) u103 103),(R (R Z7353 u34 34) u98 98),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,(R Z4774 u72 72),Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z5306,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3169 64),Z6458,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,Z6836,(R u65 Z63 65)⟩,⟨Z1142,Z4326,Z7709,Z1142⟩,⟨(R u45 Z1873 45),(R (R Z4923 u12 12) u76 76),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2603 113),Z5620,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3710,Z7004,(R Z299 u72 72)⟩,⟨(R u93 Z1287 93),Z4511,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5008 u12 12) u76 76),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2807,Z5842,Z2807,Z2807⟩⟩,⟨⟨(R Z561 u76 76),(R Z4006 u72 72),Z7146,(R Z561 u76 76)⟩,⟨(R u84 Z1441 84),Z4667,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2259 60),Z5164,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2991,Z6138,Z2991,Z2991⟩⟩,⟨⟨Z953,(R (R Z4119 u12 12) u76 76),(R (R Z7525 u34 34) u98 98),Z953⟩,⟨(R u93 Z1591 93),(R Z4817 u72 72),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2396 45),Z5445,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3261 u128 128),(R (R Z6536 u34 34) u98 98),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,Z6887,(R u65 Z116 65)⟩,⟨Z1171,Z4362,(R (R Z7748 u34 34) u98 98),Z1171⟩,⟨Z1960,(R (R Z4955 u12 12) u76 76),Z1960,Z1960⟩,⟨Z2666,Z5718,Z2666,Z2666⟩⟩,⟨⟨Z354,Z3759,Z7056,Z354⟩,⟨Z1330,Z4539,Z1330,Z1330⟩,⟨Z2166,(R (R Z5027 u12 12) u76 76),Z2166,Z2166⟩,⟨(R u64 Z2842 64),Z5958,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4034 u72 72),Z7242,(R Z695 u16 16)⟩,⟨(R u93 Z1488 93),Z4716,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2304 45),Z5229,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3044,Z6262,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z1022 84),Z4156,(R (R Z7591 u34 34) u98 98),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4845 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2472,(R Z5483 u103 103),Z2472,Z2472⟩,⟨(R u64 Z3279 64),Z6572,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3593,Z6948,(R (R Z167 u12 12) u20 20)⟩,⟨Z1201,Z4402,Z7780,Z1201⟩,⟨Z1996,(R (R Z4972 u12 12) u76 76),Z1996,Z1996⟩,⟨Z2749,Z5746,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z440 65),Z3854,Z7101,(R u65 Z440 65)⟩,⟨Z1360,Z4584,Z1360,Z1360⟩,⟨Z2209,(R (R Z5046 u12 12) u76 76),Z2209,Z2209⟩,⟨Z2869,Z6046,Z2869,Z2869⟩⟩,⟨⟨Z776,(R (R Z4067 u12 12) u76 76),Z7325,Z776⟩,⟨(R u29 Z1506 29),(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z5275,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6404,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u84 Z1039 84),Z4186,(R (R Z7645 u34 34) u98 98),(R u84 Z1039 84)⟩,⟨(R Z1813 u103 103),(R Z4869 u72 72),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2514 113),(R Z5524 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3352,Z6656,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3454,Z6745,(R u65 Z29 65)⟩,⟨Z1119,Z4235,(R (R Z7688 u34 34) u98 98),Z1119⟩,⟨Z1853,(R (R Z4909 u12 12) u76 76),Z1853,Z1853⟩,⟨Z2575,Z5567,Z2575,Z2575⟩⟩,⟨⟨Z281,Z3675,Z6983,Z281⟩,⟨Z1236,Z4451,Z1236,Z1236⟩,⟨Z2045,(R (R Z4995 u12 12) u76 76),Z2045,Z2045⟩,⟨Z2780,Z5806,Z2780,Z2780⟩⟩,⟨⟨Z510,(R Z3979 u72 72),Z7126,Z510⟩,⟨Z1407,(R Z4635 u103 103),Z1407,Z1407⟩,⟨Z2237,Z5136,Z2237,Z2237⟩,⟨(R u113 Z2939 113),Z6088,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4101 u12 12) u76 76),(R (R Z7357 u34 34) u98 98),(R Z905 u20 20)⟩,⟨(R u29 Z1557 29),(R Z4799 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2363 109),Z5420,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3206 u128 128),Z6470,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R (R Z6841 u34 34) u98 98),(R u65 Z69 65)⟩,⟨Z1146,Z4334,(R (R Z7734 u34 34) u98 98),Z1146⟩,⟨(R u109 Z1906 109),(R (R Z4927 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),Z5643,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z310,Z3718,Z7010,Z310⟩,⟨Z1304,Z4519,Z1304,Z1304⟩,⟨(R u109 Z2110 109),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2818,Z5852,Z2818,Z2818⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4011 u72 72),Z7150,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1469 29),Z4687,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2279,(R Z5171 u103 103),Z2279,Z2279⟩,⟨(R Z2995 u124 124),Z6154,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4124,(R (R Z7568 u34 34) u98 98),(R Z960 u20 20)⟩,⟨(R u93 Z1595 93),(R Z4822 u72 72),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2411 109),Z5458,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3267 64),(R (R Z6543 u34 34) u98 98),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,(R (R Z6891 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1180,Z4375,(R (R Z7752 u34 34) u98 98),Z1180⟩,⟨(R Z1971 u98 98),(R (R Z4959 u12 12) u76 76),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2675 u124 124),Z5724,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z360,Z3764,Z7060,Z360⟩,⟨Z1344,Z4548,Z1344,Z1344⟩,⟨Z2181,(R (R (R Z5031 u12 12) u76 76) u103 103),Z2181,Z2181⟩,⟨Z2846,Z5986,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z712 80),(R Z4043 u72 72),(R (R Z7250 u34 34) u98 98),(R u80 Z712 80)⟩,⟨(R u93 Z1492 93),Z4730,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z5234,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u124 124),Z6282,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u84 Z1027 84),Z4164,Z7603,(R u84 Z1027 84)⟩,⟨Z1765,(R (R Z4851 u72 72) u103 103),Z1765,Z1765⟩,⟨(R Z2482 u128 128),Z5494,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6586,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3613,Z6956,(R u1 Z195 1)⟩,⟨Z1209,Z4407,Z7801,Z1209⟩,⟨Z2001,(R (R Z4977 u12 12) u76 76),Z2001,Z2001⟩,⟨Z2756,(R Z5763 u103 103),Z2756,Z2756⟩⟩,⟨⟨Z455,Z3868,(R (R Z7108 u34 34) u98 98),Z455⟩,⟨Z1369,(R Z4592 u103 103),Z1369,Z1369⟩,⟨Z2213,(R (R Z5052 u12 12) u76 76),Z2213,Z2213⟩,⟨Z2876,Z6054,Z2876,Z2876⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4074 u12 12) u76 76),Z7332,(R u80 Z819 80)⟩,⟨(R u29 Z1510 29),(R (R (R Z4747 u12 12) u72 72) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),(R Z5286 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6418,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4196,(R (R Z7649 u34 34) u98 98),(R u29 Z1044 29)⟩,⟨Z1818,(R (R Z4876 u72 72) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2518 113),(R Z5534 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3359,Z6676,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3385,Z6723,(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),Z4207,Z7660,(R u93 Z1083 93)⟩,⟨Z1827,(R Z4887 u72 72),Z1827,Z1827⟩,⟨(R u49 Z2524 49),(R Z5543 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3618,Z6966,(R u65 Z232 65)⟩,⟨Z1217,Z4418,Z7820,Z1217⟩,⟨Z2032,(R (R Z4982 u12 12) u76 76),Z2032,Z2032⟩,⟨Z2769,Z5781,Z2769,Z2769⟩⟩,⟨⟨Z491,Z3878,Z7113,Z491⟩,⟨Z1383,Z4606,Z1383,Z1383⟩,⟨Z2220,Z5068,Z2220,Z2220⟩,⟨(R Z2887 u128 128),(R (R Z6062 u34 34) u98 98),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4082 u12 12) u76 76),Z7337,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1531 93),(R Z4757 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z5293,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6434,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z6818,Z35⟩,⟨Z1128,Z4248,Z7697,Z1128⟩,⟨Z1864,(R (R Z4914 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u49 Z2586 49),Z5580,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z292,Z3684,(R (R Z6993 u34 34) u98 98),Z292⟩,⟨(R Z1251 u72 72),Z4467,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2054,(R (R Z5001 u12 12) u76 76),Z2054,Z2054⟩,⟨Z2785,(R Z5823 u103 103),Z2785,Z2785⟩⟩,⟨⟨Z531,(R Z3991 u72 72),(R (R Z7132 u34 34) u98 98),Z531⟩,⟨Z1412,(R Z4647 u103 103),Z1412,Z1412⟩,⟨Z2242,Z5147,Z2242,Z2242⟩,⟨(R u60 Z2962 60),Z6114,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4106 u12 12) u76 76),Z7501,(R u84 Z922 84)⟩,⟨(R u29 Z1568 29),(R Z4804 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),Z5427,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3216 64),(R (R Z6494 u34 34) u98 98),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,Z6854,(R u1 Z92 1)⟩,⟨Z1154,Z4347,(R (R Z7739 u34 34) u98 98),Z1154⟩,⟨(R Z1946 u34 34),(R (R Z4932 u12 12) u76 76),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2626,Z5693,Z2626,Z2626⟩⟩,⟨⟨Z343,Z3735,Z7022,Z343⟩,⟨Z1316,Z4526,Z1316,Z1316⟩,⟨Z2133,(R (R Z5019 u12 12) u76 76),Z2133,Z2133⟩,⟨(R Z2834 u103 103),Z5864,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4019 u72 72) u103 103),Z7158,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1476 29),Z4702,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2297 45),Z5185,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3006 60),(R (R Z6194 u34 34) u98 98),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u84 Z972 84),Z4143,Z7576,(R u84 Z972 84)⟩,⟨(R u80 Z1640 80),(R Z4829 u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2435,(R Z5465 u103 103),Z2435,Z2435⟩,⟨(R u64 Z3272 64),(R (R Z6554 u34 34) u98 98),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨Z139,Z3570,Z6896,Z139⟩,⟨Z1193,Z4383,(R (R Z7760 u34 34) u98 98),Z1193⟩,⟨(R Z1976 u98 98),(R (R Z4965 u12 12) u76 76),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2719 113),(R Z5731 u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z372,Z3800,Z7091,Z372⟩,⟨Z1349,(R Z4559 u103 103),Z1349,Z1349⟩,⟨(R Z2188 u98 98),(R (R Z5037 u12 12) u76 76),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2853,Z6002,Z2853,Z2853⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4050 u12 12) u76 76),Z7268,(R Z747 u16 16)⟩,⟨(R u93 Z1499 93),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z5253,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6366,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u84 Z1032 84),Z4172,(R (R Z7633 u34 34) u98 98),(R u84 Z1032 84)⟩,⟨Z1783,(R Z4858 u72 72),Z1783,Z1783⟩,⟨(R u113 Z2507 113),Z5502,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3320,Z6612,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,Z6736,(R u65 Z22 65)⟩,⟨Z1099,Z4219,Z7665,Z1099⟩,⟨Z1837,(R Z4899 u72 72),Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z5550,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3645,Z6974,Z247⟩,⟨(R Z1224 u20 20),Z4427,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2037,(R (R Z4987 u12 12) u76 76),Z2037,Z2037⟩,⟨Z2773,Z5788,Z2773,Z2773⟩⟩,⟨⟨Z503,Z3882,(R (R Z7118 u34 34) u98 98),Z503⟩,⟨Z1393,Z4616,Z1393,Z1393⟩,⟨Z2229,Z5096,Z2229,Z2229⟩,⟨(R Z2892 u128 128),Z6072,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4088 u12 12) u76 76),Z7346,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),(R Z4764 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z5302,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6444,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,(R (R Z6829 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z1137,Z4314,Z7706,Z1137⟩,⟨(R Z1868 u98 98),(R (R Z4919 u12 12) u76 76),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2590 49),Z5601,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3696,Z7001,(R Z296 u72 72)⟩,⟨(R u29 Z1267 29),Z4499,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2073,(R (R Z5005 u12 12) u76 76),Z2073,Z2073⟩,⟨Z2796,(R Z5830 u103 103),Z2796,Z2796⟩⟩,⟨⟨Z557,(R Z3995 u72 72),Z7138,Z557⟩,⟨(R u60 Z1420 60),Z4656,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2250 60),Z5160,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2982,(R (R Z6130 u34 34) u98 98),Z2982,Z2982⟩⟩,⟨⟨Z927,(R (R Z4115 u12 12) u76 76),(R (R Z7522 u34 34) u98 98),Z927⟩,⟨(R u93 Z1582 93),(R Z4814 u72 72),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2393 45),Z5438,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3258 u128 128),Z6502,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3536,Z6872,(R u1 Z103 1)⟩,⟨Z1165,Z4354,(R (R Z7744 u34 34) u98 98),Z1165⟩,⟨(R Z1950 u34 34),(R (R Z4952 u12 12) u76 76),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2660,Z5701,Z2660,Z2660⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3741,Z7028,(R (R Z350 u72 72) u103 103)⟩,⟨Z1327,Z4534,Z1327,Z1327⟩,⟨(R Z2158 u34 34),(R (R Z5023 u12 12) u76 76),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z2838 u103 103),Z5931,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4030 u72 72),Z7163,(R Z692 u16 16)⟩,⟨(R u93 Z1485 93),Z4707,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2301 45),Z5217,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3041,Z6246,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z1018 84),Z4151,(R (R Z7588 u34 34) u98 98),(R u84 Z1018 84)⟩,⟨(R Z1654 u128 128),(R Z4838 u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2466,Z5476,Z2466,Z2466⟩,⟨(R u64 (R u60 Z3276 60) 64),(R (R Z6563 u34 34) u98 98),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3579,Z6908,(R Z164 u20 20)⟩,⟨Z1198,(R Z4390 u103 103),Z7773,Z1198⟩,⟨Z1983,(R (R Z4969 u12 12) u76 76),Z1983,Z1983⟩,⟨Z2734,Z5742,Z2734,Z2734⟩⟩,⟨⟨(R Z379 u16 16),Z3830,Z7098,(R Z379 u16 16)⟩,⟨Z1356,Z4572,Z1356,Z1356⟩,⟨Z2198,(R (R Z5042 u12 12) u76 76),Z2198,Z2198⟩,⟨Z2859,Z6034,Z2859,Z2859⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4062 u12 12) u76 76),(R (R Z7322 u34 34) u98 98),(R u80 Z756 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),Z5264,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3062 60),Z6384,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u84 Z1036 84),Z4182,Z7640,(R u84 Z1036 84)⟩,⟨Z1800,(R Z4864 u72 72),Z1800,Z1800⟩,⟨(R u113 Z2511 113),Z5511,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,Z6622,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,Z6740,(R u65 Z26 65)⟩,⟨Z1111,(R Z4224 u103 103),Z7676,Z1111⟩,⟨Z1850,(R (R Z4906 u12 12) u76 76),Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z5562 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z263,Z3671,Z6979,Z263⟩,⟨Z1231,Z4442,Z1231,Z1231⟩,⟨Z2042,(R (R Z4992 u12 12) u76 76),Z2042,Z2042⟩,⟨Z2777,(R Z5794 u103 103),Z2777,Z2777⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z3974 u12 12) u72 72) u76 76),Z7122,(R Z507 u76 76)⟩,⟨Z1401,(R Z4623 u103 103),Z1401,Z1401⟩,⟨Z2233,Z5122,Z2233,Z2233⟩,⟨(R u113 Z2928 113),Z6082,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,(R (R Z4094 u12 12) u76 76),(R (R Z7354 u34 34) u98 98),Z883⟩,⟨(R u29 Z1554 29),(R Z4780 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),Z5308,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3183,Z6462,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,Z6837,(R u65 Z64 65)⟩,⟨Z1143,Z4327,Z7710,Z1143⟩,⟨(R u45 Z1885 45),(R (R Z4924 u12 12) u76 76),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2604 113),(R Z5627 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3712,Z7006,Z300⟩,⟨(R u93 Z1292 93),Z4514,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5010 u12 12) u76 76),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2809,Z5843,Z2809,Z2809⟩⟩,⟨⟨(R Z562 u76 76),(R Z4007 u72 72),Z7147,(R Z562 u76 76)⟩,⟨(R u84 Z1444 84),Z4671,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2269,(R Z5167 u103 103),Z2269,Z2269⟩,⟨Z2992,Z6140,Z2992,Z2992⟩⟩,⟨⟨Z954,(R (R Z4120 u12 12) u76 76),(R (R Z7526 u34 34) u98 98),Z954⟩,⟨(R u93 Z1592 93),(R (R Z4818 u72 72) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2397 45),Z5449,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3263,(R (R Z6538 u34 34) u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,Z6888,(R u65 Z117 65)⟩,⟨Z1172,Z4364,(R (R Z7749 u34 34) u98 98),Z1172⟩,⟨Z1965,(R (R Z4956 u12 12) u76 76),Z1965,Z1965⟩,⟨(R u84 Z2667 84),Z5719,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z356,Z3761,Z7057,Z356⟩,⟨Z1333,Z4540,Z1333,Z1333⟩,⟨Z2174,(R (R Z5028 u12 12) u76 76),Z2174,Z2174⟩,⟨Z2843,Z5974,Z2843,Z2843⟩⟩,⟨⟨Z696,(R Z4035 u72 72),Z7245,Z696⟩,⟨(R u93 Z1489 93),Z4718,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2308 45),Z5230,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3045,Z6266,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4159 u103 103),(R (R Z7592 u34 34) u98 98),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4848 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2474 80),(R Z5486 u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 Z3280 64),Z6574,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3594,(R (R Z6949 u34 34) u98 98),(R u84 Z177 84)⟩,⟨Z1203,Z4403,Z7785,Z1203⟩,⟨Z1998,(R (R Z4973 u12 12) u76 76),Z1998,Z1998⟩,⟨Z2750,Z5748,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z441 65),Z3860,Z7104,(R u65 Z441 65)⟩,⟨Z1362,Z4587,Z1362,Z1362⟩,⟨Z2210,(R (R Z5047 u12 12) u76 76),Z2210,Z2210⟩,⟨Z2870,Z6048,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4068 u12 12) u76 76),Z7326,(R u80 Z806 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),(R Z5277 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 Z3066 60),Z6406,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u84 Z1040 84),Z4187,(R (R Z7646 u34 34) u98 98),(R u84 Z1040 84)⟩,⟨(R Z1814 u103 103),(R Z4872 u72 72),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2515 113),Z5527,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3353,Z6658,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3455,Z6746,(R u65 Z30 65)⟩,⟨Z1120,Z4239,(R (R Z7689 u34 34) u98 98),Z1120⟩,⟨Z1854,(R (R Z4910 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u49 Z2576 49),Z5572,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z282,Z3677,Z6984,Z282⟩,⟨(R u84 Z1238 84),Z4452,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2046,(R (R Z4996 u12 12) u76 76),Z2046,Z2046⟩,⟨Z2781,Z5807,Z2781,Z2781⟩⟩,⟨⟨(R Z511 u76 76),(R Z3980 u72 72),(R (R Z7128 u34 34) u98 98),(R Z511 u76 76)⟩,⟨Z1408,(R Z4636 u103 103),Z1408,Z1408⟩,⟨Z2238,Z5137,Z2238,Z2238⟩,⟨Z2942,Z6090,Z2942,Z2942⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4102 u12 12) u76 76),Z7364,(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),(R Z4800 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),Z5421,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3207 u128 128),Z6476,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3501,(R (R Z6842 u34 34) u98 98),Z88⟩,⟨Z1147,Z4336,(R (R Z7735 u34 34) u98 98),Z1147⟩,⟨(R Z1920 u103 103),(R (R Z4928 u12 12) u76 76),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),Z5645,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,Z3719,Z7011,Z320⟩,⟨Z1307,Z4520,Z1307,Z1307⟩,⟨(R u109 Z2115 109),(R (R Z5014 u12 12) u76 76),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2820,Z5853,Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4012 u72 72),Z7152,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),Z4691,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5173,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2996 u124 124),Z6156,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u84 Z967 84),Z4130,Z7569,(R u84 Z967 84)⟩,⟨Z1606,(R Z4824 u72 72),Z1606,Z1606⟩,⟨(R u109 Z2412 109),Z5459,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3268 64),(R (R Z6544 u34 34) u98 98),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,Z6892,(R u65 Z127 65)⟩,⟨Z1181,Z4378,(R (R Z7754 u34 34) u98 98),Z1181⟩,⟨(R Z1972 u98 98),(R (R Z4960 u12 12) u76 76),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u49 Z2682 49),(R Z5726 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z363,Z3773,Z7061,Z363⟩,⟨Z1345,Z4550,Z1345,Z1345⟩,⟨(R Z2183 u98 98),(R (R (R Z5032 u12 12) u76 76) u103 103),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2847,(R (R Z5990 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨Z722,(R Z4044 u72 72),(R (R Z7251 u34 34) u98 98),Z722⟩,⟨(R u93 Z1493 93),Z4731,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z5236,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),Z6286,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u84 Z1028 84),Z4167,Z7607,(R u84 Z1028 84)⟩,⟨Z1770,(R Z4852 u72 72),Z1770,Z1770⟩,⟨(R u49 Z2490 49),Z5495,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3284 64),Z6588,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨Z218,Z3614,Z6959,Z218⟩,⟨Z1210,Z4414,Z7804,Z1210⟩,⟨Z2002,(R (R Z4978 u12 12) u76 76),Z2002,Z2002⟩,⟨Z2762,Z5770,Z2762,Z2762⟩⟩,⟨⟨Z459,Z3873,Z7109,Z459⟩,⟨Z1370,Z4595,Z1370,Z1370⟩,⟨Z2214,(R (R Z5053 u12 12) u76 76),Z2214,Z2214⟩,⟨Z2878,Z6055,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4075 u12 12) u76 76),(R (R Z7333 u34 34) u98 98),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1527 93),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),(R Z5287 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6420,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4198,(R (R Z7650 u34 34) u98 98),(R u93 Z1070 93)⟩,⟨Z1823,(R (R Z4879 u72 72) u103 103),Z1823,Z1823⟩,⟨(R u113 Z2519 113),Z5536,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3361,Z6694,Z3361,Z3361⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3390,Z6724,(R u65 Z19 65)⟩,⟨Z1091,Z4211,Z7661,Z1091⟩,⟨Z1828,(R Z4888 u72 72),Z1828,Z1828⟩,⟨(R u49 Z2526 49),Z5544,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3619,Z6971,(R u65 Z233 65)⟩,⟨Z1221,Z4419,Z7821,Z1221⟩,⟨Z2033,(R (R (R Z4983 u12 12) u76 76) u103 103),Z2033,Z2033⟩,⟨Z2770,Z5782,Z2770,Z2770⟩⟩,⟨⟨Z492,Z3879,Z7114,Z492⟩,⟨Z1388,Z4607,Z1388,Z1388⟩,⟨Z2223,Z5092,Z2223,Z2223⟩,⟨(R Z2888 u128 128),(R (R Z6064 u34 34) u98 98),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4083 u12 12) u76 76),Z7341,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1532 93),(R Z4758 u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),Z5296,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6436,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R (R Z6819 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z1131,Z4250,Z7701,Z1131⟩,⟨(R Z1865 u98 98),(R (R Z4915 u12 12) u76 76),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2587 49),Z5582,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z293,Z3686,(R (R Z6994 u34 34) u98 98),Z293⟩,⟨Z1254,Z4471,Z1254,Z1254⟩,⟨Z2067,(R (R Z5002 u12 12) u76 76),Z2067,Z2067⟩,⟨Z2786,(R Z5824 u103 103),Z2786,Z2786⟩⟩,⟨⟨(R Z536 u12 12),(R Z3992 u72 72),(R (R Z7133 u34 34) u98 98),(R Z536 u12 12)⟩,⟨Z1413,(R Z4648 u103 103),Z1413,Z1413⟩,⟨(R u60 Z2245 60),Z5148,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2965,Z6118,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4107 u12 12) u76 76),(R (R Z7502 u34 34) u98 98),(R u84 Z923 84)⟩,⟨(R u29 Z1569 29),(R Z4806 u72 72),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2384 45),Z5429,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3237,(R (R Z6496 u34 34) u98 98),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,Z6861,(R u1 Z100 1)⟩,⟨Z1155,Z4350,(R (R Z7741 u34 34) u98 98),Z1155⟩,⟨(R Z1947 u34 34),(R (R Z4933 u12 12) u76 76),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2628,Z5694,Z2628,Z2628⟩⟩,⟨⟨(R Z347 u72 72),Z3737,Z7023,(R Z347 u72 72)⟩,⟨Z1321,Z4527,Z1321,Z1321⟩,⟨Z2136,(R (R Z5020 u12 12) u76 76),Z2136,Z2136⟩,⟨Z2835,Z5865,Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4020 u72 72) u103 103),Z7159,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),Z4703,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z5186,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3009 60),Z6210,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z988,Z4146,(R (R Z7578 u34 34) u98 98),Z988⟩,⟨(R u80 Z1644 80),(R (R Z4830 u72 72) u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u64 Z2449 64),Z5469,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3273 64),(R (R Z6558 u34 34) u98 98),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨Z141,Z3572,Z6899,Z141⟩,⟨Z1195,Z4384,(R (R Z7761 u34 34) u98 98),Z1195⟩,⟨Z1978,(R (R Z4966 u12 12) u76 76),Z1978,Z1978⟩,⟨(R u113 Z2720 113),Z5734,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3813,Z7095,(R Z374 u16 16)⟩,⟨Z1353,(R Z4560 u103 103),Z1353,Z1353⟩,⟨Z2189,(R (R Z5038 u12 12) u76 76),Z2189,Z2189⟩,⟨(R u64 Z2854 64),Z6006,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4051 u12 12) u76 76),Z7275,(R Z748 u16 16)⟩,⟨Z1500,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z5256,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6368,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u84 Z1033 84),Z4174,Z7634,(R u84 Z1033 84)⟩,⟨Z1788,(R Z4859 u72 72),Z1788,Z1788⟩,⟨(R u113 Z2508 113),Z5504,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,Z6614,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3397,Z6737,(R u65 Z23 65)⟩,⟨Z1102,Z4220,Z7667,Z1102⟩,⟨Z1838,(R Z4900 u72 72),Z1838,Z1838⟩,⟨(R u113 Z2550 113),Z5554,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z255,Z3649,Z6975,Z255⟩,⟨(R Z1226 u20 20),Z4435,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2038,(R (R Z4989 u12 12) u76 76),Z2038,Z2038⟩,⟨Z2774,(R Z5790 u103 103),Z2774,Z2774⟩⟩,⟨⟨Z504,Z3884,Z7119,Z504⟩,⟨Z1394,Z4618,Z1394,Z1394⟩,⟨Z2230,Z5097,Z2230,Z2230⟩,⟨Z2916,Z6074,Z2916,Z2916⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4090 u12 12) u76 76) u103 103),Z7347,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1536 93),(R Z4766 u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),Z5303,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6454 u34 34) u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,Z6831,(R u1 Z43 1)⟩,⟨Z1139,Z4316,Z7707,Z1139⟩,⟨(R Z1870 u98 98),(R (R Z4920 u12 12) u76 76),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 Z2591 49),Z5606,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3707,Z7002,(R Z297 u72 72)⟩,⟨(R u93 Z1281 93),Z4507,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5006 u12 12) u76 76),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2797,(R Z5831 u103 103),Z2797,Z2797⟩⟩,⟨⟨(R Z559 u76 76),(R Z3996 u72 72),Z7143,(R Z559 u76 76)⟩,⟨(R u60 Z1426 60),Z4659,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2254 60),Z5161,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2989,Z6134,Z2989,Z2989⟩⟩,⟨⟨Z934,(R (R Z4116 u12 12) u76 76),(R (R Z7523 u34 34) u98 98),Z934⟩,⟨(R u93 Z1583 93),(R Z4815 u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2394 45),Z5439,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3259 u128 128),Z6510,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3538,Z6874,(R u1 Z104 1)⟩,⟨Z1167,Z4355,(R (R Z7745 u34 34) u98 98),Z1167⟩,⟨Z1953,(R (R Z4953 u12 12) u76 76),Z1953,Z1953⟩,⟨(R u84 Z2661 84),Z5713,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3756,Z7045,(R (R Z351 u72 72) u103 103)⟩,⟨Z1328,Z4535,Z1328,Z1328⟩,⟨Z2159,(R (R Z5024 u12 12) u76 76),Z2159,Z2159⟩,⟨(R Z2839 u103 103),Z5943,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4032 u72 72),Z7230,(R Z693 u16 16)⟩,⟨(R u93 Z1486 93),Z4714,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),Z5220,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3042,(R (R Z6254 u34 34) u98 98),Z3042,Z3042⟩⟩,⟨⟨(R u84 Z1019 84),Z4154,(R (R Z7589 u34 34) u98 98),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4840 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2468 80),Z5477,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R (R Z6564 u34 34) u98 98),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3589,Z6914,(R (R Z165 u12 12) u20 20)⟩,⟨Z1199,(R Z4391 u103 103),Z7774,Z1199⟩,⟨Z1984,(R (R Z4970 u12 12) u76 76),Z1984,Z1984⟩,⟨Z2743,Z5743,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z408 1),Z3833,Z7099,(R u1 Z408 1)⟩,⟨Z1357,Z4576,Z1357,Z1357⟩,⟨Z2199,(R (R Z5043 u12 12) u76 76),Z2199,Z2199⟩,⟨(R u64 Z2860 64),Z6036,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4063 u12 12) u76 76),Z7323,(R u80 Z758 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),(R Z5269 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6386,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u84 Z1037 84),Z4183,(R (R Z7643 u34 34) u98 98),(R u84 Z1037 84)⟩,⟨Z1811,(R Z4866 u72 72),Z1811,Z1811⟩,⟨(R u113 Z2512 113),Z5516,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,Z6630,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,Z6741,(R u65 Z27 65)⟩,⟨Z1114,Z4227,Z7678,Z1114⟩,⟨Z1851,(R (R Z4907 u12 12) u76 76),Z1851,Z1851⟩,⟨(R u113 Z2557 113),(R Z5564 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z3672,Z6980,Z267⟩,⟨(R u84 Z1232 84),Z4449,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2043,(R (R Z4993 u12 12) u76 76),Z2043,Z2043⟩,⟨Z2778,(R Z5795 u103 103),Z2778,Z2778⟩⟩,⟨⟨(R Z508 u76 76),(R (R (R Z3975 u12 12) u72 72) u76 76),Z7124,(R Z508 u76 76)⟩,⟨Z1402,(R Z4627 u103 103),Z1402,Z1402⟩,⟨Z2235,Z5126,Z2235,Z2235⟩,⟨(R u113 Z2933 113),Z6084,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z900,(R (R Z4095 u12 12) u76 76),(R (R Z7355 u34 34) u98 98),Z900⟩,⟨(R u29 Z1555 29),(R Z4782 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),Z5309,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3202,Z6464,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R (R Z6839 u34 34) u98 98),(R u65 Z66 65)⟩,⟨Z1144,Z4328,Z7715,Z1144⟩,⟨(R u45 Z1886 45),(R (R Z4925 u12 12) u76 76),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2605 113),Z5633,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z3715,Z7007,Z308⟩,⟨(R u93 Z1293 93),Z4515,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R (R Z5011 u12 12) u76 76),Z2083,Z2083⟩,⟨Z2815,Z5845,Z2815,Z2815⟩⟩,⟨⟨(R Z563 u76 76),(R Z4008 u72 72),Z7148,(R Z563 u76 76)⟩,⟨(R u84 Z1450 84),Z4675,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2270,(R Z5168 u103 103),Z2270,Z2270⟩,⟨(R Z2993 u124 124),Z6142,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z957 u20 20),Z4122,Z7535,(R Z957 u20 20)⟩,⟨(R u93 Z1593 93),(R Z4820 u72 72),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2398 45),Z5454,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R (R Z6540 u34 34) u98 98),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3543,Z6889,(R u65 Z118 65)⟩,⟨Z1174,Z4366,(R (R Z7750 u34 34) u98 98),Z1174⟩,⟨Z1966,(R (R Z4957 u12 12) u76 76),Z1966,Z1966⟩,⟨(R u84 Z2670 84),Z5720,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z357,Z3762,(R (R Z7058 u34 34) u98 98),Z357⟩,⟨Z1335,Z4546,Z1335,Z1335⟩,⟨Z2175,(R (R (R Z5029 u12 12) u76 76) u103 103),Z2175,Z2175⟩,⟨Z2844,Z5978,Z2844,Z2844⟩⟩,⟨⟨(R u80 Z708 80),(R Z4036 u72 72),(R (R Z7248 u34 34) u98 98),(R u80 Z708 80)⟩,⟨(R u93 Z1490 93),Z4719,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),Z5231,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3046 u124 124),Z6270,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4160 u103 103),Z7597,(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4849 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2476 80),Z5489,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z6578,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3595,Z6952,(R u84 Z183 84)⟩,⟨Z1204,Z4404,Z7797,Z1204⟩,⟨Z1999,(R (R Z4974 u12 12) u76 76),Z1999,Z1999⟩,⟨Z2752,Z5749,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z446 65),Z3861,Z7105,(R u65 Z446 65)⟩,⟨Z1363,Z4588,Z1363,Z1363⟩,⟨Z2211,(R (R Z5049 u12 12) u76 76),Z2211,Z2211⟩,⟨Z2872,Z6050,Z2872,Z2872⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4070 u12 12) u76 76),Z7329,(R u80 Z807 80)⟩,⟨(R u29 Z1508 29),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z5280,Z2329,Z2329⟩,⟨(R u60 Z3067 60),(R (R Z6410 u34 34) u98 98),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u84 Z1041 84),Z4188,(R (R Z7647 u34 34) u98 98),(R u84 Z1041 84)⟩,⟨Z1815,(R Z4874 u72 72),Z1815,Z1815⟩,⟨(R u113 Z2516 113),Z5531,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3355,Z6662,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3456,(R (R Z6754 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z1124,Z4240,(R (R Z7690 u34 34) u98 98),Z1124⟩,⟨Z1861,(R (R Z4911 u12 12) u76 76),Z1861,Z1861⟩,⟨(R u49 Z2577 49),Z5573,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z283,Z3679,Z6986,Z283⟩,⟨(R u84 Z1240 84),Z4455,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2049,(R (R Z4997 u12 12) u76 76),Z2049,Z2049⟩,⟨Z2782,Z5809,Z2782,Z2782⟩⟩,⟨⟨Z512,(R Z3982 u72 72),(R (R Z7129 u34 34) u98 98),Z512⟩,⟨Z1409,(R Z4642 u103 103),Z1409,Z1409⟩,⟨Z2239,(R Z5140 u103 103),Z2239,Z2239⟩,⟨Z2946,Z6094,Z2946,Z2946⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4103 u12 12) u76 76),Z7371,(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),(R Z4801 u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2365 109),(R Z5423 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3208 u128 128),Z6478,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,(R (R Z6843 u34 34) u98 98),(R u1 Z89 1)⟩,⟨Z1148,(R Z4338 u103 103),(R (R Z7736 u34 34) u98 98),Z1148⟩,⟨Z1924,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z5646,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z321,Z3721,Z7014,Z321⟩,⟨Z1309,(R Z4522 u103 103),Z1309,Z1309⟩,⟨(R u109 Z2121 109),(R (R Z5015 u12 12) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2822,Z5855,Z2822,Z2822⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4015 u72 72),Z7154,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1472 29),Z4694,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5179,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2998 u124 124),Z6158,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u84 Z968 84),Z4132,Z7570,(R u84 Z968 84)⟩,⟨(R u64 Z1624 64),(R Z4825 u72 72),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2420 109),Z5460,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R (R Z6546 u34 34) u98 98),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3563,Z6893,(R u65 Z128 65)⟩,⟨Z1184,Z4379,(R (R Z7755 u34 34) u98 98),Z1184⟩,⟨(R Z1973 u98 98),(R (R Z4961 u12 12) u76 76),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2708 113),(R Z5727 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z365,Z3793,Z7066,Z365⟩,⟨Z1346,Z4551,Z1346,Z1346⟩,⟨(R Z2184 u98 98),(R (R (R Z5034 u12 12) u76 76) u103 103),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u64 Z2849 64),(R (R Z5992 u34 34) u98 98),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z724,(R Z4046 u72 72),(R (R Z7252 u34 34) u98 98),Z724⟩,⟨(R u93 Z1494 93),Z4732,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z5240,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u124 124),Z6350,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u84 Z1029 84),Z4169,Z7608,(R u84 Z1029 84)⟩,⟨Z1773,(R Z4854 u72 72),Z1773,Z1773⟩,⟨(R u49 Z2497 49),Z5498,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 Z3288 64),Z6590,(R u64 Z3288 64),(R u64 Z3288 64)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3615,(R (R Z6961 u34 34) u98 98),(R u65 Z221 65)⟩,⟨Z1211,Z4415,Z7805,Z1211⟩,⟨Z2003,(R (R Z4979 u12 12) u76 76),Z2003,Z2003⟩,⟨Z2763,Z5772,Z2763,Z2763⟩⟩,⟨⟨Z477,Z3874,Z7110,Z477⟩,⟨Z1374,Z4599,Z1374,Z1374⟩,⟨Z2215,(R (R Z5056 u12 12) u76 76),Z2215,Z2215⟩,⟨Z2879,Z6056,Z2879,Z2879⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4078 u12 12) u76 76),Z7334,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),(R Z5288 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u60 Z3072 60),Z6422,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u93 Z1076 93),Z4199,Z7652,(R u93 Z1076 93)⟩,⟨Z1824,(R (R Z4881 u72 72) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2521 113),Z5537,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3373,Z6713,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36424 ok36424)
