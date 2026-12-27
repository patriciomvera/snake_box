import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s19907 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136347495546896) (lf 57349) (lf 57349)) (node (lf 368657) (lf 138004682309640) (lf 368657) (lf 368657)) (node (lf 6510321693) (lf 134154378182744) (lf 6510321693) (lf 6510321693)) (lf 3260709)) (node (node (lf 9740205138888510980100) (lf 1135001672419213342) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16711622839) (lf 828752501791981604) (lf 16711622839) (lf 16711622839)) (lf 16040911047) (lf 3187075)) (node (node (lf 47832446984211) (lf 1134999473396383784) (lf 47832446984211) (lf 47832446984211)) (node (lf 97926681115941660810297348) (lf 15570960539) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104664461525) (lf 900814494413422636)) (node (node (lf 127005338427527) (lf 1116988373153349678) (lf 127005338427527) (lf 127005338427527)) (node (lf 16309199059) (lf 936856484565254164) (lf 16309199059) (lf 16309199059)) (lf 1139548161054703804) (lf 116553869918224))) (node (node (node (lf 1335443) (lf 1144052852273938448) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337364) (lf 130852286726156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 17114587351) (lf 3277113)) (node (node (lf 15944059559947) (lf 1117004865827602462) (lf 15944059559947) (lf 15944059559947)) (node (lf 1548467) (lf 891803996086911014) (lf 1548467) (lf 1548467)) (lf 1117020815994978472) (lf 98966985670672)) (node (node (lf 12416376969) (lf 7527091331768779194412) (lf 12416376969) (lf 12416376969)) (node (lf 1035945575462789314) (lf 16846274792) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 140204444672243) (lf 819750800632234030)) (node (node (lf 101716168335525) (lf 7896125297933001785398) (lf 101716168335525) (lf 101716168335525)) (node (lf 1098999269653364884) (lf 1044926384021225508) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8389599329) (lf 92364211552272))) (node (node (node (lf 11074084997) (lf 95663954444316) (lf 11074084997) (lf 11074084997)) (node (lf 30239992635415) (lf 129752775114766) (lf 30239992635415) (lf 30239992635415)) (lf 1990887) (lf 3211591)) (node (node (lf 25840603766799) (lf 9150359772062875484200) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094074909) (lf 101165472350264) (lf 4094074909) (lf 4094074909)) (lf 1135037413527748780) (lf 139651063988240)) (node (node (lf 303139) (lf 9150548925446248644652) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 936838891573641224) (lf 128106595131529) (lf 128106595131529)) (lf 9372063017957968232630) (lf 1135006073083625524)) (node (node (lf 11745468587) (lf 9372081008709192351820) (lf 11745468587) (lf 11745468587)) (node (lf 1108007568553951382) (lf 1107975676206186532) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211529) (lf 95662746484752))) (node (node (node (lf 4764917767) (lf 138546787237916) (lf 4764917767) (lf 4764917767)) (node (lf 9076626847213796245654) (lf 738675561106538518) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15638241445) (lf 3391835)) (node (node (lf 1543675923) (lf 9298059825442386935848) (lf 1543675923) (lf 1543675923)) (node (lf 1564847) (lf 138004280148036) (lf 1564847) (lf 1564847)) (lf 68727329415221) (lf 139648916504606)) (node (node (lf 8412526040113757855906) (lf 819750794927980590) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130306155323533) (lf 936839991353720844) (lf 130306155323533) (lf 130306155323533)) (lf 136905775456441) (lf 1144030866671910996)) (node (node (lf 25841409253391) (lf 698140414741495816) (lf 25841409253391) (lf 25841409253391)) (node (lf 2056413) (lf 114361558040632) (lf 2056413) (lf 2056413)) (lf 3277079) (lf 100062001020944)))) (node (node (node (node (lf 1106053) (lf 1117009263874179088) (lf 1106053) (lf 1106053)) (node (lf 3691421747) (lf 698139315498287116) (lf 3691421747) (lf 3691421747)) (node (lf 8389369885) (lf 135255769809014) (lf 8389369885) (lf 8389369885)) (lf 3211559)) (node (node (lf 9740205152083120300036) (lf 95663954444318) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12416622761) (lf 114360216412196) (lf 12416622761) (lf 12416622761)) (lf 15503777959) (lf 3506557)) (node (node (lf 10256777044239291965446) (lf 9372080988917983051816) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 125907571875973) (lf 15973613723) (lf 125907571875973) (lf 125907571875973)) (lf 9298276040563618513076) (lf 94568939372588)) (node (node (lf 8486322024707295297670) (lf 9372062977818008420398) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1744981) (lf 7305649325995941199894) (lf 1744981) (lf 1744981)) (lf 2089087) (lf 139646432673808))) (node (node (node (lf 872488965) (lf 139646432690204) (lf 872488965) (lf 872488965)) (node (lf 134702591025317) (lf 738675560569667598) (lf 134702591025317) (lf 134702591025317)) (lf 827459) (lf 3440955)) (node (node (lf 42334217707533) (lf 139646433083422) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564851) (lf 137999850078246) (lf 1564851) (lf 1564851)) (lf 9224444023324234301610) (lf 109964249595920)) (node (node (lf 1515657) (lf 9150404810258172526636) (lf 1515657) (lf 1515657)) (node (lf 1646665) (lf 138005219967094) (lf 1646665) (lf 1646665)) (lf 140204444672215) (lf 918841538044854318)) (node (node (lf 128104447402121) (lf 9372080996614564446262) (lf 128104447402121) (lf 128104447402121)) (node (lf 48934106587207) (lf 1062950678135504932) (lf 48934106587207) (lf 48934106587207)) (lf 3195139) (lf 1116985074618007568))) (node (node (node (lf 13221601413) (lf 1116991671687872540) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730988573316399126) (lf 738675560972320788) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1925315) (lf 3391821)) (node (node (lf 43433863667727) (lf 7822203205952626606120) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548469) (lf 129754721378360) (lf 1548469) (lf 1548469)) (lf 1144045712696983726) (lf 107213926793244)) (node (node (lf 1400995) (lf 1135001672419639340) (lf 1400995) (lf 1400995)) (node (lf 1044945627757707400) (lf 936857583271591944) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2039929) (lf 1135007172595253302)) (node (node (lf 1417261) (lf 9150548947436481200212) (lf 1417261) (lf 1417261)) (node (lf 53332287348821) (lf 9076626837863919976486) (lf 53332287348821) (lf 53332287348821)) (lf 3326217) (lf 1135002771930857488))) (node (node (node (lf 11208302727) (lf 1135024762163740700) (lf 11208302727) (lf 11208302727)) (node (lf 31339772813353) (lf 891797948437413910) (lf 31339772813353) (lf 31339772813353)) (lf 16443547845) (lf 3408225)) (node (node (lf 1220629) (lf 9150503887250951602216) (lf 1220629) (lf 1220629)) (node (lf 17114325167) (lf 1130537660042870852) (lf 17114325167) (lf 17114325167)) (lf 68727329169461) (lf 878297596123529256)) (node (node (lf 1368103) (lf 9371846805035894243374) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 127557308612620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 136905574121656) (lf 139648916504672)) (node (node (lf 131403384938639) (lf 1130504670667014152) (lf 131403384938639) (lf 131403384938639)) (node (lf 2056415) (lf 936857587298123844) (lf 2056415) (lf 2056415)) (lf 3391773) (lf 109956397858832)))) (node (node (node (node (lf 1597573) (lf 1117010363385823248) (lf 1597573) (lf 1597573)) (node (lf 16308936883) (lf 828747552983023628) (lf 16308936883) (lf 16308936883)) (lf 6510338135) (lf 3326247)) (node (node (lf 13490004101) (lf 98961281417246) (lf 13490004101) (lf 13490004101)) (node (lf 16711622837) (lf 129753379201060) (lf 16711622837) (lf 16711622837)) (lf 136904835899593) (lf 13086474256)) (node (node (lf 14429642887) (lf 783720899605282860) (lf 14429642887) (lf 14429642887)) (node (lf 8412670170696942895236) (lf 15838961752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9298276040562678857908) (lf 94564442800163)) (node (node (lf 22542605918217) (lf 7822320306140008218676) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327403610133) (lf 9076536757075279380502) (lf 64327403610133) (lf 64327403610133)) (lf 9408965512754617893054) (lf 6442696720))) (node (node (node (lf 1409392645) (lf 1134999473395925020) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759972) (lf 891797947900542990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 843811) (lf 3547567)) (node (node (lf 112711552835723) (lf 1144031961552699422) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466539) (lf 130853025046566) (lf 1466539) (lf 1466539)) (lf 139104127590605) (lf 117660831105040)) (node (node (lf 1269907) (lf 9150485875051465343020) (lf 1269907) (lf 1269907)) (node (lf 48933166948361) (lf 135255768875035) (lf 48933166948361) (lf 48933166948361)) (lf 136905775308983) (lf 1116988376039227438)) (node (node (lf 128105521160329) (lf 1135017065582428232) (lf 128105521160329) (lf 128105521160329)) (node (lf 65426915254295) (lf 891802892078989348) (lf 65426915254295) (lf 65426915254295)) (lf 3293443) (lf 963864884028997648))) (node (node (node (lf 1105927) (lf 100060793061404) (lf 1105927) (lf 1105927)) (node (lf 100617327796375) (lf 891797948303196180) (lf 100617327796375) (lf 100617327796375)) (lf 8929278100447367282850) (lf 3424597)) (node (node (lf 95667109314694) (lf 7896017203845363302440) (lf 95667109314694) (lf 95667109314694)) (node (lf 16980091061) (lf 1107986673805738040) (lf 16980091061) (lf 16980091061)) (lf 1144045712696983726) (lf 109964249595932)) (node (node (lf 88253503491431971867082756) (lf 9372080991117006307372) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302214667) (lf 936826797213990924) (lf 5302214667) (lf 5302214667)) (lf 8121147449) (lf 963880284506996808)) (node (node (lf 130303739076749) (lf 9372062998708729348180) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287332425) (lf 891803991590617126) (lf 53332287332425) (lf 53332287332425)) (lf 3244301) (lf 98962489376784))) (node (node (node (lf 13355835527) (lf 1144052852273938460) (lf 13355835527) (lf 13355835527)) (node (lf 11511308765289750364200) (lf 85222218203158) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 7986798663) (lf 3285391)) (node (node (lf 10182981059645083369476) (lf 1134999473396236328) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 581699) (lf 138001997561926) (lf 581699) (lf 581699)) (lf 136905641320629) (lf 1116999921246863400)) (node (node (lf 88859811120682653817520134) (lf 1116988373153202222) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1504253957890457614) (lf 9002839848374808018958) (lf 1504253957890457614) (lf 1504253957890457614)) (lf 2089211) (lf 1144050655733727352)) (node (node (lf 3154485289) (lf 1130512367248523272) (lf 3154485289) (lf 3154485289)) (node (lf 1728667) (lf 1108015263859523652) (lf 1728667) (lf 1728667)) (lf 3522845) (lf 1135017065582231568)))) (node (node (node (node (lf 1597575) (lf 138546787385360) (lf 1597575) (lf 1597575)) (node (lf 64325255864357) (lf 85221547114508) (lf 64325255864357) (lf 64325255864357)) (lf 6376054863) (lf 3424565)) (node (node (lf 80396297311661228071944203) (lf 1135006070465789982) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16711622825) (lf 828753601303609382) (lf 16711622825) (lf 16711622825)) (lf 1117020816129425576) (lf 94562496643088)) (node (node (lf 10134659209) (lf 810742497369554988) (lf 10134659209) (lf 10134659209)) (node (lf 56630687948871) (lf 138005219033176) (lf 56630687948871) (lf 56630687948871)) (lf 66528440148023) (lf 1116999921515298860)) (node (node (lf 3825541157) (lf 9372062981116543303732) (lf 3825541157) (lf 3825541157)) (node (lf 121510330671253) (lf 891795195497594902) (lf 121510330671253) (lf 121510330671253)) (lf 1040505) (lf 774711497837576208))) (node (node (node (lf 4630683653) (lf 1135001672419213340) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 114358739755022) (lf 1499191) (lf 1499191)) (lf 1990885) (lf 3260741)) (node (node (lf 112161729912970) (lf 1144052852273938462) (lf 112161729912970) (lf 112161729912970)) (node (lf 2056363) (lf 1130511270958104632) (lf 2056363) (lf 2056363)) (lf 1135037413930598604) (lf 136352529055760)) (node (node (lf 10478164998020038606860) (lf 9150539918246993887276) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 114912455614601) (lf 138005220016246) (lf 114912455614601) (lf 114912455614601)) (lf 140204310323383) (lf 1144021519413788718)) (node (node (lf 1044936279962468488) (lf 9372081006510169096264) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 135804653068487) (lf 129756332064804) (lf 135804653068487) (lf 135804653068487)) (lf 3449251) (lf 1144008871808172048))) (node (node (node (lf 4764803079) (lf 1135017065582231580) (lf 4764803079) (lf 4764803079)) (node (lf 135801968320663) (lf 138004279754772) (lf 135801968320663) (lf 135801968320663)) (lf 6778560549) (lf 3211609)) (node (node (lf 9346855575561) (lf 7896026211044618059816) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228243487) (lf 114362363895876) (lf 4228243487) (lf 4228243487)) (lf 16577880275) (lf 98966985670686)) (node (node (lf 99517413531813) (lf 810743596881182766) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249052438445024641036) (lf 936831195260567564) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 66528305946681) (lf 136352529055822)) (node (node (lf 1062952877763674252) (lf 9372081032898448162936) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 104576584825608356753915930) (lf 7305793459875714990136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195157) (lf 900819985864507408))) (node (node (node (lf 7305658333200028598407) (lf 1116985074618007582) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416639157) (lf 129752775180310) (lf 12416639157) (lf 12416639157)) (lf 16577798375) (lf 3277175)) (node (node (lf 954862087049461892) (lf 9371900844932887904296) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1728707) (lf 130855172530246) (lf 1728707) (lf 1728707)) (lf 139104933028053) (lf 783720904101576748)) (node (node (lf 127005338443943) (lf 9371900848231422787630) (lf 127005338443943) (lf 127005338443943)) (node (lf 1712332) (lf 1098956382189322254) (lf 1712332) (lf 1712332)) (lf 14020088513050675216444) (lf 92361661317136)) (node (node (lf 385065) (lf 127553751810056) (lf 385065) (lf 385065)) (node (lf 1810525) (lf 1108015263993741382) (lf 1810525) (lf 1810525)) (lf 3473695) (lf 1135019264605519888))))) (node (node (node (node (node (lf 155653) (lf 138546787237904) (lf 155653) (lf 155653)) (node (lf 335889) (lf 1098963530357309448) (lf 335889) (lf 335889)) (node (lf 8389369941) (lf 135253889826904) (lf 8389369941) (lf 8389369941)) (lf 3309861)) (node (node (lf 79791760605864921497911300) (lf 1144008871808172062) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416639145) (lf 882795697320525860) (lf 12416639145) (lf 12416639145)) (lf 16040911015) (lf 3219847)) (node (node (lf 30238650327047) (lf 1144006672785342504) (lf 30238650327047) (lf 30238650327047)) (node (lf 117111747322053) (lf 16846225616) (lf 117111747322053) (lf 117111747322053)) (lf 139104664461493) (lf 900827139401121836)) (node (node (lf 8486322024707362447522) (lf 1135002771931267118) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14295916691) (lf 936857584076898324) (lf 14295916691) (lf 14295916691)) (lf 1139548161054572732) (lf 6442680336))) (node (node (node (lf 1597587) (lf 98959536406556) (lf 1597587) (lf 1597587)) (node (lf 101716973740197) (lf 1130538755796418572) (lf 101716973740197) (lf 101716973740197)) (lf 1585320401457348696) (lf 3309881)) (node (node (lf 24740152582155) (lf 1144026463994478622) (lf 24740152582155) (lf 24740152582155)) (node (lf 1548459) (lf 1130512369261789222) (lf 1548459) (lf 1548459)) (lf 16040960235) (lf 100066497314832)) (node (node (lf 1220745) (lf 7822239236948668891180) (lf 1220745) (lf 1220745)) (node (lf 1035937878814244998) (lf 134155989114996) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 136905775538391) (lf 900815587817930787)) (node (node (lf 92919941079177) (lf 9150548930943806783542) (lf 92919941079177) (lf 92919941079177)) (node (lf 1098995421161226388) (lf 1062940782530707492) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1024097) (lf 954855485616750608))) (node (node (node (lf 13221568645) (lf 1116988373152940060) (lf 13221568645) (lf 13221568645)) (node (lf 34638307581975) (lf 130852286742542) (lf 34638307581975) (lf 34638307581975)) (lf 1892547) (lf 3260743)) (node (node (lf 43432789811215) (lf 6641611585233067819048) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107765) (lf 138001058037816) (lf 8389107765) (lf 8389107765)) (lf 140203773485231) (lf 10938990620)) (node (node (lf 319523) (lf 9298122878036193493036) (lf 319523) (lf 319523)) (node (lf 128107132035209) (lf 936839991085285384) (lf 128107132035209) (lf 128107132035209)) (lf 9150697582724241866934) (lf 900827140072210486)) (node (node (lf 11611234443) (lf 1117010363385823310) (lf 11611234443) (lf 11611234443)) (node (lf 1108003719927611542) (lf 1108015261712039972) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227913) (lf 963865983540641808))) (node (node (node (lf 4765048839) (lf 1135023662652096540) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651826838) (lf 747682760361295894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16443613413) (lf 3473755)) (node (node (lf 82814444134824463330082835) (lf 9371846801737359360040) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2089151) (lf 129755526684740) (lf 2089151) (lf 2089151)) (lf 68727597867061) (lf 774711505823563816)) (node (node (lf 8412490009117514285188) (lf 9150404811357684154414) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130305886822541) (lf 1062940780920094732) (lf 130305886822541) (lf 130305886822541)) (lf 136905641238713) (lf 136350381572192)) (node (node (lf 34637770711055) (lf 738675560167014408) (lf 34637770711055) (lf 34637770711055)) (node (lf 1810587) (lf 129754720829496) (lf 1810587) (lf 1810587)) (lf 3293463) (lf 1116992771199516688)))) (node (node (node (node (lf 1138821) (lf 1135023662652096528) (lf 1138821) (lf 1138821)) (node (lf 3691405331) (lf 698140415009931276) (lf 3691405331) (lf 3691405331)) (node (lf 14832804045) (lf 135255904059510) (lf 14832804045) (lf 14832804045)) (lf 3227943)) (node (node (lf 11342520455) (lf 1116988373152940062) (lf 11342520455) (lf 11342520455)) (node (lf 1515701) (lf 138002669273124) (lf 1515701) (lf 1515701)) (lf 136904835915977) (lf 3383707)) (node (node (lf 12282159251) (lf 6641611587432091074604) (lf 12282159251) (lf 12282159251)) (node (lf 125908377247941) (lf 16846274768) (lf 125908377247941) (lf 125908377247941)) (lf 9298276040563618382004) (lf 954857689941966892)) (node (node (lf 1384489) (lf 9372080992216517935150) (lf 1384489) (lf 1384489)) (node (lf 46734814781461) (lf 936838892513165334) (lf 46734814781461) (lf 46734814781461)) (lf 1148555360443678910) (lf 92361661333520))) (node (node (node (lf 1409359877) (lf 783718697226534940) (lf 1409359877) (lf 1409359877)) (node (lf 134702591025301) (lf 747682759824424974) (lf 134702591025301) (lf 134702591025301)) (lf 827427) (lf 3473723)) (node (node (lf 42334217805837) (lf 1135023662652096542) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564843) (lf 127554490163238) (lf 1564843) (lf 1564843)) (lf 139104127639757) (lf 13086867472)) (node (node (lf 101165137297544) (lf 9297978762848117375020) (lf 101165137297544) (lf 101165137297544)) (node (lf 48933166964805) (lf 15973843099) (lf 48933166964805) (lf 48933166964805)) (lf 140204444672183) (lf 954858789453594670)) (node (node (lf 101716168319113) (lf 7896161336625625464904) (lf 101716168319113) (lf 101716168319113)) (node (lf 65426915254355) (lf 9076626836764408348708) (lf 65426915254355) (lf 65426915254355)) (lf 3219847) (lf 783720896249823248))) (node (node (node (lf 11074183301) (lf 1135006070465789980) (lf 11074183301) (lf 11074183301)) (node (lf 101717107957927) (lf 747682760227078164) (lf 101717107957927) (lf 101717107957927)) (lf 1925283) (lf 3457357)) (node (node (lf 81604190059559036492267526) (lf 783718700582027304) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1548461) (lf 130854233006136) (lf 1548461) (lf 1548461)) (lf 131407344877742) (lf 95668450738204)) (node (node (lf 1466531) (lf 1144008871808598060) (lf 1466531) (lf 1466531)) (node (lf 1044949476249747592) (lf 114358336815112) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 66528440393817) (lf 1144014371850010678)) (node (node (lf 3020251173) (lf 9298122900026426048596) (lf 3020251173) (lf 3020251173)) (node (lf 66526426882133) (lf 7305793449980110340134) (lf 66526426882133) (lf 66526426882133)) (lf 3457291) (lf 1144009971319816208))) (node (node (node (lf 13355786375) (lf 138546787385372) (lf 13355786375) (lf 13355786375)) (node (lf 66524279136309) (lf 1130512368188047382) (lf 66524279136309) (lf 66524279136309)) (lf 16443547813) (lf 3473761)) (node (node (lf 46731190509587) (lf 963862685006020648) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548473) (lf 1130538759554515012) (lf 1548473) (lf 1548473)) (lf 112434528969722038816768052) (lf 954870334661230632)) (node (node (lf 30239724216359) (lf 918829987938271278) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898132620) (lf 1108015260101427212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1024123) (lf 139651063988320)) (node (node (lf 855780147877691534) (lf 882790748243132424) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1826971) (lf 891820484265033796) (lf 1826971) (lf 1826971)) (lf 3440925) (lf 954873077803057168)))) (node (node (node (node (lf 1138823) (lf 1135024762163740688) (lf 1138823) (lf 1138823)) (node (lf 8929043885775664726162) (lf 882790748511567884) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510338127) (lf 3326251)) (node (node (lf 13490266249) (lf 954862082686615582) (lf 13490266249) (lf 13490266249)) (node (lf 1515689) (lf 130852890828836) (lf 1515689) (lf 1515689)) (lf 136904835899561) (lf 92369915805712)) (node (node (lf 14429905047) (lf 9150368781461153497132) (lf 14429905047) (lf 14429905047)) (node (lf 8412670172895966150788) (lf 16846258264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023543) (lf 94568939520044)) (node (node (lf 3825541159) (lf 9298113875234985246772) (lf 3825541159) (lf 3825541159)) (node (lf 64327135043605) (lf 7305793441184017317910) (lf 64327135043605) (lf 64327135043605)) (lf 8523849849) (lf 136347495153680))) (node (node (node (lf 2483134469) (lf 963864884028997660) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424759956) (lf 1130512367651176462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 106994141370981130044981282) (lf 3178821)) (node (node (lf 112711552835717) (lf 138546787385374) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466523) (lf 138004682555430) (lf 1466523) (lf 1466523)) (lf 139104127590573) (lf 10939531280)) (node (node (lf 1269899) (lf 9150503889449974857772) (lf 1269899) (lf 1269899)) (node (lf 128106595147973) (lf 135255769178230) (lf 128106595147973) (lf 128106595147973)) (lf 140204310421719) (lf 1116999921649516590)) (node (node (lf 828755251310133384) (lf 1144024264971386952) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 65426780905495) (lf 9076689887159191650340) (lf 65426780905495) (lf 65426780905495)) (lf 3318163) (lf 94564442800144))) (node (node (node (lf 1006706695) (lf 963870381587218460) (lf 1006706695) (lf 1006706695)) (node (lf 135801968418983) (lf 114359612375060) (lf 135801968418983) (lf 135801968418983)) (lf 1876069) (lf 3539285)) (node (node (lf 11678113930) (lf 810740298346299432) (lf 11678113930) (lf 11678113930)) (node (lf 16980091053) (lf 1130538758749208632) (lf 16980091053) (lf 16980091053)) (lf 7986913395) (lf 94568939094046)) (node (node (lf 88255274378863047984037892) (lf 6715425586424339398702) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772262603) (lf 6051198665889813790732) (lf 15772262603) (lf 15772262603)) (lf 66528440164409) (lf 1117002671837872200)) (node (node (lf 846771849111306380) (lf 9372081013107238862932) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12691900403601495457864) (lf 1044943976341749798) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3162383) (lf 1116991671687872528))) (node (node (node (lf 11208417415) (lf 774711497837576222) (lf 11208417415) (lf 11208417415)) (node (lf 1405189058262908968) (lf 137998776336406) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 7986798631) (lf 3482023)) (node (node (lf 12147925139) (lf 7896161319033439420456) (lf 12147925139) (lf 12147925139)) (node (lf 1614019) (lf 127556637646918) (lf 1614019) (lf 1614019)) (lf 139104664576213) (lf 1134999476013858856)) (node (node (lf 88859811120685952352403462) (lf 1144009971320078382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1504253957890424846) (lf 936857583674245134) (lf 1504253957890424846) (lf 1504253957890424846)) (lf 2056435) (lf 1144050657881211000)) (node (node (lf 3154485265) (lf 114359612276744) (lf 3154485265) (lf 3154485265)) (node (lf 2056395) (lf 114362497564742) (lf 2056395) (lf 2056395)) (lf 3359007) (lf 1144024264971190288)))) (node (node (node (node (lf 1204363) (lf 139646433230864) (lf 1204363) (lf 1204363)) (node (lf 64325255864341) (lf 127553751842828) (lf 64325255864341) (lf 64325255864341)) (lf 6376054815) (lf 3424567)) (node (node (lf 9597722763) (lf 1144013269854748702) (lf 9597722763) (lf 9597722763)) (node (lf 1007677) (lf 1130504672680280102) (lf 1007677) (lf 1007677)) (lf 1049465172316979368) (lf 107213926793232)) (node (node (lf 12416376981) (lf 9150395803058917769260) (lf 12416376981) (lf 12416376981)) (node (lf 98531217785703672605851654) (lf 15839592603) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826975031351) (lf 1135001675037114412)) (node (node (lf 2751766537) (lf 9372080995515052818484) (lf 2751766537) (lf 2751766537)) (node (lf 134704470204565) (lf 114359276339222) (lf 134704470204565) (lf 134704470204565)) (lf 8523817057) (lf 783718697226534928))) (node (node (node (lf 4630814725) (lf 1144008871808172060) (lf 4630814725) (lf 4630814725)) (node (lf 31339772698647) (lf 85221681332238) (lf 31339772698647) (lf 31339772698647)) (lf 1876163) (lf 3293509)) (node (node (lf 918828891447050372) (lf 6420241649148895789096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056347) (lf 891813891691561016) (lf 2056347) (lf 2056347)) (lf 1135037413930598572) (lf 138549404860432)) (node (node (lf 10551960965571011592206) (lf 9298113870836938735660) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595147913) (lf 1130538762775740532) (lf 128106595147913) (lf 128106595147913)) (lf 140204310192311) (lf 819754099167117364)) (node (node (lf 1044936279962452104) (lf 9371900864724097204300) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 135804116066455) (lf 130855843692580) (lf 135804116066455) (lf 135804116066455)) (lf 3482023) (lf 810743593928343568))) (node (node (node (lf 1543626759) (lf 954875276826345500) (lf 1543626759) (lf 1543626759)) (node (lf 7010591510958326464662) (lf 129752775163924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906709733) (lf 3277145)) (node (node (lf 1140973581) (lf 819747497601056808) (lf 1140973581) (lf 1140973581)) (node (lf 8523341871) (lf 107762542116932) (lf 8523341871) (lf 8523341871)) (lf 16577880243) (lf 100066497314846)) (node (node (lf 95119098552453) (lf 9150395804158429397038) (lf 95119098552453) (lf 95119098552453)) (node (lf 1495245658989871116) (lf 1062931984826941452) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 8120901689) (lf 963886879429279828)) (node (node (lf 1062952877763625100) (lf 698134917183275016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1827037) (lf 936856486981173304) (lf 1827037) (lf 1827037)) (lf 3277077) (lf 918834384642424848))) (node (node (node (lf 1122313) (lf 810742494416699422) (lf 1122313) (lf 1122313)) (node (lf 136901614297269) (lf 130852286808086) (lf 136901614297269) (lf 136901614297269)) (lf 15638257863) (lf 3309943)) (node (node (lf 1237015) (lf 9150548923247225389096) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 138004682817606) (lf 1613893) (lf 1613893)) (lf 139104933028021) (lf 878297596391964716)) (node (node (lf 100616656707719) (lf 9150548926545760272430) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712328) (lf 1108015260235644942) (lf 1712328) (lf 1712328)) (lf 139104664527069) (lf 94560953008144)) (node (node (lf 385041) (lf 138004279656456) (lf 385041) (lf 385041)) (node (lf 6510321749) (lf 15570960472) (lf 6510321749) (lf 6510321749)) (lf 3178789) (lf 1144026463994478608))))) (node (node (node (node (node (lf 155655) (lf 139646433083408) (lf 155655) (lf 155655)) (node (lf 1369119578441187344) (lf 1107970729612066824) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 6241820701) (lf 135255769612406) (lf 6241820701) (lf 6241820701)) (lf 3326245)) (node (node (lf 9740205152082650513412) (lf 810743593928343582) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 136901614297257) (lf 891802896575283236) (lf 136901614297257) (lf 136901614297257)) (lf 16577781959) (lf 3391869)) (node (node (lf 47832447049751) (lf 9298275998224501112872) (lf 47832447049751) (lf 47832447049751)) (node (lf 112713432342661) (lf 15839395995) (lf 112713432342661) (lf 112713432342661)) (lf 139104664330421) (lf 918828892922937388)) (node (node (lf 8486285992611741450374) (lf 1144009971320225838) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16309215443) (lf 891794095985967124) (lf 16309215443) (lf 16309215443)) (lf 1139548160517701820) (lf 136347495137296))) (node (node (node (lf 7158066364012550996100) (lf 136347495153692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702591025331) (lf 698139315632504846) (lf 134702591025331) (lf 134702591025331)) (lf 843877) (lf 3359035)) (node (node (lf 24740957921293) (lf 117653516173342) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548443) (lf 114360350629926) (lf 1548443) (lf 1548443)) (lf 15906726059) (lf 109955994902544)) (node (node (lf 1515669) (lf 7896026213243641315372) (lf 1515669) (lf 1515669)) (node (lf 8486466154191170060422) (lf 138005085749364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136905775538359) (lf 900815593925050414)) (node (node (lf 128104447402149) (lf 9298276005921082507318) (lf 128104447402149) (lf 128104447402149)) (node (lf 1098999269653250196) (lf 936849888569131044) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 991329) (lf 963862685005709328))) (node (node (node (lf 10000375941) (lf 1144009971319816220) (lf 10000375941) (lf 10000375941)) (node (lf 65424633159703) (lf 138004682358798) (lf 65424633159703) (lf 65424633159703)) (lf 1892515) (lf 3293511)) (node (node (lf 43433863553039) (lf 6715398561528040243240) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094009373) (lf 127555698122808) (lf 4094009373) (lf 4094009373)) (lf 140203773452463) (lf 92369915805724)) (node (node (lf 1351843) (lf 9371909854331165917228) (lf 1351843) (lf 1351843)) (node (lf 1044949476249747652) (lf 936849886690082824) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9372063017957162926262) (lf 100066497658934)) (node (node (lf 15772000427) (lf 1135043453861691470) (lf 15772000427) (lf 15772000427)) (node (lf 1108007568553853078) (lf 936849888703348774) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3260681) (lf 95663954444304))) (node (node (node (lf 9597689991) (lf 1144030862041055260) (lf 9597689991) (lf 9597689991)) (node (lf 9076653868811560468630) (lf 828747553654112278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906676933) (lf 3318163)) (node (node (lf 10134659219) (lf 7896125290236420390952) (lf 10134659219) (lf 10134659219)) (node (lf 12819292335) (lf 138004548583492) (lf 12819292335) (lf 12819292335)) (lf 66528305913909) (lf 878296496611885096)) (node (node (lf 8412526037914533249156) (lf 9371765740242601426990) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854109071898132676) (lf 936849886958518284) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905708437688) (lf 138549404860512)) (node (node (lf 131403384971431) (lf 747682759421771784) (lf 131403384971431) (lf 131403384971431)) (node (lf 1827027) (lf 130857454469176) (lf 1827027) (lf 1827027)) (lf 3326231) (lf 1135007169977434128)))) (node (node (node (node (lf 1204357) (lf 1144030862041055248) (lf 1204357) (lf 1204357)) (node (lf 12282405043) (lf 738675560435449868) (lf 12282405043) (lf 12282405043)) (node (lf 16980353237) (lf 1108019664590389364) (lf 16980353237) (lf 16980353237)) (lf 3260711)) (node (node (lf 13490004103) (lf 1144009971319816222) (lf 13490004103) (lf 13490004103)) (node (lf 16711622837) (lf 90170356072484) (lf 16711622837) (lf 16711622837)) (lf 136904835915945) (lf 10938974224)) (node (node (lf 14429642899) (lf 6715398563727063498796) (lf 14429642899) (lf 14429642899)) (node (lf 8412670172896167502018) (lf 15570526296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9150688575524852891828) (lf 963864889196724268)) (node (node (lf 2751782949) (lf 7822239241346715402292) (lf 2751782949) (lf 2751782949)) (node (lf 64327403610181) (lf 738672808166719510) (lf 64327403610181) (lf 64327403610181)) (lf 1148555360443547838) (lf 98959536406544))) (node (node (node (lf 2483101701) (lf 92365419511836) (lf 2483101701) (lf 2483101701)) (node (lf 134702322458773) (lf 828747553117241358) (lf 134702322458773) (lf 134702322458773)) (lf 942183) (lf 3506491)) (node (node (lf 81000833945388945089052676) (lf 1144030862041055262) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1564827) (lf 138004279902246) (lf 1564827) (lf 1564827)) (lf 139104127639725) (lf 116559171977232)) (node (node (lf 237595) (lf 7822320301741961707564) (lf 237595) (lf 237595)) (node (lf 40136939708425) (lf 134156257550452) (lf 40136939708425) (lf 40136939708425)) (lf 136905775440087) (lf 954858784151855150)) (node (node (lf 128105521160357) (lf 9298113886230101524552) (lf 128105521160357) (lf 128105521160357)) (node (lf 65426915254343) (lf 936856485638996004) (lf 65426915254343) (lf 65426915254343)) (lf 3260675) (lf 900814488306286608))) (node (node (node (lf 13221666949) (lf 1144013269854748700) (lf 13221666949) (lf 13221666949)) (node (lf 101717107859607) (lf 828747553519894548) (lf 101717107859607) (lf 101717107859607)) (lf 1990851) (lf 3359055)) (node (node (lf 95667109314694) (lf 9150368779262130241576) (lf 95667109314694) (lf 95667109314694)) (node (lf 2072765) (lf 138004682702904) (lf 2072765) (lf 2072765)) (lf 139654017663150) (lf 107214061027356)) (node (node (lf 1351717) (lf 9298276000423524368428) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 130855843463176) (lf 5302231115) (lf 5302231115)) (lf 66528440393785) (lf 954873085252239432)) (node (node (lf 4094009381) (lf 1135023662652194900) (lf 4094009381) (lf 4094009381)) (node (lf 53332287348809) (lf 936856485773213734) (lf 53332287348809) (lf 53332287348809)) (lf 3178765) (lf 98961281417232))) (node (node (node (lf 10134610055) (lf 1135043453861691420) (lf 10134610055) (lf 10134610055)) (node (lf 66524279136297) (lf 114359612391446) (lf 66524279136297) (lf 66524279136297)) (lf 15369543845) (lf 3514795)) (node (node (lf 46732801187861) (lf 92365419823144) (lf 46732801187861) (lf 46732801187861)) (node (lf 12752224440) (lf 114362498113606) (lf 12752224440) (lf 12752224440)) (lf 139104933028083) (lf 963877533915988008)) (node (node (lf 88858040197222780681601030) (lf 9150503890549486485550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854107422429315212) (lf 936838891976294414) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1040507) (lf 1135043456478969976)) (node (node (lf 1071961176664260774) (lf 1130511267736879112) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728715) (lf 114362363347012) (lf 1728715) (lf 1728715)) (lf 3473693) (lf 963880277192015888)))) (node (node (node (node (lf 1204359) (lf 1144031961552699408) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 891797947766325260) (lf 1482805) (lf 1482805)) (lf 8523620447) (lf 3244337)) (node (node (lf 900812293645844612) (lf 963869282075574302) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16711622825) (lf 1098968479434702884) (lf 16711622825) (lf 16711622825)) (lf 136904835670185) (lf 107213658325008)) (node (node (lf 963870385950048390) (lf 9297942734051098345516) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630279) (lf 15973179480) (lf 1630279) (lf 1630279)) (lf 69827109511255) (lf 94564442988588)) (node (node (lf 2751782921) (lf 9371900851529957670964) (lf 2751782921) (lf 2751782921)) (node (lf 102762974726248130400632852) (lf 936856484699471894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1040509) (lf 138546786844688))) (node (node (node (lf 4630618117) (lf 94564442800156) (lf 4630618117) (lf 4630618117)) (node (lf 9002839869819446395028) (lf 114358738968590) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1892581) (lf 3195205)) (node (node (lf 94567463469188) (lf 1135043453861691422) (lf 94567463469188) (lf 94567463469188)) (node (lf 2056371) (lf 1130538757541249062) (lf 2056371) (lf 2056371)) (lf 130307497500845) (lf 13087014928)) (node (node (lf 10478164980977407000588) (lf 94564443078700) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 110514274869385) (lf 135255768916086) (lf 110514274869385) (lf 110514274869385)) (lf 140204310421687) (lf 1135002774548742190)) (node (node (lf 1044936279962468516) (lf 9298276015816687157320) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 103367511432038939215151126) (lf 114360215863332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326211) (lf 1116987273641295888))) (node (node (node (lf 1543577607) (lf 1135007169977434140) (lf 1543577607) (lf 1543577607)) (node (lf 105015642742935) (lf 137998642118676) (lf 105015642742935) (lf 105015642742935)) (lf 7852564549) (lf 3424599)) (node (node (lf 11678113926) (lf 9150395800859894513704) (lf 11678113926) (lf 11678113926)) (node (lf 1564735) (lf 891820488761327684) (lf 1564735) (lf 1564735)) (lf 16577896691) (lf 95668450738206)) (node (node (lf 88255274414891845003001860) (lf 7822230230848925761582) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 936830095748923404) (lf 13758980235) (lf 13758980235)) (lf 8121131097) (lf 1135017070347386952)) (node (node (lf 1062952877763674276) (lf 9372062999808240975958) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12691900407449987498056) (lf 114360350081062) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3211535) (lf 1135006070465789968))) (node (node (node (lf 13355901063) (lf 963862685005709342) (lf 13355901063) (lf 13355901063)) (node (lf 1405189058262892584) (lf 127553751924758) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 6912794663) (lf 3195253)) (node (node (lf 14295408787) (lf 9150539916047970631720) (lf 14295408787) (lf 14295408787)) (node (lf 1630403) (lf 138004280164422) (lf 1630403) (lf 1630403)) (lf 139104664576181) (lf 1135014319756378152)) (node (node (lf 100617059377319) (lf 954858784957300782) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027423944) (lf 114358739468302) (lf 14027423944) (lf 14027423944)) (lf 2056427) (lf 1144052854756982908)) (node (node (lf 385069) (lf 85221278679048) (lf 385069) (lf 385069)) (node (lf 1663131) (lf 127557309087814) (lf 1663131) (lf 1663131)) (lf 3408159) (lf 112156629106704)))) (node (node (node (node (lf 1335435) (lf 1135043453861691408) (lf 1335435) (lf 1335435)) (node (lf 64324987297813) (lf 138004279689228) (lf 64324987297813) (lf 64324987297813)) (lf 6375989279) (lf 3178809)) (node (node (lf 7453250302387237781643) (lf 963880277192015902) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178124558540946620442) (lf 882796796832153638) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 9150634525732254580904) (lf 95668450738192)) (node (node (lf 1237129) (lf 9297969755648862617644) (lf 1237129) (lf 1237129)) (node (lf 98531217821732469624815622) (lf 16846258408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 113039213253971786519593046) (lf 1144008874291871788)) (node (node (lf 31338833158153) (lf 7822320307239519846454) (lf 31338833158153) (lf 31338833158153)) (node (lf 1098999269653364932) (lf 1108015260772515862) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1040481) (lf 819747494782369808))) (node (node (node (lf 9463472261) (lf 810743593928343580) (lf 9463472261) (lf 9463472261)) (node (lf 65424767508519) (lf 127553751859214) (lf 65424767508519) (lf 65424767508519)) (lf 1876131) (lf 3342661)) (node (node (lf 112161729912964) (lf 7379472340983537303592) (lf 112161729912964) (lf 112161729912964)) (node (lf 9224227824150015983770) (lf 1130512370469748792) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1067481769849749676) (lf 138551552344080)) (node (node (lf 10551960982613777399830) (lf 9371900847131911159852) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035269) (lf 936825697433911304) (lf 128107132035269) (lf 128107132035269)) (lf 9372063017957968363734) (lf 900827139937992756)) (node (node (lf 3154485291) (lf 9298276018015710412876) (lf 3154485291) (lf 3154485291)) (node (lf 1108007568553951430) (lf 1098992669294493732) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3514795) (lf 819750793317302288))) (node (node (node (lf 4764852231) (lf 1117004865827602460) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651925158) (lf 130852286791700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16443580645) (lf 3342681)) (node (node (lf 1140973577) (lf 9150404808059149271080) (lf 1140973577) (lf 1140973577)) (node (lf 8523341855) (lf 138001863344196) (lf 8523341855) (lf 8523341855)) (lf 9224480056519836713138) (lf 109964249595934)) (node (node (lf 125905692598437) (lf 9297969756748374245422) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306155323589) (lf 936838891842076684) (lf 130306155323589) (lf 130306155323589)) (lf 136905775554793) (lf 963886881576763476)) (node (node (lf 1433647) (lf 698136016694919176) (lf 1433647) (lf 1433647)) (node (lf 1810643) (lf 936857586492817464) (lf 1810643) (lf 1810643)) (lf 3293461) (lf 100060793061392))) (node (node (node (lf 40133315338245) (lf 94564442800158) (lf 40133315338245) (lf 40133315338245)) (node (lf 12416639145) (lf 138004682424342) (lf 12416639145) (lf 12416639145)) (lf 15638257831) (lf 3342711)) (node (node (lf 30238650327059) (lf 9298122875837170237480) (lf 30238650327059) (lf 30238650327059)) (node (lf 97926090784102505085681668) (lf 1130538759688732742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 136905641205973) (lf 810742501865848876)) (node (node (lf 127004935774343) (lf 9298122879135705120814) (lf 127004935774343) (lf 127004935774343)) (node (lf 5839167571) (lf 936838892378947604) (lf 5839167571) (lf 5839167571)) (lf 139104664527037) (lf 109955994845200)) (node (node (lf 3020234769) (lf 129752775065608) (lf 3020234769) (lf 3020234769)) (node (lf 6510321741) (lf 15839395928) (lf 6510321741) (lf 6510321741)) (lf 3195173) (lf 116553870327824))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116554675683344) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 698136016963354636) (lf 1466419) (lf 1466419)) (node (lf 6241755165) (lf 135255768875096) (lf 6241755165) (lf 6241755165)) (lf 3162407)) (node (node (lf 9740205152083120300038) (lf 819750793317302302) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16711622839) (lf 1130512369127571492) (lf 16711622839) (lf 16711622839)) (lf 16577781927) (lf 3416479)) (node (node (lf 10256777044238822162438) (lf 9372062974519473537064) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 117111478853765) (lf 16846258384) (lf 117111478853765) (lf 117111478853765)) (lf 9298276040563618513108) (lf 918841537910636588)) (node (node (lf 8486322021408760414342) (lf 9298276001523035996206) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430134419) (lf 1108015260638298132) (lf 14430134419) (lf 14430134419)) (lf 9335178535360133824700) (lf 138546786828304))) (node (node (node (lf 1089541) (lf 138546786844700) (lf 1089541) (lf 1089541)) (node (lf 101716973625493) (lf 698140415144149006) (lf 101716973625493) (lf 101716973625493)) (lf 942181) (lf 3391803)) (node (node (lf 42333143965709) (lf 136347495546910) (lf 42333143965709) (lf 42333143965709)) (node (lf 2056381) (lf 91269867700262) (lf 2056381) (lf 2056381)) (lf 16040943787) (lf 109962102112272)) (node (node (lf 12416360585) (lf 819749696624312364) (lf 12416360585) (lf 12416360585)) (node (lf 1035945575395639430) (lf 135255500742774) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140204444672231) (lf 900815587818102830)) (node (node (lf 128105521160359) (lf 9372062982216054931510) (lf 128105521160359) (lf 128105521160359)) (node (lf 1761367) (lf 1044936279626022948) (lf 1761367) (lf 1761367)) (lf 3162371) (lf 92365419511824))) (node (node (node (lf 11074117765) (lf 954862082686615580) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407855638) (lf 698140415546802196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990891) (lf 3342663)) (node (node (lf 43432789794827) (lf 7379481348182792060968) (lf 43432789794827) (lf 43432789794827)) (node (lf 8389107741) (lf 138004280049720) (lf 8389107741) (lf 8389107741)) (lf 139654017663206) (lf 94568939094044)) (node (node (lf 1368227) (lf 1116987273641721900) (lf 1368227) (lf 1368227)) (node (lf 936859236700815496) (lf 936856483759947784) (lf 936859236700815496) (lf 936859236700815496)) (lf 9372058511608756486326) (lf 1116992774085738550)) (node (node (lf 15772016811) (lf 1144052852273938510) (lf 15772016811) (lf 15772016811)) (node (lf 9076798001593970114710) (lf 1044936279760240678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449) (lf 1116988373152940048))) (node (node (node (lf 10134560903) (lf 1117010363385823260) (lf 10134560903) (lf 10134560903)) (node (lf 1515577) (lf 1130504671606538262) (lf 1515577) (lf 1515577)) (lf 15906676901) (lf 3375457)) (node (node (lf 7748434236364146507923) (lf 918826689403387944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325175) (lf 130855038312516) (lf 17114325175) (lf 17114325175)) (lf 68727329300533) (lf 783718705078321192)) (node (node (lf 8412526040113556504708) (lf 7896107279136445759534) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8117504253868195217548) (lf 1062950676524892172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905708339384) (lf 138551552344160)) (node (node (lf 131404458746023) (lf 828747552714588168) (lf 131404458746023) (lf 131404458746023)) (node (lf 1827019) (lf 1108015263054217272) (lf 1827019) (lf 1827019)) (lf 3375389) (lf 1144014369366392848)))) (node (node (node (node (lf 1335429) (lf 117654187327504) (lf 1335429) (lf 1335429)) (node (lf 12148170899) (lf 747682759690207244) (lf 12148170899) (lf 12148170899)) (lf 16980353229) (lf 3309863)) (node (node (lf 11342520453) (lf 918833285130780702) (lf 11342520453) (lf 11342520453)) (node (lf 12416622761) (lf 127554355945508) (lf 12416622761) (lf 12416622761)) (lf 128108608430249) (lf 10938990608)) (node (node (lf 12282159239) (lf 7895990184446622285868) (lf 12282159239) (lf 12282159239)) (node (lf 8412634141899923931268) (lf 16846225496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9298262528114529304756) (lf 963877534184423468)) (node (node (lf 31338833174565) (lf 9297978767246163886132) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933972254741) (lf 1062939682079539222) (lf 48933972254741) (lf 48933972254741)) (lf 1148555359906676926) (lf 109955994861584))) (node (node (node (lf 4630585349) (lf 1116985074618007580) (lf 4630585349) (lf 4630585349)) (node (lf 6936804533563976614036) (lf 882790748645785614) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 843843) (lf 3350935)) (node (node (lf 81000834017446539126980612) (lf 1135024762163740702) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2056383) (lf 129753513418790) (lf 2056383) (lf 2056383)) (lf 130307900154029) (lf 116561319460880)) (node (node (lf 253979) (lf 7896107278036934131756) (lf 253979) (lf 253979)) (node (lf 48933166964745) (lf 138005085782132) (lf 48933166964745) (lf 48933166964745)) (lf 136905775440055) (lf 95668451147822)) (node (node (lf 128104447385737) (lf 1117002666804510792) (lf 128104447385737) (lf 128104447385737)) (node (lf 48934106488855) (lf 936857585150640164) (lf 48934106488855) (lf 48934106488855)) (lf 3285391) (lf 954857684640038928))) (node (node (node (lf 13221798021) (lf 918834384642424860) (lf 13221798021) (lf 13221798021)) (node (lf 135802102669479) (lf 1130511268542185492) (lf 135802102669479) (lf 135802102669479)) (lf 1990819) (lf 3457359)) (node (node (lf 9597698182) (lf 7822230227550390878248) (lf 9597698182) (lf 9597698182)) (node (lf 12685058221) (lf 1130537659237564472) (lf 12685058221) (lf 12685058221)) (lf 139654017630382) (lf 100066497314844)) (node (node (lf 29140078370853) (lf 9372062976718496792620) (lf 29140078370853) (lf 29140078370853)) (node (lf 7181295691) (lf 1108015259832991752) (lf 7181295691) (lf 7181295691)) (lf 8121147481) (lf 963880282359513160)) (node (node (lf 3020201997) (lf 9298276022413756923988) (lf 3020201997) (lf 3020201997)) (node (lf 66526963769431) (lf 936857585284857894) (lf 66526963769431) (lf 66526963769431)) (lf 3195149) (lf 954862082686615568))) (node (node (node (lf 11208351879) (lf 1144050653250650140) (lf 11208351879) (lf 11208351879)) (node (lf 1405154423445291048) (lf 114359276625942) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 1892455) (lf 3342691)) (node (node (lf 10182981046450943836164) (lf 1116985074618318888) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 565315) (lf 108862053744710) (lf 565315) (lf 565315)) (lf 136905641320661) (lf 92369916264488)) (node (node (lf 88859811084653856798556166) (lf 95663954706478) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898083468) (lf 828740402667782158) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2072827) (lf 1135043458626453624)) (node (node (lf 1071961176664260750) (lf 891797947497889800) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2056403) (lf 127557309071428) (lf 2056403) (lf 2056403)) (lf 3490077) (lf 1117002666804314128)))) (node (node (node (node (lf 1335431) (lf 136347495694352) (lf 1335431) (lf 1335431)) (node (lf 31339638464533) (lf 114359612309516) (lf 31339638464533) (lf 31339638464533)) (lf 6510338079) (lf 3309873)) (node (node (lf 1006739467) (lf 1116991671687872542) (lf 1006739467) (lf 1006739467)) (node (lf 2039993) (lf 1107975678689460260) (lf 2039993) (lf 2039993)) (lf 1117020816129425608) (lf 94568939094032)) (node (node (lf 1237141) (lf 9371729710346070769708) (lf 1237141) (lf 1237141)) (node (lf 47834058006599) (lf 138005084799064) (lf 47834058006599) (lf 47834058006599)) (lf 69827109511223) (lf 1116987276527599660)) (node (node (lf 31338833174537) (lf 9298276004821570879540) (lf 31338833174537) (lf 31338833174537)) (node (lf 117112149942421) (lf 936857584211116054) (lf 117112149942421) (lf 117112149942421)) (lf 8523849825) (lf 139646432690192))) (node (node (node (lf 2483200005) (lf 1116987273641295900) (lf 2483200005) (lf 2483200005)) (node (lf 9002857885867424645268) (lf 114359612325902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1925349) (lf 3227973)) (node (node (lf 112159649513604) (lf 1144050653250650142) (lf 112159649513604) (lf 112159649513604)) (node (lf 1400987) (lf 882806692436803640) (lf 1400987) (lf 1400987)) (lf 139104127393965) (lf 136350381572112)) (node (node (lf 10478164998020038606868) (lf 1116987273641574444) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 128107132035271) (lf 138005219999862) (lf 128107132035271) (lf 128107132035271)) (lf 140204310323415) (lf 1144009973803499566)) (node (node (lf 1044928033423917192) (lf 9372062992111659581512) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 135804116164807) (lf 127557308809252) (lf 135804116164807) (lf 135804116164807)) (lf 3350935) (lf 1135001672419213328))) (node (node (node (lf 2617319431) (lf 954873077803057180) (lf 2617319431) (lf 2617319431)) (node (lf 135802505322663) (lf 127553751908372) (lf 135802505322663) (lf 135802505322663)) (lf 7852564517) (lf 3178841)) (node (node (lf 95667109314694) (lf 7379517376979811090472) (lf 95667109314694) (lf 95667109314694)) (node (lf 4228309023) (lf 1130512371275055172) (lf 4228309023) (lf 4228309023)) (lf 16443662515) (lf 107214061027358)) (node (node (lf 88255274414894044026257412) (lf 7896017207143898185774) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1679437) (lf 1062930885315297292) (lf 1679437) (lf 1679437)) (lf 8121131065) (lf 1144024269602144328)) (node (node (lf 1062944631225090188) (lf 1144052852273938528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 778323) (lf 1108015261846257702) (lf 778323) (lf 778323)) (lf 3424531) (lf 1144013269854748688))) (node (node (node (lf 13356032135) (lf 92365419511838) (lf 13356032135) (lf 13356032135)) (node (lf 12416639157) (lf 138004279771158) (lf 12416639157) (lf 12416639157)) (lf 16040927463) (lf 3252619)) (node (node (lf 14295670933) (lf 9298113868637915480104) (lf 14295670933) (lf 14295670933)) (node (lf 1663171) (lf 129755660902470) (lf 1663171) (lf 1663171)) (lf 139104933028069) (lf 1144006675268616232)) (node (node (lf 96218610196615) (lf 9150539919346505515054) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027423944) (lf 130855843512334) (lf 14027423944) (lf 14027423944)) (lf 2072701) (lf 1144052856904466556)) (node (node (lf 3154452497) (lf 137997836812296) (lf 3154452497) (lf 3154452497)) (node (lf 9224371956932425629850) (lf 127556637098054) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440927) (lf 1117004865827602448)))) (node (node (node (node (lf 1597579) (lf 1144050653250650128) (lf 1597579) (lf 1597579)) (node (lf 93089501971846011145191444) (lf 129752775098380) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8523603999) (lf 3211577)) (node (node (lf 1155085) (lf 954875276826345502) (lf 1155085) (lf 1155085)) (node (lf 1564861) (lf 1130511269750145062) (lf 1564861) (lf 1564861)) (lf 1117020816129196200) (lf 107214061027344)) (node (node (lf 1515671) (lf 9371756731943835041836) (lf 1515671) (lf 1515671)) (node (lf 118210990497927) (lf 15973810331) (lf 118210990497927) (lf 118210990497927)) (lf 113038991888536552793096246) (lf 810743601377476654)) (node (node (lf 3825541129) (lf 7896107283534492270646) (lf 3825541129) (lf 3825541129)) (node (lf 990909030104334484) (lf 936839992964333604) (lf 990909030104334484) (lf 990909030104334484)) (lf 1024121) (lf 900812289282998288))) (node (node (node (lf 10000343173) (lf 954858784151683100) (lf 10000343173) (lf 10000343173)) (node (lf 65424767508503) (lf 138004279705614) (lf 65424767508503) (lf 65424767508503)) (lf 1925351) (lf 3162439)) (node (node (lf 1171471) (lf 774711501327269928) (lf 1171471) (lf 1171471)) (node (lf 4094074925) (lf 114361558589496) (lf 4094074925) (lf 4094074925)) (lf 1135037413930401964) (lf 139648916504592)) (node (node (lf 10551960982613777399822) (lf 963864884700430380) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912455598217) (lf 936826796945555464) (lf 114912455598217) (lf 114912455598217)) (lf 9372063017957968363702) (lf 963877534721294388)) (node (node (lf 90068884478223274941366282) (lf 9372062994310682837068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 999917328870719638) (lf 1107999868549251108) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178761) (lf 900815587817930768))) (node (node (node (lf 2617434119) (lf 1135019264605519900) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651925142) (lf 1130537656821645332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15638241477) (lf 3359067)) (node (node (lf 1140957193) (lf 7822320299542938452008) (lf 1140957193) (lf 1140957193)) (node (lf 1564855) (lf 127556503429188) (lf 1564855) (lf 1564855)) (lf 2007157) (lf 10939531294)) (node (node (lf 99517413499013) (lf 9371756733043346669614) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724033677) (lf 1062939681408450572) (lf 114912724033677) (lf 114912724033677)) (lf 136905775554745) (lf 116561319559252)) (node (node (lf 3154436111) (lf 698139315229851656) (lf 3154436111) (lf 3154436111)) (node (lf 1810635) (lf 891813887195267128) (lf 1810635) (lf 1810635)) (lf 3162391) (lf 963870381587218448))) (node (node (node (lf 9740061023700435124228) (lf 1116987273641295902) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1515703) (lf 747687708499165220) (lf 1515703) (lf 1515703)) (lf 16577847527) (lf 3449251)) (node (node (lf 47830836371475) (lf 1116985074618466344) (lf 47830836371475) (lf 47830836371475)) (node (lf 97926681079912863791333380) (lf 13959913560) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136905641074869) (lf 819749701120606252)) (node (node (lf 100617059360903) (lf 9371909855430677545006) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430150867) (lf 7305793440084505690132) (lf 14430150867) (lf 14430150867)) (lf 1139548161054703836) (lf 5234720784)) (node (node (lf 368681) (lf 130852286693384) (lf 368681) (lf 368681)) (node (lf 8389402717) (lf 15973613656) (lf 8389402717) (lf 8389402717)) (lf 3227941) (lf 6443089936))))))
set_option maxRecDepth 524288 in
private def p19907 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2245c585c107760964341863519f134065da847b08b6021c2e085c70d06199431a86230ab6125c1998bad05de150410a827483132ee45db8baf00b206245cf814308ea338c23c808719e7171c332860f02de33ae0ee8ce79776324625184ca83132ee45db814708fa32440c48ba50c0f069c1438186831311f40a38607175e016422d8a8b176a021c2e485c70c5e199432386230c2e33745df855d199e06240ee820503922eec25184bd0976103c1668582999f08e41394c4b8b12312c5dd4c91976e11f45dc845b19222e94655c1a7093132465db847d028e2ee422d817980f632440c3818902f2125a648c47d08b62eec2518c8d02ea132a2c7c2e90b1d181e5d7845b19e62e946558b9f0c0e009c017802b199e2eb45be8bb505e60d8c189839b19d5181e23a814300b2181c0b781dd0a92020c2e485bf0c5e1a043238c91177e11e4673844709962eea303c0590c0d32ae02c82f1028e11f463781a71716061c1278bbf19563332115c2ef005e0c04612838f0a822ef41158b7c99ff08e411d8cf907762e2a67ec12516f9323e1c68391175a323c5be4cfb8bd217d267cc47b05ea0c942a1833309aa2eb467a8bbc99ef2eb419983228cef19dc31a4cf5805e30922a0c02f060230941c48bbd08ba1502679c55b176933c60a1847502e133be23e8c6e99db050c11d8cdf82e2181e66f860699d715545de4ce983be05ba673c2f1028611d40b8831d04720e9c2a14ce583ba035a671cbaf19c32ed402c8bbf1956337266fc6810b7e021a66ec2f108e20eb418e4cdb8c7e1a0466cc5bf0109335e617864099ab19943074c2585de11541e2c38d06010d2e17784bb097e111c1ab850905fa0e345de417982f205d40c583470696117c24a832906662ebc5dd8b41176a0164179814703d22db406e80870b92171c31786650c8e188c61283af075a2e2c5df83c509aa2ef42ac82750436045c5be4c2585e20c742388bbf078a13546128bbd0a66156440843c58a7e130c22843c387860f941e24cd389aa11a42284cd182462df2267c2f3099d333e016802916b9333623883b30639332e04282638cca171a130c2610552098a664c05b012e001a663c143032e05bc64e80848abf13542af8542998b0bd41904cc38286038411d8171020e1834660c6710bc108de0388322846b08dc15082348cab01dc32a4511867a117c24b450b8a561772260c5110872142a25fc4c1086e12fa264c4a3099132fe26a8508997b0b9412d4cbb889e009265cc0c516ed32de04d80cc8a8b039404d80248a83135428644418a8211042a24c4185c2310230dc67f0c3532d629f853d04b20efa659c133016d32c61c084dc995f026c0674cad8292070c0124cab992a021a64cc059193132a611e8170994f005c228431b85e20c6a652c2f100c60c72651c20d0579328615282b703a5327e0a3848308a12f4e02b805917a5327626685be9937020c2fec5fd0cef1a0c2e046158cee185264cc2f10636325e0418c958c7e1a042df485d802a2172649c1c103d5194633f865089b311442b984d907ed324617881430c0e18fc0b885190639323e0268310991b11dc24c4c8b800e17ec34085a699130bbc17f4c878d0218fa642c3e307ea0d9a46bc23d11ad054e0a08152990707ac2654c818996070415e4c7f84e2141630386810c390d662828582817b0d341fe8358817302e400580bc8a7715c4210853b0b1931f609782d9019204fa63dc5710a42163263cc50109e611422c3c56f081a13e42c345b98ae20b8c2c743b5876a16e42fb4585881e161263bc56f0b06161426a846308a131d60a2804108d608a40d581648b57001c2d585a898e715c4290858d07ca1372638c461034a126a637c147049a069c0c34c6d850e159a2eec2e70b1516ce2d985dc98d711f40c34c69890e159a42ec01b019d187e62f861e8b5f16bc32d83d2864f0bd408983268153303c42e80a9106d16462b8859098cf19c43104c6585e60514027802498c70ccc3024c2b800a000461545d98d061762522ca4514860fda630c46d009e0c3a615c0f118560f4a62fc6830bf931761d383d298b70cdc302c47b18ad16de2db8604813b04cc04e4c598ce2196a62bc2f50645315624481ec928f167c4a34c53882e107449a4c5180360452621c2e105d917ce62185f2989f16ec2fc4c4d8ae2163a625c4a3098d31262438186988f051c0c44c45859630f2326c64d18871a2c3334c41838207ba61fc40b073d30f614982ec98770bd41934c3985ea12241934c37828e12240c445d18cee174261ac68b0c99176e33885da986713542834c2b98561762618c56f0b0930be34186348cab12240c3464f8bd219a22ddc5bb0c9d16e62dc86548c7718ec3328602983f0b2c60f4c2d87a618d4615c6830cb130a630c867f0bd5309e14a84950acd162e2b8858a894304cc067449f893e10d42504c258882111c2634689886a10dc26345bd8b7a1a22611c47f0a7d30860a4814b0579307e0e081d89833181c34086328bd31a1c2f446a982b20b3c0e946a78d521a9c01242238446306260ec0750645306e1068c1983820b3c15e4c178fd203243c744cf88d20c42266c6810c0d0356266843f099d034e069801301a9305607280248d0b1a1c3424c138d1617ca608c2a104b916f62de85ee981f303c49980a70f69303e05280ab0fed) (ReplayFast.packedGroup 6 0x31bc24e8549085a2ef42ae8bbf047e0eea216c3af05e2323c1e986590cb6195c34186710d0219d432185c50bbe0c740008081084a10b400184eb04d2041a637c45f08ba2eb46868bbc8fdf065c23a8cec874b2e2c5a08ba505e201440c58bb5075e0e942a78b9f0bab11d466f81868a9f01bc2a743a5875e062c00c80010ab6172431786470cba079c1e98bbf0fde124c2ae8c8f1779061e11d8cf0810f2edc0438b4119c6021c5a08bb7025204745d28baf030e024c5c583a5176a0ebc0308341175a33ac66843a5847208ec1d2418799522e940308cd5012a003c021803f175a2df463785490baa2ed45cf83af08fa061c11c8cc898df335404a803f16fa010c5d6800f00c20bc45da83af18de2e7c11d8ceb8ab63322637c47d030e127411c845318dd33560308cd499c70bd423d833b064519560a3865498d71504269851f1a0e18421d2cb9f028e31aa1d1c3a307ba0e92625c0631895335e16581d2999303841c7810707a61794317865c8bab2e9411d847500c20bc42dacbb5075e0c7432186710bc2041c0708cd08b63335c612455f88f2157a2d4c47500c6050c178809703be33242da85b10b5218bc33286830c8e183c2ea831d02e604140654ce185e60c4266fc4c906393356178818b0352185e5cf814308ea08ec30b8170995700f404a4ca9823a2e2a637c039071e038418081070c66062634085de810f06240434c5198a20332214c2f3009210a2625ccdd099215025aec63f0d02195c1e9839119f915060a185408cef047c5c546178c2218bc323831d075e2ed22c7c499093e117c1a3457d81c2041a2a7c0dd16d9147622184450049135e1788245199a33c4264ccd50c8910ae17a845b00920ccc214c363061d109e22f8d0487ab0494042802b16f9062606e80df16da32bc5ae411b808a02da043cbb7031210942138453010e046c2a483d5177e2ee40cf8ba50ac6135c5da8bbd173e11545d68d0f00ae062c24d833318962eba1eac11b1a16021a08dc0870316114c6848429010e0f545cf8197174a2ebc5df8057084e10945da8cdd075a191431f86650d0219ec2df842b177e015c122811b171510ae5da854f0a3d10a6043818b08a6339a1eac0870316114c0bcc47d0931021e2158427084a05e42a48bb908522efc1ea8b9f00ae15f45d2856319c62ef417a847b010e11542e485c7175a18bc33283330cfa183c192816f074e077428e858909922eea2bec057047a337a1eac42902f20f545d284d7834e31ba1eac42902f2135c5d78bb5000217242e3862f0cca197433e8623177e0bd423e81470a92109c212857d0472061c24a8325074e0f542ce851c8afb152413944d799c210a60bc80010b8e1994307842508a62ee42ae8bbd08aa2eb41798429173e015c215816f08f233aa214c479028e2eec1a5c4a304af131c129c52108a1079e02c8cdc82f310ac2128bb902f2095c2298bb902f22ed423d825319522e9400085c70cca185c31185c10d0618d45df8553028e0bd45458a89092e0ccc5d6802f08aa2ef41398239186e0774102827503922eec10a84a303ce07941a584510afa135c15e4253884a2ee40bc842b04a6095e5cf80571955094e00085c10d0618d40a38453177205e45da847b05ea2a2c544849706662eb40178455177a135422884a3094a10a41298c3719f214fc1dc858e84a7094c12b82bc8853114c214857d0a12141c1678389097e0d5c17e41798cee338c5d78bb908a605e45cf8059000210ac2128cf282f3051c681814702f119de23c8ce283132edc0c4818b1772116c67f8d0b033e2e942b18bb5177a31bc5cf80570cee2eb467b8baf08f63446199849a99ef33dc687c477177533de5dc818b19fe342c0cf8ba518de2e7c5df847300ae158c5de84d3176a1524625ccdd075a1914332867b18961472637c563177a2ed45df814708fa061c637823917160eec5d782f519ee343602a8676877711c41dd4d0b8ac2067c5d24d0988f61262683c62f0cf933fe5dc83c508fa06545cf43c588b60f12673c4790931333e0a3818698bb17040404677805e3094303c67701010f160c5849882370204015811b16f90eee02c82f1075e0c7431f86430d0219c42df85e10102000c08342ff803602ea0c4cbb71772116c0c48bb505fe15241dd8ba50ac62ef43038b9f00ae021c2e085c90d0618bc31a865d0789181e23d81470c0d0eee17f8549176a116c00085c10b92171c341862f0cca18d432e860f07762e7c0a18057078a2ef42ae8541177d0f1623d8c5d06662eb4177802f0789317617a8325191e31721ddc2ff08f60bd40a383bb030e12541914c8f8712323a1ddc2ff0002171c33286230a92333a17fc47b07762efc17f8ba519522e7c0a1805708e632ae04385c70cca183c0b781dd08f6339a654c45b19550bfe1dd8bbf0002171c332860f05fe2e7c0a180570a8311cc65442ff976a00042e386650c2e1704341863507762efc2a9847b08b6150411c8c3703ba315c1998bad05de00bc17f8357040a07245dd8089894612f2000c087000202222a0c5c70cca188c13943bb976a11ec17a83bb173e015c04385c10b8e1a0c33286350c1e188c2a08ba5045633da2a0ccff0ab6015c0a1847b08b609c40b88215085e15045d68d058666125a1ddc47b028e0eec681cba5034e3406127818687772ed4680800100aa)) (q (ReplayFast.packedGroup 6 0x2a1454383f6800f3304003465d88b6126a264c4c90c59196e60882ec8cb315a426a85668caf1194187464b8b8e05ba324c1931741191624181848c7f176c003432588f60c922d4c0db0b51121e2438cb48c6b015c663454180ae15021d2c0630749076e17981da885b015c216463185e6334a26bc06309ad18be1788ccc830f018c0c343598ade0d6209bc12d026d04fe097813e8af315ac2bc41578282055a0a8c14102a105560a08154827304b409c4135825a04d217ec2ef05f904f6097813c827704bc09d4173828605ca0b6c14302d90c76178831c82df050c0b745f18c6217c20dfc62f037d172631785c88c57199432245e38cca178a04cc673013118a6339864a81c719fc07146198cfe18622ebc6870bad16b634385ac8c4f1a1c32446138d16184a2e7c6830b9d169e34085a6886719bc21943d98cc60f62309c65f07b1175e33083d8853b18a414e45cb8c560a722d6c627053906fe30981be81c7175c07140998b960262003c5ad000d169e2d380068c5b018c67841e7865e079a11bc2f5046d18962b98cb08b0b15bc2c24623883a31f2310c47d18e1039e09880e689bb15cc26e458d8ae216320c2c1470309060e0a3818282cf05140b34165828a05920b0c14502c1058e0a2816286270bcc18944a98aea12a22c1c56f0b0516062b785808aff15bc2bf432585ea0c92109c14b04250c3e179830e861b0bcc186425980e6096230bc07319dd14ee173853a8c2301dc61b45ef85e631820edc35f061d075e0eb82a303b517962408c568853119421445e185ca306a2eac5ef053a19b431645c78c5e184212cc14704b2312228fc5ab0c81134e0a3824f090e060a115c14704550c46178831086030bbc1804171828605c21dcc0d901050c86015808486230ebc18e422b890e3402001c22b00060ca45db847b05ea171c1888bb70642158c5de8561177e134c1dc8473176a152402f83b1048a147c33e862f0bca15f45be85d5024e2d022eac311176e0c842b08bbf07720914239814300be158c5de84d30a922ed41d8851f0cf219c43068171031608ac23d800306520cc45d6845f09350c865db822b08f60bd400183290bc20c845a045d388f60bd431045c7983a2e2a2dac0dd00fd0ee65db822b08f60bd400183290b6a2e7a1dbc05f19850c8e20583a0862308ac5db847b00060ca417a8311064301ac19143118b8e2e7c5d2822b05ea000c1948bb71682015c0cb85d3001201d45c5823b06422efc2398bb507620cc42ea8cc3175a2ef45be845f07360c42190c5d3002e002430b8b41176e08ac23d82f500060ca45458a89176a0cc45d6845f06220c3c2058321076e0ee429183f706a61142190c22b05ea2edc00183290641188619483228c2f2d042f0c003176e178422f8bad06622ed22f0c22b176e11ec00185df8652125a2eac19700ae11cc2a68c6a8ba708ac00183290c0a2eda2e3cbb7045611ec17a8003065216d603b83228b1f067c139423f88ee126a115c58f168204a42c78b41174a2ed411f8069173e019c5c5822b175d163e5d78003065e2ed211fcbaf00060ca45db858f175e2e945db8003176a0cac5d68329065e2d042da823f173d16d602181a9012915060cb823d18fe15022c7cbb5065e0cac5a08bad0362010c04a43d58d02174a11fcca90457064c23a8063075e330c66841098d16189414e40878c4219c42e24003976e021c028823f00ee01d40358071173e2e2c5a08b6d0286163c11585490ac2158c5da8bbf177a091423983b109a6147c33c867d0ce218bc30685c50bca05cc083810900060304040422b8b1e01c45b6806b168201d45c58077173e01445da819501ba0f5400082450b82171c5df86830cca18d4307842d084a08ac2138bac8b1f01dc5cf807116da01ac5a08075171601445d2854f832e08ec1ea432188f60c82213c47b084d0f560a180dd03be000464e816c847f021c5db823f02520f522a1c357016d13ae07084a7871e00e407843d5976e0f54043449d87220f4a247c4a7099510b60a1819519d10f565d7842d173e11d45a0823f07aa15242b08563176a2efc5de81e7075a134c32286650cf6147c122867687ab08fc08f842d173e08fc0288b8b16822ebc23a82f1176a0ebc18e863f0d0216fc1ea86430ce217840928b7d01c2041c1228bbf08f2163a1eac18b07a910b611f807317162d045d7842d0a9215842b18bb5177e2ef41d78b5d03cd10b60d3842c847f2ebc11f8069173e11d45d28067171608ec17880510b690e961d783a48777116c044423f96822e945d78051047e01cc0368111021e2e7c0cb8bb518962efc1dd85490aba045c5de8ba5032e2df4015821b010a171c332862304e90eee5d28b41032e2db45da8c4b177e11e42a184d5177a156408b8bbd08ea2e940cb8b7d046a00ac10d8897198e03040648c98847f2d045d28baf00a22e2c11f8bb5075e0e942a78b9e874b0bc41dd423f975e08fc1d28b8b16822e940288bb502560ebc2478549033e00042e485c70c5e199432e862307a60e24004801504ea085407c448f975e2d043f78b9f085b11f42c743a597162d045d282f100a2062c1d2854f0c2d0e962478b8b16822e9402887ef173e05dc5dd8c91177108fe5c58b41174a2ebc1788051074a08fc5da83af0a9e2e7c1ddc1970ba908fe5c5805100321fbc5cf847d176a) (q (ReplayFast.packedGroup 6 0xbfc5f3821917860794310421988be095410b8219170e30341cd804d03ca338217fc45f1816120c0d381e50935042e604805b169e2dec06e8053181600bc0858c0d05fe2f9c2a18bc3033601fc2e08c2f180e0cc46124543834e120c2308c8d050e0a44667800902c90bfe02d8b4f005e067c5d785c1185e317c5d08bc30c420ca4300410b80b62d3c017810b18122dec06e8c0b00a62a2c04085c10b8a30bc62f8c670bc22f9c2a181a51786095402d8b4f005e2dec02980dd1816302454580810b8230bc0858c5f0b8a319c2a181a51786116464483570bc22f9c0cf803316d6054c0e48217170e0bfc02280130175150e02d8b4f181617845f3819f09062a2c22e802f191a15240958c4b0b1e2f0c11c8459199e00cc64480130012150c5b545e188ba069c247c56319190c4e0d2816485ff302459b8b3305fe11645dd42ff842a016c5a7802f16f6014c06e8c09151602042e08c5f185e2cdc599830119120e241ab8c0703ae2e1c02285e11786066c0a981c905fe03e2085cc0916f6302c24180730c2e2f9c0858ccf034a2f0c12a8217022e2e1a12ac05b169e067c01680dd00a601fc2e08c5f02aa054422c81cf17e22dac128cbbd1809042e02d8b4f1812185c5f3819f00e62dec06e8c0b0906014c59b8b330472042c1288bc308c217840d28027191a01fc2a485c518ce09c2128c05b169e014c016807f0b82171462f8c6702aa09c422984590a922fc424b81e5867a3012085c25104aa302c2418b371666042c15e81e5091d042e085823900b62d3c604861717ce067c5bd80dd00a6302c1898bf1005e01fc2e28c67022e2e1c10d8217181a2f0c22e81a5191a15242c7431385460854604861717ce01cc0a38b3716660bcc22f8bbf1786086410b8c0d170e01341cd8c61004a02741894c61808a03e2126c073049a333a625c04b08d608b40b24c4988da013c1894799839e1e6261bc5bf190e0c446034b6d80b62d3c194832d16da126a60ec447086e14321dcc02900a60ee260dc0df000130460278ce0978311640eb4bbd88be0cf45de4bbf809e17821aac04d06a92ef602481da97772f0c02385e1834a17825dcc5bf00fd2ede02d8b4f004e00b40158bc3170e2ed60d684611767089c0b24ba184322e825d7c05b00fe2d3a5d6c0750c092e9e1ab8ba588b232223f7c47b0fdd2e8622b8154973f13345c8c16f03ba034a5c6c33d09352e2607b823286a70d4c25445a980b62d3c2d4832d00922fc25b6c45f17e12a2e02d8a8b169d2d065f88a8b8662301a3f7c337046d1a6623d849a8ce3016c5a7866f865e301a30ec333061d18066128c068b53016c5a78329065a16a2282c217047616dc282826e806700cc0e781528b8f00e410b81548b6f017c11d817088d30834172825e821b0434073436f88c2058a192c03b08b2075c10b863d0b6e05520ebc38f0601016e08e8b9d03ae2dac01e846916f6016c1b78bf900d6302419d8665064a02545eb83a7031606c40ef8be7047605b43068cc10afa2d021b7cb9d08d22dec0eb8b6b007a301c34c860100b600f423a8c090c3a191c2e3867f06dd18761d7831d065616a66028bf108be076a234c1d716d600f45ce8c0700ca11a404a83290b522f5c02f87ef17f20ebc23a831d0c82191c61785c70cfe2f9c0938b87196e07740b7818d1786302463a8341181a19c45f845a980ca11a43228c0a88d3075c5b58b9d180e11a42d483291712017c0c5809b00ca0ebc23a831d0c8e171c3374469980e075c5b5836f0ab6019401e8b9d16da062c04d84690c3a13345458c0903522f5c02f8ce502d92a2e11d860197ae199460444699786062c234823b0b5330240d48bd688d309c410b8b4083af2e7460385a916f61a640eb818b15162fc4021812902462f9c5c380e100622e345b68bc3042e054430085db01e20e241c88ce108d23032545c1d700ca00d45458b91171b073c5c64b918316048c5c3838f17162e365b68bc2971711640a9863b0601075e032809f012a010c0208bf11786075c0e78a8b117a06641b74a8b865630145458c0897132fe43f7c33b18111a666028343181116a63f78b9d02462e1c070803102462e1c1b7808d0126024419480db012e016c59b8b330d322f0c604833b0bc22fe42d48bd68bc311f42308ccf030a05942f0816296fb11b40b247ef968204a45ce80e101b6025c02d8c0717ce1a645e1804116da0254035806917f22f5c0c987ee96db06bc60446998062027c0a681410332073c10b81d70d32322c0a8410788da058a003c0e1000e041a5aec311075e16be2d786428a3f038404b803105e2147c18842ef80720bbc070863f09d52d060918b869517316c5fc4a8980860d0404a4a8784ce098411d88d88fdf11d4094811d02462f9c5ce83b7170d1fae345863286df04a45f3436986d20f7c1b74679807219e2345c47500c61334337cce502dd19160f486448cdb19b41d7866e86230184188468789da1142341c2df05d91a060e384508cbf197c5c4467f8326061a33ec47708b6126233dc38f07a519e61c782fc8cef120461d4631894618c233ac455060119ce0ef816e8ce300e4612466f87662f02336cb8d075a2e421dbc3af076d19960d48069012919263248ba68cc710946444661871e1faa32fc3af07622eca267c47503260eda1aac39b099d02761aa809c87ef) (ReplayFast.packedGroup 6 0x16d22efc3fd06b513d627a850308a1172e20085b7858a029409c45b588d6059a2d4c5290b1f10842c6454f88c2059a2a1c2e91899123e27184e51359039e1c380e688a70b346184433884216e21f3c46702c508c627d823087b3119c0b043a98a5616321adc34d06b50e6e27d8582864f08e40b5826d178e0c9c5f2439988ca33821aac0f707410d4630d85f6864f120c0c1431b80de07ba13ac5f10ca5090e0e9846702c909060ac823083cb0d341b841bf837e10ca0f1c37f0739078615581d4839b1a2411f419188d605820a6c04d0cad04560ba81ea821711840b0410180ae0cbc23a8085192a0c72019c459006503461c78039185a0c02066c4610082058a056c45f1a21026e02985b48133171c2fe800080b7302c05680cd181203440c88bf900b611d45eb81a70135016e13a81e1022a079460580ad01a206445fc81e31812033408580bf00b62d3c5988b35064e2e741cb809b034e2f5c042814105e217042df8c5f099a321c0a9862d06360c740e681cb0486090408085cb0b560d4404c409b815a016c5a7810b03c607840f28275022a0e5c5b5809b029a033460581b300de0392193cc0b015a03440c88bf9073216fc266832700da09d40f0811503ca078c085805b169e0e5c65b8b6a84eb09d45c3811501a2116422b8bf106aa30321ccc1e103ca0e6213acc0b015a03440c88bf9019a302413a8be703c207940f184770216016c5a780850b7e133419384cb086e0a6424b427583c204540f28c0b01a2078c604810b00b62d3c10b80850b82171462f8c6702aa114c23b82750a92125a0f0cc0b015a03440c8867117f1045660580ad01a206445fc805b169e19bc60480cd178606b45f3805b169e302c05680d103222fe40d28bd708ea07940f1810b022a18d42df81dd099a321c0f041e5981602b4068819117f23024066805b169e009c016802f005600a45db8bc317e22e1c5b58be7028a0694179809b0b522f5c60383a5173a01b460a40d198120794068432783c6042c0568c0b03ba07a45eb829d88ea05ba0f0c1870c5a0c740f08b9c81a3016c5a78bf1005e0ca4056829d17f20344037806d17ae2e7423a8c37073503465f8829d17f2016c5a7802f0652078c08580ad064e2f0c22c839716d6026c1cd85bf021602b40688c0a87370ca41ccc1e302290e5e01980df1935034634580d103d22f5a193cbf1053a2fe402d8b4f005e3024066832903c6042c05681a5035a04545eb8be70b7e11d42668c870b6e05bc0b8831d173a07740f0c239074e078214ecc09066e30120f1cc0b181211dc056805b169e014402a805700b22e745eb8bf903d20c9c30841e180da314208ac10b00b602145a740e583d20342066c0ad01ca2fe460580ad022a016c5a780cd178600b408b8bd700ae042c66c8c0b015a045c5eb847500b62d3c02b810b173d04560568c0b065206445fc81151811064603885e4822b302c23b8b6c819b302c0668329181211dc230849a819b03345fc80ad01cb30243f78c04819b302c6048461019a0644066805b169e03945c3802b181211840f08c0b015a045c5eb810b02ca002c0278bf1022a30343f58250822b123c60540cd80b62d3c0728b870056302c056811717ae11d40f08be70c6a077408a801b0199045660580ad022e2f5c23a805b169e015c0728b870056042c04285bf190e0c741d384cd0c5a08e40f181e1022909461c9867481cb302460581e100b62d3c056811717ae015c085804b176a078c072829d0b7e0944042429d81ca302c056811717ae11d402d8b4f00ae042c2668c870c5a0c7411c83a702290946017802917e22dac04d8c64841716ec1ec41e183c230220f1cc0b015a045c5eb8b9d00b62d3c5f383a5180d078660580ad022e2f5c0388bf900da2e74004810b08c2059410a81e117ce061c11d860d18ce09c42a48c8c83c300242308165181606461488c8c821702b4605818b022e042c5eb411780de1912085c05b032a2d3a056c191024a2f9c056805b169e2dec029810b17ae045c2a78b9c822f045c0c840ad80b62d3c0568b4081c7025c0b680cb01fa16aa056c0ad16d6094460440ad981207940c88c0700b62d3c1cb8bf9065e042c5eb847505e2117c605847716f6036404b8029009a03a40a1805316622cd418783570936062c1dc85c10b7e173c2d584cd190e02bc056816f0c5a0c4418e82c503c2078c10583a901c60a721cbc45f0322302c23b804d066633841cb839907ce1814662807507810e660c8845f009a0ccc67083990c3a027c1bd836a85ff00ac19881d684ab085c0a84191980a2e1c02d8b4f03222f9c0858bd7032e00ac5bd805301ba077c03f8c090b7e1334339816d08ea08ec5fc8b9d066e2eb20c8cb870322302210ec46d182106460858bd700b62d3c12a8bc3032200ac5bd80530b6a042c5eb805b169e09545e18191181611dc0158b7b00a617042df8c2f099a0374339821d084a11d46068bf908ba158c60385df00b62d3c01581d7084e2fc212acb7b02162f5c02d8b4f01ba06540d684610056014c03f85c10b7e30bc2668673084a10bc23a8bf9180e09540708b9d00ea1814194833303ae2fc212ac5d900b62d3c015810b17ae050c5bd80530b56025c5b5804702ca085411480f10722303210ec19b08ae087403f85fd02a908660258bb4821730245bd810b17e2)))) (q (q (ReplayFast.packedGroup 6 0xbc509404d826613d402680cf0bf9013602e82b7055a1a2402e8005009a13d425f86710abe19cc3df8605046d157e15282ad0abd12fe25085fd056e0ab40f782a5097e19cc2afc47d030a069c17644bf8f8a1eac0ff879b092a0c362d287c684c7066c0cf8a80829b014c216860f04c6316c11b8082809b116c1f183f106ba0cf40a6830d097a12fc21f804d0a2113d602e89fe81cb158c2c1405d81ca01721d8c02d00522832072c00508b6128c3a780e508ee0fac1568499199e08b61d484c681cb0014251874f034e020615282ad05d90176002805d0a3a286c4fc8adf0052037c040822d151e00cc22c860304c60ec41cb83b900ae28f40728aaa87630ca419685e515e508b64fc80810e1a08b4237848109062f4c55580830b7e12840c4422d89461874116805301ca28f2116c46701120d5c040851d15be020c2e08c2f19121154591822d14ae19e4586422d809608b20c4c4cd085a28f208bc4f50b050206251818b032a066c0cf8aab151e2b140a3848308ce195c37d801108a1017600282b702620a9409981d318ca1c3402e86eb14362b7c01480df161a157c0c58195033e26b45558ac5164e120c08b8ccf049a28f411c8a7500a60ec404085c10b7e30bc0c48c250afa2c8c6258a568abf072425184670e1a037c01481450abe11fc514892d15e528a623f82f51876114429984c68abf2c3425183eb055a2c9c5148af30902157a514c059192e079a4d6c18b032a067c555822b158924b602c80df0052020c64885c3117b07743f5c61504091bae37587eb0009215e23b84c68fd70fac23b84a3055a157a375c477000a0a9415b81d308ce1bac24c81a509461d3e23b861c8dd70a94156875080bb001425182a5056e074c233870d026604c46328145055a27ac4fc847718b627bc4fa86eb004a1144025815b13be12641c7854900ba2794031874f0ea31584176474f93ea27bc2d78a0480bb15244fa89ef199e045c29289dd140a01742d746eb98b611dc099813118ca119c15282ad00221bac4f281a5199e0c4c24c827b05d91bae00889f513de11dc23383eb07e21d3c24c81650dd628141de83ad0dda064c14689e68dd727d44f583e307e215842ae89e7073a280c0c9838d0dd51d3e15282ad035a0bb2386c1330262319419485e5046e27bc4f5832b13e908de11b832d06622bba11bcad5065e2b6a06bc2b7055a04cc06b8c55046d1476232851c8e0f1284514462d894228ba2fec0dd01be281a2afc58d098d14761ae80888a1b04c4099874f0ea2009227cc465061d109e0988133089a32ea187c35d061d0ce61c685ae866b065c042416189f2160a0a8c13102661472026c4f90741001619a82a5056e076450f804d15c600144fe80410cea05840a88b05060f0d0c58d415182a22bdc06d87ad04ab0cac5884161800a27f459585e506722c120a8c4a11481001615282b703b20cd40268ae3004e287c0a88a9100962c6c5718151152205840028329065a181457b416188c2062c0ca819f02c22abc564847d0e0e333a002cae302a22a442308a5b060e17042df85c5185e17642668c6704a22cb4002825515ee0c2455781a508fa05842fe8ccf042a2b24199c23904dd0c260998475085a18b212aca5b15c60f8c1f88b11073e19e41c78b05066e24b40558856800b11840028057155e06940b08b11042a129a0a8c0df033600cc30182631636054457b8059065a020a0a8c19b0066180c13185d3077229043f78b04809b287c013804f0086013433a8a9113fa296c0cd815104aa0c1e5888c1b01360cbc5208af7160a1fbc58d4255833617042df8c5f190e054c12a842508ae2c6c5648b2d0ac62c44183842715ed0c1e02c832f03ce22f418e8b3305060e9c2af4151808627f406f804f1522066c0268a5b004e0c24183870d0b8216fc62f8c8702a6054412a8457042a2c6c5648b2d06662bdc2b18b1103ce143426a8b328e1b0ca40004709812e036c057470784f61262382c4a114791c06576832f15fd039609980e48df70acc1f8822b0bfa1372345c68b009e010c4f1468b93d601045414689894207ba19ac335165519d650f81cf152119ce33981df156119ce1fa83eb07c60fc452246718266035a32bc1310266195a337cc9d0105195e0b1814508760092329c13102661c1438380248c8b19140c6819b13c9191653f819513c518d6547818d1555187615b82ad09960dae25081ea866b0a9415b81d90c3a04c41f582ad0266287c5578635004a051421e844508962a440e7818d0dc6194c571833515ee1c241b58701062e1c3458d8497098e14a42c6436b828a287c15282b703b20fd41f186450e0a0dac19e833f036d191632286c6866b315c19a8333036d194e15282b703b205145488a1f039e1b1c1fa83e305f60db43828645814e1a5a31ac2a5056e076430e8aaf143e04cc17982f515c62bdc01a847500c6191454881cf08b206340a986350bf5191655782f515ee018c23a82f315c600d421d813302c6062c58d81af13fa037c19680830b7e18d626686730c5b05bc6728a408c3b0fd409883e30266051c01282f308760db450f861d1522058c0d28b1a8c3b073c38386c90c37029c34d4601826204cc37d86f900490d6620682d106b116be1d685af19b917f611481608bef02ac09c45f182ea0a0c0dc45b58292051c0f5422d845a) (ReplayFast.packedGroup 6 0x96c11d87bc81df12046484035806a27d206bc1c9024900d64f980d713ca00d40ee89ff13fa120c648403581ae279407789fd056e02fc15681ef007e05dc03989db00a200240808035024b073c1f389e2806b14744f5832b13c20ebc1f583f1062a0efc497803507760d22080c2b7017e0ab40f784a3007e06040bb807313c20ebc4ed8051002e002400c82a507c607240e9846702ca00d408b84b8806b0d5c1ae89eb006a0cac38485cd0ba2321c31b8663063903be01f807313c20ebc1f583f1062a0efc02687c281af02fc0b482ad056e07ac02ec9ff13f211dc64889fc809b013402e80db01ba276a02ec04d007e01744ed8a0700e201bc0368a15141e282c0ca80d71422286419783a481af022450c80a3875e0402044c02b024a282202ec04d01be277402680df13ea037c026803f00e227bc03789e508ea050c178806d13c2014400482b7054a0fac1f883af077e017409289df01c200c40448245140a035c5c886090c1e17642d5862b0142028c18e80ef10660ca4195838903b20e644f540d7809a062c32289f908c2023e2b08ce6811315f42f1860f02e207dc0b9405d81be01344f083af13ca11d44f9803f00a20adc15282ad0566279c12d823b0cfe214c30780a5014e18ac49289a1063a0764195835d13d5013601f806700d201ac032805d009a02241d781290246023c06d8a2d1456133c512408f9422283c2678a088113285406d8a3080bb282c06d8a26809b286406d8a3a807f013401f8093045900fe002804d00ba0c3c11682a5056e00fc0e9815b02a205740a28427011212bc22882f5035606bc0d1815907d60ab415983f1023a048c61f830504b60efc3a686d10dba1cf43a1850d01da0414523403f800a013402e830f045a04c4099803f028a01040d181af0356009404782f507d60ab415983f1023a0c1412d83bf0e061b4436e87430a1a02940828a0a811f0bd4187813102660c14353403f800a013402e830f045a04c4099836b007e1a2434b869b105500fe0478035009a0174002830f045a0dac0c58089007e11941ab8033039e17fc2e8870901ad11961fa83eb07c60fc4546832b151e316c1fb403f82620fc409986a70f5a00fc34481cf187e29243308a8c86d7023c0448357000a013402e830f045a062c06d836b0e0e18b401d84590e9e00ca1b5c08f01b60014026805d061e12845178a3b065628f462d8a3081af013402e8005061e128451d8a2f025204740918005009a017418783f1011230fc195836b071e11941828a3d0bca035a232c04d00ba08b415682b30352096c62d8a690e1a2aec550823b12450dae52b8a250fde2942047c005009a0174187822d1426283450c808f1432284c0c58129024628441928a08811f0cac50d8c5b14290226026822d011e0222182cadf11862bca044c1310266022421d843d00490226002804d045a0adc09882a502660dac0128449011206bc182408988ca04cc098836b004a0014026822d0c6a022430081a30c36073c547461b8d92186c3294601856e0ab40f686710ce61b3430080ab0e5118d60a88005009a08b415b82a503a6068c15b82ad163e12840f58c9088cb04cc098836b004a1124002804d045a0adc15284bd03a606bc50d436b800a0adc152814508960c12187c46500860cfc187422d809a08b437586ae845b08b450d82b7054a0514007814703a62a3c31a81cf06d51abe1168adf0f32286c02684a1147a036c15b8131054a0f8c1f8813302462c341cf8a57071e1abc0ff80250f5e01040e948c386562c323ccc22d1436128451e80db045a286c02682b702620a940998695004a01040e98799151d08b602e804d000a0adc15282ad08b60d0c24d847708fa05440f680410ce2074c339822d117628840e78a92845b2a4c0c68ab080bb0134002805d1612120c58081a9045a333a415c08f00491d3e31d8c88845b120c25183eb055a08b433e46578082195a344c68914251c361fa83eb07c60fc450a81cf07ed1bee51e81df15551bae098813305e6010c01244f5856e0ab427a4689839e2a0a02eca1700ba036c2508a3686d704c409986e30dca0092182c1d3097901762508aa5142e013415b8131054a0ab409981eb146e077c34f869d004a01040e98003039e1eaa026c04d16120014251804d160211dc26582b7055a0dac002804d00ba2c0415b82a5060a1a240e943058946116c1dd84bb060a3212072c2a507c6125c24d80e503651a26099813118ca0d1c310430585e611dc09882a507c604cc0a38c9f004a0c142fe84968cf32a4c565821914b903ae61785ab01d60bf230ec147034e157a302caff06622b622afc45b05660fc4251867d08a2158c2b084dc80bb013402e847b000a116c17a83f5056e04c415283e30266157c1b38b09094612f425c81d3028a0094228815b0cfa17f627685828abf318c02ecb01009b013402e8b1e82bf0cc4586414d833e2b12026c05d13fe12842fe82b700ba04cc09882a5009a074c63284bf07ea0fac1f183f102be11bc23e8ab1032a0534522415f89420adc02e82ad03de04cc09882a5009a074c632814507c60fc42af81850ce61814012815f00960e7c55881951056230c46480ed14b9181633986e9032a2ac22afc05d094217f415b82ad03de04cc09882a5009a074c0a2815b034a0094339869e89eb07b433844bf8052)) (q (ReplayFast.packedGroup 6 0x296c051818b034a0c84063caaf0b7e0bec26683088147001c1948b1b160a2c4419b8af7068627f402c807f14b600c4571838f01460fc41f1839f08c20a940b28229159202b459984d5017f30c428340ad8aa616ba051c5490aba16bc02d407f960a001c58d834313fa0cdc57b805900622b8c588846106520a941598b2d19ea18cc31e8c870b92079c599847900fe296c190818b02ca03c4119407f800e2c14588833715ee0d0c4fe832900622b8c5968cf50c66321c0f38b330c7a172431c8c59071a016401782191592156419a808507a62abc0c583af04b229e203ec1dd06dd00c65828007067a2c6a003c0c70146001c520807100ca0362003c0a3018e001c53c806700ea0362003c18115c6031c0048b05000e00c44fe802d00522a4450f846d03b500c600380ad014606045718b0500fa03ac4fe8a1f00620952003c18115c62c1400380eb0099001e00380c701162c140c08ae301d6287c04b8007031603ec05f80fd155e031c02883eb07e227f403c807f0b7e032c0ee8b2b0902035466283c10a52144458d407f818e014403f40ad818e01ac07e8af701f62abc1f582ad05660fc40948b11077e2b2412d83af04761f7a003c0c7015a27f40358af705e203f4557814303022b8c0288b0501d6287c04b812902462c445648a5b075e08ec00340ad81fa03ec06380bf00f601e40c08ae3163611ec056417b81962ee207ec0a3018e01dc03480d995ee0e444fe40a3818e028c03b8af705e201cc53c806f14820a144fe81cd03022b8c0288b0501d6287c01480d90772025c3c786a50f3e17040bd85ab01fa1f62051c28513fa07340c08ae3018e2c145578311148201c403680eb15ee29e450f802901462c42188caaf050a27f40e6818115c6031c0288b05062229e403a8af708ea03ac50f802901b20ee464c878f0b7e03241b7c4cd02dd0c461888aae86d7032c2df4311850a27f40e6818115c6031c0288b0501d6287c01480d90772025c2df8c1701950a160e680c700a20fac1f8806500d201ac0338a41155e2bdc53c8b11077e11d41d78311113a1fb432380c10c9507360c08ae3018e014458281cd13fa0194034806b00ce29045578af714f203ac5888123028611d450f851f14b507360c5818115c6031c58283eb055a0acc1f88b1b177a117c0e68a1f01b22e34520847d08f611e40368aaf15ee016c13283c714f20ecc122899e839b062c0c08ae3018e002458282a507d60ab422f8ce1171a127c23b84790b0e16443f885950fe50606063805100120734142806f00d229044fe80dd06d6066c0cf8b1b15222b24230818106250dae063828500d227f4017806f148203740e6805100120adc1528133010617046178c5f06d610946448b1b06ae188454881d502a602ec33a436b818e0a1403b8af700de29040e6806913fa03740178051010616fc643807314f20c445884285839a031c14289fd005e0dac55789fd15ee0bec588436b955e0a144fe81cd018e0adc1568071148207ac0ef80dd0f7d0bee0ca805108ea028c53c806d14820374337842c850b2abc0e680c7056e0fac15683f100ca01ac0338a4103d62bdc53c8b11077e077c1d7896684ab048c52d41cd839a27f41988b10813706540ef823b013632740b641cd818e01ac12a8af6818f031c58d40eb80920d7c65940c7960a04c4099836f18b60a1457b89fd05e201640e6818b000a2ef4571832d005e1284520837706ae037435280830d4e1df43c785c1008a031c0758a5a839b2c140e682fb15c6117c5c6847716550bee58283f507c60bec1b541cd960a0a144fe8c5b15ee0fac15683e307e22ef4571832d165611dc0e6849f09361174230858d165a2a44588839d0ac20e34564819d11bd0e461978b1086df2c1414289fd18b62bdc01f8bbd15c60cb425087e901ba2902142c3f507c60a146558a8906d70db41bb4285856e0a9409981af007e075401e80b4845b04c4099814700ee0092102c4590076326c0a94181805e08641148a5b165a181c12840cb82860f54266816f02da032c21780fd0b4d05ce0f680d282e329ec55880a31629059e1f582ad1899049660787848203065455540e585160bb206bc19f153100d64fe89ff13f200fc01a89dd00de2794072818b0326035c4f340e5894627e423b845b007e00d44ee806d13c201bc4f2807113de013400b8019056e0a941f1810101ae06b40e984bb01ca0ca426b8c7714090406251847708b601b44f0806f13ca0ab415989e704b608ec265879d036604040e4806d13c201c44f7806f13ca279c33f88bd0c15045e0ee82048203006400b84a300120a941f184bb022e059a078c5610931035e00b801908ee157a01ac9f9007e00d44f7807700ea0ab405f82b703d627940ef810102e2050c4f089db012e014400482a513fa035c22d812503a603c40b2417193c2279415682b313ce057612d819304762312078c21507c60fc410c822913ea277c1d08a0307220384018872d0c7e03c2092c36f0c8a22ea080c9fd006a27bc4fc8101066e27ca080c10113f2116c01a89ef08f6062c01f807713ca077c03a89e1055a02fc15b81eb009a01441528497024a279c0d68561050a074c5028245121904960ef89e1047605b43f5860a820327e401a89ef007e01dc4f281df00ea278415680bf056e07ac4ed804d0566073c4f181ad13ce) (q (ReplayFast.packedGroup 6 0x1fc0218009007e0124022804701e103fe22c85c680ff0fc4004847b002200141f581a70c2e187403f83c1187103c656c8a5300062afc1928afe81d7000403d8005154a01de23d8009007e011c22d83370cba125c14c81b2806700242e98001800200cc00283290852057c56f40018066010c0758adf005e0004555807715e603c4004810108ea015c041807d031216fa078c0f1006501de0198077001203c207ec3570cc501de17a8033026204cc03b8a8f028a011c012407780660004555804300ae03ac56f802f0202020c2e08c2f08b203c402280fd14ad000601980eb15be010c07f82f5045a01dc022804714ae2a3c22c810100022c342e08c2f05fd040606e870481ff00140998af301fe2a3c0e88047016903fe0758adf01e200240228a5701fe03746578a3c81ff116402c802f0086020c2e08c2f01fb075c58640f1800a02fc58040eb800a012406cc3631965035e05f80048197037451b40c783a202d2051c36106c62b62044c1d1017501f600484a080672c7c04480c700660014251803f00da01bc0448051009a010c5798a1b155629d4014847509ae020c59385bf00fa001a019c08900662bca047c2a507c601e663b83eb055a1632019c03f00a201340218a1b147a00a405180830b7e13340198a7500e62aac23a842c806728f450d803f009a00cc044807b01f601e4002800901462c7c24184a300a2119c00b8019011e07240b180af82ee132a047c0050946025c0148043054a0f8c04185c10b7e173c64380af0c5e0d5c5938c77097100ce044803f00a2013402182b7055a32841d880c7010617042df8c8715e60bc401981eb00e605dc5478a1b147a29d40a08397039e025c2d5842510e603fc18e4033811e00fc03d81b702fa01cc026805100860ec40028089018e020c2df8c870b82317c00b8a8f143629d401983970c5e2b7c22b8b1f164e18c459140c795e6028e1978b0c811f013402187a10f161e6c0648a3c811300fc03b807100ea01440268a3d0086286c53a8aab0df600a404b817a80ab28dc5368a17154a0154014809703be0daa02ac08307720222021c005031601540218101011e017c01f807703160154021808f08ce017c01f800902c607240a681650452089c080806f00a2013452b8a1b147a00ac04b8467054a0f8c58f8b010946160c25c835706ba02bc11b85cf18b9023e0cd8a8e8087015402189f880ab062c22d8055028a017c01f8019014611e404784a304ae19f2047c18b00aa017c0218035011e067c565408f8146062c22d808e8147031c021818b00aa017c01a803f00e6047c05140c78316015402f803f00860adc15680c708f611f423b817300f1031e02a818b00be00fc004845b02ca031c1488498818f062c22d805500be00fc00481650032010c01a8145056e0ab415983f104be0f14051806f030607bc251845109e21372051c19501ad017e023805e80ab010c0c5864508fa01544f1819913ce185c051867d13fd028e021819913ce27842b185611406281402189f5031619744f98329066e0cf44f789eb00c218bc01d85b080ab010c322847d03160fd41f583e307e2066c131861714c2015405185490ac615845468a95152e19741948003066e0cf41fb83391505028e33e8a9280ff0adc15684d3063608aa02fc46703a2058a021c11d0246031c021812903160fac1f8805f01b20d0419d83bf00fe03ac0658069031600fc0cc80a314c103ae034818b07ea0fac1f183f1007e066405183f6819701a40c580cb007e06640518a8c819704cc0988069028e00941d782030d6101fe1f583f1077e032c0c983f107c60e7c098813314962a9c550807f153903660c581290086017c1f583f10cca0254032806b077e032c0c98aa715420ebc22d818b056e0ab40f5819914fe058c0e8804d03f21f0a065c19314c5017e02f8ac1149a299409883eb07c60fc4099834106760e7c55b83bf157601fe1c783af0eba1d6c046802480bf299456083eb07e2025403583bf15760ebc02f830f157d017e5608a4d07c60fc41cf8ab7071e0cac4d540438252062c02180d9019629945268ab715322b0402f838f012201fc32e849f157611e42a4832b0b5e2b4206cc45b08fa024424d40cb87e20f8c021839f007a0a941598129008208bc03d818b07ea0fac156825b01962a345308a4914fe1a2c1c7823b012201fc4ce832b07ed032e1f883e3073e05040c78a6314962a745078217154e0e3c4c687cf108e224c08180a105dd031e09480c7007a01040218027054a0acc1178a7514ae2b145478a1b01c2085c56f845914ae0f8c1f8839f161a129c1c785b30f9e211c30180a502ad031e0948ac50316031c0c98aaa818f04c4099814700d21bac012803f05ea02fc1a28094817f0d8465940a383a2195a03fc45b0d3100c609881330892112c012400788fe132a002cb05000e001418389fc800b2c4403f8af700b200c45718005152200ec00383290146066c04240a3800e01ec03f803106922bdc57180051522116401d8329054a0f8c2e085bf185e321c67a830103ce2cb41c48b3308ba13542ae80be80ff001c58283371635001603f8009008e001203fc03115c6001c1948b0516360d0c19b89fd16222bdc017805900fe028c625818b034a031c04240a3960a001c58d834313fa0cdc57b805900622b8c0178b110652) (ReplayFast.packedGroup 6 0x35a071c935018621f2070c21109b902be29c80ae80df07b403781ee81b3041409e40d798421a0415e406f80de333a066c0c1027d032e15e8c21038a1142063c1c1059e000411181d2817f030c20e813e8177131422840af8a6a1142051c41b027d026e26183528133041420d813c812f03dc1d1408f86060e8a044c5250a5e1142040c159037501fe1678240807300e40eb405d858a017201ec2d1007900d6163803480fb018c14e407b866233d203bc03904a10186030862e80eb013c0834073835e033202ec4070bed01560ba8cbc80a710142db402d880e00b2028c4ff074101361da813c80930b9408a404589fe0d5201ec4fb0b0100d62048138806712dc2c2402d814e04e2002c52704a50006000802d13e6000401689f9000a00cc15b82ad008a07bc0f5803d000200b401a836113ea010c152807f177a316c1dd89e313d627bc0e4803b06562e2c1c68a030bc20bb2022c001005a017201ec02d000200d40028009017d00ce000802d006a00142508009017e000401689f280630a4c0d9402d806200fc01e8005011200b41948cb306c604cc05a81c906ae02fc0218ad90066000a018c08d005b010c018803f009a0ab403482b700ca07ac022802d0df50116045879a805b00c401f806b07d60fc403383bf055a01a415b806503d601340218005009219cc01681af0f3500b601f806b00ca0ab403482b703d60134339802d0f7e1f0c3e083170e1900c601e8005017e0224214803102a201ac0018045060a11dc5844045826602d40e48cb306ae010c0198ad88063001401e842901120114018809500a20bd41168129036901466598005026602d40e483570112010c1828a8f15be00ce22c8032806300f46598005026602d425780bf00d201940188b08808b001401e8cb3026602d425a849b0362020201ec009007a00fa019c03b008900b602682b7054a1eac3cd81af03a5009e01d845902a500060028001004e00b4028823700661c02028c0270002001415b82ad05ea08b4029803f00e207ac0478b0905ea009c1168005000200b40198051153a0cc45534051800200b417a8027045a014c01f807500e2001415682b703d6023c019807b08b611ec1948497148601441f583f100aa15841e08cc480ab01541988ae680ab29c404d8ac080a700b41948005085218140028027017d00b601380050002010c15b8131055a04cc016807b00a60bd411683370fde07ac07786730e4a00940288075017e0ab415b81eb0ce61c8c393804d010617042df84cd07aa0fd41f583e307e228845588a4501c629ea029c0050002009c016807b006601cc22d804315aa035c01f804d0032005c02880830b8216fc61784cd00a601bc5508af9094611dc26384cb00fa077425c80fd02dd014e03980050002009c01680d700ee2be2016c073005a2bb2018c2b7055a320a016c055012e32bc17a8027045a00b402b8053145500b615682f5004e08b415b81eb026604c404b8025028a00c402a8001000a10ac23d8043099600b204bc001000a0bd4013822d056e0ab403881eb1612023e23d8c90805b032c0998a9315ce00b410280830392170405d8c2f174d0156021802700e600fc026805100322bb450b822d00ea01c40148aa514da015451b809b157d01ce000808f00e600a4002802700f6285a047c005004e01cc016802f011e0364541408f800a009c044c133018d01ee016802f026600cc25f8a8306c20222039c027000a01cc05f807b161101fe0d2805e80f701cc002800108b6128c03d84b909760d840e481d1000600141b1836108ee128c26581dd011e07a4065807e811f00141b0835700b2010c55280a3053a30645d2407b800a01cc013807a80ff0164021820515b101ee09980b7096e02d203cc019194d01ce0028001007e006400b8073094611dc03c807a80fb128c047407b800a0004039845b08ee128c02c8043009a020c2e186150976072408b84ca80ef11dc25182b7055a320c01f801708b611dc00c84a308a20acc1f880770cfa01ec26e84f109da0c4c65084ba80f7005c22d847700320d2a03bc477094602bc01f407380b2010c02680830b8a319c2df84cd0b8200fc1788027000a000422d83f5056e0fac15683e307e201ec0f7807708fa01cc03e8425086228845228a7b072e025c54985ab034a0c4c0708183042a0ccc33c407d80b2020c2df8c87063a29ec1d78b1480f700fc037806d02e101de55886730539012600b801908b6128c23b8451092e131c1f582ad18f50116644863b02a500ce19e84f8804f002401f8047008a012401380010086001415b82ad006601fc23e807b00ee01f40f78185034e026402c8acb01e22b9c0758a9281e3002401f804514b903ae07f8ccb0c05026656a8a51150a28c455d845901ba026203dc00100fe11f4004803f000a116c251807a80ff03ac004803f000a000422d807f156103ae0198009007e01240008043000a05a402b823701d613d433980f10b7e13340b7847515f103c6013808481d7002401f845b00ff128c23b807b80fe128c007801100f30a941f18079098d01de004803f00920ca403b8ad9065a2bb203bc36106ed00ce004803f000201ec002803302d201dc022804915b2294c024860500ae011c013804306421704617800317822bfa03fc4b9016612ea019c0010012316c000803301d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1574248846108b604d40a0819d061e040440c83d1079a202c409810d0a621f5413487e48203078c2ae85610922118422d813502820c3c40c81010b3a2082080c52b0fca063c13481010fa9078e1018134831f0dec0c7419d861e080c3f8418f80062d2c0ce8be082831584230845b026a05042d181ff00361eca0a0c2cb031d04d624981350b46006c3d341358aba116c2498491026a0c3c470890102820f3447e85290b3a24220a0c37517f904d624984910aba116c18788e108be24040f1814111ee102c1d1839d01d20fb41bf836d11fa027c2088831041e04d4188c64f08450506187883112020fec47081e311e20dec209836918022fb4211809f0726050433441e3879a0f4447e88f70816078a187c2cd0b010836106827917110bbe20083fb0f020bbc2d281610f090c26174858a860f12ac1a94137858204da0b1c40702c50a0616982808137071c04d430583ba0c9a16ec0fb150d04ce16b82dd12c90436148813281e703cc08640fd882a105c20888b081bb030407e40db81ba036c59e43018912114217fc8af079222aa17dc8e307a223e2158c2b116e90b9e0a282e685e31a5c0f8869c85df0ffc200878685cf05240ea410d870e043216dc40107fa0fec42d42c3828a0b0a107c3ff080220c2086c20f02190b461ff840107fa217a065c2cf01950b1e1ff840107f6218a161c147036501ae03582b780820252159c5f302790ac606e8b4a834b1e941e787a881df069407742ad846a33ec04c4261881a31e42c1403389ca00ca0bfc20902a5043e087817f04c1092e15e824b03d50a762358508850b0a142ab855b16f10a165b7855516e109f613e82890425002e0058009019d0a0625984f70b0106d60da81b30126125a131c2e3059a057c22e845b0b01088616b82690412088212fc27f05d9095e26d821284ab0b5c110420589fe2e220edc2e102f9006e101801a819b0b6c06641c9989e07920c8c19107b216020dfc4770acd061616f820482c30b340b0415b890a13620a9c1bd057e16b208bc2c30af102ce0ad80b2817f045c05f415185a617f2098c01d002e076a01ac467097100ce16081c90469006e00d803502360b2c0a88033026220b446988ed11ce0b0420380a701d600b20a8c15302a223fc2cf890082a3054c01a82cb052e05420a9c01b006a04c616581be816702cc0e940f185c608b200dc01b01e200d409889028037054c078801b006a0b4c170818502fb0a5c176401b82a603c401a890105c20b2c2c982ed052e23fa006c01b001a02da0a9c0f1006a04c6165825081e3095407881fb02f903c607881fb108103c608d80f103f62562078c03502a607ec44482dd02620b0416980f1046a12dc2c38974826304c42f3425583f62612129c2d30065081614082ec82c310340b041c981da0812075c0eb0bd90566194837a822b103c0ac4035822a00d416681c904a30b8461e423785c208b614a82ec837f0a4c0c1417b859a160a0acc4b109ee15fa071c40f0b0a160c25584b10d0d036616f827d05d9028623d8450806b00d41008948806b00d41008834806b08044a38115040221f40bd892702b20ba40ee811b1232082416b87150e220b1c204812d0ad616a462980e3126a036449f85f50bf217a434285ad0b7600d4050837106e615e41a7831909ce06fa0bdc201045a04540ba827d02b2251c16f852b0cb50456100817a80ab045402a41cb83960422116c8bf10ee08b4480882d081216dc2f38c1304fe08dc46d424988c205920dfc4e1037d011e0238164848f13f427780ba845b08b416581c8848313f42b44237839a23b211ac2c1080a03b409b409985ae0262116c20302a30bb41718150845711e42a34223809e2df210fc5eb0c32087a110c1050836091c1a8813c840b30a4110415182a224020fcc01d001e02da05dc4c3017507be00f80110169046e145811a83d30dfc0f0c303187d076e06785b483af0dfc20583030739046e08d81d18592310a0e6c2d7017d07261018201117d06ee0f781eb0906333a0dbc2d10735069e17383a8834b08bc2358232823707ec08d82011221054e0fd81528337121429f417b83f624420acc5951295054e0a9898282870fbc1f0839e809b14641be841b0099046e167817b0512310c167814302f60a24176815905120b3c15482ab05be08bc35480330236048c0d9418f83c20bb20bdc28b059e310c0bd41898886112426341858b3223fa0c1c2e305d906061678503096616020bec599130105ee10181fb1195058e05381348287058c170816305c6050a08dc11b0026311c091847d037503861c2852309e203820bbc123045d050e0a181fb02a505ce1f883eb077d058e145816282e304740d94163859e0bb20afc499191a11e42c541578b2a1daa0a9c595130905462ca890282870a2c0a18901059e0bb417081f71305050e16782ed05aa050a0a6c3510491050e4598159059e0bb415482ab05c60b8411786a913ae260c074809f019a21ac2fa80f70bd227342028134828317a409a413389fe03dc11a40d9927e106c06c4131982602fc4b7411799f600b208ac11d0be10446088831f0785041e1ee83ed06d9040e2ba81c50579033620f80cc8203048c11a40fd85b204fa051c0c105b2028a078c841005a25aa077c507046503ae314835a81b3249c49f80d910f9035e15882a3056e) (ReplayFast.packedGroup 6 0x31241af835d03b10166014802f04460a9c15a8b8880a3014424f404b877e110201ccabd055e0ad423c847d15fa016c551402f805e00e457a85750ae2215c57d40398aea15cc0a282f500da0c4a01ac57505720abc2b884c701aa120c0f5402f805e05742ba856f006a2c1a017c059009600bc18a806500520fa41f083ef15c2017c1ce8b25071a237c1a4803900d204641df8a77075e23ca034cac7164a0a9c15a8a590466086c467405f805e2b8402c804b062a01940148c4b0106050c52c838f11be01e41a44059809600bc03280290ae615bc0348ae113f6016402f807b08d6312c0a18a590a1e0e3c114812b0b5e2b1c594819704b22ab203dc05f005e2b8403489fb009601940148b25071a01ec3198639190e31640f3818f165229dc12c81951559017e0178ae100960c54034834900ca0f842b783ef0a92020c1ce8b25091e15641c6854b13222b1c594822700be2962041c46b02dd01a6025802f00ca00a4034846b189605bc03cc54915c229641c7811d14ee0ebc5ae842501a101de1d68c2b015901a6025802f00ca0f841f7839d15c22c9401c8325158e156422a83af01a2048c52c4039871a115418a806507d215bc1f7812714b200e431c85db18b204841df8a77075e19ec27584e31395017e57080770c66321c02f806188fe2c8202fc5730ae214f429f83a7049e0554556405b84ba065c46b404b805e2c3a020c04b176500be0b6804108c20c5403280290aea15cc1f482af07c215c415a83ef028a016c28983bd00f205bc1ce802f15ba2c5c02f8a5504322b0c2a6819f120e23ec378851b08a2237423e825c80bf11c402c8571072601dc3198c8700c20c74539805f11f2145447a402f82da016c020807907d20c541f78513077a019401483ad03ce19043218c2f18b201a4017854b00f6127455c8219149d00be014804100b60fa418a816d07de144c1de807908c205bc1d6806903ce1904617806515d22b3c0178219071e297a034c553033e23ea017c02f05fa02841ab806880f3118401485750ae60514245845100220924146833a80bf06540cf8aa90c2e2b0a02dc16d0082118403280290aea15cc15382af028a016c245845100f20044124805f0ea22baa02fc2a7055e00bc3a882150a92016402f8ccf047209ec569819f04e2021c042405f85720abc55a81950d2a0cdc0fd81ed0dd1016e020846100ca00a40b7819b005e339c02d8b191676017c03d8a2302f218f406f8ab50b92020a0cdc3150ae60fa42b883ef15d611e42438a9f032a0d02050c3ef07c20e741f48315077a2cbc5728b130142016a0b7c0290ae615bc62581430a0d05b60148461047e0104032802905720abc31081ed156606543cf81fb118d010601480410aea15c442b8a00808301041a18249012a019c1f483150052118411f83ef093e078c3108291078e066a050c38d0a960eb44e440698aea15bc25c406580ca02841948069043a06aa0aec02907e60f841b3805f06c901a60ae80690052012c07b824882bb01a41948029093e0194050802900a2088c0d5405187c20fbc028406980ca02844fd834f15e90196157816d00ca019c0348019014215d415c8573056a05140ae8a33154629ac57a846108a207ac23c81df04ca2bf412289610f7a030c443415d82da01941f4806700d2028401483ef02de057423c8477078e04a40cdca7d15662b3459c819307660b720aec2af057207ac51f8aad03be04a453b8aad055e0ad40ae8ac682df05b400c85750ae60514190845108c22b841958b0e82db0ca401482b681430ca401480a100d605b2050c06d01422b841f482f5028a0f842ba83f3057611b40ad8b2900ae2ab40148329043a17bc111816f03362c920b7c215045205ba0cdc21507de137c191822702df0cd4563416d80da27ea050c02900da0c6c4fd832900d501b60a284610141015e2ba857305ea0c02014c02903420cea015c5730ae2066a014c33b035a068c0c5814513f62ab414c8319005605b4179804f064211bc240847f15ea2ca426b8a7700da183c2168a3f0052015a036c62b051d015e02b85750ae201b4594847302de0774268848115ea336c147c1e7161d01b62ba85730ae211fc61184d1047201b20b6c33b035a2b8418c8299034627ec0c5828f005e2ab402b85730ade0a741998b2480db07740b6402b867606b4590402980da00a40158a1d0a8a296218cc33b035a068c4fd8327067606b41a8831915e90d460d681a3069e27ea14cc29906750d062b985710a7a14fc1d3823906810d3e1978b0e86970a9c17643418992055219dc2a7055e0bb2050c5750ae60bd4050433988f606e219bc57103110cd62a88540866702142e08b0f185e01ea193cae106370cc458741ab835627dc578832d15b906ae0d589ed065e2b5a0d5c32b066227c20d1c11d035e068c55681ab158e29dc0c5831b15ea11d40918b0f076e2962192c11d14ed018e55e806315350c862ba8573028a0bcc2368450863706bc17a85750ae60514189c31308a2119c58e431985ea15d42b9814508da1144189c4811641083e2ae8cbe83c7127c08084790935067611d873a831f0ebc1e9408380ae0654041415588ea32920a0cbdd06562f6a09ac61f02a904062b0845b02022f8c0f1855d0922116c09a8141033a0c3c0c788130a5220842ce8818831f0f3440c410183c6)) (q (ReplayFast.packedGroup 6 0x168c3894143889610f425d4141842e067209ec001057904d625b82d305cd016e0a3814b00b504ae007801d016a094c0fc41278cda197c5d84121829605143a382310e7504660fe81f70df20b8409840ff8dc6029436240e387be12a206fc0510bb9036e06d8b3f01be2d42009c013001202da026c3cb0099035e20c831706e503460e38306819f149c26283088197117461940bb804e1632057c5370a660092050c41701b901ae20280ed00d5024600d86b2811b0244046802281130b4c0a88281186212b4012402788fe30c4251802680f314ac6364077882e0acc21140118022032a039c01104c101be00880e280db004405d40598022091a02bc01101ad014600880ae800b0044002404b80220222020c011195900ae0088c78804f004463b402580221142011c0110049007e1f4857107de00ac025401984f211a2008c01f0032033c00886ab024e009c620814100ae2ddc09a8378802300440208057002203440fd80788023015c028805700da04ac01381270032004400f8253016e033c3ac8379004632e402c406d8b4a015a02cc06d00ad010601382cb030a049c22182e1038208dc03740278082015c03b8041004e015c10180a08083016414b82cd1886015c06880270082080c2ce86c080831b9434a81f30dd100e63248199031a2f1a013c02700ae0b8c028803900820dea013c073004e0b34116402780e6010402b80d1004d01ce149805705da0b3409540518b4a16743b9404f85c6162a01cc1210072015c2ce811880730bcc17a83450072015c027849501a20bcc17a834700e6000c224843b097a0be40b08453007a0c3c1ed855d00a20ef409e83c917f9013e17982f501fe0d1a01cc0570072013a014c2b9005105060a0869f01861b5a0a0c0c9018a1a4209ec6ed0e7e053c387406585920192013c0270eaa165c3ab40c78826108a050c5a50de100e6068812a804707041748571089210ec0118011089a0b2c01c81d903a60af425c80a104fa031c0b2413584a6168c35e412b8b4616943b7402980520752093c2f30256046417a8127068e062406880fe824f049c0c4837900ae03442d185a50ede094c1008718825711242218589098d0466013875701a20462093c0570312034403b4121889210ec17b82f303de0d9c1b4840f0975046602b80270b4a1d4a07fc44308760bd417983450126126203dc2c900f502b614b80ac81df0f24188823481a30a5c17180a100b102b617180a1859a0bb202cc059004e1d5402086f504061af204bc6290cd5021e03e8622810b05c412d4083818a079203ec5f3084501ee14682ec80f3167439c40778b4a1ae2036c5a50e6501ae11a8275072901a609e8cfb0469019e17185a880cb09dc3414063881e06da030c20904d6146412a405f8a2e09b40b58bc880b70b7c12d40598b46015e00d86b4807f144c110403b89fe025a01cc019002232cc01f402782b2009a01bc2e11925009e01382f5006e00ec1958bf4806f009c01c82f505e600dc1958057035e06a40d88003179e05040c5832b05ea0474091855b172e2e0c11d80ff0c3e09ca01bc05705ea0bcc02c8039031606bc0d481b100062f2c5ec803705ea0bcc08e8123172614145bf403785e60bd402c8039036206a45e581af0006062c17a82f3084a2f6408e812317262dfc11d8037042e04d4137405980720bcc02b81a9179a11d401382f505e600e402b81b1028206a45e6818b023a048c5ca83b7170100ee1798bee804f0bcc0ac8bed00b2056402b803917f606c45f081af00060ca4221843b092e15240d48bd50076062c01381f500fa18243068c5f18ce2e84600855d180608f413940278316009c2fd84cd030e04745cd405980720bd402b805917a206a45fb405985ea00e402c812917bd016602c805700720bd45d882f317d6062c08e812317322e1411d80ff042e187c137405980720bd402b81af17ed015e01c83290032004404a404f809e055c3b3404f8b3a168c3bb4039865200e41bd804e80a31d7c2ce876080730ca41bd8038809f2d2c17a82f317da0cb45f9403980720bd41798b4706562d2201cc331007101161c5861280830bd4179849501260d2201cc2f505e60cbc5f4402f886a10fc25e402980522c0c014802f064211dc5854029805200bc111846d0ae615bc0208c4b0452016401c85490a0e0114028805e808b00bc020803900b200a41118229067a017a01cc029005e088c03283e10ade15c41f78039067e0874022805a8073013c014802f044601041148215064211b417980650aea0fcc15d83e907c20514030803900da015c0ad89fb155a1504594403993e22bd419e803880c3013c014802f044601041148c4b042a0c842b982a70ade0ad4031821d01de0cf40308c69155901864fd854100c1018e0278059005200bc111804118960c8410a8065071213fc031833d14b201dc030c0611651018e032856f0ae2016a027c059005200bc111804104520c84032804f13d22b1c036847908fa0cf401c8ad300c608741c485ae809f0164014802f04460104114832108de013c032833f00d6025410e8abd00ce0e245ae8a6680bf156c5634059805e01641ae8b1280b300bc02c85ee80b726bc4db85971369016619e8b0e808300a4017846d07c20fbc02c804107420874624833d06ba2c7202cc02f005201d415c82a700b2) (q (ReplayFast.packedGroup 6 0xb2c14b82ed0556019c069837901aa038c070852d091a122c23d847d0786047408182b10b3a0bea070c28100a20f7c08984ed0af605fa060c18b018203820c5c8a9018a22320b1c06702c5040e081819f031500a62b981790051044e2c081130ac9038e14085670cb214b404a814b00a20714071418f83820b2c1218c1e80fb105c03e80a0831b168c4d4418b83262d0a0c4c5a30b3a274a0b1c5a30b3a07ec4c5412d8b3a22b207bc0950acd03860618972812316744ca404581c213ec022852d012102f607b81e8808b052c01e402d880204b4209802d014e0d340b1829b008a02f20c3c99913a208d4437418588c2125a020c59d1019005e02080b1002d060e0e281d880bf15c40e0805e82072d140ca8bc480b314cc2b881830426040c02c4183886a10e421b8213190105fe254801c82f312d4257801c8083010400b41778916124400e41138a46052a020c04101390066089801882e30fec1fe889e82df16943c2416d8b46169440e416b8b4a1e4a0b2c5a30b4a22d20adc59d0b4622e20acc59d0b4620820abc2df04bd05560aa815702aa048409a825305c631140ad810d051609fc0ac820311b2239443a88d111d60b5c0aec2c1017d056e0aa81210b4a07ec4bd41598b4a219a0aac135059a076c090815903f605520acc0ad0269055e2d2859d13a905562ce897e804b00942b24005850200120a9c00506110546140805102a2010c2938308829712cc256801c8107104c0414135824204d40a582011285052e09a812102960b2c101825111f9052e0fd897c82930464002414783f608044874139858204e20a2c013195d050620b814082870a2c0e841418826229209eccfb0b9504d60958120822f100c2748116826316744a240c9883a0322090c80f027a04c440a82e30242204c09a82d302f9032606481c90c4504d63d8880f026a04f62d28810826b048440982cd03ea1f0c11b81ff0f4904c62ce880e8243168c40740f1851a074206fc297030502de166804c815f1034011857e812b14b4291801c805710342c1857f054212c4255802b00da18940214033841209ac019409185221592046c2c91945022620a8417115901ce17182cd081e01ca03ac0751366168c4dc40758b3a16544d8400f801e0482039c00f00e901be007809480db003c06f406b801e023202cc00f015d009e007802680a3003c044404d801e01ca025c00f00dd010e007806c8073003c02c402b801e0142002c00f00090096007804a8047003c015401d801e009200bc023001f013400b82cb001e010c0358090801f00e400b8445087a051c0078145003a04c41658293016e06d409a80f1012100e60268017059600040358038826305240a28cd7002d024604885a30b3a1dd2095c5a300350486166806e81db1014076839482330404120402185ae0082086c2cb1885042622e820e80af0aac02b4029854e00a207fc2e5049503e60c58304819b0a4410240578572015a05dc5a5105d02d62ce8906812b108416682e300eb02ec2dc403b821a01d401d406b8292052c2b882e30579017e17482bc809b04ac026405b858200b2026c149028a0b340e9801680630df40354021820a013200bc14b028a005c14f802100620a341178095002e0b8402d811905e1016e37380cd0dc500c600b82e105c600c4010828b002e113c17182df088a14fc02d82e1028e02d407f80f90e2e017c37140ff828e051439886e70a2e09b45e4818d175503e60f880cd83e61a4a05ac2c30042051400b829f029605da02dc02100b6005a04ac1230585016e16f82e30e96085414f805b0a920a3409087490b2e1d1202dc2df05c604c43a540218042005c17185950b461da2010c01700420b8436a86d30db206f415f82df0db60b5410482e30dc215b434786df0d8604b42ea85ca8043005c17082e3004200c638e873703e61afa010c017025e0b7c16a802100b602540988031019a1adc2cd86b2806308242b685f502a600c202dc12f0042005c16f809500b61bfc0f986a2812b042437e405b8ada04bc00b82d50412016c2fa80cd0d761a5c0b080950d59016e00b82df05aa04f40a9816100b5008600b82e1003a15b416f82d5001e00840a286f90e6a1c7c390869d057e08240a081610e5603e436580b500a6029407680fe82830b84398859b0e5d04f63a4871b02fe1d02098c7470b361d12084c1f30d4103fe2f381cb16a50256104812f057e15b40de8153021217d42f380cd046a1a3202dc01705c20b8c38e86fd0da61be438586c7046a179c60980cd0d2d00c638b859b0e25005e01880170ae2025402d87630b261da204ac017006215bc2b887750eda166c3b2405b8b42165c3b84031802e15bc2b880310e361c742cb87128063005c2b7857100621dd42ce87648063005c018829500b615c42ca81fd0d7d016e2b7857100731bcc37b85970ddd00c61a580178292052c00b82cd0279005e00b86bb0b461aca00bc0011842005c0188119007100c60a38145006100e637181f302621b9a00bc2c9028e05140a182eb002e00e410086e2802f003c00b8095003a02d41a18123023a016c08c80ff028e05140018b6116ca2d640a08b548287003c00e80b50592051c0a5814502860bac08e8123010a05545af8b6316ce2d6c0a08b5682ab051c0a28155039e02945d18ba9171e08ec36741558e36) (ReplayFast.packedGroup 6 0x7fc3da4013880208d409c85a5101200ac025400b861a169409440098016059400a84170026043413f8145017e002404c401382da059400a84170306028405f80099826199c2fa85e902da0854200800900b608d41e683cf02fe016409285a31379002e05f807102da059417182150b96179c60980a1030606140b1825105260a84151800b028a07342d28110801705d4024801300aa002c2a7418583fa05b2088c5a3138904264d181cd1385021e0848111082e01841e78851010e213a084c41701ba17d42f48401014604e402d893300c20422026c20905ae0132036c3cd00d905ce2d28896811716740454167843e04da0aac5a30b3a266a0a9c5a5109105462d28824827b168c44c4031879200c2099c8391096053c418408787fa021a091c3fb0245009e152802681630854099409d81620272092c303026e04e4074809f024a023c231802e824b023c0f083810a11041e2d1899281ef0b3400781150b0a12ac24580f680d3105c034410190c60f2443440ed87ae03b2054c59d1135012e0548124805f041c61f4023898a130c025802305420e8c312830b0085007e0db83e307b6018c01e84fb0ade15942b48101077616e401784bd088e129400f8546814704f405140198a6200620a6c8c1105e172c3d44109814e042202cc5a500b105162d285a3134905062088140823b047400440e78592039a09fc5a510f104ce00b80e103f60482070c017000204cc0fd80e08267019c00085a503f604a60fa87b4822307cc41b40e18b3a07d43dc407f8b3a01fa06ac59d0b4a26fa066c5a301c102fe2d180cc80a31674441402d81d2078200bc017017e255c0168885082e168c2ce895d12be05844aa883d02520f243dd84230cce19a460985e90132172c4a98051121502fe016801700ce16744af404587920352016c0170b4a256a00bc02d017e04442ce813f0802005c446898b007a05841408045095a25e44bf80250f960f244b28105026504fe2ce884482470f4421141118aee032a00bc0170b3a080448b40d985ae03560828076817f00b4171807a805b03540c1802d01820d642d288430f8e25dc1e4897b002a14ec210891312c601cc16282d712da02fc4b8402d882e03641ac84010b4a1f1c4bb84230cce19a42f486270246094c088802d12e104a620083fb107d048e42185cb1225047632785ca822716942d1899681af168c42540858b3a0212068c59d109903362d2886c81370b3c04d409d83860272057c3c90845026e14884ff019a08342b48565042208aa036c0c70c9a035a013c3e307d6009c0b3404d820a053404c402b809a00ac25584b109e6010c036404d813600ac0578501098a01b2025c4c3098a013200ec2e9022a044c02582a1023a010c068801c823b13b46394113887e13140a94027804e1632012c4fb050e0092075c50b0a560a1c01c8564800b0ba40a883db0a861634261800480a3069c295850b050e0f6c0df805081570eac2eb405d880e02ac075805c822316944b641098fb6029449041038b3a1e22046c59d011903fe2ce85a3138d03d640080610fb903ce0a7877881b7036c0c240e78512310a071c59d0319024e2ce80928167167405940478b3a011a070c59d10e1036e2c4859b031503662d2884281ab169444540cb8b3a168c4c540c18b4a16744c440bd8b4a21fa059c5a5129d024e0958950811b1694437408b8b4a269a042c5a5133101fe2d189c080e3168c2d2894c808f16942d189d8806b0b440b082da803f0b7c046401580020552009c28301090026200842280030b2c00082e105da050c1288157052e002400f801480130b840e0803503760024009818e801b01fc3e540018002003403882cb08420b8c2c68c4d08fe001c21b81c505da3244165828b0226011c0ea408190021ff43ee877f00661f3201bc59d006d01fe40286230f2d01c60008c4505c60036006825302b100de2d2881e801b005c2ce800c805316743cb40178b3a1f2a006c8050f2e03243fd4001801a03840008017002a050c00fc01f00e2002c657818e803f043408f82cb02ae050c17081c10786007c42e807e802b043417081c10596310401b8483049a00a40a18157037619541e1801500ff095c0b982bc8003003408680170252000401ac00b028a050c0c74001801a31041bc80db002e043400082e103820b2c01a80ff002606ea00bc2cb04a2003600b800d04a603840b181f70305005e006825301c20b2c04582930126034c17682a905560b5417180b302ca030420b813f0bea17a406a80f300fe020405e80170196044206ac25301aa075c0f4830301ea005c18f811102120d2206ac4c1050a038a045c2cb01b2003412980e10526034c17682a905560b8c059808b01a60dec06a8075020603045a68b73065e2ffa045c11d0246022c0738016801b003421980d306f2061a0c5c59d116d061e0608b76826701f40998076830716940c140c18b3a03020c2c5a5116d0036069800c80b3168c4da400d859600340948058801b0b2c0ab80d505c60bb4145800c80b30bb417180d4801b000416580d506f21084171858d01b6003402c40818512020205ac5a5016905fe2d2817e800f0354003858e8307168c4c3417f8b46273a0b1c5a50b462412089cc910306132a081c611067206e40c281b281c716740c340e18596076c0b1816104a6)))) (q (q (ReplayFast.packedGroup 6 0x22b405383c9005a22a2007c001000a0034031800300161674451882911060174454400d8006002c06d40078006002c0144003800a001c078803f000a050c0008005000e002c00180e1002e00340c0803d095a009416c80b1036e0fe41ac859d101a01143f3400d851a007a003c00b000a000c01b828b000e02cc0868038800f002c01b8005000602342e585e71826028400b80e703fa02d2000c00b02b60014003800b008e0564000809b058e000c0788017002a06241e4807c800f00140058159008e024c00680e70076062406680530bce304c0038135003200ba003c005001605640238093001a039c01d8189000e0332006c0050016056400180b1002e028c066400b85c6001416480e4800b002c01a8003001a00c400782530002002c0158161000a05c400b80d3112205041bc8893112a223c062834d01060df451a8a39041500c6018800b006b000c05440318056019c0078161001a002c001889310f6225400388228057002c0018172801f002c001813c801b0034005c00f059a00ac005804104a6005401883c9000600d403e81db002d00c6018800f0016058400180908083002c00782cd03b600ac0018017014217d42f48031000603442e5859d123d00c600780ad0017000c042800b05c600ac62285a504062352005c041001e0b3412880310056000c0a980a5010a003c131800b009202e41bc8b68809300c4015800302a6172c2f38c13010a003c039801308421694084400b882e002a020c02b007f000c01cc1fb002d00c600185a5123500ae00782cd000616942ce87d301be1f5a007c00302aa044c004802b001e000c0aa811300ce04d406b80a30b96005c2f38c130132001c08380eb0b46263a015c0030b462472007c0030b461f52006c0030f19002e08e81fd079e2352001c02b059a000c006808d03b6002a006c02b059a002c170817d00560b34128800d000602d400780d500b6179c60981ff01660054086827f0116026406d400f8006094c0fe80b2801700340158003001602340b0800f0b3a0fec422882900fa07cc1e480151075003e001859d10c9002e006802b000600e40b0800f040200c42ce82350bd219a4200800b1106000400a80fd015d002e11a85e718261004050891700160052018c003011200fc018805b0bce304c06e812c8063000c2ce89ba801f00ac01c8161052e0b340018253001e161408a840f0956160c26f8041009200c409880950ace11ec17683c305aa03ec03480508093000c2ce893c808300ac166840f0b06137c01c8161052e00340f985cb0bd617a43288669007e00c4020812307a203b2020c0030b3a25a407b897e807f000c2ce8978807300340158003018200e406a805b0bce304c05080da8073000c12981f301650036001803700560b340ed80030206000c015803702c200e411a85e718261674006403980060102015c00300560332017c0e3039a03fa015c00302b2011c14b802b021a0804049402b8006056c20b840102b2011c06580dd0bea304c2f4866700b604dc2e58139046a01fc0748093013e062400a802b00ea0c0c0f0802f07020e0c06984af02f205dc04e856700d612141a4402d87fa177c04b80c6800f1044003402b88220f34211400787920472001c0070012001c056800700ce04d4001812b005600e40168201110100b6033803f058e00b442a810101b100fe067829705c6008c02785130232148402b8201125601340b481ec80730a5c20880670a1614ac075810f0cee00e4413888105fe047201cc2c70a5610440338215005a218408080c300da031c42c8667184e304c03c810b026604ec07d8126805b002c100893a8057000c095820103f62452011c4c3007205242b24003800e000c004c2cb01bd000e003806702420854177800900460b340b0801d046e0de40c880030056002c079877a80571ebc0a787a28047002417785a3000e019c09087950f0e1edc401805d0ff2002c40580eb0fca0b5c04c81050bea01dc2f483cd026e1fc407481e1011e0f9401c85b88017104407740098b46001c05687b703ea1f22003c007002a002412982e3004e0b3462280230016043402f8267023e081c015816b040604fa015c02b0b4a080c46e88ef11d20b5c0ae80ba805704bc1bc84110b4a0bbc07a87f70fc60d3412a8099020a17d45cd8a6f0155002e003800904a6002c0b581510b4a222c450805b0bce30d404188a680170b8c0038c450016080c2d281fb1199002e003800904a616943fb87c701922002003c007001616941008836800f002c00382010179001e003800b00120b3401185a5005602e41bc804b04a2098c5b4402b8b4a01cc210802b04022502015c40f02f6137c1668585095616940188201126e24a449c81cd016e17d426285e904a2013c01f814c800f008c0058009042a001c0a38141005602f408e83cf03e6222a003c2e300de10cc2068007183a128c187402b88021694016807d010e0f2403983e5005500b610089128057100405080a300fa17d449c83cd0bd224c4016813680470024009c2cd02ad002e0b7816b0012085400581210a7601bc206840f010216943da805d0fed002e166800b04a2002c1608401082e004c07a85a50fc61ed43d4805d041209a4156814f04421fdc0b388090a2603a4011804e80270e9c20080130bd219a421183cf034a) (ReplayFast.packedGroup 3 0xc4033812105c60a5c00f80170012007400580df00f60a8c00d8037004203ac0118001009e07b42898169009900de11a85bd022d0026018802903ea002400c4031800e00c401485950016094c01b4031800e0b840be82cd006100de0fa8018806b00ac00540318b2a002a017c599000d00b62cc800c8057167c006400180021f82014c0010f89009600087f480430004403401f80021e4200dc0010fa1006600087b2802f00043c1401580021e9a007c0010ffd003600088168017000440c40078002206a002c00102361e4440b80210fc1000e00d80018002001400680630006001c0058359001e00542ce88a31052)) (q (ReplayFast.packedGroup 2 0x6c019802100260034206806f005d001e002853b000e0024016400f805e0032002c1210012003c00d801d06b200840328004803b002401a400f82420024006800f0027167c005400f8012003400f806100260002004c009004a007c00e80c9001d00760048025002e00a414b810d0033003c02e80188013) (q (ReplayFast.packedGroup 1 0x1c009800f05c610842c685330a6e10cc00580270ade00040068181188a052c0af8043002200541878029044a03e2009c01700120014003800d0002) (ReplayFast.packedGroup 0 0xc0008009005500060028009002e002c007842100e6009400c8009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19907 : (runProg 6 (evenMask 217) (s19907,get4 s19907 0) p19907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h56 h64 h72 h76 h80 h96 h103 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u64 (R u56 (R u24 Z2849 24) 56) 64)
  have u54 := (R u64 (R u56 (R u24 Z2855 24) 56) 64)
  have u52 := (R u64 (R u56 (R u24 Z2858 24) 56) 64)
  have u40 := (R u64 (R u56 (R u24 Z2860 24) 56) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19907 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4880 u72 72) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z6016 u55 55),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u45 Z2333 45),(R (R Z7800 u40 40) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3493⟩,⟨⟨(R Z163 u12 12),(R Z5220 u79 79),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u96 Z1446 96),Z6358,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u113 Z2613 113),Z3866⟩,⟨⟨Z528,(R Z5410 u112 112),Z528,Z528⟩,⟨Z1736,(R (R Z6606 u40 40) u52 52),Z1736,Z1736⟩,Z2989,Z4330⟩,⟨⟨Z981,(R Z5578 u112 112),Z981,Z981⟩,⟨(R u109 Z2115 109),(R Z7249 u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3206 u128 128),(R (R Z4761 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4903 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1330,(R Z6086 u55 55),Z1330,Z1330⟩,(R u109 Z2420 109),Z3585⟩,⟨⟨Z249,(R Z5282 u79 79),Z249,Z249⟩,⟨(R u93 Z1485 93),Z6414,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2680 u120 120),(R Z3998 u72 72)⟩,⟨⟨(R u76 Z599 76),Z5445,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1812 u103 103),(R (R Z6660 u52 52) u55 55),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z3026,Z4374⟩,⟨⟨Z1017,Z5674,Z1017,Z1017⟩,⟨(R Z2185 u108 108),(R Z7495 u52 52),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u64 Z3276 64),(R (R Z4791 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5110 u78 78) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1374,(R Z6150 u54 54),Z1374,Z1374⟩,(R u113 Z2512 113),Z3644⟩,⟨⟨Z308,Z5324,Z308,Z308⟩,⟨(R u29 Z1506 29),(R Z6506 u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2786 u120 120),(R Z4048 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5496,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1860,(R Z6798 u40 40),Z1860,Z1860⟩,Z3048,Z4462⟩,⟨⟨(R u93 Z1070 93),Z5816,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2238 u108 108),(R Z7550 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3352,(R (R Z4818 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5170 u78 78) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1410,Z6238,Z1410,Z1410⟩,(R u113 Z2552 113),Z3735⟩,⟨⟨(R u1 Z408 1),Z5380,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z6548 u52 52),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,Z2953,(R Z4250 u79 79)⟩,⟨⟨Z931,(R Z5524 u103 103),Z931,Z931⟩,⟨Z1966,(R Z6963 u40 40),Z1966,Z1966⟩,Z3087,Z4672⟩,⟨⟨Z1160,Z5966,Z1160,Z1160⟩,⟨(R u109 Z2316 109),(R (R Z7705 u40 40) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3427,(R (R Z4844 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4886 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1255 29),Z6034,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2339 45),(R (R Z7835 u52 52) u54 54),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3500⟩,⟨⟨(R Z167 u12 12),(R (R Z5230 u79 79) u112 112),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u96 Z1450 96),(R Z6370 u40 40),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u113 Z2617 113),Z3878⟩,⟨⟨(R Z537 u12 12),Z5417,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1754,(R (R Z6614 u40 40) u55 55),Z1754,Z1754⟩,Z2994,(R Z4338 u103 103)⟩,⟨⟨Z988,Z5585,Z988,Z988⟩,⟨Z2136,Z7311,Z2136,Z2136⟩,Z3211,(R (R Z4767 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5072 u78 78) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1348,Z6114,Z1348,Z1348⟩,(R u49 Z2493 49),Z3593⟩,⟨⟨Z263,(R (R Z5291 u79 79) u103 103),Z263,Z263⟩,⟨(R u93 Z1489 93),(R Z6424 u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2731,(R Z4012 u72 72)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5451,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1818,(R Z6668 u52 52),Z1818,Z1818⟩,Z3031,Z4388⟩,⟨⟨Z1025,Z5707,Z1025,Z1025⟩,⟨Z2191,(R Z7517 u54 54),Z2191,Z2191⟩,Z3319,(R Z4796 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5124 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1386,Z6178,Z1386,Z1386⟩,(R u113 Z2516 113),Z3672⟩,⟨⟨Z320,Z5333,Z320,Z320⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z6514 u54 54),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,(R Z2835 u120 120),(R Z4132 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5501 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1868 u108 108),(R Z6848 u40 40),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3052,Z4506⟩,⟨⟨Z1095,Z5840,Z1095,Z1095⟩,⟨Z2243,Z7586,Z2243,Z2243⟩,Z3359,(R Z4824 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5181 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1415,Z6258,Z1415,Z1415⟩,(R u113 Z2556 113),Z3759⟩,⟨⟨Z459,Z5387,Z459,Z459⟩,⟨(R u93 Z1594 93),Z6560,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2965,Z4260⟩,⟨⟨Z936,Z5550,Z936,Z936⟩,⟨Z1973,(R (R Z7010 u40 40) u52 52),Z1973,Z1973⟩,(R (R Z3104 u108 108) u128 128),(R Z4706 u112 112)⟩,⟨⟨Z1193,Z5988,Z1193,Z1193⟩,⟨(R u109 Z2320 109),(R Z7733 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3452,(R (R Z4860 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4891 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1287 93),Z6058,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2383 45),Z3506⟩,⟨⟨(R u76 Z182 76),(R (R Z5239 u79 79) u103 103),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u76 Z1455 76),(R Z6382 u54 54),(R u76 Z1455 76),(R u76 Z1455 76)⟩,Z2668,(R (R Z3984 u72 72) u79 79)⟩,⟨⟨(R u76 Z547 76),(R Z5426 u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1762,(R (R Z6634 u54 54) u108 108),Z1762,Z1762⟩,Z2998,(R Z4349 u112 112)⟩,⟨⟨Z992,Z5610,Z992,Z992⟩,⟨Z2152,Z7318,Z2152,Z2152⟩,Z3263,(R (R (R Z4779 u72 72) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5086 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1355,Z6134,Z1355,Z1355⟩,(R u49 Z2498 49),Z3620⟩,⟨⟨Z283,(R Z5302 u79 79),Z283,Z283⟩,⟨(R u93 Z1493 93),(R Z6434 u55 55),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2777,(R Z4028 u72 72)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5470,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1833,(R Z6681 u54 54),Z1833,Z1833⟩,Z3035,Z4410⟩,⟨⟨Z1035,(R Z5781 u112 112),Z1035,Z1035⟩,⟨Z2199,(R Z7532 u108 108),Z2199,Z2199⟩,Z3325,(R Z4807 u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z5130 u78 78) u103 103),Z88,Z88⟩,⟨Z1400,Z6198,Z1400,Z1400⟩,(R u113 Z2521 113),Z3710⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5346,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1533 93),Z6526,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2839 u103 103),(R Z4152 u78 78)⟩,⟨⟨Z904,Z5508,Z904,Z904⟩,⟨(R u45 Z1886 45),(R Z6893 u40 40),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u64 Z3059 64),Z4568⟩,⟨⟨Z1140,Z5851,Z1140,Z1140⟩,⟨Z2253,(R Z7598 u108 108),Z2253,Z2253⟩,Z3375,(R (R Z4833 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5192 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1437 u12 12),(R Z6266 u108 108),(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R u49 Z2589 49),Z3823⟩,⟨⟨(R Z483 u12 12),(R Z5395 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6576 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2976,Z4304⟩,⟨⟨Z960,(R Z5563 u103 103),Z960,Z960⟩,⟨(R (R Z2001 u40 40) u55 55),Z7125,(R (R Z2001 u40 40) u55 55),(R (R Z2001 u40 40) u55 55)⟩,(R u109 (R u93 Z3147 93) 109),Z4726⟩,⟨⟨(R u24 Z1202 24),Z5996,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2324 109),(R Z7761 u54 54),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3458,(R Z4866 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4896 u72 72) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1322,(R Z6074 u108 108),Z1322,Z1322⟩,(R u45 Z2393 45),Z3566⟩,⟨⟨Z218,(R Z5245 u79 79),Z218,Z218⟩,⟨(R u76 Z1459 76),Z6406,(R u76 Z1459 76),(R u76 Z1459 76)⟩,(R Z2676 u120 120),(R Z3991 u72 72)⟩,⟨⟨(R u76 Z593 76),(R Z5438 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1782,(R Z6648 u108 108),Z1782,Z1782⟩,Z3009,Z4360⟩,⟨⟨(R u24 Z1000 24),Z5651,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2180,(R Z7363 u108 108),Z2180,Z2180⟩,(R u64 (R u56 Z3269 56) 64),(R Z4784 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5100 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1360,(R Z6139 u40 40),Z1360,Z1360⟩,(R u113 Z2508 113),Z3637⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z5312 u79 79),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1497 93),Z6496,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2781 u120 120),(R Z4040 u72 72)⟩,⟨⟨(R Z695 u16 16),Z5491,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1851,(R Z6696 u55 55),Z1851,Z1851⟩,Z3043,Z4420⟩,⟨⟨(R Z1040 u88 88),Z5788,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2232,(R (R Z7541 u40 40) u54 54),Z2232,Z2232⟩,Z3333,(R Z4812 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5155 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1406,(R Z6212 u52 52),Z1406,Z1406⟩,(R u49 Z2532 49),Z3726⟩,⟨⟨Z354,Z5357,Z354,Z354⟩,⟨(R u29 Z1567 29),(R Z6538 u40 40),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2933 113),(R Z4202 u79 79)⟩,⟨⟨Z920,(R Z5516 u112 112),Z920,Z920⟩,⟨(R Z1946 u40 40),(R Z6924 u40 40),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3068,(R Z4640 u103 103)⟩,⟨⟨(R Z1145 u88 88),Z5872,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2312 45),Z7688,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3413,(R Z4839 u72 72)⟩⟩,⟨⟨⟨Z139,(R Z5205 u79 79),Z139,Z139⟩,⟨(R u76 Z1442 76),(R Z6274 u54 54),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2603 113),Z3855⟩,⟨⟨(R Z510 u78 78),Z5402,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6586 u55 55),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2984,Z4314⟩,⟨⟨Z969,Z5571,Z969,Z969⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R Z7155 u108 108),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,(R Z3183 u54 54),(R (R Z4752 u72 72) u78 78)⟩,⟨⟨(R u56 (R u24 Z1208 24) 56),(R Z6006 u52 52),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2329,(R Z7789 u54 54),Z2329,Z2329⟩,Z3464,(R Z4874 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4881 u72 72) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z6018,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u45 Z2335 45),(R (R Z7801 u40 40) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3495⟩,⟨⟨Z164,(R Z5221 u79 79),Z164,Z164⟩,⟨(R u76 Z1447 76),Z6362,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u113 Z2614 113),Z3868⟩,⟨⟨Z529,(R Z5411 u112 112),Z529,Z529⟩,⟨Z1749,(R (R Z6608 u40 40) u52 52),Z1749,Z1749⟩,Z2990,Z4332⟩,⟨⟨Z984,(R Z5579 u112 112),Z984,Z984⟩,⟨(R u109 Z2116 109),(R Z7257 u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3207 u128 128),(R (R (R Z4763 u72 72) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5060 u78 78) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1335,Z6096,Z1335,Z1335⟩,(R (R Z2457 u16 16) u40 40),Z3586⟩,⟨⟨Z250,(R Z5284 u79 79),Z250,Z250⟩,⟨(R u93 Z1486 93),Z6416,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2708 113),(R Z4002 u72 72)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5447,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1814 u103 103),(R Z6662 u52 52),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z3028,Z4381⟩,⟨⟨Z1018,Z5695,Z1018,Z1018⟩,⟨(R Z2186 u108 108),(R Z7496 u54 54),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u64 (R u56 Z3278 56) 64),(R Z4792 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5112 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1377,(R Z6154 u55 55),Z1377,Z1377⟩,(R u113 Z2513 113),Z3647⟩,⟨⟨Z309,Z5327,Z309,Z309⟩,⟨(R u29 Z1507 29),(R Z6508 u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2828,(R (R Z4122 u78 78) u79 79)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5497,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1863,(R Z6810 u40 40),Z1863,Z1863⟩,Z3049,Z4476⟩,⟨⟨(R u93 Z1076 93),(R Z5825 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2239 u108 108),(R Z7559 u54 54),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3353,(R Z4820 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5176 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1411,Z6242,Z1411,Z1411⟩,(R u113 Z2553 113),Z3738⟩,⟨⟨Z429,Z5381,Z429,Z429⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z6550 u54 54),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,Z2959,Z4254⟩,⟨⟨Z932,Z5529,Z932,Z932⟩,⟨Z1969,(R Z6966 u54 54),Z1969,Z1969⟩,Z3093,(R Z4698 u112 112)⟩,⟨⟨Z1165,Z5974,Z1165,Z1165⟩,⟨(R u109 Z2317 109),(R (R Z7713 u54 54) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3428,(R Z4846 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4887 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1266 29),Z6038,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2360 109),(R (R Z7844 u54 54) u55 55),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3501⟩,⟨⟨(R u76 Z175 76),(R Z5232 u79 79),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u96 (R u76 Z1451 76) 96),(R Z6372 u40 40),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,Z2662,Z3881⟩,⟨⟨(R u76 Z541 76),Z5418,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1755,(R (R Z6616 u40 40) u55 55),Z1755,Z1755⟩,Z2995,Z4342⟩,⟨⟨Z989,Z5586,Z989,Z989⟩,⟨Z2145,(R Z7312 u40 40),Z2145,Z2145⟩,(R Z3259 u128 128),(R (R Z4768 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5074 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1349,Z6118,Z1349,Z1349⟩,(R u49 Z2494 49),Z3594⟩,⟨⟨Z267,(R Z5296 u79 79),Z267,Z267⟩,⟨(R u93 Z1490 93),(R Z6426 u52 52),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2768,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5452,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1820,(R (R Z6674 u54 54) u55 55),Z1820,Z1820⟩,Z3032,Z4394⟩,⟨⟨Z1029,Z5768,Z1029,Z1029⟩,⟨Z2192,Z7520,Z2192,Z2192⟩,Z3320,(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5125 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1388,Z6182,Z1388,Z1388⟩,(R u113 Z2517 113),Z3675⟩,⟨⟨Z321,(R Z5335 u112 112),Z321,Z321⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z6518 u55 55),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,(R (R Z2836 u103 103) u120 120),(R Z4134 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5502 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1869 u108 108),(R (R Z6856 u40 40) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3055,Z4510⟩,⟨⟨(R u24 Z1096 24),Z5841,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2245,Z7588,Z2245,Z2245⟩,Z3366,(R Z4825 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5185 u78 78) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1417,Z6260,Z1417,Z1417⟩,(R u113 Z2557 113),Z3761⟩,⟨⟨Z466,(R Z5391 u103 103),Z466,Z466⟩,⟨(R u96 (R u80 Z1644 80) 96),Z6564,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,Z2970,Z4288⟩,⟨⟨Z941,(R Z5554 u112 112),Z941,Z941⟩,⟨Z1974,(R Z7029 u54 54),Z1974,Z1974⟩,(R u45 (R u29 Z3115 29) 45),(R Z4708 u112 112)⟩,⟨⟨(R Z1195 u88 88),Z5990,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2321 109),(R Z7734 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3454,(R Z4861 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4892 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1304,Z6062,Z1304,Z1304⟩,(R u45 Z2384 45),Z3525⟩,⟨⟨(R u76 Z187 76),(R Z5240 u79 79),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u96 (R u76 Z1456 76) 96),(R Z6386 u55 55),(R u96 (R u76 Z1456 76) 96),(R u96 (R u76 Z1456 76) 96)⟩,Z2669,(R Z3986 u72 72)⟩,⟨⟨(R u76 Z548 76),Z5428,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1763,(R (R Z6636 u54 54) u108 108),Z1763,Z1763⟩,Z2999,(R Z4350 u112 112)⟩,⟨⟨(R u24 Z994 24),Z5636,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2156,Z7353,Z2156,Z2156⟩,(R u64 Z3265 64),(R (R Z4781 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5096 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1356,Z6136,Z1356,Z1356⟩,(R u49 Z2505 49),Z3632⟩,⟨⟨Z292,(R (R Z5305 u79 79) u112 112),Z292,Z292⟩,⟨(R u93 Z1494 93),(R Z6436 u55 55),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2778,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5478,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1847,(R Z6682 u54 54),Z1847,Z1847⟩,Z3037,Z4412⟩,⟨⟨(R Z1036 u88 88),(R Z5782 u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2209,Z7537,Z2209,Z2209⟩,Z3326,(R (R Z4808 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5132 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1401,(R Z6202 u40 40),Z1401,Z1401⟩,Z2522,Z3715⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z5347 u112 112),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1535 93),Z6528,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2895 49),(R Z4194 u79 79)⟩,⟨⟨Z906,Z5509,Z906,Z906⟩,⟨(R u109 Z1905 109),Z6903,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3062,Z4580⟩,⟨⟨(R Z1142 u88 88),Z5852,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2266 u12 12),(R Z7599 u52 52),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3382,(R Z4835 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5193 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1438 u12 12) u32 32),(R Z6268 u108 108),(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,(R u49 Z2590 49),Z3830⟩,⟨⟨(R u76 Z488 76),Z5397,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6578 u52 52),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2978,Z4306⟩,⟨⟨Z962,(R Z5565 u103 103),Z962,Z962⟩,⟨(R (R Z2002 u40 40) u55 55),(R Z7137 u40 40),(R (R Z2002 u40 40) u55 55),(R (R Z2002 u40 40) u55 55)⟩,(R u109 (R u93 Z3150 93) 109),Z4728⟩,⟨⟨(R u24 Z1204 24),(R Z5998 u40 40),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2325 109),(R (R Z7769 u40 40) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3460,(R Z4867 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4897 u72 72) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1323,(R Z6078 u52 52),Z1323,Z1323⟩,(R u45 Z2395 45),Z3575⟩,⟨⟨(R u65 Z221 65),(R Z5246 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1472 29),Z6408,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R Z2677 u120 120),(R Z3992 u72 72)⟩,⟨⟨(R u76 Z594 76),Z5440,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1788,(R (R Z6654 u52 52) u54 54),Z1788,Z1788⟩,Z3018,Z4362⟩,⟨⟨(R u24 Z1001 24),Z5652,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2182,(R (R Z7370 u40 40) u108 108),Z2182,Z2182⟩,(R u64 Z3270 64),(R Z4785 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5101 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1368,(R Z6142 u108 108),Z1368,Z1368⟩,(R u113 Z2509 113),Z3639⟩,⟨⟨(R Z298 u78 78),Z5313,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1498 93),Z6498,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R Z2782 u120 120),(R Z4042 u72 72)⟩,⟨⟨(R Z746 u16 16),Z5492,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1854,Z6704,Z1854,Z1854⟩,Z3044,Z4422⟩,⟨⟨(R Z1041 u88 88),Z5801,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2235,(R (R Z7542 u40 40) u55 55),Z2235,Z2235⟩,Z3335,(R Z4813 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5158 u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1407,(R Z6214 u54 54),Z1407,Z1407⟩,(R u113 Z2549 113),Z3729⟩,⟨⟨(R u24 Z356 24),(R Z5358 u112 112),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1568 29),(R Z6542 u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2934 113),(R Z4206 u79 79)⟩,⟨⟨Z921,Z5518,Z921,Z921⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z6927 u54 54),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,(R u64 Z3071 64),Z4650⟩,⟨⟨(R Z1147 u88 88),Z5954,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2313 109),(R Z7689 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3417,(R Z4840 u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5209 u79 79),Z141,Z141⟩,⟨Z1443,(R Z6278 u55 55),Z1443,Z1443⟩,(R u113 Z2604 113),Z3856⟩,⟨⟨Z512,Z5405,Z512,Z512⟩,⟨Z1712,(R Z6588 u55 55),Z1712,Z1712⟩,Z2985,Z4316⟩,⟨⟨Z970,Z5574,Z970,Z970⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R Z7165 u54 54),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,Z3201,(R (R Z4753 u72 72) u78 78)⟩,⟨⟨(R u56 (R u24 Z1211 24) 56),(R Z6008 u52 52),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u45 Z2330 45),(R (R (R Z7797 u40 40) u52 52) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3488,(R Z4875 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4882 u72 72) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u24 Z1222 24) u32 32),Z6022,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨(R u45 Z2336 45),(R (R Z7810 u40 40) u54 54),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3496⟩,⟨⟨(R Z165 u12 12),(R Z5222 u79 79),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1448,Z6366,Z1448,Z1448⟩,(R u113 Z2615 113),Z3874⟩,⟨⟨Z531,Z5415,Z531,Z531⟩,⟨Z1751,(R (R Z6610 u40 40) u54 54),Z1751,Z1751⟩,Z2991,Z4334⟩,⟨⟨Z985,(R Z5580 u112 112),Z985,Z985⟩,⟨(R u109 Z2121 109),(R Z7258 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3208 u128 128),(R (R Z4765 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5070 u78 78) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1337,Z6102,Z1337,Z1337⟩,(R u49 Z2490 49),Z3589⟩,⟨⟨Z261,(R (R Z5286 u79 79) u103 103),Z261,Z261⟩,⟨(R u93 Z1487 93),(R Z6418 u40 40),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2714 113),(R Z4009 u72 72)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5448,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1815,(R Z6664 u52 52),Z1815,Z1815⟩,Z3029,Z4382⟩,⟨⟨Z1019,Z5705,Z1019,Z1019⟩,⟨(R Z2188 u108 108),(R Z7514 u40 40),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u64 (R u56 Z3281 56) 64),(R Z4793 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5114 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1380,(R Z6156 u55 55),Z1380,Z1380⟩,(R u113 Z2514 113),Z3649⟩,⟨⟨Z310,Z5328,Z310,Z310⟩,⟨(R u29 Z1508 29),(R Z6510 u52 52),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2831,(R Z4126 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5498,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1865 u108 108),(R Z6831 u40 40),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3050,(R Z4494 u112 112)⟩,⟨⟨(R u93 Z1077 93),(R Z5835 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2240 u108 108),(R Z7580 u40 40),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3355,(R (R Z4821 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5177 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1412,Z6250,Z1412,Z1412⟩,(R u113 Z2554 113),Z3756⟩,⟨⟨(R u65 Z434 65),Z5384,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1590 93),(R Z6552 u54 54),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2962,Z4256⟩,⟨⟨Z933,Z5531,Z933,Z933⟩,⟨Z1971,(R Z6984 u40 40),Z1971,Z1971⟩,(R (R Z3101 u108 108) u128 128),(R Z4702 u112 112)⟩,⟨⟨Z1187,Z5978,Z1187,Z1187⟩,⟨(R u109 Z2318 109),(R (R Z7719 u52 52) u55 55),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3430,(R Z4847 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4888 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1281 93),Z6046,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2361 109),(R Z7846 u54 54),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3503⟩,⟨⟨(R u76 Z176 76),(R Z5234 u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u96 Z1452 96),(R Z6374 u108 108),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2663,(R (R Z3978 u72 72) u78 78)⟩,⟨⟨(R u76 Z542 76),Z5419,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1759,(R (R Z6630 u52 52) u108 108),Z1759,Z1759⟩,Z2996,Z4346⟩,⟨⟨(R u24 Z990 24),Z5591,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2150,(R Z7313 u108 108),Z2150,Z2150⟩,(R Z3260 u128 128),(R (R Z4771 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5083 u78 78) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1353,Z6126,Z1353,Z1353⟩,(R u49 Z2496 49),Z3595⟩,⟨⟨Z269,(R Z5297 u79 79),Z269,Z269⟩,⟨(R u93 Z1491 93),(R Z6428 u52 52),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2769,(R Z4022 u72 72)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5466,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1822,(R Z6678 u54 54),Z1822,Z1822⟩,Z3033,Z4395⟩,⟨⟨Z1030,Z5772,Z1030,Z1030⟩,⟨Z2197,(R Z7523 u40 40),Z2197,Z2197⟩,Z3323,(R Z4803 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5126 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1394,Z6190,Z1394,Z1394⟩,(R u113 Z2518 113),Z3680⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z5337,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z6520 u55 55),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,(R (R Z2837 u103 103) u120 120),(R Z4136 u78 78)⟩,⟨⟨Z883,Z5506,Z883,Z883⟩,⟨(R u45 Z1873 45),(R (R Z6859 u40 40) u55 55),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z3056,Z4564⟩,⟨⟨(R u24 Z1106 24),(R Z5845 u112 112),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2247,(R Z7589 u40 40),Z2247,Z2247⟩,Z3372,(R (R Z4830 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5190 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1422,(R Z6262 u40 40),Z1422,Z1422⟩,(R u113 Z2558 113),Z3763⟩,⟨⟨Z478,(R (R Z5392 u103 103) u112 112),Z478,Z478⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z6570 u40 40),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,Z2973,Z4292⟩,⟨⟨Z957,Z5556,Z957,Z957⟩,⟨Z1975,(R Z7087 u40 40),Z1975,Z1975⟩,(R u45 (R u29 Z3121 29) 45),Z4722⟩,⟨⟨(R Z1196 u88 88),Z5992,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2322 109),(R (R Z7741 u40 40) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3455,(R Z4862 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4893 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,Z6066,Z1307,Z1307⟩,(R u45 Z2385 45),Z3547⟩,⟨⟨(R Z190 u72 72),(R Z5241 u79 79),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u96 Z1457 96),Z6390,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2674,(R Z3988 u72 72)⟩,⟨⟨(R Z564 u79 79),Z5429,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1765,(R (R Z6638 u55 55) u108 108),Z1765,Z1765⟩,Z3005,(R Z4351 u112 112)⟩,⟨⟨(R u24 Z995 24),Z5637,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2159,(R Z7354 u40 40),Z2159,Z2159⟩,(R u64 (R u56 Z3266 56) 64),(R (R Z4782 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5097 u78 78) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1357,(R Z6137 u40 40),Z1357,Z1357⟩,(R u113 Z2506 113),Z3633⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5310 u79 79),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1495 93),Z6444,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2779,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R Z693 u16 16),(R (R Z5483 u103 103) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1848,(R Z6683 u54 54),Z1848,Z1848⟩,Z3038,Z4414⟩,⟨⟨(R Z1037 u88 88),Z5786,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2212,(R (R Z7539 u40 40) u108 108),Z2212,Z2212⟩,Z3327,(R Z4810 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5136 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1403,(R Z6208 u108 108),Z1403,Z1403⟩,(R u49 Z2530 49),Z3719⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z5349,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1553,Z6534,Z1553,Z1553⟩,(R u113 Z2921 113),(R Z4198 u79 79)⟩,⟨⟨Z907,Z5514,Z907,Z907⟩,⟨(R u109 Z1906 109),(R Z6909 u40 40),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u64 Z3064 64),Z4584⟩,⟨⟨(R Z1143 u88 88),Z5861,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2267 u12 12),(R (R Z7605 u40 40) u108 108),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3384,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5202 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1439 u12 12) u32 32),(R Z6270 u52 52),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,(R u49 Z2591 49),Z3843⟩,⟨⟨(R u76 Z489 76),Z5400,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6580 u52 52),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2979,Z4308⟩,⟨⟨Z967,(R Z5567 u112 112),Z967,Z967⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z7145 u40 40) u108 108),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,(R u109 (R u93 Z3151 93) 109),Z4730⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),(R Z6002 u108 108),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z2326 109),(R (R Z7770 u40 40) u52 52),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3462,(R (R Z4871 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4901 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1327,(R Z6080 u52 52),Z1327,Z1327⟩,(R u45 Z2397 45),Z3581⟩,⟨⟨Z244,(R Z5271 u79 79),Z244,Z244⟩,⟨(R u29 Z1483 29),Z6410,(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2678,(R Z3994 u72 72)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5441,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1789,(R (R Z6656 u52 52) u54 54),Z1789,Z1789⟩,Z3020,Z4366⟩,⟨⟨Z1003,Z5665,Z1003,Z1003⟩,⟨(R Z2183 u108 108),(R Z7390 u54 54),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u64 (R u56 Z3272 56) 64),(R Z4787 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5102 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1369,(R Z6146 u52 52),Z1369,Z1369⟩,(R u113 Z2510 113),Z3641⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5317,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1499 93),Z6500,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R Z2783 u120 120),(R Z4044 u72 72)⟩,⟨⟨(R Z747 u16 16),Z5493,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1856,(R Z6723 u40 40),Z1856,Z1856⟩,Z3046,Z4432⟩,⟨⟨(R u29 Z1044 29),Z5814,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2236 u108 108),(R Z7543 u40 40),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3337,(R Z4814 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5162 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1408,(R Z6218 u55 55),Z1408,Z1408⟩,(R u113 Z2550 113),Z3732⟩,⟨⟨(R u24 Z359 24),Z5360,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1569 29),(R Z6544 u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2942,(R Z4216 u79 79)⟩,⟨⟨Z922,Z5519,Z922,Z922⟩,⟨Z1962,(R Z6951 u40 40),Z1962,Z1962⟩,Z3080,Z4652⟩,⟨⟨Z1148,Z5958,Z1148,Z1148⟩,⟨(R u109 Z2314 109),(R Z7697 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3418,(R (R Z4841 u72 72) u103 103)⟩⟩,⟨⟨⟨Z154,(R (R Z5217 u79 79) u112 112),Z154,Z154⟩,⟨(R u96 Z1444 96),(R Z6280 u55 55),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2605 113),Z3857⟩,⟨⟨Z524,Z5406,Z524,Z524⟩,⟨Z1734,Z6596,Z1734,Z1734⟩,Z2986,Z4318⟩,⟨⟨Z972,Z5575,Z972,Z972⟩,⟨(R u45 Z2084 45),(R Z7207 u40 40),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3202,(R (R Z4758 u72 72) u78 78)⟩,⟨⟨(R u24 Z1213 24),(R Z6010 u54 54),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u45 Z2331 45),(R (R (R Z7798 u40 40) u54 54) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3489,(R (R Z4876 u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4884 u72 72) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1254,Z6030,Z1254,Z1254⟩,⟨(R u45 Z2338 45),(R (R Z7825 u54 54) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3498⟩,⟨⟨(R Z166 u12 12),(R Z5223 u79 79),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u76 Z1449 76),Z6368,(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u113 Z2616 113),Z3875⟩,⟨⟨(R Z536 u12 12),Z5416,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1753,(R (R Z6612 u40 40) u54 54),Z1753,Z1753⟩,Z2993,Z4336⟩,⟨⟨Z986,Z5584,Z986,Z986⟩,⟨(R u109 Z2122 109),(R Z7285 u54 54),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3209,(R (R Z4766 u72 72) u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z5071 u78 78) u79 79),Z35,Z35⟩,⟨Z1347,Z6106,Z1347,Z1347⟩,(R u49 Z2492 49),Z3591⟩,⟨⟨Z262,(R (R Z5289 u79 79) u103 103),Z262,Z262⟩,⟨(R u93 Z1488 93),(R Z6422 u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2720 113),(R Z4010 u72 72)⟩,⟨⟨(R u76 Z605 76),(R Z5449 u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1817 u103 103),(R Z6666 u52 52),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3030,Z4383⟩,⟨⟨Z1024,Z5706,Z1024,Z1024⟩,⟨Z2189,(R Z7516 u52 52),Z2189,Z2189⟩,Z3317,(R (R Z4794 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5120 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1383,Z6170,Z1383,Z1383⟩,(R u113 Z2515 113),Z3651⟩,⟨⟨Z315,Z5330,Z315,Z315⟩,⟨(R u29 Z1510 29),(R Z6512 u52 52),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R Z2834 u103 103) u120 120),(R Z4130 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5500 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1866 u108 108),(R Z6840 u40 40),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3051,Z4502⟩,⟨⟨(R u93 Z1083 93),(R Z5837 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2241,(R Z7582 u52 52),Z2241,Z2241⟩,Z3357,(R Z4823 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5180 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1413,Z6252,Z1413,Z1413⟩,(R u113 Z2555 113),Z3758⟩,⟨⟨Z455,(R Z5385 u112 112),Z455,Z455⟩,⟨(R u93 Z1592 93),(R Z6554 u55 55),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2964,Z4258⟩,⟨⟨Z934,Z5545,Z934,Z934⟩,⟨Z1972,(R Z6987 u54 54),Z1972,Z1972⟩,(R (R Z3103 u108 108) u128 128),(R Z4704 u112 112)⟩,⟨⟨Z1192,Z5986,Z1192,Z1192⟩,⟨(R u109 Z2319 109),(R Z7725 u54 54),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3451,(R Z4848 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4889 u72 72) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1286 93),Z6050,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2363 109),Z3505⟩,⟨⟨(R u76 Z181 76),(R Z5238 u79 79),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u76 Z1453 76),(R Z6378 u52 52),(R u76 Z1453 76),(R u76 Z1453 76)⟩,Z2664,(R (R Z3982 u72 72) u79 79)⟩,⟨⟨(R u76 Z546 76),Z5425,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1761,(R (R Z6632 u52 52) u108 108),Z1761,Z1761⟩,Z2997,Z4348⟩,⟨⟨Z991,Z5596,Z991,Z991⟩,⟨Z2151,(R Z7315 u54 54),Z2151,Z2151⟩,(R Z3261 u128 128),(R (R Z4774 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5085 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1354,Z6130,Z1354,Z1354⟩,(R u49 Z2497 49),Z3613⟩,⟨⟨Z270,(R Z5301 u79 79),Z270,Z270⟩,⟨(R u93 Z1492 93),(R Z6430 u54 54),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2770,(R Z4024 u72 72)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5467,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1827,(R Z6680 u54 54),Z1827,Z1827⟩,Z3034,(R Z4402 u112 112)⟩,⟨⟨Z1031,(R Z5780 u112 112),Z1031,Z1031⟩,⟨Z2198,(R Z7531 u40 40),Z2198,Z2198⟩,Z3324,(R Z4806 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5129 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1395,Z6196,Z1395,Z1395⟩,(R u113 Z2519 113),Z3684⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z5345,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1531 93),Z6524,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R Z2838 u103 103) u120 120),(R Z4142 u78 78)⟩,⟨⟨Z894,Z5507,Z894,Z894⟩,⟨(R u45 Z1885 45),(R Z6876 u54 54),(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u64 Z3058 64),Z4566⟩,⟨⟨(R u24 Z1107 24),Z5850,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2248,(R Z7597 u40 40),Z2248,Z2248⟩,Z3373,(R Z4831 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5191 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1434 u12 12) u32 32),(R Z6263 u40 40),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,Z2575,Z3774⟩,⟨⟨(R Z481 u12 12),(R Z5394 u103 103),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6574 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2975,(R Z4294 u112 112)⟩,⟨⟨Z959,(R (R Z5561 u103 103) u112 112),Z959,Z959⟩,⟨Z1976,(R Z7121 u108 108),Z1976,Z1976⟩,(R u109 (R u93 Z3141 93) 109),Z4724⟩,⟨⟨(R Z1198 u88 88),Z5994,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2323 109),(R (R Z7742 u40 40) u52 52),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3456,(R Z4865 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4895 u72 72) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1321,(R Z6070 u40 40),Z1321,Z1321⟩,(R u45 Z2386 45),Z3550⟩,⟨⟨(R u1 Z195 1),(R Z5244 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 (R u76 Z1458 76) 96),Z6394,(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,(R Z2675 u120 120),(R Z3990 u72 72)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5430,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1770,(R Z6644 u108 108),Z1770,Z1770⟩,Z3006,Z4358⟩,⟨⟨Z997,Z5650,Z997,Z997⟩,⟨Z2171,(R Z7362 u40 40),Z2171,Z2171⟩,(R u64 Z3267 64),(R (R Z4783 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5099 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1359,(R Z6138 u40 40),Z1359,Z1359⟩,(R u113 Z2507 113),Z3635⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5311 u79 79),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1496 93),Z6494,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2780,(R Z4038 u72 72)⟩,⟨⟨(R Z694 u16 16),(R Z5485 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1850,(R Z6684 u54 54),Z1850,Z1850⟩,Z3042,Z4418⟩,⟨⟨(R Z1038 u88 88),Z5787,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2229,(R (R Z7540 u40 40) u52 52),Z2229,Z2229⟩,Z3328,(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5150 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1404,(R Z6210 u52 52),Z1404,Z1404⟩,(R u49 Z2531 49),Z3725⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5353,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1565 29),Z6536,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2928 113),(R Z4200 u79 79)⟩,⟨⟨Z908,Z5515,Z908,Z908⟩,⟨Z1924,(R Z6912 u54 54),Z1924,Z1924⟩,(R u64 Z3065 64),Z4588⟩,⟨⟨(R Z1144 u88 88),(R Z5868 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2302 45),(R Z7625 u54 54),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3405,(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5203 u79 79) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1440 96),(R Z6272 u52 52),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2602 113),Z3854⟩,⟨⟨(R u76 Z501 76),Z5401,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6582 u54 54),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2983,Z4310⟩,⟨⟨Z968,Z5569,Z968,Z968⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z7148 u40 40) u55 55),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3158,Z4732⟩,⟨⟨(R u24 Z1207 24),(R Z6004 u108 108),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2328 109),(R (R Z7776 u52 52) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3463,(R Z4873 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4902 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1328,(R Z6082 u54 54),Z1328,Z1328⟩,(R u45 Z2398 45),Z3582⟩,⟨⟨Z247,(R Z5278 u79 79),Z247,Z247⟩,⟨(R u93 Z1484 93),Z6412,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2679 u120 120),(R Z3996 u72 72)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5442,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1800,(R (R Z6658 u52 52) u55 55),Z1800,Z1800⟩,Z3023,Z4370⟩,⟨⟨(R u24 Z1006 24),Z5666,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z2184 u108 108),(R Z7493 u40 40),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u64 (R u56 Z3275 56) 64),(R Z4789 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5108 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1370,(R Z6148 u52 52),Z1370,Z1370⟩,(R u113 Z2511 113),Z3642⟩,⟨⟨Z300,(R Z5322 u112 112),Z300,Z300⟩,⟨(R u29 Z1505 29),(R Z6502 u40 40),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2784 u120 120),(R Z4046 u72 72)⟩,⟨⟨(R Z748 u16 16),(R Z5494 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1857,(R Z6740 u40 40),Z1857,Z1857⟩,Z3047,Z4448⟩,⟨⟨Z1065,Z5815,Z1065,Z1065⟩,⟨(R Z2237 u108 108),(R Z7544 u40 40),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3351,(R Z4816 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5163 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1409,Z6224,Z1409,Z1409⟩,(R u113 Z2551 113),Z3733⟩,⟨⟨(R u24 Z365 24),Z5375,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z6546 u52 52),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,Z2946,(R (R Z4234 u79 79) u112 112)⟩,⟨⟨Z926,Z5520,Z926,Z926⟩,⟨Z1963,(R Z6954 u54 54),Z1963,Z1963⟩,Z3082,(R Z4656 u112 112)⟩,⟨⟨(R u24 Z1154 24),Z5962,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2315 109),(R Z7698 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3422,(R Z4843 u72 72)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5219 u79 79),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u96 (R u76 Z1445 76) 96),Z6350,(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,(R u113 Z2612 113),Z3861⟩,⟨⟨Z525,(R Z5409 u112 112),Z525,Z525⟩,⟨Z1735,(R (R Z6602 u40 40) u108 108),Z1735,Z1735⟩,Z2988,Z4322⟩,⟨⟨Z979,Z5576,Z979,Z979⟩,⟨(R u109 Z2110 109),Z7248,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3205 u128 128),(R (R (R Z4760 u72 72) u78 78) u103 103)⟩,⟨⟨(R u56 (R u24 Z1214 24) 56),(R Z6014 u55 55),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u45 Z2332 45),(R (R (R Z7799 u40 40) u55 55) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3491,(R (R (R Z4878 u72 72) u103 103) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19907 ok19907)
