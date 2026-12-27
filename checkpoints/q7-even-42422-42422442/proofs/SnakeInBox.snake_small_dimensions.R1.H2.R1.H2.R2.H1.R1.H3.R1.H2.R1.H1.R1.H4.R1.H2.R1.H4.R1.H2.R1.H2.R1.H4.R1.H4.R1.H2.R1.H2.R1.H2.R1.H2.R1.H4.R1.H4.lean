import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s29705 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 57349) (lf 57349)) (node (lf 999886538786652302) (lf 1135017065582231619) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 118210990497927) (lf 1008905279020367918) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101296856) (lf 972858889278324756) (lf 15101296856) (lf 15101296856))) (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 1134990677302951960) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 954875276826345536) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274537) (lf 828753594659684384) (lf 7047274537) (lf 7047274537))) (node (node (lf 29139004497941) (lf 3408255) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104703966975552176150) (lf 954848888547180572) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151174) (lf 828752499644497956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 972867685371740196) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551422750854) (lf 109962102112296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107765) (lf 8265105202209998159902) (lf 8389107765) (lf 8389107765)) (node (lf 778323) (lf 1098953083654373384) (lf 778323) (lf 778323)) (lf 115457101795695841518534718))) (node (node (node (lf 1335435) (lf 3391789) (lf 1335435) (lf 1335435)) (node (lf 10625756967207516225560) (lf 1008923970718318659) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 57729796874309) (lf 1008922871206674478) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 8560172037099036901396) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3490135) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 1008889885857677336) (lf 3691421747) (lf 3691421747)) (node (lf 122059348295822) (lf 9298077857433082495048) (lf 122059348295822) (lf 122059348295822)) (node (lf 13429788191944845590604) (lf 972885277557686304) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 86321931657349) (lf 107212584779800) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 9371954881531346681884) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 6789032397843495747592) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421687) (lf 9076626837863919976486) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 48932092846101) (lf 138546787147820) (lf 48932092846101) (lf 48932092846101)) (node (lf 4228243487) (lf 109955995140136) (lf 4228243487) (lf 4228243487)) (node (lf 6510321741) (lf 76971182915596) (lf 6510321741) (lf 6510321741)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682161262724) (lf 702645107706527768) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147913) (lf 8265042163909842763828) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 6125057705276382412822) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758603405) (lf 3195235) (lf 13758603405) (lf 13758603405)) (node (lf 64325255864341) (lf 711654505716105244) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 9298122900026426048596) (lf 14295916691) (lf 14295916691)) (node (lf 17114718439) (lf 1099005860212703264) (lf 17114718439) (lf 17114718439))) (node (node (lf 17044108140563) (lf 89620666974236) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825639449) (lf 963857187447619614) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 1098953083653980168) (lf 5973401625) (lf 5973401625)) (node (lf 974937) (lf 9076770962947600744504) (lf 974937) (lf 974937))) (node (node (lf 119309428007061) (lf 963870381587324982) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630403) (lf 1144052852273938472) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 828739302619283468) (lf 16980353229) (lf 16980353229)) (lf 3260681))) (node (node (node (lf 1543626759) (lf 3195205) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241189) (lf 9371657641756916432920) (lf 57727112241189) (lf 57727112241189)) (node (lf 1925323) (lf 8265042165009354391606) (lf 1925323) (lf 1925323)) (node (lf 7449927719) (lf 9002902903167637831702) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722761) (lf 3482023) (lf 9597722761) (lf 9597722761)) (node (lf 134702322458773) (lf 1134992876326158364) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 738672810515529750) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 828752496758816804) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301511) (lf 86865915412510) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 954849988058808350) (lf 1564861) (lf 1564861)) (node (lf 119311441666201) (lf 7969822176946659196936) (lf 119311441666201) (lf 119311441666201)) (node (lf 1040507) (lf 1098987168514834502) (lf 1040507) (lf 1040507))) (node (node (lf 85837127537679366701088780) (lf 123156241842240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 117111747289221) (lf 138546787123244) (lf 117111747289221) (lf 117111747289221)) (node (lf 2089183) (lf 738668409583337486) (lf 2089183) (lf 2089183)) (lf 3277079)))) (node (node (node (node (lf 155659) (lf 3326245) (lf 155659) (lf 155659)) (node (lf 18144022470681) (lf 1008918477656555596) (lf 18144022470681) (lf 18144022470681)) (node (lf 1646665) (lf 1144014369366392878) (lf 1646665) (lf 1646665)) (node (lf 843843) (lf 6789140490831622602772) (lf 843843) (lf 843843))) (node (node (lf 9740205143286557491204) (lf 3244369) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90673421238057828838834188) (lf 7379508360984463310872) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472097464516) (lf 1144026463994478656) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15638257865) (lf 1098969576328445984) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190509573) (lf 734172511369134104) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802505339063) (lf 1144000075715313692) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215052822) (lf 972878682836893752) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 134705544077493) (lf 1098968476817162276) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31337759301653) (lf 123156241842216) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 9372080983420424912926) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608356753915930) (lf 9003056017858387312648) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1148555359906676926))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 1144031961552699459) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 1144037459110920238) (lf 57729259970569) (lf 57729259970569)) (node (lf 8929278100447367282850) (lf 9076861015148939018260) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3359067) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 7822320290746845429784) (lf 16308936883) (lf 16308936883)) (node (lf 1071978770662473870) (lf 9371954905720602493000) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16980484325) (lf 1107993268392067104) (lf 16980484325) (lf 16980484325))) (node (node (lf 117108257235077) (lf 954846689523949592) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655861) (lf 86865713889310) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 7305577260705321746440) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310192311) (lf 9002983976757023670310) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48932092846089) (lf 123158389325870) (lf 48932092846089) (lf 48932092846089)) (node (lf 17114325175) (lf 123151745286184) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 1107962482066194444) (lf 8389369941) (lf 8389369941)) (lf 3227907))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 7379400274593406222360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906121) (lf 8265105214304626065460) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 738672807629848598) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750411) (lf 3178857) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 6715326497336932417564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158341) (lf 9298167937122211463254) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114718439) (lf 1108016358136594464) (lf 17114718439) (lf 17114718439))) (node (node (lf 47830836387863) (lf 107212853215260) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107974297) (lf 6715425577628246376478) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973385289) (lf 738665111048454152) (lf 5973385289) (lf 5973385289)) (node (lf 958569) (lf 891820483728162884) (lf 958569) (lf 958569))) (node (node (lf 972878684850667668) (lf 1135007169977540662) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 46734412161093) (lf 98960341893164) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523620447) (lf 9076861010750892507148) (lf 8523620447) (lf 8523620447)) (lf 3195149))) (node (node (node (lf 4764917767) (lf 3342661) (lf 4764917767) (lf 4764917767)) (node (lf 31338833158153) (lf 900803493189976088) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388921925) (lf 9298077847537477845046) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040927463) (lf 9076861016248450646038) (lf 16040927463) (lf 16040927463))) (node (node (lf 9530605704) (lf 3449251) (lf 9530605704) (lf 9530605704)) (node (lf 9002839869819446395028) (lf 85766202310684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 107756703186971) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566579) (lf 8781478931584518651940) (lf 8389566579) (lf 8389566579))) (node (node (lf 118207768879239) (lf 918821190502998046) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 1144001175226941470) (lf 1564851) (lf 1564851)) (node (lf 123709622395033) (lf 9076626821371245559816) (lf 123709622395033) (lf 123709622395033)) (node (lf 2056427) (lf 1098997064119550032) (lf 2056427) (lf 2056427))) (node (node (lf 846763051944411276) (lf 138549404860480) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670170696942895236) (lf 1008918473160097836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338129) (lf 9076536752677232869390) (lf 6510338129) (lf 6510338129)) (lf 3391773)))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (node (lf 53328528793625) (lf 1135019264605519939) (lf 53328528793625) (lf 53328528793625)) (node (lf 40136939708425) (lf 117653516058670) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 7969732111551181389844) (lf 1990885) (lf 1990885))) (node (node (lf 9740205152083657170948) (lf 3424597) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61027123585063) (lf 819738699360550936) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062970472097415308) (lf 1144030862041055296) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040960235) (lf 101160438923296) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980732527781374738436) (lf 711652308504789016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968418967) (lf 7822338307344378200092) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 1107993270875504708) (lf 135804250415303) (lf 135804250415303)) (node (lf 1103514964915290292) (lf 8707908128071660404772) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48930482233367) (lf 10939269164) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 900818886352863272) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 6051171644292049518604) (lf 2056413) (lf 2056413)) (lf 8523849793))) (node (node (node (lf 2483101701) (lf 3375413) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 1144037461594194016) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 9297978767246163886132) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258181) (lf 828744798566613014) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143932939) (lf 3490139) (lf 42333143932939) (lf 42333143932939)) (node (lf 1482805) (lf 9298077831044803428376) (lf 1482805) (lf 1482805)) (node (lf 184724396580940) (lf 9298113888429124780108) (lf 184724396580940) (lf 184724396580940)) (node (lf 1957999) (lf 1107994367903711264) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 1008889885857701912) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772715033) (lf 1134993975837786142) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106603593) (lf 675614713043927048) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144050111280234678) (lf 9076861025044543668262) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 84122774184073) (lf 98960543318068) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575905) (lf 954873077803057192) (lf 4362575905) (lf 4362575905)) (node (lf 8389369885) (lf 7305649320498383061004) (lf 8389369885) (lf 8389369885)) (lf 3326211))) (node (node (node (lf 13221666949) (lf 3506491) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298439) (lf 711652306692849688) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262138234951729288) (lf 9372080995515052818484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 8781388851895389683734) (lf 16443547813) (lf 16443547813))) (node (node (lf 1215997190170861574) (lf 3195245) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134702322573477) (lf 7895918118056491204636) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 882780298318929928) (lf 64327135043605) (lf 64327135043605)) (node (lf 1941737) (lf 7305658340891777351716) (lf 1941737) (lf 1941737))) (node (node (lf 47832447049751) (lf 1008895937198424092) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416630936) (lf 819741997895434270) (lf 12416630936) (lf 12416630936)) (node (lf 6510288921) (lf 9002749773083725561864) (lf 6510288921) (lf 6510288921)) (node (lf 7852597305) (lf 972885277557784644) (lf 7852597305) (lf 7852597305))) (node (node (lf 253979) (lf 112161125400640) (lf 253979) (lf 253979)) (node (lf 97926681079912863791333380) (lf 963870381587218476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523603999) (lf 6051207674188580175886) (lf 8523603999) (lf 8523603999)) (lf 3211535))) (node (node (node (lf 11208302727) (lf 3260743) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378440740) (lf 83565971079192) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 59928820162573) (lf 9371954895824997842998) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 891802890870751264) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 7379508363183486566428) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 118753161642011) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415221) (lf 882795692287361060) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118208171532423) (lf 1008893184392585246) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466539) (lf 9298059819944828796958) (lf 1466539) (lf 1466539)) (node (lf 977398781112287384) (lf 8560172030501967134728) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 139104664527069) (lf 9076861061328427384936) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414155484147122316) (lf 139648916504640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47833655336967) (lf 1008922871206674476) (lf 47833655336967) (lf 47833655336967)) (node (lf 53332287299617) (lf 9003056021156922195982) (lf 53332287299617) (lf 53332287299617)) (lf 3522845)))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 1008922877850550356) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745223) (lf 1008916274136809518) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990887) (lf 8707691946493453205524) (lf 1990887) (lf 1990887))) (node (node (lf 13490004101) (lf 3359063) (lf 13490004101) (lf 13490004101)) (node (lf 11142328842320922066958) (lf 900803493190172696) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040845511) (lf 1135030259721961536) (lf 16040845511) (lf 16040845511)) (node (lf 16040943787) (lf 1098979471933243424) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235091) (lf 819744752580083736) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 9298113862040845713436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 1108015258624950299) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523800631) (lf 9076861023945032040484) (lf 8523800631) (lf 8523800631))) (node (node (lf 31338296188949) (lf 123156241842220) (lf 31338296188949) (lf 31338296188949)) (node (lf 8523358271) (lf 900819985864507432) (lf 8523358271) (lf 8523358271)) (node (lf 1728715) (lf 738667307118886924) (lf 1728715) (lf 1728715)) (lf 1024097))) (node (node (node (lf 4630618117) (lf 3506485) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 1144052852273938499) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147973) (lf 963869282075672628) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 972859988789952534) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758472331) (lf 3408225) (lf 13758472331) (lf 13758472331)) (node (lf 64324987412517) (lf 8265105198911463276568) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 9298167931624653324364) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538450182190) (lf 135247849717792) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7822230218758660702340) (lf 1143997876692082712) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953542169) (lf 1134993975837818910) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288983) (lf 828737101985218568) (lf 6510288983) (lf 6510288983)) (node (lf 7986913385) (lf 9076680890955053170744) (lf 7986913385) (lf 7986913385))) (node (node (lf 119307280507017) (lf 1008913530995081268) (lf 119307280507017) (lf 119307280507017)) (node (lf 581699) (lf 954875276826345512) (lf 581699) (lf 581699)) (node (lf 15101304989) (lf 9002749775282748817420) (lf 15101304989) (lf 15101304989)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981061849222) (lf 7379409281792660979736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167996939) (lf 963870381587300406) (lf 5167996939) (lf 5167996939)) (node (lf 7986815079) (lf 7231871356900223533078) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171591) (lf 3244399) (lf 1171591) (lf 1171591)) (node (lf 101716973625493) (lf 819740897712603164) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974708232082422267924) (lf 882783600545136654) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852679219) (lf 8707610890496253411364) (lf 7852679219) (lf 7852679219))) (node (node (lf 84023517546408279781031942) (lf 1134992876326379548) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1007679) (lf 8264961087021922041886) (lf 1007679) (lf 1007679)) (node (lf 119311441764553) (lf 8707610875103090622472) (lf 119311441764553) (lf 119311441764553)) (node (lf 729145) (lf 9076770969544670511172) (lf 729145) (lf 729145))) (node (node (lf 1269899) (lf 116561319460928) (lf 1269899) (lf 1269899)) (node (lf 125907840344261) (lf 109955995140140) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321375) (lf 6125057700878335901710) (lf 15101321375) (lf 15101321375)) (lf 3195157))) (node (node (node (lf 13355835527) (lf 3490121) (lf 13355835527) (lf 13355835527)) (node (lf 3154485291) (lf 1143997876691894296) (lf 3154485291) (lf 3154485291)) (node (lf 100344827885064449117683724) (lf 963880277192015936) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 1062939679260966944) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 8264961085922410414108) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 135247849324571) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852564533) (lf 7969885242734605287460) (lf 7852564533) (lf 7852564533))) (node (node (lf 7895918115861830975622) (lf 1144001175226966046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575901) (lf 9371864810638310735902) (lf 4362575901) (lf 4362575901)) (node (lf 761939) (lf 8560181037701221892104) (lf 761939) (lf 761939)) (lf 1139548160517701820)) (node (node (lf 86441664369572614550798358) (lf 963880277192015939) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12027736550504384708614) (lf 1144031961552699436) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123709958095064) (lf 738671705165398036) (lf 123709958095064) (lf 123709958095064)) (lf 3522847))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 90117) (lf 90117)) (node (lf 999903581552459926) (lf 1144024264971190339) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503909063) (lf 100059853537326) (lf 15503909063) (lf 15503909063)) (node (lf 843877) (lf 1098959680723746836) (lf 843877) (lf 843877))) (node (node (lf 22541666164741) (lf 3490125) (lf 22541666164741) (lf 22541666164741)) (node (lf 11068316684945203691532) (lf 1143997876691910680) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306960629957) (lf 963882476215304256) (lf 130306960629957) (lf 130306960629957)) (node (lf 7047258153) (lf 882796790993436704) (lf 7047258153) (lf 7047258153))) (node (node (lf 46731190542357) (lf 3441023) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 963856087936139292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103366625961301253300994070) (lf 90170356006948) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461525) (lf 1044925280483409956) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1253401) (lf 109955995164712) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 9298122870339612098590) (lf 4094009373) (lf 4094009373)) (node (lf 778315) (lf 1107960283043332104) (lf 778315) (lf 778315)) (lf 1148555360443678942))) (node (node (node (lf 1597579) (lf 3440941) (lf 1597579) (lf 1597579)) (node (lf 10625756967207516209176) (lf 1008923977362178134) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 44535120437257) (lf 1008923970718318638) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 891794095449096212) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3539287) (lf 9597722763) (lf 9597722763)) (node (lf 7717953587) (lf 1134990677303099416) (lf 7717953587) (lf 7717953587)) (node (lf 130855441318030) (lf 8265096218100487585864) (lf 130855441318030) (lf 130855441318030)) (node (lf 13429720636300764741676) (lf 1044942872669356064) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 99516339658901) (lf 900803493190197272) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558581) (lf 9372080982320913285148) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191327264458147414166) (lf 666607513789169672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 7969876236634862157862) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 31338296188937) (lf 4496818222) (lf 31338296188937) (lf 31338296188937)) (node (lf 8523341871) (lf 112155286831144) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 1044912086343483404) (lf 8389402717) (lf 8389402717)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 3473719) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682161262724) (lf 702645107840745496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107668906181) (lf 8265060178308352278580) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 6789140491931134230550) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093893) (lf 3228003) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 711654505984540700) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 9298167936022699835476) (lf 14430134419) (lf 14430134419)) (node (lf 1958119) (lf 1108013059601661984) (lf 1958119) (lf 1958119))) (node (node (lf 30238247673875) (lf 810737553593761820) (lf 30238247673875) (lf 30238247673875)) (node (lf 4362543145) (lf 1008893184392413214) (lf 4362543145) (lf 4362543145)) (node (lf 53332287332425) (lf 1107960283042938888) (lf 53332287332425) (lf 53332287332425)) (node (lf 974905) (lf 8707908139066776682552) (lf 974905) (lf 974905))) (node (node (lf 119309428007049) (lf 1008906378532118582) (lf 119309428007049) (lf 119309428007049)) (node (lf 1663171) (lf 4295344172) (lf 1663171) (lf 1663171)) (node (lf 14832738461) (lf 8560117989505461846028) (lf 14832738461) (lf 14832738461)) (lf 3293449))) (node (node (node (lf 2617368583) (lf 3227973) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174537) (lf 810731499300388888) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663115) (lf 9298059833138968330294) (lf 1663115) (lf 1663115)) (node (lf 7986798663) (lf 8781623039076013375510) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171597) (lf 3252619) (lf 1171597) (lf 1171597)) (node (lf 6936804533563976614036) (lf 85766202294300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 828744803063103510) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 7969822192339821985828) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985504407) (lf 107212987432990) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548467) (lf 963857187447767070) (lf 1548467) (lf 1548467)) (node (lf 123709622493385) (lf 8560117987306438590472) (lf 123709622493385) (lf 123709622493385)) (node (lf 2072827) (lf 8560262136579375169606) (lf 2072827) (lf 2072827))) (node (node (lf 85837127663781805736280084) (lf 123151745310784) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670172896167502018) (lf 139646432968748) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826975) (lf 7969732108252646506510) (lf 1826975) (lf 1826975)) (lf 3408153)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35736342749213) (lf 1008918473160097859) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535120453701) (lf 109955995140142) (lf 44535120453701) (lf 44535120453701)) (node (lf 106994141370981130044981282) (lf 7231862348601457147924) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205152082650513412) (lf 3342673) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11068532865973856010252) (lf 7896017195049270280216) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 990904631520952460) (lf 963886874261880896) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15638241481) (lf 1107976775717404704) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801187861) (lf 702645109250031640) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 7527172387765978988572) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 891820483057057819) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041812513980628) (lf 1107975676206120996) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48929945346069) (lf 123151745310760) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091061) (lf 4295327784) (lf 16980091061) (lf 16980091061)) (node (lf 1827037) (lf 9003074032256896827400) (lf 1827037) (lf 1827037)) (lf 9408965512754617893054))) (node (node (node (lf 1089541) (lf 3408175) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 1135030262339436640) (lf 1368227) (lf 1368227)) (node (lf 57730333810761) (lf 819754092523339828) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876069) (lf 9076897043945958047764) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3391835) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 7896107267041817853976) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 9372081006510169096264) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676941) (lf 108857020432416) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136316053) (lf 963853888912908312) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558569) (lf 900806791724859422) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 666607517010395144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805189939383) (lf 9076770953051996094502) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84628054144109948558278664) (lf 138549404860462) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 17114325151) (lf 138546787123240) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 6125057699778824273932) (lf 6241820701) (lf 6241820701)) (lf 3260675))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 8264843990133075312664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044953874296258756) (lf 9298122882434240004148) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906676933) (lf 7969732112650693017622) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603750407) (lf 3211625) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568007182266614972436) (lf 711654507326717980) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327403610181) (lf 9371954913417183887446) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040960233) (lf 1108019656671526944) (lf 16040960233) (lf 16040960233))) (node (node (lf 47832447000599) (lf 918820090991370268) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416630964) (lf 810734798640676894) (lf 12416630964) (lf 12416630964)) (node (lf 48933972287513) (lf 7969732104954111623176) (lf 48933972287513) (lf 48933972287513)) (node (lf 958553) (lf 7969885260326791331908) (lf 958553) (lf 958553))) (node (node (lf 972878684850667656) (lf 109962102112320) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 46734412128261) (lf 1008905279020367916) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510338079) (lf 666610812324053006) (lf 6510338079) (lf 6510338079)) (lf 3244301))) (node (node (node (lf 4765048839) (lf 3162439) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999397) (lf 918817891967893528) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710789) (lf 8265096208204882935862) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577798375) (lf 747687700647411744) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 1008892084880785436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 107760394469408) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679253) (lf 9002839860469435924516) (lf 7852679253) (lf 7852679253))) (node (node (lf 118209782161559) (lf 954849988058832926) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564843) (lf 7527172388865490616350) (lf 1564843) (lf 1564843)) (node (lf 1008925627905638600) (lf 7305793433487435923464) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2072701) (lf 1099008059235991632) (lf 2072701) (lf 2072701))) (node (node (lf 990878240020267148) (lf 138546787147840) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172895966150788) (lf 1135019264605519916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510321745) (lf 7231871352502177021966) (lf 6510321745) (lf 6510321745)) (lf 3440925)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 53330676293663) (lf 1144026463994478659) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933703852103) (lf 123151745286190) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876163) (lf 8560027921910960783380) (lf 1876163) (lf 1876163))) (node (node (lf 10268778631) (lf 3473749) (lf 10268778631) (lf 10268778631)) (node (lf 61026049777679) (lf 7379517368183718068248) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 1008923970718318656) (lf 16040681671) (lf 16040681671)) (node (lf 15906726091) (lf 972878680487821344) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840614172431630340) (lf 878288798956634136) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968320663) (lf 8265060165114212745244) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1130538759554515012) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041811574325428) (lf 8781695104366632828964) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 31337759301641) (lf 4496818220) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592311) (lf 918833285130780712) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 666609712812425228) (lf 1827027) (lf 1827027)) (lf 1040481))) (node (node (node (lf 4630585349) (lf 3391797) (lf 4630585349) (lf 4630585349)) (node (lf 29140078370853) (lf 1144037459110920259) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527523827993837576) (lf 900818886352961588) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047258149) (lf 882787994900365334) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 3539291) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579237) (lf 9371864807339775852568) (lf 31339638579237) (lf 31339638579237)) (node (lf 184724396580936) (lf 9371900864724097204300) (lf 184724396580936) (lf 184724396580936)) (node (lf 69826438324271) (lf 127550328799264) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 6641530511650192507012) (lf 1008913529116033048) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825655849) (lf 1144001175226744862) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 675614716265152520) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 882806687403638840) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462613) (lf 954862087988478004) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543137) (lf 963880277192015912) (lf 4362543137) (lf 4362543137)) (node (lf 15101305045) (lf 738667310071709708) (lf 15101305045) (lf 15101305045)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 100066766635142) (lf 6641539518842936737816) (lf 100066766635142) (lf 100066766635142)) (node (lf 1044953874296258696) (lf 900819985864589366) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15369543845) (lf 9002749780780306956310) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480971) (lf 3244397) (lf 10671480971) (lf 10671480971)) (node (lf 134702322573461) (lf 8264852999531353325596) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 76974068596748) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15973843176) (lf 747687703466000420) (lf 15973843176) (lf 15973843176))) (node (node (lf 84022336846697872777953286) (lf 1008892084880957468) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416614552) (lf 7379517371482252951582) (lf 12416614552) (lf 12416614552)) (node (lf 5973286937) (lf 6789149491433807593480) (lf 5973286937) (lf 5973286937)) (node (lf 7852466233) (lf 1044942872669454404) (lf 7852466233) (lf 7852466233))) (node (node (lf 1286299) (lf 112155286855744) (lf 1286299) (lf 1286299)) (node (lf 97926681115941660810297348) (lf 1008906378532012076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321431) (lf 738668406630514702) (lf 15101321431) (lf 15101321431)) (lf 3244303))) (node (node (node (lf 13355786375) (lf 3293511) (lf 13355786375) (lf 13355786375)) (node (lf 89464347826474012186542088) (lf 83567179038744) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 59928551661581) (lf 9372080996614564446262) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 90165322481696) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 8264952078723155656732) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 118757658394656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566549) (lf 7969876235535350530084) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782210711) (lf 1008913529518686238) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150015983770) (lf 9371846796239801221150) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1008925627905540248) (lf 9002893888271801679880) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703836) (lf 9076870070726705397868) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1302559) (lf 139646432993344) (lf 1302559) (lf 1302559)) (node (lf 12027664485213765386246) (lf 1135023662652096556) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6510288929) (lf 9076861011850404134926) (lf 6510288929) (lf 6510288929)) (lf 3359007)))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 1335431) (lf 1335431)) (node (lf 53330676293657) (lf 1135023665269669972) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166964745) (lf 954875276826345518) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892547) (lf 9002839851673342902292) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370117) (lf 3408215) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142328850567594852366) (lf 918817891968090136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14966907023) (lf 1144037459110920256) (lf 14966907023) (lf 14966907023)) (node (lf 9224444023324234301610) (lf 1107986671322202144) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626131) (lf 819738699561877528) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 8265105201110486532124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 1108015261108060268) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 8560118003799113007142) (lf 7986667575) (lf 7986667575))) (node (node (lf 48930482233365) (lf 123151745310764) (lf 48930482233365) (lf 48930482233365)) (node (lf 4228309039) (lf 963870381587218472) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956932425629850) (lf 747674506507845644) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1024065))) (node (node (node (lf 2483200005) (lf 3522869) (lf 2483200005) (lf 2483200005)) (node (lf 98967120789636) (lf 1144052856904466556) (lf 98967120789636) (lf 98967120789636)) (node (lf 110514274869385) (lf 1008905279020466228) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 1071939182068498454) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093899) (lf 3473761) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412501) (lf 9298167903037351002136) (lf 64324987412501) (lf 64324987412501)) (node (lf 5704933395) (lf 9371954907919625748556) (lf 5704933395) (lf 5704933395)) (node (lf 1648378493627318318) (lf 1044953867785797664) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7822230220957683957892) (lf 734173611149213724) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 1144001175226777630) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348761) (lf 882780298318970888) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986913369) (lf 891813886658396216) (lf 7986913369) (lf 7986913369))) (node (node (lf 119309428007063) (lf 1135006073083625524) (lf 119309428007063) (lf 119309428007063)) (node (lf 614467) (lf 1008918473160097832) (lf 614467) (lf 614467)) (node (lf 14832804045) (lf 9076536751577721241612) (lf 14832804045) (lf 14832804045)) (lf 3178761))) (node (node (node (lf 1543577607) (lf 3522881) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981061849222) (lf 7895918115857467949080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679563) (lf 1008906378532094006) (lf 1679563) (lf 1679563)) (node (lf 7047274567) (lf 7231952421693516349462) (lf 7047274567) (lf 7047274567))) (node (node (lf 1302671) (lf 3285391) (lf 1302671) (lf 1302671)) (node (lf 134702591025317) (lf 85766202261532) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726246480931749908) (lf 81372115107860) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 9002758795676143108132) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301523) (lf 1144000075715338268) (lf 87421443301523) (lf 87421443301523)) (node (lf 417835) (lf 9297978755151535980574) (lf 417835) (lf 417835)) (node (lf 119311441764505) (lf 9002758780282980319240) (lf 119311441764505) (lf 119311441764505)) (node (lf 7047159865) (lf 9076861041537218084932) (lf 7047159865) (lf 7047159865))) (node (node (lf 1286173) (lf 117653516083264) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 116553870213164) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827031) (lf 6789140487533087719438) (lf 1827031) (lf 1827031)) (lf 3277077))) (node (node (node (lf 11208417415) (lf 3375437) (lf 11208417415) (lf 11208417415)) (node (lf 128654337392778) (lf 83567179055128) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344827939109294114947084) (lf 1008916274136809536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 1071946878649925664) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 9297978754052024352796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 135250333057056) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 8560181053094384680996) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026205551489900690) (lf 10939105320) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8389140541) (lf 8265096195010743402526) (lf 8389140541) (lf 8389140541)) (node (lf 761931) (lf 9002902895471056437256) (lf 761931) (lf 761931)) (lf 9335178535360133824700)) (node (node (lf 86441664369572614550798350) (lf 1008916274136809539) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14430052551) (lf 1135030259721961516) (lf 14430052551) (lf 14430052551)) (node (lf 123709958095064) (lf 828743699054985236) (lf 123709958095064) (lf 123709958095064)) (lf 3244321))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 155653) (lf 155653)) (node (lf 999903581552459918) (lf 954875276826345539) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14430036103) (lf 900819985864507438) (lf 14430036103) (lf 14430036103)) (node (lf 827459) (lf 1107966880112705556) (lf 827459) (lf 827459))) (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532865973856059428) (lf 6715425574329711493144) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 121509793800333) (lf 1008918473160097856) (lf 121509793800333) (lf 121509793800333)) (node (lf 7047028777) (lf 91264834125856) (lf 7047028777) (lf 7047028777))) (node (node (lf 46732801155093) (lf 3473791) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 1008892084880932892) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 137999715794980) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 1062939679261327396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 18143619768341) (lf 109964249595944) (lf 18143619768341) (lf 18143619768341)) (node (lf 8389107757) (lf 9298167906335885885470) (lf 8389107757) (lf 8389107757)) (node (lf 680011) (lf 8560262102494514708488) (lf 680011) (lf 680011)) (lf 1148555360443678910))) (node (node (node (lf 1335443) (lf 3457325) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 1135024764781297750) (lf 303139) (lf 303139)) (node (lf 57730333745221) (lf 1135024762163740718) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990851) (lf 972858889278717972) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3178841) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 1143997876692058136) (lf 12282405043) (lf 12282405043)) (node (lf 130856783528078) (lf 8265105225299742343240) (lf 130856783528078) (lf 130856783528078)) (node (lf 16980484331) (lf 1062957271447273504) (lf 16980484331) (lf 16980484331))) (node (node (lf 117108525703317) (lf 918817891968114712) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772813353) (lf 810734797835272222) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571222) (lf 6789068426640514777096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 1098969576328790054) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 48930482233353) (lf 123156241842222) (lf 48930482233353) (lf 48930482233353)) (node (lf 8523341855) (lf 116553870213160) (lf 8523341855) (lf 8523341855)) (node (lf 6510321693) (lf 1062926485121400844) (lf 6510321693) (lf 6510321693)) (lf 3195139))) (node (node (node (lf 11074084997) (lf 3506487) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 6641530511643681980440) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 8265096207105371308084) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 7231862349700968775702) (lf 15638241477) (lf 15638241477))) (node (node (lf 918820095354028164) (lf 3309923) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93089501971846011145191444) (lf 711654506118758428) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 9371954912317672259668) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2089199) (lf 1099008059235991584) (lf 2089199) (lf 2089199))) (node (node (lf 47830433718291) (lf 89620667170844) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362543129) (lf 1134993975837835294) (lf 4362543129) (lf 4362543129)) (node (lf 6510288981) (lf 6125057697579801018376) (lf 6510288981) (lf 6510288981)) (node (lf 7986815065) (lf 9003056044246666379320) (lf 7986815065) (lf 7986815065))) (node (node (lf 828746454143238280) (lf 1008913531129298998) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1728707) (lf 112155286683692) (lf 1728707) (lf 1728707)) (node (lf 16980353181) (lf 8707691942095406694412) (lf 16980353181) (lf 16980353181)) (lf 3326217))) (node (node (node (lf 4764852231) (lf 3260741) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999399) (lf 819738698689347608) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772246155) (lf 7822338321638029361206) (lf 15772246155) (lf 15772246155)) (node (lf 7986798631) (lf 9076770944255903072278) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171593) (lf 3375481) (lf 1171593) (lf 1171593)) (node (lf 9002857885867424759972) (lf 1008892084880769052) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 90168208162848) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 8560118002699601379364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171548823) (lf 900806791724818462) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548459) (lf 1008893184392560670) (lf 1548459) (lf 1548459)) (node (lf 123709622493337) (lf 8707691939896383438856) (lf 123709622493337) (lf 123709622493337)) (node (lf 2089211) (lf 9076861042636729712710) (lf 2089211) (lf 2089211))) (node (node (lf 85837127663781805736280076) (lf 123158389325888) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7822338331541218279556) (lf 1008916274136809516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587295) (lf 8560027918612425900046) (lf 17114587295) (lf 17114587295)) (lf 3424537)))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 53328528793629) (lf 1008918479804039244) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933166964805) (lf 112155286831150) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 7305649324896429572116) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869319544422404) (lf 3375445) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 25841409253391) (lf 8264952076524132401176) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062962225558880396) (lf 1008922871206674496) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 128108541542600) (lf 882806686598234144) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46732801122309) (lf 878287699444989976) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669479) (lf 8265042150715703230492) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 891820486613844036) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980596) (lf 8560262117887677497380) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 18143619768329) (lf 123158389325864) (lf 18143619768329) (lf 18143619768329)) (node (lf 16980091037) (lf 4295344168) (lf 16980091037) (lf 16980091037)) (node (lf 1810643) (lf 9076861008551869251592) (lf 1810643) (lf 1810643)) (lf 1040509))) (node (node (node (lf 872488965) (lf 3440943) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 1135030259721961539) (lf 1400995) (lf 1400995)) (node (lf 48933703852041) (lf 7527091336166825705524) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315726437) (lf 738672804677025814) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 8265042148516679974936) (lf 16308953267) (lf 16308953267)) (node (lf 1513262256791060552) (lf 7896161338824648720460) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16980484301) (lf 1044943972181000224) (lf 16980484301) (lf 16980484301))) (node (node (lf 99516339626117) (lf 963877532842246168) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558553) (lf 963857187447570462) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 7969660047360073564168) (lf 1777753) (lf 1777753)) (node (lf 1144050111280365782) (lf 8707908129171172032550) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 84628054252200188107210772) (lf 819754099167117364) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 139650796011678) (lf 139646432968744) (lf 139650796011678) (lf 139650796011678)) (node (lf 8389369933) (lf 6789140486433576091660) (lf 8389369933) (lf 8389369933)) (lf 3293443))) (node (node (node (lf 13221601413) (lf 3440955) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 9297861658262689251352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 972888033719779464) (lf 9298167918430513791028) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906676901) (lf 8560027923010472411158) (lf 15906676901) (lf 15906676901))) (node (node (lf 1215988393071165446) (lf 3309929) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 93091568025198314593222676) (lf 7379409283991684235292) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972254741) (lf 9372081014206750490710) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958125) (lf 6789149506826970382372) (lf 1958125) (lf 1958125))) (node (node (lf 47832446984211) (lf 954852741669879836) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717040857240) (lf 8264952079822667284510) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973385241) (lf 8560027915313891016712) (lf 5973385241) (lf 5973385241)) (node (lf 958521) (lf 8560181070686570725444) (lf 958521) (lf 958521))) (node (node (lf 972878684850651272) (lf 109955995164736) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 97926681115943860034904130) (lf 1135006070465789996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8523604055) (lf 6051198666989325418510) (lf 8523604055) (lf 8523604055)) (lf 3260685))) (node (node (node (lf 9597689991) (lf 3211591) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 963853888912687128) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 8265105215404137693238) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 828752495148040224) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 1134992876326207516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 108856349032475) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679221) (lf 9076626836764408348708) (lf 7852679221) (lf 7852679221))) (node (node (lf 118208171532435) (lf 963857187447791646) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564827) (lf 7896107270340352737310) (lf 1564827) (lf 1564827)) (node (lf 8265118743802991411352) (lf 882780299124572168) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 8389566573) (lf 1108015258624950352) (lf 8389566573) (lf 8389566573))) (node (node (lf 990895282651873428) (lf 138551552344128) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 1144026463994478636) (lf 1630279) (lf 1630279)) (node (lf 6510321697) (lf 9002893891570336563214) (lf 6510321697) (lf 6510321697)) (lf 3473693)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 35736342732825) (lf 963886874261880899) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874311) (lf 138546787123246) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876131) (lf 828743700665794580) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370119) (lf 3490133) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142112669538808283150) (lf 8264961083723387158552) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13624729743) (lf 1135024762163740736) (lf 13624729743) (lf 13624729743)) (node (lf 15906726059) (lf 1044936275599491104) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657363) (lf 810737553325326360) (lf 86321931657363) (lf 86321931657363)) (node (lf 7010591510958326464662) (lf 9298077833243826683932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1098987168514752539) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 9003056033251550101540) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 13086752812) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592303) (lf 1008905279020367912) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 6051198665889813790732) (lf 1827019) (lf 1827019)) (lf 1040449))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 1144037463741677664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877768) (lf 918833285130879028) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852630117) (lf 891795194289324054) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797112474035109892) (lf 3318163) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339638579221) (lf 7896161310237346398232) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513262256791060552) (lf 8265105227498765598796) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826438291503) (lf 129749620490272) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822122132367603810436) (lf 1134996726496591896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825655833) (lf 86865713922078) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603545) (lf 738665108095631368) (lf 48934106603545) (lf 48934106603545)) (node (lf 1144050110474928310) (lf 8560172056890246201400) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 119307280507029) (lf 1008905283517022260) (lf 119307280507029) (lf 119307280507029)) (node (lf 11806208975238779568160) (lf 1008916274136809512) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15101305037) (lf 7969732107153134878732) (lf 15101305037) (lf 15101305037)) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 126456052375714) (lf 6715326495137909162008) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 918834384642506806) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 9076536757075279380502) (lf 1892455) (lf 1892455))) (node (node (lf 1171595) (lf 3162479) (lf 1171595) (lf 1171595)) (node (lf 103916265447589) (lf 9297870667660967264284) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762089264516544363790356) (lf 828739305504964620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 7969741127546529169444) (lf 1990771) (lf 1990771))) (node (node (lf 84023517438318590189256710) (lf 1008913529384468508) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516147) (lf 7527091324072197799966) (lf 516147) (lf 516147)) (node (lf 103971162662587912732344344) (lf 7969741112153366380552) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 860249) (lf 1098986069003206724) (lf 860249) (lf 860249))) (node (node (lf 1302683) (lf 112163272884288) (lf 1302683) (lf 1302683)) (node (lf 97926681115943859833552900) (lf 1135007169977434156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 882783596853854222) (lf 1843423) (lf 1843423)) (lf 3260687))) (node (node (node (lf 10134610055) (lf 3342663) (lf 10134610055) (lf 10134610055)) (node (lf 10920940896786378440712) (lf 1008889885857513496) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 100344827939109294114947140) (lf 918844280247222336) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 972867685371379744) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 9297969746852769595420) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834291348) (lf 118755510911008) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8389566517) (lf 8560172045895129923620) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782145159) (lf 1134996726899245086) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 8265060166213724373022) (lf 4362575925) (lf 4362575925)) (node (lf 1008925627771322520) (lf 891787498379329544) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1139548161054703804) (lf 9076897092324469669996) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 18144022421519) (lf 139651063988288) (lf 18144022421519) (lf 18144022421519)) (node (lf 12027736542807803314182) (lf 1008923970718318636) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6510223393) (lf 6051207677487115059220) (lf 6510223393) (lf 6510223393)) (lf 3408159)))) (node (node (node (node (lf 1597575) (lf 3506473) (lf 1597575) (lf 1597575)) (node (lf 10625612834976808796184) (lf 1135023662652096579) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 57729259986953) (lf 1008918473160097838) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892515) (lf 7305793440084505690132) (lf 1892515) (lf 1892515))) (node (node (lf 13490135177) (lf 3424599) (lf 13490135177) (lf 13490135177)) (node (lf 11142328850567594819598) (lf 954846689523925016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040648847) (lf 1144052852273938496) (lf 16040648847) (lf 16040648847)) (node (lf 1941613) (lf 891820483057057824) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 89620398735384) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 9298122869240100470812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 1108015258960576620) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975031351) (lf 8707691956389057855526) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759285257) (lf 123158389325868) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309023) (lf 1008906378532012072) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 828739301008474124) (lf 1810525) (lf 1810525)) (lf 8389402689))) (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 125356406513826) (lf 5829873772398985314328) (lf 125356406513826) (lf 125356406513826)) (node (lf 128107668906183) (lf 1135006070465888308) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564517) (lf 1098960780235374614) (lf 7852564517) (lf 7852564517))) (node (node (lf 10537246853) (lf 3514795) (lf 10537246853) (lf 10537246853)) (node (lf 31339638464533) (lf 9371954879332323426328) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 9372081008709192351820) (lf 14430150867) (lf 14430150867)) (node (lf 17114718443) (lf 1098997064119549984) (lf 17114718443) (lf 17114718443))) (node (node (lf 7822230220957885309060) (lf 711654507528044572) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638497305) (lf 86865713938462) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973401673) (lf 972852292208558088) (lf 5973401673) (lf 5973401673)) (node (lf 7986913337) (lf 1044936275599687736) (lf 7986913337) (lf 7986913337))) (node (node (lf 101715094446217) (lf 100066497396790) (lf 101715094446217) (lf 101715094446217)) (node (lf 680003) (lf 1135030259721961512) (lf 680003) (lf 680003)) (node (lf 16980353237) (lf 747674509326467084) (lf 16980353237) (lf 16980353237)) (lf 3211529))) (node (node (node (lf 2617319431) (lf 3547567) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174565) (lf 8264852997332330070040) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772262603) (lf 1135007169977516086) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 828744800177422358) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480971) (lf 3309935) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025301) (lf 900805692213231644) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400518164) (lf 828743699054944276) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662547) (lf 7231952429390097743908) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834835) (lf 819741998096760862) (lf 100615582834835) (lf 100615582834835)) (node (lf 1007659) (lf 900806791725056030) (lf 1007659) (lf 1007659)) (node (lf 123709622509769) (lf 7231952413996934955016) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872483031964266987576) (lf 972886377069412422) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 18143888187405) (lf 117660831105088) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853765) (lf 117653516058668) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587351) (lf 7231862345302922264590) (lf 17114587351) (lf 17114587351)) (lf 3162391))) (node (node (node (lf 13355901063) (lf 3391821) (lf 13355901063) (lf 13355901063)) (node (lf 24741897609229) (lf 900803493190025240) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939107644646129676) (lf 1135017065582231616) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 1098968476816801824) (lf 1908841) (lf 1908841))) (node (node (lf 29139004465171) (lf 3359103) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855654) (lf 900805692213428252) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 135248185573408) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329169461) (lf 8707755005684329529380) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026202252887867526) (lf 10939121704) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074925) (lf 9298113863140357341214) (lf 4094074925) (lf 4094074925)) (node (lf 1007709) (lf 972852292208951304) (lf 1007709) (lf 1007709)) (lf 2089087)) (node (node (lf 86441664369572064459407374) (lf 1008916280780783688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503794375) (lf 1144037459110920236) (lf 15503794375) (lf 15503794375)) (node (lf 15101313244) (lf 882786895388737556) (lf 15101313244) (lf 15101313244)) (lf 3277089))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 286725) (lf 286725)) (node (lf 8191210140077751713934) (lf 963882476215304259) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486466154191170060422) (lf 1008906378532012078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827427) (lf 6125057704176870785044) (lf 827427) (lf 827427))) (node (node (lf 9740061028098481635332) (lf 3211601) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11068532865973856059404) (lf 810731500105793560) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 1135019264605519936) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282128667113555558440) (lf 1044926379994693664) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 29139004465157) (lf 3506559) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015777091751) (lf 1134992876326354972) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 101163324801080) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664330421) (lf 1071946878650286116) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13745439023113) (lf 112161125400616) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107741) (lf 9371954882630858309662) (lf 8389107741) (lf 8389107741)) (node (lf 1007699) (lf 8707908112678497615880) (lf 1007699) (lf 1007699)) (lf 1148555360443547838))) (node (node (node (lf 1597587) (lf 3506477) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 1135024762163740739) (lf 319523) (lf 319523)) (node (lf 48933166948361) (lf 1135030259721961518) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990819) (lf 1044916484390387732) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3277145) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 7527172385566955733016) (lf 12148170899) (lf 12148170899)) (node (lf 130856783495310) (lf 9298167929425630068808) (lf 130856783495310) (lf 130856783495310)) (node (lf 15906726093) (lf 1098986069003108384) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516071190661) (lf 954852741401444376) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 819741997224230942) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076770979996205891734) (lf 7231790284410349322248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323383) (lf 8560262118987189125158) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 48932092911641) (lf 123151745310766) (lf 48932092911641) (lf 48932092911641)) (node (lf 12819292319) (lf 117653516058664) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 1071933684510359564) (lf 6241820749) (lf 6241820749)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 3522871) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 702645109048705048) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595131529) (lf 9298113875234985246772) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 7305649325995941199894) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3342691) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 6641539521041959993372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 9372081013107238862932) (lf 1744981) (lf 1744981)) (node (lf 17114718443) (lf 1108015258624950304) (lf 17114718443) (lf 17114718443))) (node (node (lf 30238650343447) (lf 85766403784732) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 1144001175226794014) (lf 3825541145) (lf 3825541145)) (node (lf 53332287332377) (lf 6789140484234552836104) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986815033) (lf 9076861034940148318264) (lf 7986815033) (lf 7986815033))) (node (node (lf 972861642219094152) (lf 1135007172595253302) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1613893) (lf 123151745138732) (lf 1613893) (lf 1613893)) (node (lf 6510338135) (lf 1098955282677628940) (lf 6510338135) (lf 6510338135)) (lf 3178765))) (node (node (node (lf 2617434119) (lf 3293509) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241161) (lf 83567179005976) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 8265060179407863906358) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 9003056025554968707094) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155209) (lf 3424633) (lf 1155209) (lf 1155209)) (node (lf 9002857885867424759956) (lf 1134992876326191132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 101163324604448) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 8707691955289546227748) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834823) (lf 900806791725080606) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548443) (lf 1134993975837982750) (lf 1548443) (lf 1548443)) (node (lf 119311307448473) (lf 9002839845076273135624) (lf 119311307448473) (lf 119311307448473)) (node (lf 2056435) (lf 1044953867785797712) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663780156267462668) (lf 138546787123235) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412634141899923931268) (lf 1135017065582231596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 9002749776382260445198) (lf 1843297) (lf 1843297)) (lf 3375389)))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1138821) (lf 1138821)) (node (lf 35736342749209) (lf 1135019267223158860) (lf 35736342749209) (lf 35736342749209)) (node (lf 57729259987013) (lf 116553870213166) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 738671708118220820) (lf 1925349) (lf 1925349))) (node (node (lf 9740205152083657170950) (lf 3391829) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 34637770711055) (lf 9371756720948718764056) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097464460) (lf 1135023662652096576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449976939) (lf 891813885987192864) (lf 7449976939) (lf 7449976939))) (node (node (lf 83417800140907063963435012) (lf 734173610880778264) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669463) (lf 9298059818845317169180) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 972885277557686299) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513849524) (lf 9076770951952484466724) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 31338296188951) (lf 138549404860456) (lf 31338296188951) (lf 31338296188951)) (node (lf 138551150149788) (lf 98960341893160) (lf 138551150149788) (lf 138551150149788)) (node (lf 1810635) (lf 639588115048153100) (lf 1810635) (lf 1810635)) (lf 8523849825))) (node (node (node (lf 1409359877) (lf 3457327) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 1135030264486920288) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 8264961099116549947444) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852597349) (lf 747680004065984534) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3473755) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 8265060162915189489688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 184723389907016) (lf 8265096220299510841420) (lf 184723389907016) (lf 184723389907016)) (node (lf 1135037413930598604) (lf 1098987168514752544) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108525670533) (lf 1008895936929988632) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543159) (lf 1008893184392364062) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348821) (lf 8559955857719852957704) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050111280365750) (lf 9003056034351061729318) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 84628054252200188107194376) (lf 98966985769012) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4362592289) (lf 918844280247222312) (lf 4362592289) (lf 4362592289)) (node (lf 6241755165) (lf 7231862344203410636812) (lf 6241755165) (lf 6241755165)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 3473723) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 9371648634557661675544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044945627757707400) (lf 9371954894725486215220) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547845) (lf 8707601875600417259542) (lf 16443547845) (lf 16443547845))) (node (node (lf 1215997189164187654) (lf 3342697) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 101716973740197) (lf 7526983236581629083676) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 9372081019704308629600) (lf 64327403610133) (lf 64327403610133)) (node (lf 1958121) (lf 7231871364596804927524) (lf 1958121) (lf 1958121))) (node (node (lf 47830836371463) (lf 963856087936163868) (lf 47830836371463) (lf 47830836371463)) (node (lf 101717040857240) (lf 9297969747952281223198) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510288969) (lf 8707601867903835865096) (lf 6510288969) (lf 6510288969)) (node (lf 7852597337) (lf 9002902928456405270596) (lf 7852597337) (lf 7852597337))) (node (node (lf 237595) (lf 109964249595968) (lf 237595) (lf 237595)) (node (lf 97926090784102505085681668) (lf 100059853537324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376054815) (lf 675618011578810382) (lf 6376054815) (lf 6376054815)) (lf 3162383))) (node (node (node (lf 10134560903) (lf 3227975) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 1008889885857480728) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 9298167919530025418806) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 882795691481792544) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422740499) (lf 3375485) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 810733699129049116) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 108859906113568) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415253) (lf 7305793448880598712356) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100615985488007) (lf 1008895937332641822) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056383) (lf 8265042151815214858270) (lf 2056383) (lf 2056383)) (node (lf 1008925627905638552) (lf 7969876220142187741192) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 114852565098911132447113276) (lf 9076861052532334362712) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990895282651873420) (lf 139646432968739) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 56630687899719) (lf 963886874261880876) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510288977) (lf 9002902898769591320590) (lf 6510288977) (lf 6510288977)) (lf 3490077)))) (node (node (node (node (lf 1138823) (lf 3375401) (lf 1138823) (lf 1138823)) (node (lf 53328528777241) (lf 1008922871206674499) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453641) (lf 139646432968750) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925351) (lf 7969822183543728963604) (lf 1925351) (lf 1925351))) (node (node (lf 10268778629) (lf 3539285) (lf 10268778629) (lf 10268778629)) (node (lf 11142328850567594852390) (lf 9297978751853001097240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040681615) (lf 1144031961552699456) (lf 16040681615) (lf 16040681615)) (node (lf 16040943819) (lf 1062950674377408544) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190675) (lf 810731500307120152) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 8265096193911231774748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1108004263508508699) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800663) (lf 9076843009546522525732) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619751945) (lf 116553870237740) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592287) (lf 100059853537320) (lf 4362592287) (lf 4362592287)) (node (lf 1826971) (lf 6051207673089068548108) (lf 1826971) (lf 1826971)) (lf 8523620417))) (node (node (node (lf 2483134469) (lf 3473717) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 1144052854756982908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119310502125765) (lf 954862082686713908) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693637) (lf 82468741054486) (lf 7315693637) (lf 7315693637))) (node (node (lf 10537246859) (lf 3375457) (lf 10537246859) (lf 10537246859)) (node (lf 29140480991253) (lf 8265096191712208519192) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 9298122895628379537484) (lf 1728595) (lf 1728595)) (node (lf 1648386740300103782) (lf 134148203872288) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 7822230220957885309074) (lf 1134990677303123992) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953542185) (lf 1008893184392396830) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348809) (lf 747672307484590088) (lf 53332287348809) (lf 53332287348809)) (node (lf 974965) (lf 8707746009480191049784) (lf 974965) (lf 974965))) (node (node (lf 101715094462601) (lf 1008905279020490804) (lf 101715094462601) (lf 101715094462601)) (node (lf 565315) (lf 1135017065582231592) (lf 565315) (lf 565315)) (node (lf 16980386013) (lf 8560027917512914272268) (lf 16980386013) (lf 16980386013)) (lf 3514795))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 126455045701766) (lf 711652308303462424) (lf 126455045701766) (lf 126455045701766)) (node (lf 7181279307) (lf 954863182198341686) (lf 7181279307) (lf 7181279307)) (node (lf 7449944167) (lf 6789149499130388987926) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480967) (lf 3211631) (lf 10671480967) (lf 10671480967)) (node (lf 134702859493557) (lf 9371657643955939688476) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726248130400632852) (lf 738668412469018638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 8560036937906308562980) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517546404981246148614) (lf 1134996726765027356) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516139) (lf 7896026205547059920926) (lf 516139) (lf 516139)) (node (lf 123709622509781) (lf 8560036922513145774088) (lf 123709622509781) (lf 123709622509781)) (node (lf 860217) (lf 8560262135479863541828) (lf 860217) (lf 860217))) (node (node (lf 1269907) (lf 116553870237760) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 1144014369366392876) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114603743) (lf 1107963581577822222) (lf 17114603743) (lf 17114603743)) (lf 3326223))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378424328) (lf 1134990677302935576) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 100344237589254090412032012) (lf 954873077803057216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 1044925280483049504) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 819740898383806492) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 129750627352608) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 891802891542118436) (lf 7852564565) (lf 7852564565))) (node (node (lf 6715326495144419672198) (lf 1134993975838007326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575917) (lf 9298077834343338311710) (lf 4362575917) (lf 4362575917)) (node (lf 778333) (lf 7969885227341442498568) (lf 778333) (lf 778333)) (lf 1139548161054572732)) (node (node (lf 86440483642843358226989070) (lf 918844280247222339) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 98531217821732469624815622) (lf 1135024762163740716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106389051217826615441096736) (lf 675621313334919188) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3440927)))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 1204363) (lf 1204363)) (node (lf 10625756950164884652056) (lf 1144030862041055299) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 48933703852101) (lf 1135019264605519918) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990891) (lf 882786896194338836) (lf 1990891) (lf 1990891))) (node (node (lf 900803497552822404) (lf 3473751) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466419) (lf 963853888912883736) (lf 1466419) (lf 1466419)) (node (lf 130856783528134) (lf 8265060189303468556360) (lf 130856783528134) (lf 130856783528134)) (node (lf 68726792233005) (lf 107757508788256) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283283) (lf 83567380529176) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 9298167905236374257692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1130538762238869612) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 9002839861568947552294) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 48929945329673) (lf 138549404860460) (lf 48929945329673) (lf 48929945329673)) (node (lf 8523341879) (lf 1144014369366392872) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 882782497342226444) (lf 6510321749) (lf 6510321749)) (lf 794689))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (node (lf 125355399856260) (lf 702645107438092312) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125705) (lf 1144013269854847028) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 1107967979624333334) (lf 6778560549) (lf 6778560549))) (node (node (lf 13758472325) (lf 3162467) (lf 13758472325) (lf 13758472325)) (node (lf 64325255864357) (lf 9372080980121890029592) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 8265105231896812109908) (lf 16309199059) (lf 16309199059)) (node (lf 1958123) (lf 1108004263508508704) (lf 1958123) (lf 1958123))) (node (node (lf 1237015) (lf 878288799225069596) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 900806791724908574) (lf 3825639465) (lf 3825639465)) (node (lf 48934106505241) (lf 1044909887320227848) (lf 48934106505241) (lf 48934106505241)) (node (lf 974953) (lf 1062950674377605176) (lf 974953) (lf 974953))) (node (node (lf 119307280490633) (lf 100060054945846) (lf 119307280490633) (lf 119307280490633)) (node (lf 1614019) (lf 1144037459110920232) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 7231952416195958210572) (lf 14832803997) (lf 14832803997)) (lf 3227913))) (node (node (node (lf 4764803079) (lf 3178821) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 9297870665461944008728) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 1144014369366474806) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 7969822184643240591382) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671480967) (lf 3342703) (lf 10671480967) (lf 10671480967)) (node (lf 134702859460773) (lf 1008892084880736284) (lf 134702859460773) (lf 134702859460773)) (node (lf 117112149942421) (lf 828743703551475732) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 7305739405685070168100) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879251) (lf 89620801388574) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558540946620442) (lf 918821190502973470) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509721) (lf 828737103596027912) (lf 123709622509721) (lf 123709622509721)) (node (lf 1024123) (lf 1044943972181082182) (lf 1024123) (lf 1024123))) (node (node (lf 85835946946058649289785356) (lf 123151745286179) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 125908377247941) (lf 123151745286188) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038111) (lf 7305649321597894688782) (lf 14967038111) (lf 14967038111)) (lf 3211543))) (node (node (node (lf 13356032135) (lf 3440973) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 1008889885857529880) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 1144024264971190336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047274569) (lf 1107975676205760544) (lf 7047274569) (lf 7047274569))) (node (node (lf 46731190509587) (lf 3383707) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 918820090991345692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 138005219033120) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 9002902910864219226148) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026205551489900678) (lf 10939269160) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094074909) (lf 9371900839435329765406) (lf 4094074909) (lf 4094074909)) (node (lf 761883) (lf 1044909887320621064) (lf 761883) (lf 761883)) (lf 8523800687)) (node (node (lf 855771350710796430) (lf 1135017068199903304) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13490512007) (lf 98960341893166) (lf 13490512007) (lf 13490512007)) (node (lf 15101313240) (lf 891794094777696276) (lf 15101313240) (lf 15101313240)) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p29705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bc427183bf0c8a436e22183e8a05f089c0c982f1205e023a86cc1a31ce5434e77b805f1e021d6477090d31da608ac3378fe504b2392418681951e16023c80f90c6a1a73c048698ef6a1af0ee41138667049a0fdc17790d589ee1cca869ce7300be069486650ad9dee3c0402f8f0b218e21ac47587bb215943467808e730bfe17cc1d98c7aa19f1a3c78350cd811e432e3e290c990a621d481a50c78772198c27c83f6a07340e447588c90d0d43161d590c38bca080a860c2ef06a142fe006801d0c9e13841f450bd9f6e21b285dc7491e1142e61279015a02a205285bc00d003242d627282dd02712046113818f05e209940a98811049942ce39f8f0aa16322d440950af8306070c0de8f011c1e13ec07681548f471e8c42f50ad811e42ae0d28e72a153187c38550a7876e18ec26583d2a02b214c43a83f48a530f0421d90148a4f149c2c98528a14b156c851c4bd0a49428636d864f0c51427e00480cca13b13341e95091876e01a420784ff211e42440ab509b8aea0fec2b750998c9e138480b4f87877e3e1a84bc18d1ce5425617c907aa12700c40168db282ab0ee41fb815521230bb4438508f8cc613fc1fb508d916a1f0a845c1b900de027a18ec67700e6101a18dc31b06d20c72844c06103ea0552843c6430d19421603080a100153ffe1128ffea0f7089c83d5083901e420647187d2a0ff144c203507d802200340bb507b8cba019c126481190220bb646d87e085d30bb41b182e8a0f3176c1fd8520a0ef16cc2e985f89f6b01fc7da5075824a16fc27750738baa17f2838c5e10d8a1e0a837c37b06ea0ddc5e6506da0da1e743cb8bc0a0db2ef43c88bbea0d716442c583a90f0d41a60bf8dfb033e3a4a0bfc19d035238020bdc17f003205ea833d06720d239dc1348e94a0d309b41378e6ca0cf34fc69c826b1a694196114804b0475418e1a38343150d418622d84a0a0bf03c409947138b66158c2fc470f8e26184438740bb803e02ec7c7505d8b6e17f282dc8f7104b238441250598dea1bec647505784f20a6a121c6530485415626f859aa0a71b6c38650518db6193c386420586ce0d842ec820481bb0374014504f81e205e2826c853119d08d61128037050208d2825c0f1027141262ed859a8e6b1b6c38847318e62186439a40f783aa03dc2cd504784563f12822c58b0b1e127a821c3bf0b6616d41f546018f1a2a922ffc6010b1617fa420c8e9108141061df864f07d616fc2748f7a83df074c0f7503f897e1b92811c05f204540f6179824ca0771eec3d1c7a3207321ac1fa5037803618a281ac66707eb0ee41fa5033805a00dc6a85031877201ac1fb47af90261ebc43983f8a05f0934816cf850f7540ae2ea84a0a05319d4038825690032004813c8ed0f7940767c288c8a027404c80e808aa04b4034442502387720fd4810c08b203f21ac80ec8eb0f75406e269901991ea22464748890a02f0efc2229015808e0fa2809c3b9044e202c435824d0e360fda808c335068a314a473c00b0ffe23ac3d047b58f6a239a807c3b707a14036475886aa017089411a500995fa2b341078a48a0031d9c8005007876e18c421083d0a00b116c24550038baa17e2800c6dd0b353ffe15e8633007608da7fec7070eed3fee07881349ff317941d587889f130e9c7c44ff78b760f5c2454ff58eca177439487868af707441ce814703f111fe38186ff0c51080e0ea820288f311e42bd847e9fe714147f8cfb10fed1de62e08778827b1d8c3bb87790db619243144137826e004409e4fef8452011432882db04813fb602883e49fd7002c3d3c7a70f491f9647487e49fd319141f14fe78c6608d27f2c22b061609627f1c3a90f093f86272856e9fbf14442034fdd845619bc12b4fdb8cee1b6c18787329fb30ab41b94fd78b76123a18bc2a5062d3f5602881389fa703c40be478b8eca1e2a7e8c4bd0b353f3e325848307c53f362dd859a91ab23ac46a4fcb8ca6014c1f34fc9916a219a7e3c8ed1001202636d87328f671ecc40448a7805202b60ec80ac8fe7236c453412f825e1fca12dc76504b619d433c878a9f8b19e412c4fc381e205da097c8ff116d0476097811d005104a608c8129005107b62df81ec9f8316ec2764fbf90c61f2e47187ca9f7b236c3ed48d391c6234a41dc5b70b722c523dcc7b910753eee2db838b1f731d8c3bc4fb791da21827dac67b04b1226647f88989f671fa445c482191e62082450c8bd11413ec63da889c9f5f228445e88449f4f074c7d3480790ce22d44034fad906a23a43f54fab82ca072a7d3c5c51f4d1e163b287849f53218447688ca9f4f0e340f74fa5906a23a447a4ebb9d761d3c3a88e929d773a543a98eba9d833a6475e875b1d813e8e1198e6c91f31edc47c4fa1845a08bc1b94f9f87263e2a7cec8570fd323cc3f440f781ee080a419c8f310653e6e1e183c50b353e6636d870e9f2f14cc25c84d69f2b12e42824f93898a166a7c8c38902463dea7c7c1ef03d60e2409c4c05872a0e4c6024f8d85360d6c17f4f8b85420bfa7c4c1d502c6080a7c3c64f07d13e16475880a90b71ee442d48bf8f4622fc305482f91c220ba414c8ff10513e0e07880289f0307541024f7f897a13ba478c8f311e13df642a88fd91fe1fca3f7c8ff11f91ede3db87ee83db074c09281ec9ef7074c0f64f7988ba12227bbc461093d) (ReplayFast.packedGroup 6 0x8ac3378259210e0c348904a7d9dc229f48938183013e010c70781991ce5449e2248f01034e39ca869d01307ed29f67708a7d0c56449c86950df80d6039c0728db31bc2028414983f5019e420443750d39dc21a3433590de94fb3b848698a7d1c9143462df81ea94fb449c8978ed30d9e3c1c0728de121a20a4c0dc8a7ca25f08ac33782590d1a0c4c3218f0b0e7a3c22869c0e71b663bdc1dc80691fba3b4c333912d0892111c7808ef109f600e41fb886d11da21841e8847321a544b67698ee11ce603943678de11e0e0a4c1d98c0aa2332184476806b223144ae3ac8ee0a2531cf47855127889243da892c1f51655448e337910b888e442a88bc8eb0fb9440e303860321af0bc41264fdf877e01347ef50ab89c613948558ef0a19f1454187817aa1970b742728710a18f432c04650b188b61292048c22701211ae611386cf1e0e1984149868f219e093c35c82ef0efa1cba856c66d078210f483f5013a16221ca7efc48707cd121624284810b351d0628b859a8ccb0f04335843d1fbd181632f83f481073c0c04186050da23c2c3158d051e0a18d431b8f091de2199430c87411fcb0efc22184e10e223fa4385838b0ef1199634684430e81181680986651da6098c770805d0c561814301866b0da21a3478286350c6e3c24778844308723c0477b9117101213dc1fb834b06a221ac16e818311d6383c3dd802f01111996809862b045619bc12c868d05de42b478586651dc23f9472490c71de218dc869c6d11e09431e22184391e02198c77b50ad8cde08ac8098259061a199477050ab8c763c2281ec6df06e5404e3688f050c6e3bc488e86031dee017c81e866f0cd63b4c78590ad21ba404a81ec05f1e0a18dc77886351e1218ac3028603207a3c0485587c510a621d48638f0b0db6434a855d0ab011d434e30286030f8a1f0c42988b510ea204c1fb90d709ee13ec8698ed2a07b017c1df90dd0886138404583e91fd21f14026885310ea0fdc27b856b0b6a123c28ec5950bf9020e78180830a39198e0ca866321e1020e36880828e831d0478048c191da23043054083810640f47809101223a3bc40198f0122063b4c02e82631dc2424c43088ed0f7a42ac04451038cda08ac8818258a23b19b421c910aa2070c34879d0f71dc140f604188dd8cda0f0421e8407210e144489040839dee017c78286651dc240f476988dd0c321834334866b1e0e1a3c8818083223a43cc8558f00a23b060c785834f1ce6065c70782dd0e6e3c22879cf050cd23c1c347866b1e16183430d86190cce089c1dc82ef206a21b443988ed116a230443088130c16093c1498de105ae3bc41e8847301c636ca16bc6d71e12341422184e121e61c2c7f482d70ef1440e7858667044e017c1dc91031e02431c436886b11da23ac46087bb0c16022436b8033005e3c247788e0f222b13a416e8710a207017c86ad0dd2221237678291151e0242ac880903d1da6199c88b822700be0ee486a8089005e383c88183f710da21cc47688b511822374867872f0efa1b3c783868f0d6d43561dc87bd0f8a23b442988c110ea433c86a83f6a22f42ac17790f11c920c3c88050f180be0ee427d83f710d621c447588db0f761f848785115a22a060c88b834f1ce606340cb8e491c1e0b740788f0902fa145488f5117a22a445c88e864322433c2488fc7371e15447681e8ed300be447443088ed2231447678286cf1e0e1a3c81e8ed3222a445c785868d08863bc486e8667044e017c1dc83d3098e446447688c10c161b5c8798f0905ba446e70781971ce544664369034a22f0c3c84b8e48a22b437481e8ed32227017c888d0cb0111433e36a860b0d9e433a81ec05f077208ac3378fe504b23924177830d1e16423c27f886b10e223ac46d87bb0fc240f4780819521e302240028156a07b017c86e90970111199613190f08a3b3c0c368851c8123199481e408f811e0004048510d861a0962884c3b700660f4a881c4f709f639247e9c1b31fa5436e1df90daa1cb1b6c87250f98cce408a86fc7431e15434e39983131c9114767818f0521a6437c78091031da6017487c8ee10a3a1ef447688612212443421c8ef1076e00cc1e983d1214e133484984c708e63c247078f0b1b660b7417c80491c9206cc825510d8cda4434887cf0b0e76421c784510da1263bc4885c6450d1943ee3a58f08a1270edc87d451d8cda0f046828d03011e022c0ca819f005600cc8498e491c1e3bc421c864507d20f9c20384bd09ce120428e859aa213017411387c3116a204c12691078cc244163678f06a1f700cc1e990a7099a43ec78482dd1c1d440e86f8f010cda08ac87c8ee104b20c34880c7411e1543fe3f487f4a04f409c43050fd8066429a87dc03307a6429c2638f090c861cd287cd0df21ef1d6478050df8cda0f0421e84070a2614447248f0b00b6437c3e188b5102643d476982270cca0be412650f58cda438a879c6d50dae3c243218710a1c708ac12b50d39e063bdc8698f0300be437404587c3116a204c87182ef21da43c67ee8ed2a1b7014486d50e58e22131c27090e4a1db089c333824ca1c7017c86e808b0f8a214c43a90e321d943be3378fe4a1db40d476950eb8e661b6c874c74d1e11439e26384e321cb0f4c77850e38cde43861158258a1bb00ac019802f21b9437e047808b030e00ac01990dd9c1e)) (q (ReplayFast.packedGroup 6 0x1f428f840687f30fe476946bb8cda01fc87143f985ae01fc87a8f0285af0fe402b8ef707723c0c16b8d4900de01c40368e491da6378411386670d7619a43358f071e160a4c27f82f90f5d1aee0418f0305ae35243a68ef722163bc42068f010386430435d48d185f23c2a3a6c3f905ae35240378e4900e23b4c77082f10d773bdc1fc82d71a9201c47698667044e01b46f080571e061b3c3688f071e0a0a4c34786bb049d0b5e77b808308223bc420d8f0105ae1d32452c8ed11a11d361fc8ef701061044778840908363c0485f8f090e9a3b823d7c7af049d1f6e36784a2894f116c2cd44a38946165425347cf83e605e21fccef70772020c2048f0304e61f3c780841b081a1f6c6a48ef11da6011c885806b0cce027c3358183036e06f47858e491c1e13e407682f902ae1f8446d887107f11f3e04184091e061b3c3688f071e0a0b5c77884111a92070c452809f01ca039c707802b1bc239cc6d98fdd00ca02840ee84731da602d414987c7019e18d647587ce85af3c0c04184090d9e3c1c3688f050d1e197c1dc8d05077e191434686190cde19ac7f28ed31e163c24113877f05ae18d4461c60b11861adc47188d88d7306ec86742739dc2020c2048f0304e619ac35c48a5837e219e021809e909313842b846bb8d76205442988de8cc71914331480b901623ac3dd80869037175c2fe47db81063c0c20d840d1a92448c77846b9a10e43a2139c2731e15198e27190da84e71d0c770421d91fe21241af40839e06020c10e827300f237840398d4900fe3b4c33680570cc63c0488e8ef122020edc3688f050c6e424c433886111da22d440688d7118a1ae2331c66d1a0a10f434690870d9e1844784911f06131444399872d0bc20c243c4427380fa01cc03f8d4900ae3b4c7708e49220e098c817421d81063c0c77b821d00e209ca10ecf03010608743318ed31dee1f6c40d807500ae0d441778667044e42e46f082932209206e6a48e49212e198c7248ed3043a015c46e8ef70cce0ee478084fb07ee21ac47588a50f763524878808905f200bc7858e0f103639ca46ecd4921ba198c77b8ed300ae44423edc1831dee198c76986671a9208741dc80570fb606ec0b381b31e02383c01780890f8a214c43a83f7215e43ea3edc1831dee198c76986671a9208741dc80571c921f6c78084fb07ee21ac47588a51ce6071c880881b9e0217cc2aa874b098e3c2432182dd0e691f6e0c190d48cc7352410e8057003601ec3ed807b1c92206c780821d1dee0d44177830d0cc63c2a40dc07b1c92425c10e90dd00f6392477b8057077202243e2885310ea423c785830d06a11f6e77b8e491a921f6c78081831035219601787dd94da02223edc1830cde43740448a6d09fe3c2c1868254843b087477090f700e2112489642cb89f61f6a10ecef71a921f748798ee100ae087403d8ed321ba436413190c6843b437477080571c920b2c10e8ed28597064c432421d9dc239240c990dd0772015c006801900ee378473981f501121ef43df82cb11da238c43087fb11ba04d40ed83b30439237685590e6859719bc1dc80570f7a1f14476885310c221d48478f0b0596110c7788a6d09ee237426383d30c07180c1fa4a6d8f8a214c43a83f387720fca165c66f210e0b2a3eecef700ae1f7403d8ed31dc23524131818321991f6e1dc87da8fbb3bdc3ee81ca903719bc3678f070cbe43c417782548fbb015c7708d491c92206c76980771bc219bc0c1801b21ba02243dd88eb0f9e1f7473981f504aa01dc6f0805705de427c0a948dd9c1e2374784863b09a20f4a46ec6430db61c443858733054a0e2c17147db84c61f6a432c263011a40b4088481b84c6199c81747db8cce434c088c2f121d903be035881b21d9020e0418d491e06044407744f584563ed20c5d083019d044633683c10882101c08890ad0a3e443c78041118cda0f04220840709ee392427a9087223a1a34778862b0222027c02180411c1e2374780818b1551044677883b71e12060c0e181bd1e02383c73984cb01da00f41e9885f10ca23ac46d87dd0fb642240888de101c236ca27acee10cda110434686431e1213d43a98f0089eb3c247708665225113c6278858d09e9206e86488148597383c7708f0905d20b0454440ef9dee020c6a48f0314fa0b2c077425984b23c22165c81b0596392240dc81b08923c040c88e729037060c04f8043099f383c0c28e7281df3c0c0418d491dee29f407782cba1de09ce769866721be4412077cf030106352477b8a7d099e111c77880e71b6600e404e84491e020ee4724806909f603bc33383f710da23b443087d9214e3c2473981111c1e096616e8352822300e407684cd03ba0442077cef71e02392427d80691e06020c19083b91da608ac337825905de0c347858527211e29b443882730e76236c40d8f090fc223840ab883701de03b41658e0f05ba2a2a857c4f709f23c2c3358808899f133c72481b7013e011c0218041225d133e8908ed30cce01ac8578db3099e027c0238043225f3bc4554ce0f1b66340c739912f03ba3c0452484cd03d616fc554512f9c1e36cc6818e7303ba29240f585bf0b7215d2267c3b9038606f404b8f011c1e39cc27d80ed006a07741fb886d11da1f6408884c7099e13347848ef10c86449e1df83e8a15f0104070809f1ce637840fa90aea243) (ReplayFast.packedGroup 6 0x4dc7cc90cb004e00941c685c50c1a183c09e43138e8e3c2c33c8515062643aa3a5c2650e951e960fa87418142033239cc30506e519fe43788e30fa60332058c0830eaa02c21e8c1dd016902c677b800501063c04058840f06133bc484c90ba821f116c24740b19e063c041848ed31c1e020c77b867f1c9242ec00281c32182089c041800521323bc407690911e1600f4318865b077202c41fa886d11da21841e890e50e82192478240b1810603b401e86310cb60ee400282b107ea21b447688610f4a1f641e8800b021e02c439c4741800a11cc39cc0e71b6519fe78080830cfe00140e183508cff0c3c8594659a03a1a1a1fcc047088a422a184cf030106001403882771e160fe40028f0300e209dc785822b1c1e020c77b87391e12426477886591c9203b418490908cb300141f4c071017708ac05d430d8eb63c0217ac22b06263f12126c2f5212100160418d49049a09bc770800500be235c77b430b80fe095e33d90e2800b020c6a4824d04ce3b4c115800500fe055633d825681770c2c12940058106352412682671da608ac1378ee102aa352484b80831dee196c1dc8d49083a02ec27b83f710e2236c3f0886b11d61eec12682671da60c3403b8de1011200141f4430d81063bdc32d83b91a92107405d84f707ee21c446d87e1049a099c769822b0cb2001418646599a92020c77b865b0772107405d84f707ee13fe43588eb0f7602220aac1551c910fa68448e728177020c6a4824d04ce3b4c115826f1dc202ec0aac30b00f6094a05dc0831a923bdc20e865b077209341338ed31c9202ec03b8de107d23c040ca84fb07ee21ac73988eb03ea1eec0aa800501110fa60418e4907d2383c6a4824d04de3b8405d81c1216e3c241338ed3205e207205dce490106352412682671da609bc77082771e1602ec1fcc7451e0102ee6a490971a92020c126826f1dc20fa470781c11dee0ee420e82671da609dc785908f10e2236c3f084ff045619f4681892d1556113c271805104ae094c30682ef07d6055c0758029026a170c05d43e99dee0fe41f48f0a87f3020c6a48187083a13fc43243e98106352412682671da608ac1378fe51dc10c360ab830985de094a13bc22b0e8109366a48083061a1024214841d08623bc477b8f01077e093402b805d00b63b4c724867b20fd09366a48083061a10a477883bf08623c0420e8ef70812341468188d9049a070427180511fda0fa4308860d0c9e3c2413b8511103909de46f856c849b23646a48083061a10a477883bf08623c0420e8ef7081209340dd851300fa101c33b8f0b10920fe2126cd491c1e00bc041830d08623c0420e8ef71c9203b40c3824d09ee1444785865902ae1f8446d87c1010d09366a4830d010610a4778841d1dee102433f8277077e19dc203807900fe3784769880b044e093412582ef05260c2478348d9861a10246a4808308523bc420e8ef708623c0446c8ee0951322e4447c8f3111d23661df80830ea21d1c7848f0b217e144433b8406919f0edc318909c90133e741da430d861a1f0e5448f008d73139c82a465985de0be427a8ed2861b020c18688d90d710c3635c8d491e06235c04190b3061a1ae432c8e4900fa3c0c6a4830f15524132186c6b90cb2392403e8f031a92020c3de87c3061a23b445a8ed310c2204c113865d049a0bbc7e98e0f005e09dc03e8fd31c1e020c33b874d101210dc7848ef10c5e13441e9c3b707a519666a48659212e413232cc6b901061f143e18853116a233c409830d1da6197484a907b1e160bbc33b88091e1218bc343430d8f8a214c4678f030d720f04041822b00fe19ec2038fb5086e0c347788f0b0c621964343504d811e352281dc22704991d2e113865d21ad1ae604186b90e961454859474b9c92352477b86b909ee425c041865b0772352402f83f710d623ac3dd808e8d7309dc781874b061e0c2478186b9061e1cc42f283ab1a0a1e22554cfd322351d2e77b8e491a92425c5548f031a92017c041808d006600bc7788e0f0e9642ea184c0830ce20c22817c22b1fcb0c3433c82549f27196c81d4f038e7e3b82554cd4900be1f14429887501062a2e32d83f495131d5404148d18456234253ec02f033e023246fc5b5080e006422d85d51f25237627181c10ae1235e02e88d704563b4a44ec5010b12227447488ac91b3144485948d780ba016c7698e4911a30c2c7da48c3814e166a43cc7471e15219e32b8686903b1ce4785474b8db6193c88a47418cf2443239fc75701051cee04684358f8a413434343f98e723c22184c80921750b5e813808c84ef3c2c139c73f01073c0c16b8083081219b4843874b07f2020c139830905ae0c841f6852d086a21e445e881d04ed0fe6781808308120b5c33683091a9201cc8438f0907f239243a690ad1e161cec78043f99e06020c20482d70cda421c784874107f2019c781808308120b5c33683091a921a343208f05223a3bc41db86110c56421c784807311ae1994468474b9e121d063a58f008daf06f4433430987f2089c1398f0305ae19b404184091a0a421c88e868d1e123bc431586110c821b3c1db84271e0a3c1c78086610d1e0c2478586d70efe230a28dc51b0e81235e1fc822704e63c0c16b866d1a0a1b3c78383090cc21a3c785824d0dae20543058853118d1ebe03e90ac8937126c2cd474d8782))) (q (q (ReplayFast.packedGroup 6 0x39aa80ece4303ea39b280ac2f105e63952809c46f201d180e301900e9fff377c2058ddc9ffb1e8442f48e984b20332048c091002201bc474809701213fe66d5846f1d9d3ea67d48fe69feb3b742378dac9fdb36dc2108dae9f9710ac20f8ef48123024403780051f96237c04f908b036e1f647718edf1cda17c42098ca509f23bb417a8e0f1d993fa629c855115553f9e31886869fcb19cc2034fcba1163f2a7efcee5082a3b7a7edcde5082a377a7e9cde5084237727e7ced708423b3a7e5cfcb0fb2001447187e1012201bc04f80e7036e06c46d68ee31cda38240f581dd0be22c327e5c09100de1d347858fc5836e027a7dace771cea1d1473f4f9f9cee10ac73a4f999bc610ac6f24f8f9daa10ac76b4f0b9dc63bb43a28ee49e13404c4304f0388de401a048c09100de422c78188df0fb53bf6233846f08e23bbc77e8f078c960f9a782c0351fd53c0e73a8f018eb639da77bc5930b321282778ce77082a39c2770cbb51c922b72769c0b700513b062ec8f809d7702840ee8035016a088c3fe87cc9ce7449c3278de69c9316e40f548e391c63be420a8f0c9c1f2054703c86f1bc322242594db3a0061754187409180de02446a4c8e11a0b128c32ac67521c5024603780e7013e06c484580050122128c3ec87e103d61b3c32a4d0385822bc246cc8d91df2102c77948d9883e104c77746558caa38446da8ed51e1a3be40ee8265082a2b7232ac5f111c62ed4586865504ca384c0ee8db68cab381c0ee8daa812300141f684070e9a237c32a867311b21d6c76a8265012123666f28ed71b6e236478980630142062e149818b049d2aa64378889125b12cc47fc5e70ae523ce2b8857311db16cc83948eb8bc60eac7c048d7954229741058a4a8123378c7868ed51e1e018c46b809091d305e40be83a70bc63e0246bc65d00c6204c43988d71df210541fa48e38856104c77d48e18cf6101a46fc66d080d236e0648fea91b33b5c77d82f30e9a3c5a3ecd0030baa1f6246bc74d119f1d1c78748118cba2042165c1d31f1d01ae03582ca84b708ac12d48c79d763b02462c1c1216922f60339102916b0efc85048b38772423a088c06b022122c61128fe682ff068c0bf48958ec63ff20f1c1cf03c507de0e881f683f707440fd476f8ebe1dba11bc225046d07960e781e483cf073c0f341df839e077a0f0c1cf03c10f361db83cc879f0edc1e743d5876e0f5242ec3231f3d07f60e881fc83f307440fc424f844e093a124c22704910fde1dc83f68497089c12547818ec21e02189c4250625211e42e88468ff321743fc47f190ba1fc2428c8bd10a1220e45e889490a722f444147b190a61ec23ebc8530fad1f1642987c48f5b22d43d64873916a21ca440c8e1110121de4708876906b23a441a481991d22062427c8f3109d1eae47987aa90fb23cc43e48a991fe22a241ec8ff10791ff646d87fc9113238c44447fb91c61fea3e4c8ed0f911e8647587a08c17231c30548af918a182a2c4c8b30b1122b64568588915722bc2c448a991521622428c8b10b11213e455858886bf21441af484d909a0d7a425c84f06bd1eae425835e80171eac00547a98f52002a3d0c7a100151eb63d6800a8f631ec4005487983a64342302c0650c0921ae0e090b690cb155c83b486180d643b218ec3c10639090e1148242909308ac814483b8ece40fa11ac639046920763b29070902b01ac81a47798ec61de2405c26b1ffd1f7e1df8fec8f870efc7e747a7877e3fa2372c5b5107503e60eb80f884f71d9c372422d845a09ea3c1c7650f051e1e3b287868f131d943c44255845609520f4c1d303d107ae0e981ea83e3074c0f842418452090211ec229047908fe114823e84a708ac12943e5877e0f921f5c3bf07d51a6e3b4869a8eef1d8c3bb47758ec61dd23b9c7630ee5101e1e08406855f08bc15744c5878a131211dc229047508060ea8200840f075410341ff83aa07fa3bdc7630ef50f9e1df83e687c70efc1f142f580f60bd23a6c6770e991cfe03d90ee861b01dc7ee415587523fd2058c7651ff1020e1df8fca800b020c0aa8ef7016201ac769880b00090c260ad802884b318d442f4155800a020c0aa83091e0105560aa80830eb61d143a78ee11e163c2428f8fda82ab055477080051c92020c186806904b23bda267c07121c50c3e2c784a4861b02c400281551dc2020c12cc2590e7e3c0212cd12b02ab0c34780830f000a0964038822b1c9201a40aa8ef6861b001412c8273220109667248ed3061a1f0c0028067016201cc21f8259000a1b5c2674259800a09640728de084b3001403380b104b23c2c17c8227000a070c058843f00e61b5c04f80e71c1e00ac0238e731b6603b477881f5076e054c84287a70fbd0c360418ee1061a39247698ee10106019c05880050e7f096443c4313807a233a187c0050162020c184d0b304b310fc1e08511063902c600280831dee02c420c840f06123c02058c3131dc209640588183010642cc18783508627096405880831dee196c1a3833506263b4c80a90ec8627020c3ad83131e0109660588e49099e02c40c1873f1dc2020c3a4825890171cfc770827321651f862c587d98b1e12823e0c64b1fbd02c604180b10eaa3c02139c07104ed02c605880830e7e3b841398f0b0f8242ea3e9c85310291f0600281bf0086139416e86db216a) (ReplayFast.packedGroup 6 0x27a126c66b0d1907260058005039209323eac7d7111507260e4804700e6027a005c0e7001515561d381fe84b30a9c07c424d800a1f6c471414d855603e2005c183012200140058259037e070c3ea814d049a36446ee8dcd1ba611bc0ee85548fe7170c0f545558fc207ac8028b0a849b02440058259037e070c00281830faa05343ed80050122002c12c81bf0306070c3ea814d0aaa01843ec87f31b6e36c46ca8d991b5a196c07681f507ea093440888711b7636ac176807102a60bbc82347f3800a002c12c8091030606fc0e187d5029a15543ec846f0fe50b061608f02919f3ff478147f389461f8482a900516d6024c80e907103ea2ebc32a82651cd51f660308daf1dea39bc77780a10cb607d43e5c67f07e915566cb8e471c8a3bc4050803908de019405a87c70f9640344318602829b01cc18e88df11c20c6c82a814d1ba2376c6f287a51bb1053618d855500c21f643f98b6d16a605344b288cf1b6d25961db80a100721ea23f9d01d20e21e9481447a9819a25943d447d98fe63b3a3eac7d51fa62ccc7ff47d58fb22dcc0308b9b081636bc7058e6f014200d40ee81f5019a1f443ea87c90ffa02d4255821e973701847778db11ce23bfc01c846f014207d405a87c70c6a03325b9ce47081639123ecc07311be23847f68fcf0142089c03187d90fe60edc21080391c2641c407680cd0f5342043d447f380c6382c77a8e6f1dba03b40fa88108fb339342108e4484b3002c0488005039209646c88ddd1ba2378c3ec8ddf00d213ec5b98de5000a07243f94b738072196c7818b57a17a0fda3ecc07311be2e7c6f247a38b2a17e212ccacd04b10bce01c8f030cb61e8a12cc259037a0014179800b0392024425187d916e6024c32a8b571735096600582f3000a072404884a30fb241544248258994b11bc578c0391e0612b446cc88910c50bce002800b03920244039831d11c23f9417948cf9b5a1d1c6dd47a585e209945cc45559c9a390c3a38e5485e700146d9905504b206f418d8f0b05e615544678f0c8aab236478042f39c5a392c72a8e410be20bcc63042598aaa01845788ef31e1a36d473a87a5007209647814af180c2236473b8df91cde3664735831301da00d41db80a1044e3ff246cc1f50be22dba2aacd971c9639346fa8ef11c8a0284189803508de0b067df80b48393236403988df1f963bcc2108f0c8017011c00581c91b2215540df81c3213237346e98ddb1bce0ba40ee82c115e221e40f585c307c9155604881c9001600146f185551bca1fce6f180911ba22ccc6ef84fb000a374c2f887d9194915566e8804703062e7c6ef806909f6196c1fb88710fe615542f88dd28aab15543a784c71ce52e7e18e87451bd107260e48acd96661f6a0e4c00b012207245668b9e914f08042c988a6959b011c0df81c321321f840f59055159a15942ea906107c92b366818acd1cee39b43a88e7c959b07d45668b6f04322d72681c2e91bea390c7298d031de3365c7788e2c9dbf365c27d8db4973f07245cf81bd0fb23b7a787c5d904013bfe6d88e7103ba383276fc0050016024404984a31dbe19545cd4edf80c600143f081eb1dbe0ee440a886d10de420477687a50be2329458684fb1b2e3bc60ee8df48f4b36d43d28e4a9ddb018c1138df91b3238b4076803501423faa76fcdb11ce22d2470681dd16192e7e0e48b9f1a0b01c46824b9f83921f640e4800b012200145cd8b5716e7390c7368edf16e63b8a5abcb5705e238b47258e4d0be209945da4b9b9c823b4476a8b731cd52d5e5ab8b2504ca393473b8efb16e717c427d8ca496af2ed40778b499df217c47384b2d9cee1d6c7364b259dc63c341328ed495b313a47c341c98016011c0488073063a23847f284070c1a449c1f3845b094a17842f185d5039206fc0e1909910f20ba418d8ad916562d4c5b98b6d165a1c7477641c98122002c039831d11c23f9420386190c1a011c1f3845b224e16ec24784a50b2617842f185d5008e449c1f385bb03921b5c2778b2516922dbc5a98b7316da1c7429c8f0e96932d2472587551c992d260fa8fb48393072418d8f0b024a04ac56c8b2d16552cce03988de8cd319a4251400b966601cc00584a30cd2442a599c00b11be011c322912707ce16ec25186cb021d229e0ff820106d20dac2ca80f9114d0be62f282068017024400282f900e601c47ed800b1de10be600282f91bca3e640e190991bb61d446f342f98122001417c8ef11a0a002a463d0170c1a438a005c8e303863f7c0df81831dfe0ee420a80651c9a36dc76b8e1305e203b40fa80a1006a089c0a982ed00150be60238091000a101c18e88e11fca1864306912707ce16ec22d84a5091e164c2f085e30baa231c0e186d71f1e40d443c84ef164a41347cf81f516660be478b842b1e1d2cce5ab8ac916b2077429b8db4964b0d24356870c918f0c6c46381bf213221e41748ad9164a2cb47218e6d1b5a38247768ecd03ba0be45644b2d86662d22592cb2716662c94596871d207d2b6618d901d2052405483b8b9f15b22e6c5ce8717041a39fa463c31b1f1e3c2c0e49015024a04ac27488c7164e2d2619f8b48918f231c83bc26520e339340fa8e76918f2b645ce820d118d41562f182009dff238c77d8fdf21321d4477f504d9c9610ac726503f86523bb281ace1308563842814ce4103ea)) (q (ReplayFast.packedGroup 6 0x1236246858f09210f4601e83d08d2b3ea4020415381da06240a9463586e6180e34a80a4888f00e4237844689d320944254447895e221c4428fb7201a180a189c0f11fa90bce15282e285db19e487142ad855a20ea139c5930b321292068c5f50009002600483ed1a0a03420c8c4e907d5051634c80a5814a08b2004c009032205141398efb08923be2139c43f08823c320a2c00903220c4c204800504e6039c0a28db084e7102421f80e7028a36d20c8c0d100e206441278fdd1df5093e03882568323034403880e70caa128c002800901a2064433e8409087612cc4438fb70eb61d1447987cf008209cc6dd41918a5a10245a485f1087639bc6cc8145808211bc08f40eb91120bca068c0d11bb20024204800501d6378c224843f088a37946ef8ddd01ce093a075c0d11bb2002400280eb1bbe374c2f8840901ce36443aa8de5088e377423784ac81d7002422087551bc90346068800908821f6a068c009000a064407582ed00ca02740688ed71daa40a42228ecf11d2039c6d540d180ca00140048409102a21b44378fb72102222431a84450e823bd483880d1019a0a4c0018f13028a1b342638f110ade11b42f384ac8e8300242228409000a20544378889210221b47db80650e8e18c402080e71b2e36640fa87408f5311b4803474785e639ba31ac409000a39d4179c5f509650bb6075819100120014189874700c60bb421f8efb1c8e39c40fa800511d2039c6d842ed9e1a39d472581f501ce23a46da411f91b212ba075c1910012102400282ed01ce18d4032811f01d63b5c1798daa81d700241f683c70896019400283b900de039c20482270cce2054436886f10ea3edc84088890fa6233c07586310e83033400183d3098e1f442b7411f823e3b542228ece823f01941f683b900de039c20482270cce2054436886f10ea42043e988cf023e11146d780eb0e81047e08f8871164918d631a87479da210fc76a463586260bb4037822700c618d421f88dd1df518d603182271e1a18d46da4313862610fc3a343139df210ec77942ed837206dc78687571dc506460048409000a064447983c706260bb4002800901ce102403187550f8d0c4e004852d032223cc1e3844b00e6102400283130f520bb61768ed68f53018c11380e70eaa1ea2189c009032223cc2048005036e06c459685f111fe1d6c70483131bc2218a0c8c7f312ca248c7358e41205213ec0c8905514b5248e0048409102a21bc444892292cb02740044923800a12cc2f780048fe7248c3f987551dad1fce002806f01ce0ee40048409102a21b4437908111121fcc496c5f10965248e0028009081206dc59685f11c1e3b5c3ad8ecc91ff1d6477248f391e61d5477a48f3801210ec3aa8efa895b205481284ac87a313341e742c1807a028423783d0849f0b046c8417987520dca075cfb700c6089c0f9817902f6413c07582ef049e03247f588f31b5e00f46ca48f3808200d470548e9814223a402048dd8c6a36c2438c06f036e039c6da80a1019a07cc0bc904f01d621c470848cf80de039c6db80a1019a07cc0bc904f01d6384c438c0350f6121ae2db87728fe7018c1138d99014203340f98179209e03ac7828df88fb30d940f742ed81ce0bb47678dab1ff22bc23eac0670e951f1e6db90711cee028423785f1019a1f5425647a98f5236da31ac3b70142010401c863510bd1ea6237803901420edc3d48635098e13343e38e13016a010c0ed8ffa8f530edc050846f0c6a1ea23e7cdad1fea2bc23d4c85f079d18d631a87a1019a03ac3e74747888a3bba176c5f11cd50b0688c80408393403440a418f87ea40344648fe682b317947c04145879e11b43668f10823f3be476a8db500c6028440a80ef10de0bbc840817b03e60332004c00900e23522048c11f01f1010601c8f02801718ec1e94009959a00246ec8de5012237440e4800b000a01046ef80e71ba605146c882651bb62054437888902b206140c88dcd1bc623fc256846f11ba37720accaab09f624b46f1414189c6449a020c073063a37a43a38ddb01ce1b5c04f8d911b9a011c6e98ddd030a07742378a490fe62a9a004c00b01ce01040e48091000a0b0403087a900123b5c8148dab0cb602843e54009800a024400581c900820b040a280e70f520504030881510da21bc4388fb721020bb40c788cf019a034400180090142091c0ac8d991b6e3b7c0c28d950dae21ac2b888dd1b72131c3ec862f07a5233e0e48005102a21bc44481f51b32128c25784710d9a39e20c7c06112ca03340508d99031e36b20a0caab028213ec0fa90291cea2aa440a47d18bce12ca3d4c0611ce236c40fa80a1028203340c281910c6a383477c888500863bf447f84ac8583039c02081c9012200147238e411b2e019440a80a110de420444480cf0526394425784710d9a393a0a0d05514b101060e4800b012200140398fe5013e00ac0238041008605020a2c8f30aaa2c2a0a0d055058201843e8814116da259c0a287a9014236640c28d948283018483881f5205205040a48d991cde089c4fc80a1119d1f46030892314b207d48148d991cf63bb405082930fa2033a585ca691766052459542c19c9a39146cb8ef1014211bc1604965a0e24074132902891e729a45d9814b1731081e1d3820691c70d8418f4811808e19141f341c9801623cc0e447d780e2) (ReplayFast.packedGroup 6 0xa4c125880f1026420484680cf000629240438423085a06747ad8f6f0cc638a252dc41716911d0659287411736296c5b98f309737062c6c6802b00622b3611f8f188e832c943a082570c861a2c3ba8ba10f362eda3a0c18b1b1a1d044b38f19006226147b28acd16e7095c7b9818b1b1a29245a9c0e31be52926330805d0526022c816824a8e830d841b1832104ae3dcc0c58d8d1a323474006802b009a012c0248f5b1e3238a431f89851eca2d4c7ee8f3100ba198404687bd0e823f1c09f8237063e0ac41a5498584ae3dcc0c58d8d1303197c81142579ee6062c6c689850056095c7b88b2516e63724026804b00923d6c78c8e2904be09a431f8f311e8e19bc186873f1be639a402c8a49011226043de8f651f6e0f4c16084d11ede3dd421e90869733109c7b74b7384ae3dc4015800d031636347ee8f3104be3c64029804f1eb638a45548f65154e2db60cb8ec695532d4c0c58d8d00ba2aa40444b6b8cda10f43464b53831636340c3819f1cd21ebc7b74aa98f7e22247b6846f095d095e006818b1b1a099c137826d1e623d1c78c8053009e012c7ad8e291b9210a412b8f65155202ec7344aa9831636340c38aa6930b3dcc0c58d8d130a37245548b251ee2099c20e8f3106163d92592cb2516933d940c58d8d223a2cb67ad8b2b88463db2592c18b1b1a2bc620b8f6c9553062c6c68aa915e23dc43e58f1904be09a47988f470e7e27e47344b0b80f63f72578c18b1b1a2aa4133826f04da3cc47a38f1915ba01ec73481871c520b6411d4adda1c6183411f4aa9831636345548f6515ba3dc4133830b1e612b760c58d8d0f963c6412f8acd8d763cc2555c43907cd095e0c58d8d04ce095a554c18b1b1a2a9e32f805f005a13fc1fa498180b226024c2c18b1b1a261478c825f1e6209b47b882691e8e00c452dc73f1cd20c343378f7321c601fc7b28a491be6062c6c680591eda105c4c04a49831636344fcc18d1d8d26160c58d8d14923d1c4c28f3104ce27e2524c18b1b1a09bc4fcc7cb1ee1261668f8d1b059f259c11f90650c1a183c16790e3002e0954116830706e5260627f860492cf0b5411d496588de2eba496c03d057a08da491c06705e240ea47fc891115923ce328824091d3191c220866d0d19231e0958f7e900f057c07c47fd80de3f123e6c0711fb91f2e323823e8cff12f482444cd8b76043a224c5930bf10b0626683d2849f18cc34341dd8c7e402c40383d283173db40c58f3103ba01c41608f5b0842093a160c2c11ede0774204818b1e6201c40239123013e3dc420a88c71eca156c47042c183ba062c79880710856093e7ee8f7083bb062c79888491ee601c40728df303ba3d94302886d10de3edc44480e71b923db47ee90e31ee2183402084af1eb6119c02383e7088a3dbc4968ec6848b194c11f41dd8316093c798418b848a38a40728df30f96062c7b780e71eda3b1c6e4819b03ba17c47078f65089219fc73482c103ea1f343fe821e88931f2c7b68ec701ce37240c58f6f048a38a40cd81dd0be2383c7b2867f05821f343fe82231dc211240db83431e8d11265248e4915590b061228e2901ce372401a80e51be6028476381dd1eda1f2c16080b51eb6119c023808310220f9478c8f7110f2098456e418b8f96062c222843f08923d6c7b28f6d1ee220544368fb70082039c6e448a7846e3c620c5c7cb048a38a40738f6d1d8e37244538f470386062c7b888e9030a39a484583f9008a3d6c2468f1908de09845d748e99c523b1c6e481dd14d2292413081e91e320e2446ec0450475229e76382451c5206647b680e70f9603946f9818b1ee209944c28a691302024c04b81b9114e449473448d9a0aa2d4a467c7571ee11f2e7b6840901ca1f2c7b7842b0826107c7b88f651eb601cc46f88110d9e176c85847cb88121f2c7b8818b848a38a40728df301ce3b1c6e485f503163d1c0cc83b31d76119c23788111eb5062e0728df301ce3724050806303861b3c1a88f7305de19840c547cb881210542108f651eb601cc0239099013e3dd40e187511e8d09163e58f6500e6010c1228f6f037e10fc04f47cb848a3dbc02180e51be601940738f6d1d8e372446788d91e6221243e586051ee523661228f6f1eda233c0728df301ce3724763806500861f2c40a48cf882a102c7b888878cc63d6a3e5c0a110da21bc7db9081019a07d4734908b07f211247ad80411ee11f1e7e38329046d1e963a48f74848b03946f98043048a39a40d887a51eca3db476385f108261f1c79888491ee6381c30247c78826383a3d2c06f1d8e039c7b68dc90be2027c33fcf6d081210ec2208f5b194a3dc2122cec71eda09147b885f101ca37cc0fa813f0a5a039c6e480a10cfe3d94039844111be176c29290550b1a1664801848f16de204420f8f5a8cff018420984fb0cfe0fca122c0e51be607d4030852d0856039c6e480a1048a3d9432d87ca848b01cc122825784ae3cc2122c073048a10ec3e34245848a04fc36b87a51e8d21c688c83d2900b178c10147f39f7a20123d2c31b0f491f463a88f748f9f048c1c485c31ef51f1e7b787c71eb63dbc7b680e71d8e372424685f108de17fc5dd47c784c2099478c8f471fde1d3c7ba4747881210dc7f38f5a8e8b1974133824a8e831ef43dd8fc71f0a08dc805824b20760df415b827907361eac248c83f05fd)))) (q (q (q (ReplayFast.packedGroup 6 0x3c647a389851ee110c631584311ee23db444384988863062c6c68431093312640c58d8d0c0a023a24cc6090f7640341608dc90c5601440438f310082347c68d86451eda221c40a8f6508722aac893848109321ae2160c62b00a20b047b8873b15b23dd4438874f1edd21c61608f710c56014439d8ad91eea18bc0438f31031636341338df3014200b402c84e3224e0f9432984671e3221c43de818f831e022a438c18b1b1a00b43e48fc7016a21c411b81db1e8e0ac40e081368e77021c798818b1b1a0b047b882671be610243ad87bb201a1cec7b784371a051cee16086098eaa3dc2160c18b1b1a00b43158051010e3cc43318f6f05823d94333841b2046097c3e58f188583191431580511556116c315864500a210e489384e7155602bc2474249805e109c16041538f76445c7c287bd044e248c17880ed0c12092446d81528c5718ac7a380410d9e233a315ce2917663dc40438f310cba062c6c68267005e37cc02c873b011642344668fe71eb61a1c31586330c5e3c646528f7496e7194c5b94d499f5e1412681c8151ec92ece3678040973f200411b4b99809e26125b6c18b1b1a00cc26384e517320f4a36fc6df055d2d4e02683e4828310dc0a049f98ca6014c1f54305845a0dca043c0410cea062c6c68d1f1a36021c8718255002e00343678f7104de09b47a38f19060e0c144b3886786e61d1e34c822c810f010404386bb8d9e3dc2167c5e104ad021e6f9818b1b1a021c0c7818b1b1a01643ad8dc9059e3c64018808a859f010433a818b1b1a347c68d804b21c608fc167807b0ca63d1c7348f5b0326143e019808c810f062c6c68df300b2021a12bc3a90f0d03ae30f860f0e21021e0c58d8d0f764034020867521c601fc7b2841d151501063a380411cd2143c0758dc91ee6021c7b8865704ae062c6c688cd211a1d6c6f980750d76062c6c6825701d6372428788cd211a203a3a3cf7304ae143c0438f710e8e3c643198866901f00b4045475b805a016404547478eb63dbc4fc908d119a143c0758dc91ee6021c7b8865704ae062c6c68fe70d0e3d6c315862f00a63dd440784e11eca1d1c893475b93f24234466850f1ee6021c7b8865704ae2ecc7ad865300a61a1c317875b173d27e60208e690a1e03ac6e48f73010e3dc432b8257031636344fc80570d77017402f8f31011e3d947b686951eb61aec595c513086e23824fcc50f16550106287818b1b1a03ac6e4802d04ae016c4fc8b6d1e32062c6c6805b0a1e03ac6e48f73010e3dc432b82570f7a42347db88cd1eda203c5a980411eca18ac3178f5b1eea014c6818f470eb63dbc3a384e1224d340e5b68f19010e3dc43de8fb701d637247b680411eb6014c0c58d8d1ee6095c287805b16a618bc7ba862b173532960298b9a97671ef47db850f031636340758dc9005a021c7b886310582429c7148f75175f013c17088f2973f3d1c7ba8b9b85b609025b9c053224d2db60c58d8d00b6143c0758dc91ee6021c7b882570c662d4a4fcc9f901192d4e0168657169310d4045473b8316063c6c6450f83163634043818f1ee11436287850d0b3503ae0438f7103163634075818f885e3db2089c113046d03ae0c58d8d01d601645a940eb831e021c7b880eb1e3218cc5a48f730cae095c0c5873b1b19063e0438f7101d63c643198f730cae095c0c784351655063e0c78f650316363402d805d1cd23cc476381a311a23d1a595cb4904ae062c0458d8c959b062c5b68d8c81d72b347b68257031636347148ec7032e023c07587be959b012c1148b49031e3d941e08f73010e3dc432b8257031636345958df3014601e401480f11cd2016c045908d119a3f9c3438f5b0c5e2b347ba4b2b8316363402c8b4904ae022c0c58d8d00b2012c0438f711ee61eec7c28b2b1e620a4c3a24b498316363401880331e323d6c3298b9a959b194c1708240831f062c6c6805f1ee6021c7b8865704ae2b34026818f1eb52cae0438f711a3e346c11f82cf0ca21f447a34b2589c61f7a566c18b1b1a017c7b980871ee2095c554862b0c662b32554c657207129ae0288ad8910f062c6c6842d0846221c7b7449b8c8a2aaa24ac49509352616323896585b20902438c2bf13091d662f784b2819f18fc8074087819e372412b8f73031636347b689651ede10b443880cf04ae021c88e875892cb2c944b249858c7a08da4b2c257019e021c3ac86451b92062c6c6802d130a2dac7b247599eda37240c58d8d1eb612342118964810f021c78c8f6d0812062c6c680cf1b9200b43ac82571ee6022c3de8fb7154e29ac7ad4aa78c7e404a535c43910e33d9432fc65f101f00b481147f388ba1a6a043c647047e00340438fdd1e61021e323823f009e38a40298f5b047a062c6c680cf1b9200b40438f47164a0b6c5548f751eca18ec2688870810f3dcc3308e291eb6033c6e4875904ae062c6c68321033a021c3dd8f85124639a43f98f6d091a2a9c2378f6514d61ebc0e647f383162cac6c640878316363401680868eb3062c6c6805d00b23cc41868df282271fcc08947418cc2092a35dcf6f0c0b069476340cf9eda1d047a380cf1e62203c30287591edd18160c58d8d061a37cc02c866f04ae3dcc52d8f5b0066022c3dd900d0c0a1aec7b24a5b8c8a110c346480f8316296c6c640cf9e8e095c7b9818b1b1a017433080e31be6) (ReplayFast.packedGroup 6 0x31fc59688ee9c9f09e41434e4d8d5a1222725c5b90bf9236e43888da9bd31ca46f44e47824a13b246dcdb711b539161d487329c871c5c6c64e418b723e42716c1231c2138a60608fa69c2716dc40d4e11871a3dea707c7951955383606081ea9c1731f43c68c7e91b7236c57e4e098aca17fa703c55f0bfd0a2e412828b1f71365e6f28d97050537e633c825485171a741454df5880a41826f9c07704a537a60b583189bcf20d41634de586fa08cc19f82cc9bc7048c0f44de18c9a08fa6efc21d103e0a12192c37d05420c9411982c51b2e0a2a467c64d0479212e1ce81d1109a212c420882f119d3776123829491f336c447c81e69bb316d440d4dd3850a0d6c1634dd1904e1edc0f34dcd90520a6a5b7cb6f16b93726328864d0ef536ee35687789b6f16dc8394db59b2e0b326d9c54509ad36c634f85ad0edd36be1c68fb89b570e340f64b718d3a3ee25b7cb7116dd365e41a88229b2b03ec26a4b71a0e616dc5b84d8d897214cc2824d1f8ba617f25b7c79f16dd34762318d1c96e31e6c5b84b2d8bae22645968c5307521b143c44d1d81aa02b268dc595091d346623484d29a07192c8934ca585922ece3dc889696db3ebc17f4b338b6616dc63b86f318f92cb6296855f0aca31e463b85cf02a21c6c7ca4af18f3231f256cc39d0b9e054438d81fd05fe2b3642087f694b3095427a86c9094519d633a825494ab175c2fc4985898203e2496c8970f720b32483c7f1112d236e3cd8b0e8ff71fec57e8213161923664e7821313f9233e17d81f5052922c625e8522914f100c31442fd848e0bf2443c12b05cd210e417884290e316e48394861a012218410a820b14b1218654c820916b921462ec8f888ff708341058c7a8fa30a84123884b105e0a5a3d2d0010e211d2e08081e28e8b04c47bd473b90a2241a35dc89109a51ae61e485311eb118ae0a582fe8c130a8410e460585720a22256c37d0b4e02cc24cc10b03cd10f6337825488631ed447a43b39142241a1a7c65104790b863f487e2858313ac0288f06851f013c11d428d827e1c5418c42238c8e08f2110c5b903dd087e02e841b0cce023480f83f6834706c4827418f8c8e011411f418b88822cca043c19d125a2004047404180ea3e0a001c003008212740434111853620bc42540879eca044478c8041000603c47988667031e062c6c68031010e408a0c7c0030082062c0c78d8c8223000c020818b1b1a04440c7c49d15e23d92088c0410006044424e8f6482ef0b5c853411182ee0442005c4d1001505de0c58d8d0082000c0788f3100ba021c0d1818f02ee38a40278baf05b23dd4120862f0ca63d6c019808d0f7a1d3c7db8f6f07a6070437d8a6282ef068c020800301e23cc40c58d8d00ba021c0bb418f8346010400180f11e62062c6c6805d010e3d1c0c78baf0fa1068e0d18acd1c51068e5d787a4831f38a40bbc02f218d021e001804101e2021c79840f180ee1952043c0410316363413386ba8007062c6c680871e6218ac001825f0932013c78c4003831636340018f5b006618ac0438f311be601640208d191a3a063c04587bd1f6e3f1c0788177030607040d98f6f1d8e39a485381f51eea0b041e9900f175e3c6480586bb0f7e1fec14685450166087a0bbc0f1031e062c6c68df300b2000c7ad803301161eec7c280871e6205dc81d82ef03463dc4318834f01e2063c0c58d8d1be601640018f5b0066022c3de8fc70c560ac416c88a68347021c798818b1b1a37cc02c818f00063d6c019808b0f763e140bb903b05de03c43de8fc70c562e6478c834f0c7e0ac411b4177810e3cc432e811197663dc2078cf47031636346f980871e62044476381a3044603c473482f103ea415452a40f1831e062c6c680031eb600cc0438f3101e243e47b240f18222062c6c68f471d8e068c1118177051e07cc31580f1031e37cc02c80031eb600cc04587bf0ff601f40be85131ede0b841978220851f18ac078818f031636346f9805900063d6c019808b0f763e140438f3110c22a4c7b2807d07f605f2111c18b1b1a063c6f9805900063d6c019808b0f763e140438f3100820bbc81d865d0d7504467a3818f031636346f9805900063d6c019808b0f763e140438f31044639a418d811105e21d2c7b28f711d8e07d40e5843d11b1088e0c18f47031e062c6c68df300b2000c7ad803301161efc3fd87bd1f6e18ac07881b51d8e3dbc8538f7505820a3c5b682e108620ecc11144318c56076c218813a82ef18ac078818f031636346f9805900063d6c019808b0f7640340438f3102ee05ec03e84f71eca199c1fb428f8582063c0c58d8d1be601640018f5b0066022c3de8fc70c560ac41474431831636340018f5b0066063c6f9805901161ef47db900f1f8e18ac02780491e323724059900a85c317c47b642c180063d6c315863f175e3c62147c23705c23c620c7c18b1b1a2cb4001c62b010e3cc40c58d8d1be6016468c8d1d00a20b0424c84311ede198c7b880031e3200c40c7828d8c6600c432e80590f7a1eec7e38f85116208dc3a2903b05420df4146828f0283087440f82868007021c798862b00a212642188f6f0cc63dc432e84e3031636346f980590ca627e40a0912708ce3d942048f6d102a21bc43a9023095a42043e28003019a023c1088ec6893318ac0438f310316363412f826304ce)) (q (ReplayFast.packedGroup 6 0x41d281ac561039529666f98a58a067222c816c8250fd940061a19000a0530bf4812c35b0529407603d90e2a02f17947c450158752404e36285e10f11402e08d812d0051402638582e8a00f0d141978a94a0030cbc5ce4fff87ae123212dc343068a29ba0acc25b00ee05627fec14b0359297655c815114b93fe608b80289feb080c07b817c85532a54636814916b109ee154827a9fe70b94173804f047d3fb64cc899d0c513fa62d685b116253f7e230869a9fb70a9c0144dcd9b9a1f9a478c8f10edd3f5647e81fa9fa73b3c1754f718e4e3dc27e7c599093d3f2e33b87329d0b3acc00282611d093f161cb839316b13efe02587ca9f7b0e541c98c069f6b0aa41b94fa98c221834399480391a6200a6dcc3c31b713df67be83b49f4b01341f54f9f803e05f27ccc6e10c513e3e03882529f0f0f5c2444f83815208b27bac5e507561e2a7b9c13103e13dc639086289e3316fc78c4f6f989a1e6c61d4f6d8f36326a3a2c3890e893d960a885cf03f11bbe37788c090a7214c4134f5b8d7e1b0c3144e5387123dea0a9c5db0949019e0338152888f102c2234303881e0c0a670c05d19c106a620d81a89b67167c6d94aa9882a2aa2555ce5315550b0e31e82c29cd3017c7344de9875237a2430c4bd10c1302e10b8c0a8e970dfc3a54aa7806e2a9a0eec03f03b93d662a78fe898830e0c6204ef3870e3bca067c03f019d327e3288c9e9b63109c87e400b807a002a0d1c06f03452cae1c28db08e8b16fc3a24a558b6e2952220c07d16550f4e32683d285a70b4c22041918c9e0642729c3c11ca53d1e029824491c301fc470424380a6090a620c5af18813cc62d78809188117ee2b285fa9e333dec0f780a302393c5e1c5812b0e0e0b9a12bc5d704ad3c4e33b8517080d3c2e0608e508aab05cc2aa4f058b6a17e2781cff303f13c061c481ec9dff173c0a481f89dfb178c06d8f809df717941d587869df3058c1d383149deb1b140584ef38b620792778c077208d2d5e2e181ee9023151463b42f987560be236fc0451bc10f4e0258240860700cc318865b060602343de87bb1f6e40341e9853307ed0c0e32d80330c6215342a08b5707a50c0618183550601110607986de832301440c8418b8316176c22086450a5220442dd84bd094d3bbe01f863f07a52aae3228439155601fc89388df1ddb16ec22d867e85870b0c11b46598cb2092a771c20b19093b8607084a09dbf007481b4a3d8432084c51e4edd841a291a2cbc59706da1e22043c63f010d3b46318900e9d9f012c6f04ec7809e378275dc729063d39ee73d820b0426255273dc949041a279273cc211041e2792739c1d303aa39c64b1893f043225ca53ed02714f92e6e3288b9a822718f41618112900320044054e6988220fd272ac4e10e21394e0eb81d9045601fc014408f84de064c0474e4784be022a34ac6610842098434a4e2d8ba207ea708c20d16bd374e3ca8bbe8cbf105c32f406b883601aa10fc19509f6087a6dcc3c1093d0f3e7db8feb01fe0f3a6d7cbdf15c6083459a48b380a2417a1fbc05f07ed13fe27f88b29aff108434a41a980be09a40d44ce184c606a60d4808c92df25bc10589e099af185c3574ca3823e403a44ac5bd0716225264fc2db0479310605981e48d571a9c35586289867192c32484ea90b3210442c4c198ed21a5e34b859a981716943a54be59f4e012446c4bb582da05c40144ba1897a15642764b6f8d521a943144b338e021c143144aad874e177c0b9820293971864306871091ef0e9c0b181fe91b7177c0b282009157177c0b2820282df0e9c0b781fe8a4b16642ca852490c3156c72345c98b92172c5b4428b9ea635fc2088f5e8367036420284a281a32dbc068828b036621c4430450d8a1a12823fdc4b90a6a135a145c21104262a620d9cc7b041e2ab2068cb6f11b61fec068821303662f94455828b1f4e3944387428b97ca22ac62086e706ee02bc3cd8ca70b8a0e3446c80fb176a08cc6f2828b106d23662e28e1091571b9c1bb83890246378c7bd80af0182171464f8ca70d3e22aa0d9c0d103661fea25ac5e10f0d06ce1098be50366084c05780c1193e12d42648ca70d3e0ddc455cdb111ee209460c888b86ee393a264c5c5071a1dda25ac213096a329c2e2838d1c5a07b462086fb194512d610986f3194607b41c486f518810cde6a78f1104ce3b620d9cbe50366327c5da8fa7194e1a7c7288ca306ee12d40f4838918821bf419b82331b6223d447b8835104a374a25ac37701f6048c62086fd066e08cc6d88fa5059906ce7288ca31f4e329c5f2818308ce170c0f58121024608ec5da8c41066e08cc37e8eeb1b7200140d981bd096a394c6a890331116016c192c7c5011103463fd8bd918f60c9463a85c3018207ac090812318662e8411d823301a10c963fd8bd909920c9434e869f18fa17c62e28dae89930e141be8c7d186611a62e28e2c864b31ec4e587fb11b22ccc63e85c5071a3e9c7088e2d03da02dc05e80fb022a31dc0148c33015e16842e58bd903a203646058ba120ca393c11983251046209c412800518a620d444888530be2059c234847d19ae22ac2648de499af33840fa8cd688d3161423484d49ca3049443c4de38712378a599c79918f52cb603c840691b72dbc46d820b17b20e0c839859d0b6a16dc63a8c7d0d3e17fc599878d0ede) (ReplayFast.packedGroup 6 0x16846434fdb8712074c7d08fdb06e542b6114822f21592d5e0608b56a15b189c30a90aca31315448c4518f96520ccc5a848118a9e204217ec39b05f946362d185a10b3e32c28c5c58d01f146262a28a9c895316642544ab58a8a2ad28c3c5c70a013e7e00b8f9ea30b036c46d51838b9e05440fe51818c4a184c388517f874e3bf28bec399072e2e1a8bdc3a11dfd45e64108284852f09e414b51779e8e233c8bad065091945b62de847f0eed458637d9150a28715040a490fd1dfd44b61cf9160a21b0a848af4a5d83a64432154ca5d055144362e2904ea11f0e748474c4da21a44b4626510d8dea45b2430c5bf10c103d607a837294bb443452e4867803e0aac43350c98756074c3b2838d1f424322188c12103d103d618880f4a26b450c89a51738bba1e227cccf9b1f32166a15ec3610eed0a6e1a788cf0ee503d607a829a855f3114546853518910a6e37182ae82230a841bf81cf04f20e6c14d8111105620b42be87e9104221040f38283057a0bfa8b8c2a1159b0e74566425184a20c6a24cc37f0b561262845c1cf03a22b4a061c5c30242030a15ac5e32115041e0e78107056a079a8b7c6e70ee53f461cf8fd0a29704048a5516d8de631128b5c0af1f4d45a61509150a2cf0dd416440c3818607aa868c0dd21a200a28b2c4b90792134a8b1c1050ff545868b09088a11f1fdc420908ea2c31fdc4208719211d457e13c837d0f55423e1508327211d457619382c8a2b723645f28138857320843d582b9050945661918f7ca2af1e6c5d451558c9e1c428a9c79b189945461bf8ef3225d453e19382fea25b1bec6614ffd8a823ff2890c37f020244b43a550fb960a2a84890810120bf38c482f8dfaa0fb41f487d8c3aa0fb0cec1948c5aa0bf41f482f430f8b160c3a85bc719216d3f462e68fd0a29b2ab4649514b820a2c5a7cecf9d225d442e8858a2a9de7042c77951498d5a1dca8a3c393073231c28a2c149035909fe13f821c9bcf379c426514386760d0455044e98dce13a28a0cdbb227f0d84809513d8f2a304a89dcc3b0df31e5462746ed8dda1be43055139821644de37d82c8a26b30ec1a28a8ca1f70cbc61744e98d3a1dca15ac2bd056a13a4141410786fa041a15bc2b705050ace7b28b1a853b43ec3f541078fce1fb410e882506b60acc14140fd81fa041c3d84299853a0d5c14c4fc19f8216647fb513382d6176c852485990b20ed2898c6cf016144be1bf85ab0216078a7b2c39d1ec944b63f5883505892b360a885cf05fe2b340fc512b815e1232779cfad059123ee2d8838711f63bca894c04b11e5432e8658e94a24b012c02482e2a2471c6438d8ccaa2432d94550814718b5447e38d8d8c8ca33fec328511b8ba20e940fc511587161c1c2de877a9c5b0e9471651118d120ff42275007a00e4442849c651008a0b8a803d007212544468038c5aa21f191c32182e8a107176c841510d8296051c5c0461f8c3e185c3994fc187ae3f02885c9e10f2228c287bc4610cfd19461718651047d3f4638e87809f6b1d9c7da4d378b763f4269acd3f1a6e098469a410f8b821ab40874747871636ea054c0a90e8d3db67b690f6a20f153465f50c98b8a074c2f890c90d2202c27b6c78d1ed918ae38d862aa20b12f427984ef0ab21f02881c4c30b35338e67187aaa2030cd438d8f40a1fb1fdc87dc7e50359229e25284a308c2229a506ca09141a00a287cc1d31f36170c506465185c61944173505b870a0a1c82d876ea1ef32643ca8ccea1eb03ec46c50b98b9e14d485c50f385ca19347f944758a960f24269858508e943c62e086ad0ef540b68168286a1df1e5459050ed8f2a2e1a875c79517f943a660990e78f2a30a2872cbdf0f362fea86fc46d019d06ae04081aaa1bb178c7c450db8e3612e429981510a094366816828291f71fc447d4d5787420e8c5c34d538c92190c3694d459aa635141358d56a16742cc17683188d4f1af435350a1a14234e474082671d29435e1a28932a1ab1c6c85ec4b91e07173c78142e18d8e42f20d7c2e1035d43362d590cca1a7236416e84c8a1a3058482a50cf8b560de4866c10303c5432e1308e80a1931d8c77d80b10bca19c4827425b84b62ea41a38aa0a18f040c3fd50c18bc21e243c386c71ee142f63648b32a1770ff425150b989723c0a85bc71718d942d62078d74a1670a9418a48fb91f61dba857c20300ea3e02856c70b05c942ae2ed849e9f9f176c7e746798cf201dc8714e578296395a853d0a704d2098c73550a79a6e097469a50a1a14209941318d3ea1433a1c1378d36a13b20f43f34ef982c6427477c509f84d639aa84ec3190cf2438c03b81fe9b9f01dc03d8dcea12f1ac43c4509580de05f2849c3351541424638a87808fc7223c3f14f958a6a3e52847c14705fd422e09f82029ee716fc7b9507f8cea41fa844c5d10af542162e1810ea1073bdc291507f89ea37cc251507b8f362ef283bc171040105662f283ab02b140fe81f8c6e9f1b17940588efb04063e043588715027e031c7c6507586f20ddc57247f387da142a353c6a70fe541c634e82869f9f3f3c291504f9f3604f2826c71510393cc61bc8f30a0931784858503f977a091c613503987f6128a6e6c4731e65346e2c58d1a86130584184498584f2373206fc15b1309037606f80dca05320f44148247065640a281bc55b097a))) (q (q (ReplayFast.packedGroup 6 0x12ce2e18e0c84ef0efc1e287070b7a13ca086c9e5084a14b407d810d04ee071409f84d113fa15842b38a23143212e4259832f138a058c4b983970e863c0a259c42513ca043407d8277038a13440c183c1077e3a347478d39007a017c04487bf111212cc74844d184ee0f041df84091eba0cec19789b9138a0a940b5856b1e2e35f213bc61b0c2602744fe898d0d1a1a141a18e94821b10940e1861b0c260f041df898d021a34fc4fe410d8c3604344dc801d069243844e2898d084a070c00a8625077e15842b38a230e66286438d8e8b1a863aa412f84d11cfe2e6c765410d884a070c0dd81830c260f0400e80150c4a0ac47b184090ace286438886fb021a35047578e3d131a090427f8e7d1d96097c13b8e889ec7070c30d861307820efc4fe898d1a7f1a343428ea31d5a104469f4f5f9ebe177c2f28a230e2e28d27afc71507820f141018f890a560eac89189c49ebb34e474684111d1d3d5e2f08d76959b0a84194871b15993d4e3cd88d9145d39364f28d7d8f3628ba212c40d084a27f26bbc795146935d63b181d30b8a3e6a6b7ca2f0d3e2672489c41312c6085448949219432040c499490da14e475a215c2170206473a212c3c1077e479a20fc3971e6110661e183bf1c99104e209892104122522209c20f04162432206cd6f07821064209840d084a107c7af44198812186c309868c88270f041df84131e9a10ac7a444138832104c7a949d993aa0f244ec4d6f8812186c30983c11ade35d43468f629aeb0f046b783bf1e9610847ae4d6f877e35d46b784090c3600741e180e50d9e46d26bacd751ea2103c7b34d75882a102c7ab4d6f9aea0f041df91e91ade35dc2058d7ca3d30f041df91e9082e108c7a551e987820efc7a884111eb936e62ea8db8a3bf040c7004d75a3be0f041df8d74a16b10a485a4d759aea35ac2098d6c9aeb107c2068d74a3bf109c8ef51e7813a11328f1c3c10786178c8f151e58fd6224426a51e381b61282752c4711d494786362849ea3bf0f041df842d08363d221eac4d107a91ce61838738a12b01c436b4e3580b210bc0454887836e425227fc05b09fd13f6383888689f7082c10a8a50807318dc01c44f989f238d427e8eb089f313ec27c8e3e91cf03b447345f98b6617e2738ce7b1ce14466205911921bd442603f8654a0db0194223503180ca2a2a01cc03923bd25968368964a023017c017819d011925965d68ba90f1e2eaa452c04f12c91bbe45286ef0d4129b6536808c9fd718c421491088287050c7f54a93a0222a4c1978a989e133c2481842d785ae44228efc473201d143e214850e91af28f446b83f587ea083c1048b0487eb2d9410a8ad28003102c236863707ea000480746a38d1e0a0435146598cba1962735cd3504da099c735429d82060a7486651dd8b6a41ca8edc1470af60c9c87e4fcd88b63f32894c2db22514766060848c9c8f00c472350318cce40c28ebce6d1d02097c69c51d58756080a8e9c8e106293e767ce83b4a3a31db46a84ed99db2353c6b2825d1ab13b668e8826904c63b628e8cee704be3c728e7c1e11f673ecc2fb4f7f8b66155c7bf51cda1fe07e28e5c74b21fe3bfa443c2a50692221a8dec233000907f61d281fca36b46d425150db8b9e436a181c05f060506a601881a892bf0de44af5183841e46f208cc39d2305037e08c80de9fd3168c7f442c380760b0a605c37f18150f3e1db83ce8fa30e6c3e8450d8bb6143284dd09b089e15d28e4c39f180546e628991b898130e641ca83931811471e2528463018947161c181e48913116c24451a7895631fa4afc383234d24ee49d895ea387005c00680c4a38331045e74807822e201a8dfc64f07d546f61cb8efea377176c29144a98b2612a28dcc07d080d46de02683e6a36b054c2034ee5890e3b928d9c60d080d46c61c181e2a35f0da41b082e4a35b13d42aa88e09b4311cc6d051ab8b8a1dea8d4c56708a5469e1c38be09ee70e247b951a59b4a36842368d9e8123130404851a3a0163dea8d0c5a10b3e32028cfc79318fd467609f8526900f130c40350a981060f8c3ef864f05d13fce32490a90d5d18667f986190e15466e321864705c9463e8c783e4a333168c2cf8c8ea32f01441744b118b4a16842cf8b10a32b0e2c599877aa31f0e24096804d03d112262e08488a1971aa435683ea994711b431b8ca29ff3153c63c42a7966a310456540bf817e00a2048c2a70121201e153880699af183466b483b86d220ea52cc07714b13e968658e6c9e5330cc357474d8bc23dd41d5874d04053b7676e821304322b024afc95f041a251249dc213043224ea6e6cdcd1e7d3b7676e8b289e4f01247fc4a598bc2296417683a90f1538467938e1115fd3c9e1098219159d3c6e73682811d2d3b761068ada947b28f476e8a3d14ae085c5654a3d843628f276ec2111db93c3632583e29dcb192c7d24ed786d20d841754ed580860baa593d18f06860cbc5934d55824e01526a6c2f11e512ad62a88ab4825f04bc0fc4ab58a722ad20bcc765054a05e2532ca65065e299a6a2cd4d1b0a3554130826d1a8936166a6826f04ca35126aacd4704ce3b326a6cd4d1aaa09741348d449aab3c6c12f8d629a9b3b9476b82631a99352e6c28d4b04c209b46aa4d4b9a96099c76a4d859e1a361412f8f26a32714e42a28c8a8a2f145c24a51918b46) (ReplayFast.packedGroup 6 0x388c2118e1c9c23104420b8e1e9a5334a4693840b1a5538362a581ae935f26bc1938323123926be48a832d135d380e0e98763071a3e826fbc9bb0df6286a6dcc6f3136536d63cf879913d136be150914e9b4b0c8c8b8469b8d4a36943c4858b0b2a3ee41b2869a9b4b0d841b58fb90b1e1a6a6d0c9e51fc5362e3928d3e9afb0c8c8b448c78e0e231a699c07500fa1f820c4c1891a6639740ce8df68313062469581931c2906260c481871abd35de0a883290e360e747c54d758a664352173c2a506920b9a2c2c75f0b52213a0f0c5af020607841e487ed0fd6220444884770b0a13526b7c5d9147d35b606d90549ad715241e485a709b911d62d384749a3334644544d41846636d200ac0d300292a262f18f81215e2772459c2331ce91fee392871f0c511b263fd86c91dfd14be1fd91ba89af14bc25c85f71512135a275c4ef116613aa69fc5dd0f05344e10783971a2343f40fc4bb587161dda5b7c5d70b6e1e1c3488788878b16ac08583c49667052485c46c991221fda04dc6c90d8e18a204ac09b012a00a2051cef720f10126051804900292b0e7c08a7d86c207ba110c5b70bb20e347bd822117ca3b0410180a300291a463388fb90d2204f24dcc1871371298e2468243000903de3b283ab01ed294610b91de947f16d42fe412f8b9604bc2fb477b8bc2118436384a48e5b1ccc0bc872c8083013477283eb0c9e1dea00ac015008128ee00a91a2946b00548ca4a2f802a3f6a511c01522d9286600a8f26941b005480549fd802a4342184c01506110b8600a82e0914f005445349f5802a3d6a4f6c0152181037600a80dc93cb00547b849dd802a3c624ecc015176904a600a812893ab00545b746ab802a1aaa4e7c0151665047600a811c88ff005423f413d802a04f2314c0150c5100a600a8028901b108c86f47c78cba01741348031101a40ec3e3833501191f1e31987c70f79203602e863304d200c440688131f8e423411b8341011914a602380730876101c2948eed07cd271653e824889cb13942ff431389c606d41894319808e0f92176c2ed0632094a4dcc03100b602324d4caa7204e203a32cc05d1c8d018e14980630cb126768af8856932b1834396448183e213b4277804d0c9e12041f341e18206078247cc387016623e205fc9331b5e2b941058b368173005405c80be931b005405e8ed292e725cc533833b14c525ce1a08345171d258e5288a67041628fa4aacee522aa1dea4a4c7930f3e322249fce1116ea3b8c5894933926608341098ae292672b0c10c8b349227031c7ea487f87923d521dfc89110fd00762b485fe802b0efc00e80148e5f22542b746259d163b241498dd68c370e0c8664613874a3bfa209c21721990f0e20a842f1ad50efe1df8db887830e9c10143bf803a0054438801d002a47743628913003a00542ff861b0c4a0efc8f189f50782104c2af85650ad22774396872f0f1a1c5c4f68d111a2617542db8f9a8783244c8f1896313ea184c00e80150fce23f471680c707820f0c815492181ca0022489c7950f36244c3628a3a922700746db80148e5f27644e7401d803a1cba45dcf7d230510ae2a3842a8e5f1e7c3c989f48c4311bc2368da48c2725244ca8c4113a9139626484e511b1104e2098913127d164674f8da11d6913fe7d9912e8833054485e440d883a35b20d7d0cd020606ba1abc881117509de08291da804f0e848e5402382960a7200ec3c1078617848f0401593ca007400a8d7c803b3bd46bb4015802a26e400e8e7112e611a473c8932802b35f415880150c26008c120899d06763e9c4c68233004e039c206402791b20e34158802704ee456c27284c884ef0ac40f681c11432460437d8eea804700744aa8215126639ec7398e7109fe008a086c5ab0df63e5a011c7630562043401380151f123e6c4e2872f0b7a28648c0813b0df638ac38d8f5f02ca288a00ec41912aa27942c8810d06f200540138023003a39341ab8a0d0b5e078c3f48857076a279413b90d68b230e544d44425872a0ed2206c3c1077e103422689fc883327947268f571ae909de72682770b8a0e347c881ed2302132213bce4d04ee0d5e2e0841884ef0434013801504ee26e41ab8a19230204ec37d8e0286af27943ca8a35227e109472685bd12aa043400a802700460074506877709ca267406280b31b2509de7268d4106ae2864095827686af188430d86130c4a3fb44aa8015004e008c00e8a0d084a0314059810d13ca0de42d781e30fd2215c3f588910fda209472683bf1b3e0f244fe8561144626347cb83430dce0ed43ba835720e10f16897890709ad043649080fb11b2043449986130c4a0efc1e2859113721c340828e0c8b2303ec69f8e530b22162c87c88d9145e1d1450c86f30b861894309870b021a24cc0cb86211ade1abc73e8d8a9a7f184c3128d3f0b1616442e285bf0b8643e45178a190e161bcc31086131ade1abc762492192aa04344998101124226e273ec0fb021a24cc50c810513720e241e083c31ca607a42c58ee09a7f03ec08689331cfa28640828d3e9cfb03ec1e283bf0b7e13cc30986250e8a23643864e3d871a07c2490c92113c9383650c85bf09e5248608680fb124209dc6be4d418716393269fce5313711cbe30d86250e661cbc268c3ab1155043608680fb09a2478c73844ff8bca35da268cf5313c9)) (q (ReplayFast.packedGroup 6 0x14e0298ec28077044c761803b00a7196c53e8eb0807700ec7a38e7e8077296c0298e8b07f2350c0898ec30c6609b403f86551d9202ec01d84371d623ae402f8aa88177044c7618a5b07f235846a1403b80a63a2c52d83f91a8601fc32a8ec902263b0c13680bb1b521f04001868f0c66381401d82251306093c4658fc711820b0c11b86d51d960ac43278e5480ff044c761826d1c0a00ec03f88e687f3011c22281c30fad02ee0298e8b14b638146968ecb2132350c6ba843513721d6c71f8dcf0175014e334804d1b52089c0298e7f02263b0c1308b9b07f2350c02e880f086b044c7618633086919a611380531cfe044c761826117360fe46a1866902263b0c1308e050076296c32784e1224e10dc473ceb9043e3ac21fcce050076296c0238445213203940e183f9013e039c4c18ecb1bae38fc02b8da9058602844734b9b94b6044c7618d751a86011c5cd4d7582263b0c6b0c42f1d712e6e20481c3013e01cc75c84151d61014e0298b9b1d9634b608987491d8529f632e86571d1644247644a5d9f26404252dcebf02261d5476147dd9d72283c6eb47db902a3a2a3ddc7571d3519a63a48eca8227044c3dd87db0cd2296a3edc64516d51eee08987bb1a861f2e67f8cfb03161f6a3ddcebf02263814017819f0eb3375c02c8eb9085a02243df88890eb1133602c80890f76403440a8fdd1d15110e6eb805900fe3ac427c841b0fb908d60408fbf01d1044e11a80771d16044c73f800d0f9508d611a8e7f00a6297475f844316e6020c6f08fbf0999297667f8cfb046a39fc3778eb11fba3a2c70280e51a8600bc0cf841b22251bbe029843911be126c7768b72846b381411a830d1d1508d60728d4304be1bbc758849d1d923ae40718da9046a1ba2377c03b1d72199c0728d4304be087e20b9022822703946a1825f00621914006807500f238fc758821f1d7e110c33190bf224e381476584c7030e03b408946e98da2000a0e4c1c91d611ade84c82df8ea23b2a168c6cb0005001e00386b71d96327c1a782df05a23a6c849826f1a851ade32b8631076e1ba44578227079b0c2c7454007975e0a3c76582d90ea23a6a000c46d0d1e195c2108631076e1adc00087a9019e0f344368007007a39fc3778e0511ab2ebc76546b78d1e217c43188d511a61adc3c686a091e73a6c1358e7f008a1d447658baf11e60b7c168909292c701c40228adc90071d5475f411f88da047c86f44bf897e3f32242c1d30bba12f424288608d470e348d54427840207fc2c58a7c85af00cc16b41778066109c0bb417d802200340be4639808a1f5a11ac4710c7208d440186a289f7258c52e8ac109f62ca252ec209041e2b6a528c39b205106662ca8198947716ec7c340f78bca03da463c55b118d28de1ce8a5091f316bc47c410d821604321eac03d07a9289621090b4927716cc49d42219c06088250dc215219d13f61c584fc941f105481841fd8ba207f24ffc39b1f190ae61be82b8820f0e0c08349eda15e3fd24e3c763209d26ee3b18a5c879f00f41e7486783ae219a453c5db114d26be1c48a3a8c570cd431549ab866a3ff2043c269010d267e3a2918e92eb0c846c24957875227b249ac5dd0ff61e1a48ec4bd0ab214ba00ad0c3002a23aa48cc3611df9243e4bf894104322622484c4070945066e484819b12391c361cb91591ec91c2e34e85f08deb0c8c150916685c70c8c798422f845608a46cc8d9b1b1e368c6d3829304c225f20ccc59909261482051c3fb014505ce16e834c826b415430e801b004a03a4251813502fa027420341358026006c0b283fb013d04ce17189ab026a066448c834d026504d6117861505c605cc31385570e1626ac0128013026a08a417583610dea0c842ae91270a5a174c4ab83791a4a26ec3c385110a2a243c3cd893513fe040c70881ae8deb185400980250c4e08a409a90088333055469241338c2a004c01286270e1a04cc7bf86f5033105ce3cd899f135624d41a28e1505c605cc2e989af12ad05ce1cb8399072625d451b8173138d26ee3cd8a1a935f3cc47828a0e9357381c17149438c3a189c40e8e4520250b8e3cd82e28333066470d42e39a4a255c171820b1dea25d2171c9ab12ae349417189bb135e283c19d894312ea0e5c798899e9357376469242e39a4a267c4ab8a25126a26ac1ca8d2d06420b8c4d7c361135d34b67988dd9141d28966928a2512ae0de41a289ab072a0ed442a88fd230625d41d589ae921f0854105890f0bb2080a171c22f04520b8a692c7950f3628da4abc79b12ad0b8e171812b215924be2ae85fe9213066c4848219125d344e2e5857a928707544a14a5182a235d2515c79313e105ce1d3822b045e05cc75d49bd8b8245224d9c5411a250a762a6829c929b1e743cb8a3692871d941d58fa0924f1e7c3cd8a2a8333250c0cc89269287250c4a689b2935f1e6c3ca9013146d26b61da879f1f7925be2e28e3c923326bc4d689bd067224624a8c20d225d24ee2b190028deb37dc37a8db8922b151c52841a7927625bc4a84199833224520cdc19b0436085c4a2419b92a208544f04199821624220bfc17f033606940d38d2482ff05fc6b081991a5905fe0bf81971c2d2536080894c9c2b27a410a89569a6b39ac69a8e8704be39da011c5350045250e08181051285344e2e781491a2534a66948e119c22) (ReplayFast.packedGroup 6 0x3aa436880030c6e3814124805d0066067c1928868807b002c745802d1d523afc01e8e7f1d721b3c764805716d63ac488c86e880af002c745866104be00b4754863f0066089c1db86410c86000c765880d08da1a3c42f886310d222fc46987b30d421bc411b403d9d7e191c5b58eb100163a2c02e802d1d523efc6d484471d7100de0058e8b00ba00b4754803304c600dc01e8813211a21cc670808d1d7e064c71f87af00c900f60058e8b04c601740168ea9006600f442f88690f8a33840468ebf032638fc3d781c8807b00f473f800b1d16098c02e802d1d5200cc0358dd71d72022c02b8e3f117a019c8078e0508da3b1c001405780163a2c02e8263005a3aa403580571d62016401e8e7f0f5e3afc6d88ecb175e38144e2863705a101ae02b8eb1007a39fc0058e8b04c600b4754849d1d723b2433089231c7e3efc3d78da91d7e11bc01c83d100063b1c702405780163a2c131805d005a3aa4019902100161f6a01ec00b1d16098c01b803d0f7a3edc02b8eb880cb205475840599d163b24312874080af00b4754800b1d16017401989a9101a36a400186cb01c63b245248dd6807b002c745805d005a3aa401b82630066022a01bc02d1d5200c62118eb8801700dc702802d1d521f346a18eb90846002c74d80871cfe015c01e830d1f7e375c6d48059014211bc04487bd1f6e1f2480780b50c0e0f3a005c7cd1a861cfc71f805b005a3aa42118057006e381401e80890f7a3edc0058ecb00ca36a489480311cfd01960168ea9154e327c73f40578f9a350c01b8e05033a061c74d873f1c7d00ee4248ec8806f00dc3e68d42806f3ae40168ea90066108c5858e3f00b600dc73f8b99175e3a6c76581930c7602243de8fb7201e11b423780031d9e36a201bc02d1d523ae421186d1023e000a018c80d0dd100b60188ec3005a350c07287ca806300c4758802d1a8600ec01b840900ae39fc035886f210201ec6eb8065011e01bc0d880e71b52028406681f303463f0c27b82ef00fe3a2c1308f0880ff00c4758807b1bae00b46a1808f1d72015c73f80650c6621241f4807e811f00b46a1803100f6023c6828e8a811f00c40168d43006e111475f84f91c7e01ac43a87d300ae39fc2048eb1007609843ea8f090e9e3a6c1778ecb037a05ca03fcec911e62aa203dc02d01ca350a035c02d1a863ae40188eb1141e03946eb40578076235401b802d1a8611140a14031805a350c67d8cff031610ec01b8ec2805b33ec67f80571d8600c473f806b1c7e00b4758807d0ddd00b60188e7f00ae3b0c01d806b1c7e2c2c745866717323a6c1318fbf1b523ae4016821e80d700ec02b8ec30cc63afc0188e7f17323a6c03d8eb100d63a2c7ee8077046901ee01d80571d86198c0188e7f17323afc74d843914d61d4c76540318076015c761864500a233ec67f807b1d6210e489384e709be12546eb8eb90076014402b8ec319fe01ec7588aab1d16097c01886631d7e10b452486cf1d9101ee018803b00ae3b0c3318ebf083601ec12f82691d163a6c186873f1bae38fc0ca8443099901ee01d80571d86198c75f841b00be0fb4018807b1c7e13e40ca8a6c80f701fc745803b00ae3b0c3318ebf083601ec233873f1d3606a43df8889095e3ae203fceb9006201fa03dc0310076015c761805109363ac475c807b1d16097c03fc667043d01ee01d80571d86198c75f805109363ac40c88ecb00f63a6c018873f1c7e0654186875880f718f401881a9057e09a45cf405780f601fc01b867d010200ec75c845300ae138c4fc8e7e80f702ec745807f1d6200dc204803b07b23ae402b8e7f0226229403b807b1d36375c71f8a0f203e023a02bc07f1d62196c1368056817700dc07783d902ae00ec05d88a51cfd02ee05d908d119a099c32e80370812093a077c267006e00ec0c88ecb0e9e3afc271843713f23ac475c80ef1cfd02ee01b84090176196473f40bb82ae02ec01d4157806e102401d8e9b0f8e39fc3a888d4822700ec028811304da2b7473f411382261954764411380fe3ac404080370cfa114c02f803b09c63ae4554865f0c5a36a4772800280ff00dc21b8802806f00ec5358ecb0ea200ec5358ecb006e39fc5b984e3028500de74d80371a8635840898e8b045601fc01d8a6b1d9601440ab822509c61f7c8938d031762183430785750b6a1bcc37d8bb7146a2e42112c03b14d6050c76541578382050e3a78ebe822700dc6a18d61006e350c02e865d006201fc01d8a6b1d9618bc5a440ef8cba015e018821e806f089403f803b00a242543fe86d7037a3a2c71f805700da01cc6eb8eb10772039c75c8da9082a283c050803714d221b40a180ee80ff00ec03f8e9b017639fc13682611a86425474540bb8ca6229203fc03b00a209bc13582651a8639fc74586390ca62dcc09582408077044c761803b1d3601fc137826b1a8639fc023824480ff00ec74d81131d860b7c05d807f1d6200ec74d8a5b02263b0c702909909c2350c5b9841d2022200473f40bb80fe3ac401d8e9b14b6044c7618e05081211146a1826f00be297203fc03b1d36296c0898ec3086e01fc73f8b7309c20b7a03fca5b00763a6c0898ec300fe1adc6a1407f80763a6c0898ec300fe3a2c6ba87c680ff00ec74d8e05033a044c761880b0ffe445c52d84370882238471f84f700b603b40ab82ef09e9))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb613682611ab1009636885f080430e245ab401b841e15ea009c3750e19002e01680210c2a004c36886cd00161ab486583e70b7a006c80983610eee250c27083fb09460394229401b802600b4010800b2196185435683e7127600e2005c02d0d9a008431186150d5e120c243801b20e6002a00dc45b0036009431387650bc2404c40e8037093e0db424a851b00ae3c4a016c031005a00c401e803980b228ac4f0403180421854009904320e5008600d8039004200ec01f8871026600c44f4403f8d8a207436990730bfe1994822403b805a008601c8489007200f46db85f100260084062803b00b2274401f91a480bb18846cf403d8c3a185436290130da60d847dc904512860fec346403b8076036c01e40598f3e1e5451840398c46185402c80390d5e36dc4c4879f12fd00e602c803901c64774356803712c9016601c80e7045608a402c86d11a6a03048ee80e3034e178c36690b080b3039c057869d0c4618541158013004a08a401086d10d5e03146db89751a8a34d446c84c921a603ec46286e71a9617cc4f08999134a26d444583b11a8100e634e86230c2a00e407280590da21abc3668db71f4e017401e822f00be00fa01ecfa71b6e00ec01e819a80bf08ac114822f1d0a0184237805e80c308ac1148e6f1d060984751405f8f3e282202ec97b130e25f44a0897f121e016a01cc69d0c46185407480db00720174357803b1f4e25ec4c3897d1282016c4bf405d8072477480285c11312263c3ce897e807303a406d822b045201748ee90050da200e469a405d8c46185411582290da21abc01d8d3480b702cc8198c4080b34014366830e80af3fdc262405381824212024c5910c423a9201fc991128a02cc4e8403da30a3bf41b0917f0c3a004c00d80211b7603140748135013a1b3420387e11f7100ee6db8fa7034d00e62e181a68017002c88540319a4a00c201bc6c5209100c63c689f0805b36d449389e0801725344f8878f13d1001e33a8df90f05000e07680610f4100060058ec3005a3aa400084211d7100060058ec30f76002c01b802d0006113c7548d430066000402c8007119a42340454007801600b40248ea900023f9c7614003800200b4754800b1d863ae4001800b1d86197432b803b1d15000e6bf80308003000400180070072350a003c0071d16002c7618cfb19fe09bc1368e9b007a39fa01cc0010006001c745803700163b0c0168ea9007239fc1358e9b100610fc7588eb901ce36a4553885f201a2a2c1f480691c7d00e6000803e800f002c761826704c2350c36f8e7e800300dc0168ea900163b0c31880011d16099c13082651a8639fc74d88031fde10fc0728ecb1d623ae46eb846d141e41b44368da91f6e41941ea82d91c09000601b802d1d52002c76180071cfe09b46a18803109210fc7648eb100023ae2003c02d1d52002c761863100ae195476486570d1e258c56e8d43009636a401c847310be218c7e4900d11a61a84003805280af002c7618cfb19fe005c00680711a8609bc74d8967047e18343078255045a1ce201ec64d1bc208f4007800d05aa438c30b822d0e72094a01bc05f1d62002c761802d1d5200dc6a1803300ae3edc7688feb098e3f1c3188cfb19fe3ae423787a91b52000c02e87550eae1d2475f8e9b1d96018c73f8237007a0ac43b889cb237238fc02d8b490cba195c7458ec911c21274249850c80c70b6c1e9405d80160174761405f80163b0c0168ea9006e350c02b8fb71fd6131c32d80631d16099c1818ebf1fce196c02f88c9119a403484683f70a1e13dc0c1857080c700dc6a1805f00163b0c0168ea90066015c7db8ed10c6201947648eb9155211bc3d4806280cb00dc6a1805f00163b0c0168ea90066015c7db8ed101e2375c54588750f8a3ae40168ea90066002c761846f0f5238d4031cda9000601761368ecf1cfd015e01b8d4300163b0c0168ea910da015c13386811d160c2c029405980ba016c74588d11c7d015e465802d1d52002c76180491fcd014e7348eb08093002c029403d9f6e033c7778467098e3fca01bc0371d16212401e80e5094500f61e6803780163b0c01b8e7f008a00f41328e9b1fde3b2c0248eb100e6027c0e18142809300b475480371cfe002c76186df0006039c6d4803910be403407287dc807b00dc73f803d007f1b7c001403d80163b0c32e802d1d5218c434388cb1f6e00e4018403780163b0c32e8261007a232c01b403d80163b0c0168ea9007e3edc01e800b1d8609840168ea90c621b347648eb90d2a018c6d480e11bad00f600187a91d7100de0168fe71d5100c60738da8801700c46a1800b005a3aa401b8e7f0d9e039c07286d11d7212343128da9000611bc1408bc4806f00c40c78d42806300b475480310d9e00f401b8e9b00163a2c02e802d1d521b44001805700ca2e6430a86431cfe3b2c12f84cb1b6205dc0ee885f032a0a047c28e3f1b52012402c40659d921b44001868f005a3aa431b800b1d16198401e80371d3601740198227076e33e467e8057173239fc12f80651d96132c6d8817703ba217c43481951f0a22fc3d9824b20761b6411b829122be20fc6d7406580163a2c01b8e9b00ae2e6473f825f1d921b44001868f005a3aa431b866100ba089c1db80650daa22fc42f880d1d71019616e8711098e0b5c0c1835280af002c745803d005a) (ReplayFast.packedGroup 6 0x236407d84c90dce069a00dc1a907a2092c00d83bd07720eec4e689db0a62088448f813513e61d842e6824912c2176442889bf0e3a140444d803d0bfa251c2ce82d084930744125813513e606a48ee89d30b4e0f5209ac24b026a36dc4f541358496088448f81a90036131c1dc876b026a073c0e8894712c2390418489b10dfa1c3c68a4135849609240d483d10496276c00d89cd0a62173c09a422184960f444ed8221128e073c0d485ab02060edc00d89cd0a620ef426a888d045627cc1e089eb043e09221e0c24b07a2276c1108947039e06a42d58103076e006c4e68531077a1354446822b13e6060c263857114a908ae1de83bb0ec21734454422183520f4412589db0036273429883b7077a076c1e782211136223c26a85a70b5208a44f5422187a2092c4ed822113e617340d4801b139a14c41de83b90392140c4b0813f029617641e04221879e06a41e8824b13b6006c4e68531076e0ef41dc822b12c20eac8628221027e27ac2d484d5111a226428387151df50f3e2dc81a9049603ec0828e53136108ae0d483d10496276c00d89cd0a62173c10f81c913d6226c447822a8353092c1e781a9049627cc2eb89d70b660f642fd891e87b3092c0d489f304920f4412589db0b9e006c4e6853f0392228c3fc83e907a70e844d141a98352092c4eb894704961e3427289ea87830f044df41a987ce076c0e783d90a7a0f4c8ee8db703510f6600d83d923ba27da1fbc3a507d3082477f43e787a2092c4ed43d9839e16bc1eac3d10496006c4e689db0a7a0f4e3b083bd07720eec2e6871711390f4612585ff0aae275c1e889eb0b5214b41de83b70de6134c44888f507a6274c595899287a7092c1e889eb0b6a1e3440d89f287a3174c82e43cf90e2251a1e6c45d00bd0ec60578476835306a44ac85af1421066e1de83b903350cde37d81a6864b1e5451c430991d612743a641d988b619fc25e81d903ae0c240b4840511610c2603d802907c213b2177c1511eca3fc4281424b8bfe1e54125879b1b6e28e2125cdb710e2092c3cd895884973bd4177856504961e6c50e8977144e082c51b901513910c0e77a893c85df006c12585710b66206a170c20b146d0b5626485f10c921a940a1881c8497155c2af85d30f2a14b482e824b00760b52125d05d0f36092a16fc13f1ad90b6e1f283e3001a46ca16cc8ff09a90a462e781c91fe2460a12bc11501b9092e12589588037006c77a82568497287414889368037095c2eb824b003600ec389893d12d624bc4b685330f360a444bb89110ad2295212bc01b05b2095c4bc42d9849600c412b82d485af36547bd42d58f3628e2168c1cf109d0b0e1ee8ba0857f1bec1e24291876e0ef42d5810323ca286a12bc7950495095615283491bd1066e0cd889b0a05093e80d876e8497006c4b085d9049641744f5424b84961e344f9424b8036092677a8960848b226c44784d4843f173c0e883bd077614d42c2821e847f0ef41dc871d0a1508de0e883bd077616243fc81f8846b173c8c185410fee3ec40e442258e5241e210fc89b039107ae04e80e8835316c42d6894a803717fc296855d0ac615a400d81a8826b16a40f5401b8ac6157429683b7077a006c44781350b9e072445187f92306087c112822b128e16ac117c10309a908ae2e781c911461fe48c183b7077a076c26486e709a6169c114c9d31c52251a112c55d0ac6006c44781350a5a173c0e488a30ff2460c4eb421f8aba158c00d888f026a14b42e781c911461fe48c1821f0b3a089450e881b0f1a287a112c1d1077a0eec2c289ea843f173c0e488a30ff2460c0e8819b0ebe27aa09ac52d076e0ef450a8135144e1bcc2d484d2826b087c2d385ab140e38a44a7401b8ac6157429687f5113608942bb81c9142a16a42d58a27129e0e344ed801b138204d43ca8a28844b158c2ae82250ba2173c5148e13144e1e6c4ed422591361fd429681d1077a0eec0e48a1503d6289c10f888d112e22a43f887611452276c50d801b129e27041c68135875204d210fc52d076e0ef426a80fb020623644a741eb876e0ef41dd875f0de6077635d88ac83930ef41dc81490a0506a61de83b9125624a42e781a91136140486d87150e2e246c12b8938835307441de83bb0b0a24dc0d485a70b562494714890a83530eec1de8585126e16dc44783b709a61b9c37d8bb5122d069e26c857909b9068e33b8528833f3db43cf8f6d0f321e4c64e419da22a1c1c7e9419b87760ef44274195865e0cd41948a86832701e446f405d82661f640564049809201720c7c1150265062e324869300bd002e0058a8882ef002c49a4015801600520abc00b1b41025600580948137002c04d414380161fea09ec00b0d2104d60058b6e8267002c4c640b9801602e2094c00b135d047e0058f98823b002c511411380162862077c00b141903b600589ba81bb002c4fe40cf80160c22066c00b05c102ee00588a6816b002c4fa408f8016255a046c00b01b9022e00589e48113002c4e340878016277203fc00b13b101ee005812880df002c4ea406b80161aaa034c00b139d019e005811c80cb002c45a4063801611fa030c00b0279017e00586288053002c0144059a07a1dda02bc3a904a900fe0f481eb06c2162c101403d8bb2392a01dc5b9103500e638d80008063176482e402d866e00b4796825f1b0d)) (q (ReplayFast.packedGroup 6 0x2b0c5f280b700fd0616005879f13b505be3cc824a82db130c0b6811b04b103de07b89468017002c4a3800b01ef006c3cf895281bf006c1db83bd01f6049426a8a16801703dc005801b02de36ac0f68e5106c60d8405e80b701be06140ee8a110b4228b20eec01b0b4616b45054185815e006c1db83bd077606145168a0b12e2266c3af81d10b9e1a7c454887b08f9061605783bd0776171c0c281d104421d7c3ce88a910f609120e4c15d02ce04ca0c2c1dd12ed037e06f808d019e07fa0b7c00b01ee05bc0c2819b039208ac4b590c9143e1e5c4eb422b91b23e9c07d80af076e0ef41dd84d51126220412b822b12d1095e46c8fa7016e2f9412b41c991b2045407d8be500360edc1de83b9142e25c426a90c90522223451989c31132173438e85008337006c1678a170b4e282a0c2c01b030a16742bb857f231a3e440cd8a2c830b006c1db83bd0772072407d8121022a06144bb8a2d143a023414884d511d627244468a3911321c748c341858392045409080fb076e0ef40c284d5112e1ee40918115024203ec00d879912e226dc14886fd13861bd44f14249811a109a0c2c01b142e25ac04688eb0309072600d81c9142e28743ce89d68393006c0e48a2d14160b5c12489e285af006c1db83bd1bc626dc37e899b09a64064595424980360edc1dd80af13361a7c4d3847d10a6222a0e4c24912ee0b5c05e80b703910b5e48c81e88493171c1de83b903ba378c124889b0a0604fc01f82d684930edc1de888f09a61bf43ce89b083bb02f405b82d70393033c6b6416f81ee002c12482cf0392173c0ee81d1076e264c4d089970426236402080fb19d605ba167c59f0b4228120eec00b01ee09240e485cf03ba21ec44682cf13d6084c11487971392405451c42cf876e0ef41dd8fa711b202bc07d84d5140a08ae385847c83bb09240e485cf03a20ef41dc83bb113208ac45491870a061c540a881dd076e0ee47d389eb042633ac6778cf519a627e421b8ce51e1a0a0467b41dd876e0ee405e81dd11b227ac1098ceb19de33d421b83e483bb063c0ee804114720b3c4e441dd876e0ee40ee42498392173c0e8801b076e0ef41dc83bb145a285c5058fa711b201042d3818f01f6135444688991152140c0eecceb1a1a07d403c8cd88393173c0e8801b076e0ef41dd875f03ba3e446f1859d015e22a443d82450f3a266c0e48a0a848b0edc1dd89930392274a0eec5cf03a207740cdc01b142e066c4db40f78016006c2e18f0b01823e440f78fa70966030c1b18361022a01741228971145a03dc50b89b703a2066a122c24505ae092202ec1ef06c202340ff8ac302c20174067429191ee04d40698028849325dc4f58015064909162e380fb09ee0edc1dc81d103ba28744f5816f042633ac6778cf5045210dc18981c123a627220eec1d10f3a077211fd0c5033d08a61de83b905dd07764eb819b136103de2e1801b0b9a173c519897111d6116c06180f70119066e3af83b7077a0eec2d486fd03b905be1db83bd0776167c16c400b8016242c00d893102de168449285a31c5224da0b7c01b126205bc3cc893682df05bc49c801b12620ee41de819b0e2a461c45188471136223c1db90c90be2132448886e70db6134c4948895122e35dc48d872700dd066e0cd8937003624c41148793127108a600d89310b8e0ef41dc90c9122212d41d4891f1236084c177419b803624c43c7881d127105be00d8793126104d606b816e801704d40a5814900161e7c09f8961137e0e9c4024185943a1e3c50f41358016061409a83b9077a171c281889b10fa08a411f85c717ca13241c683b71c5241046758ce9033617ac74f423f8f3e171c1db83b912c227ac3af85a30f1e066c4f98ced19d233c421b83088453086c2f685f512c208a44f5878f1dea27ca114c3b707763e9c1d8822883931a7c23e41858f3e251a09ac3b9077a171c28188a30ff20a4410883d303f1002e09a801b12a6285c0058a331dea06120cbc06710f1002e00d800b030b25c414889e28017006c3a289b7032e270c0c28a2d071a0e9c00541978b9a0e7c38e814b047e0c9c1508b6c80bb165402e41858036072209ac01b026a0cdc4a981850036065c51681c98f22278a0cbc4c7071a01047d38ee50ef101061c685c5008225bc028819107d6192c351418580360cdc4a98135098e13dc0cb8245049207242e68761076e0ef4115819b111a13540c28ea0849313dc2638248848b006c1db83b91a1e342c668843f0ad9065e00d833712a604d40cb81c98b4e16a45058e291459065e2e684c709ee0c0c0e483b7077a0ee40c68197048a140a181c5cd0ec20edc1de822b0336223418143378f2604d2181c18709a90b460398fe48493006c2b741c980360edc1dc8cf119da0b446744135826a07244ad81350605072600d81c904920cdc3cc8a32866f3bd400d897105af1e744b042d1886e15b2125c01b0f36278a124c01b145a08863cf89ea843f091c18041c9876e0ef42e2838d0352167c0e482d7112622042f8869d043e38a4509421f876e0eec8b5847c8393167c2e383b7077a0ee426485f121921b9c32484d3111a2264281814b011e25720d4c01b146643244b841a7820a0cda09ac01b077a0eec0e882910b9e05240e4821f1136228c7d8888f0ff204d40fc8359115a167c4f1413580360edc1088953145a) (ReplayFast.packedGroup 6 0x1e5466642898ece3f62005c0f90051000e005800284af002c37640fd801603f2125c00b0f6108de00588ae846b002c305422980161eb2112c397072a2d02024c0490b21088622a848e83b331b439891230001066e7da872c8317031c01b4185828e04ba0b8c69d05ca08c414440cda11e15ea047c1330621006e2ee84bd0b7a1d8c3b98fb90e060d841b381770d2e1e22005c01b0016023c3c9901313e5023e3cf801a80c316f403187728017006c3cf836f06da0d8400d87930f3227cc4f583ab075225844df800b05de14e42de89db0eee3ee433f86c50dfe362c0c5400b8016006c10685cb1b76274c11489db011e12ac4e686c5103a0fec6c5869b208a0182047c00b003608342e585a50bee22e43f48c411325006e00d808f030a28ca055c0af021d023e00d89e30016006c0478a170b5602ac510824b145a0edc1de8379019a3bd44b883970a6608d451b893113860ea40b889b707160a941a4819b0fce22340f184d301f61b9c173419b8b9e0ef41dc88fd113207e4146850082e3002c1de82be819b006c005820b1dea25c2047c01b049628b42de808f01370af4809408f8036092c51689e30e0e1c0c37f89b70136178400d80ab1442002c77a8783011e25c438a89c304163692055c0ab0bba006c3c3836113c6269c066801b1df625c41258a2d0eee170450587750016082c00d869d00b6266a066c01b02e2285c00580ab13c63bec4b8820b02aa270c69f824b145a1b9c6be80cd136d05c600d80ab0bba1e1c1b683611a7e092c51684bd0b7a3064360811c8157177400d824b145a1ca439289c302e2146428a819b136e02ac50b85bd011204f41b38c1900c6050c619877281131d943c4859706c202242cd86931f71066e00d824b145a0e2c0b8851f0a2a1c940ec814300d2066c3ba41d98036092c07b8a2c83370edc1dc864b0c823d3c7a5874f1e9905c600d872913861c941258a2d02e2285c0cd86c7028602ac4db838b00d2068e35487748157002c2d5837f05421bec194810b194a02aa0cdc01b02e2285c4f1819b003617741258a2d13c61ca44e1871f0e4a002c3c4836100de1a6c3ba81430dce1c146be89b68337002c00d820b218a25c20b8c71f0e4a006c1258a2d0b7a01bc3b9806301ef1af434d40a78ab6029a055c00b076e0ef408584da814f16ec0ec401787f6116c855400b814e006c0cd8a330016005c50b8533144217742a489fb0a9a24c44a9852d015628b47d388d908d2045404e82c302d210040d185230dc2149a055c0a70495005e053801b13c6005c3cd8a2c802f006c05389530016005c51085410441005e00d80a712a616fc0cd8a330eca074c005852d097a17742cd8017024a40dc430864f01ee02ac829852102e212041b084930f1505c600d80a712a6005c81b88610c9e03dc0559053097a002c29690788157006c05389531b56005e053801b033628cc25e800b0a5a24c42a989fb044a029c00d895313c6005c3cd88d91459005e00d80a7126202ac4b889e3041e270c19a81470016154c4fd819b146617744a981d30b7e1d9425e859b0a5a0edc1dc8131069a005c03384011d1d005e2ee801708ca3f0c8518e5b07b6050a055c0a70036002c498855313f6066c51985dd12a6074c2df8765097a166c11b8171001e02ac1484237814e006c0cd8a330bba47520cdc0a7033508866d589308347006c0538a17136e1bec005854913f6254c1c685c50a5a0edc1dc895508a23d3c110871081ef006c0538953001614b409040a7814e03da0cccf471a89029e3c980a700160b640058799014e068c714852d04ae0b5c26883030b8a178417783970426172c1c6876303a60b3c02081990b3208dc28d86c50f050b0e0998fa6846f0edc1de83b90776342c686884f0fea07ec06384a9027a467411b42218c86190435141998a5a0b5c3b181d30bc217142cd822103321e0a110c2d70ec6074c2f085c50b3611841c6872500c1068e2a28a1c814f002c3cc87930612029c6d58539144d029e184852d044221841ee81a302d2057c01482c3097a16fc0e987650bba166c0538e5084430c242a78861206e193c0928a01140625bc11091b68347068c161cdab1471068e4308125206e193c0e987650bba429445881a3038d05c62df817100fe019c16143098aa224dc49c8539048a24aa12bc55104ad00561d58014809b013482043038a8a25aa177c54513ad0b662a28a1e85af14e416b405d896603042e180c3022a017216bc5451429048609188071bc604cc0b48093038d00fe01f88db0242045404642918bbe12f42df81d304023e04561807f06de230a12bc545125100fe0b288ab11b600fc1b4836101ae3dec8c5813283ff074c33f81b308c6019a005c1ff0f26002a0ffc19b001506a62ef81dc8337006c0c2c79513c505be25e85bf03fe1c1c88a81311ee61f0427940df827e14aa005c0f70016006c0b78185145a288451981a9003617144f18257041e3e9c46c893101f603046d58f911336285c0cd89b701be1bec44b87b91bca262a12cc96f0b8a441435142578036278c1c683b7077a36ec122819b133613240aa8a1706ee1b9c4e184d3065e225c42d89ac830b1e7c4f9879f02de27ac0c282d501ed09162f884c90d4a018c115c6c11b1508863b18485024a25ba0ffc5c5097a1c1c098855909dd07762e280db0402))) (q (q (ReplayFast.packedGroup 6 0x31042558fb2818b0fec1d081fb03f2031c09f84a3084e04f406243a396e20d621ccd0ff0af50d6662080b320590d5e1c2869f0ebe310405987e70fda23ec10e88250c0909de2a38276866f12ac1e942cf8662087a13dc3a30ec2443212cc9130fcd06861a282ce811f0044047419d871606720b7c5c702dd05fe0bf81a083ff0dfc1e841a78a9a069a0d5c767097d06161d589fe82df167c26b40278412009a096c417130101b63cf806c81bf0e541cc8397168d021e07b838b048a01a42c687750d5201bc0a1827a80db01b4200812d010e01b42558af0810f021c2fa812c81471bcc5804087810e01b409685e70146037c0cf40ed874a0d5a06fc3fb0bb605543628f770bd2112c1fc9013103a0da41b08715028603346a9868b07aa1b4c1a890f2814701b42f38446810f0b94036c12d030a028c03680d1095610fc54d406d830a028c51e808717ca23641fd85db071a13242f8806d139603ac037904b01da0d62043c38d0b8a074c21c8259071a06cc04381fe818b176c19b40a3814604e43c98c88814704b42558139233e031409c843b0f2613240e985c50be21aa403684350b320fec1c685db027206142e485e7182e2da41e783a10146031c06c81fb0fee1f940438c3f0682324438881050db6037c0d640a380da30fc2f886a5071a171481c845d0d8604f4365813f023a028c0fc804119221fdc84d81050fca06aa036c5f10d4a1aa426485db02de010403640c5825a12ac09c919f0f2603121abc3fb0bb623f43f781fb03f2031c09f90391dee1ac4848852a83bb109c22e40c5825a04e40c285a1087612ac2e48c1716d20f3c06284bd0b7a225448e855906ae33cc2399078818b0e845848c910206031406381fb0fea1fa422840c599222c240e789ef07f6176c27b84272072128435f86c308aa118c5f18245188202cc09b87e71b2637fc66d8dcb1152031406580c9097600ac1f9824b10e906160ee83db1536085c0c243db83ba04b425580db03523bf41b083db084e40e43668fb887b72a6410b8afc83bb04e44a4812d027212ac8cf80db0aaa06a409c843b0bbe07541fd842720723bdc60c86c3048a1e4c1a68c171612317c1e78be3066a31043f381dd085615646844245871601a43bb41dd87b62c220c2c1a915fd04b63cf824503ba04b46068a7b167a16840f0815518060e740c242458f3e09148c8812d03ba100c2f383f9033e0e840aa818508971e6462e4245825a112c12284030f261182239c4eb0e5610e40314461991216841d085cb079e04bc2fb813f116e22e447e87e910fa223c0fd80c708a617141c684c90be21b9c34e86a508ba31fc23a8c9100c61b0c0ff445d8bb60fec81c8ef7027a14aa229cb0908a331045f1424582aa112c1d0812d0806114462a8551028e09140974451889604b420182d508a106162a8818488a315442d081550742172c09785f7028e22e43f484428897077409c844488070b9409c843a84b31b0c08e41ff83a6171421c8763094607fc2018258848b16948d0824515fd07762f381dd088f3bd40cf41dd8f3e077477a81e18f26305a0eec5df025a036c0ee85551dea25242d0843b01e6078444a8195069a111c68387e70f2610ae0e78c5f17c630fc1cd8279070618220f0c949087603cc8c487930b422f8c6488c410166040c3f687eb0856078444088910b0616048cf8db308f6109c274444798821d2c5e44443a3822bda124c38b0e0a1dd20b6c103186d04b63cf844280ff177c0b6812d017a02dc046807f040104b62ef816d025a092403f808d009d11163c98b688887179c221819f08860b941088ef507f1110e3c985e70886085c108844503520b545b4444596123bd446b44438f262a9477a82d51479110640e871f07d504b61c4812d03d110fe1088b5e88771e4c55242418bce067a09cc81d0e3e1b146c5901306c201bc1f58d530ee9013e7c0836b02722b0a025c241009e012c4b744358bb610d43d241e592be079221cc76921ed10de0af83e6886b1d8c2de867e885b03c452c40a78bb6029a213c3fb0fc1106e225804708a509767d2825d04ca427a12ece7704ba3a1a023c047237d06868348d231a72068469e440d9a064012204c5130fc110063cc8c8687f31e645b343eb81ee050c02f86c11a7d0f9e2b0852e87b7324461f82c318bd0f663cc8c1487ab1e6461e43d38b4a150c27f43d1854204048ae43cf8aa22a921e0c54519210ef62de88c68777176c40e86c50a220dba1dcc3fb1f9d0ede1e3848c802f1b1400b43b18b461694583436f88b6127a1b6c51521890d9e0eb910286b31b74295425980c609621abc34d032a3a4a19bcef70a550c9607586a2832b0c940ca834506762a12192c19515220d046154313a0b230f43798c3686230cd45cb4309879212ac7a843058e561c8c76f428b851628942068f4882d30e641d191c88273163c056400f801e04e44b7415f82d2057a181c33305f90bee12382fa85df1e4c56b415f82be00a2173c40108990b963cc8aa281e71e4c584401f803e03cc18240e1956a441c55c406d8e0201a405a911121760ff4070806d093e25bc23180ee85b316842a183c90bee0d5c23c42d78f26325a15bc82106ea0e5413c82b722bd0b3e37d810522cd0b0e150832922c10af615e8bf8846f15942fc4229845208da15ec71917a10a468978cc0851b) (ReplayFast.packedGroup 6 0xbea043c22b010d091607b824520d61c9c124425783a63e9c6d58469071a17c4264860305121aa438840fd81fa08d412b82a3058d133606c8028898b1c6c26244cb81c60c3a262c33302a2436c7d7821e86ff0dfc89c44c386fe126437d8ef2897f324c25dc499120e0432249cd7721b6124a14cc2991086087a25ac09300511206123848085bf0b7c10f44af89523eb424c43b98ac20ee2254c10b0935044684b8110822f045c093802889371bec37a449586860ed2213c55b097a109a249cc8d112a30ea156cbdf01662c12045c08b0559122625c8533057d121e65f912f189112163b0871709721cec3c0419b821a241c256411d823a066c6db8aa3090a1802239cd6d01b634cc1878fe50fc10db677d836d0bfd11861e48f38823b066c08e847300623bd423044739b6e21c43cd8472890b36dc40d85ff20261b1440e830f0752411406c85110cca187c7d486af0da511ce52f820b14990ebe1998247043e0c0c0fa9024833711cc550811d075e2abc24281d514ea1e5455e80f7219223ac0588efb075629fc52580c71f061ac436080b320ae20ac3f4882111161a740308ab7095a2a341c580870335121608e88d715421e5417c8abc89073bd417c88d689030f24741447f87060d621abc27906ad0cae1ca832a88fb3bd452b432b86560ed2230c7950f362afa20fc3891ca6046c09981ee823b118408e841f0f36180220fc41f0f362a6a20fc03b083e1e6c53d441f8f3629cc0948a46823b118408e8031154629dc5408ab1072a120c018803b016223ac52686b1018e2614620411d88c204745588a9b1c261e54559411d88fa107c24385b710e21224240838b1f721a7423f8a73148e0e0c08e447f87163ee434e847f00b61212244ca870f2a2a3a20fc47d083d121e55184838f2a2afa20fc871083e295c3ca8a60890329ec3ca8a82883f0ac420f833f12e5107e2408a7b14e2107c5214481874212042418a73090b1e5453c448386fe09e4798847b0466299a240ca4708ff1e54527447d8076384c5518a7714be29341cb8f31065e405454b447b816643646204477872a0c8c150899d0661041e2d780b3020e3cc2230c461155d11ce2398aba88eb1e5455e446188c229d2239c79b1541118655084610f362aea230ca7f15420e543ca8abd202a401c79882f9149511765238a9d02162a1a228ca371901111e1cc809905f21142007c5f10d52171407b838d03a61d941d48245001d0f4e2f283ab0eca23ac24b89ec813308b41e98098859f0cb442c82ce81330e6477a8098883720b442082ce813308b403685e7088e05ec22884250a76106c04c4451845a1002223d015073110fe3cf8b5e884b1e7c64144018f3e1002066cefb019a1cca1e9c21b07a5106e0a5814916a9091607b824507fb18341fe42498e42022c037824887fb1b040ab43d3842e2bfa103c2070fcd0e661168948868320a482b433186ee1092116c79f0055081e44c8f94835b091c72b40678e2a087a015c0671dea00aa0cec799191d065e5ec8c4115f904b63cc8c94819b02c435e8efb075607543b286e3019a0dca094c3870d3e047613c8358819b08b47c1819c813338e439782ee8123052c094402b80ce024417c80cd00da019c0488099023a14ec1fc814920261b1440e83a9005504763cc82f919290266033809101320be4066c21107f1026603680670122033480a82f90b8e0f54225809907f1003e0ab86c110ce04740378289028a003c11640cd96c630e42e58211202a316404cd04d01990246033806d0bce065c0bd81ad147a0cc429d82071c721cbc362881d00571c540bd8e371c7638e42e385e70ade15cc1ec844b07f202447b287f71f6214241f684a301aa036477880291c5e00ac04c8247025a34c2198cb0316c631642e5857b064b1fd43f48c4117b906b6036819702f6168451e81ad040e0bbe0ca834d1c61081e0a5814916a106b65b18c59064a172c1cc4197a02a019a0b9c799160d05be0a5871d1f2904a613c82a106fa08cc0949179107d04be06d830e80cf01b42f38241035a1324033855105ae23647f0801f0e6205cc3c9910118bd019e033821107a5019e3c983d300da0b5c2a88241035a17c435284c90bce019c61f889500d215bc09784ab18fe1a241fe841a825f324426486e721ea05ba033c5a1068204bc648810506621f8c033412f8b4204bc255819718fd04be0a4843f025d065e2f886a50d52132437f8063016a42ec06a80d901c6065a0d6c1ad042e03ca0d6c2ef00da09043c982d70b8e14ec58484530bc61f9c3f588990fca224406d81ad187e0e2c44a8c910972040c6d986e70e6e1ddc28083ed0fc106b60808341135606b462f813f040d0bbe177806d05ae0f4c3c984530fce23f477f843f8742305a21cc737218d0c06196830085f30e342e286c501363ee440e86db00de19dc25180e31f4d06767cf82f882630a94098819d1ee504a61cd8128886b187c7ba43318df6458a192cb030e9630e217dc671033504a619882fa80cf14ec1089144803f1d8c7d380b711b20e342e281d3074e04d409980670252007c352832488570ce41968c2c884f16f4619801a88070cd41be82a1020a44da1f9c79f14ad0f6e3c9879f17c50f4e3c9879f16d10f463cf8b08879f25cc19e906284ef08442e58276852f0e6c123829685df085c10882ee827b)) (q (ReplayFast.packedGroup 6 0x4745258ab70d5a073c1bf84af021638644188cdf04fd06a654a821515f106960488039001e06941a681a903be0a8419c81e307262bac1988855107a18ac58d90ef056f03dc77d801b0d52050a0efc33915f2073c1be8fbd180e0cc4798885718ce02ae05581de8353069419c81372296337466f81a908ee09f657582c3184106a657c8c6b22c20cd41aa41a594962a5408e86ad05862adc083c47501c303dc77d80b10ce20182048c03911ae003c803834d21f6003c01c88d72116401c1a68ce704fa3f141548323020202446fd86ad026e006c3ca82b6812302441718477183902466038c6704f2041a01cc03917be1e5417c8bfc8073003c01c80e1219244ec7d380e7099243241c68b57023a23641a690070be206a434e87311fc2024485b8d69034a3d02157cc3b041e2d32070c0391f4e2364007838d03a61d8c26482d309060eb41b986030be100e6007803901c2012c0078c3b151a30bc5ca8c01169a3ef41bb8147059e1c6417c84dc81c3012c17c84dd001e0e3415780e085530aa40bd82ee855f1e5462d912d16c903866dd811c807343240d48038801f0384197800f01c22c145ef8c3b17522a8419e835308c1022e07b83fd011503860078bdf18762ea41198c1304f20df426488d91f4e1b9c07d80af1b2d003e070825b06a6003c83a88d7155a1e541a082af14e90d0610a8af316422c6c07b854107fa022c09b914b0ade385a157ca8d157a292c5378ab901ee08cc1fe834101162ada007c0e1071a003c00f8b57023a083c87640e189be0d4c12d80e10f2a2ff45df8abd189e118459040e181ee05541fe808b026e15bc6fd8e93055e0384299914b156d137e025800f0f2a13761a9825b177e2ff47d18c4e89b32c1415685af03cd135e414883d075d0b1e1cf833f06fa09e41634355972a0a845ce41cd813a159c0e6434182161bec496810c83b3043415c888d06aa0d02048cabd185231c46658091177d00e60ec84d70e6200e463844d78e6242dc00043358df6042c8978fad1bc90a760a383350539125644a8c8c83c70e4c1bb83b510ae073c0f1442b9626073c21541e382020a840f14461820208cc2308dfa89173ef41fa8b1318ce0cb41da88570fd2286c44a8cae890f3ef484583f508572c4c60e8c430856319c19882a10202078c42b42c587c2122a15cc10d17660dfa15bcc2908ee31c2009d12f090e004c63541df8fd247140ef857d056d09f654a8a7f08ee2a320f1c8330fd2078c0ef82c5059215f4140827d05710ace1598af888c30a3c7364375868a26ca171c21505c50cbe8bf88d686472bac57c8ce708ed012e1c685c51b92012a08cd0db1fe204620b8c09d206905060e681410ac2034485484608283071428a81cc82230a7c1ad838b02e21dd2034c11d00d2439c08e811102820b7e0348795189e2ff42348b21016616bc1c5837718e20e541978f3104162e1c5df8895198a461413c8c711996448c398853309720b7c40f888d11ca0a1c141869d0eea1b9c269875d079211b41368ca9013a360a16fc83d05bd0a5612387ab105620fc14a82fd018e236c8914141823a01a40a090ea858f0a843b087d1109a1dfc42082fc8283044408e8069092a1e54638832305420e541588279058e082c5c380b3039e0dd42578cc50b7a135c0a0869d12323ee226bc2b1177e0d2c119849b99aa419468044958f2a0dd45908c710b8a36ac1c68f7b1f4e331407d80af0936109e13c8837104a1c2c1434111823a01a4088842721d61e5462782a5069212545c383a71df112561bc8395041631043f48857092a2efa213d0eb0f2a0e54213820b21ba2e1a213c33b1e61044608e806902220474877830388d21be2088d0eb022243ba151c00508e23b9a088c5c5071a3dec7d380af01f60dd42f884c90d3a1b9c4458823106a0cec16682331ba501a607b901500d2301c5e382f915d60444600838b112a021c6108c2305c209245a1411185f22bac6038111168607542f284d111d6431477d80b1092e04fc38a86c105460a2461041118166082c62087e711fa3d946118177095e3082034d01500d22f4c17c8ae502223bd459b4111841604445e58895010e2fc451b8bf48223082c150832302222fd40bb916117e105de07b81768223082c5664069a02a3ef417c811106060fac05984271dea2d34362808717021c6c13c837700d21a74143881f09ae294459744d7818e0222034c38b01ee3ee43ba858b00d21e0c220c66b0da502262f0881d04e60c3c25186770111109e07b8c2f16b20e2c043824887d7082c8008f30860703dc57c8af3071622540438249162e2c6c56984c515bd044622082b1058e082c05980f709ae044418184af16f605de21383eb02ee050c37f883a8223179447590c507563bec063813f0e2a0442181c2b1058e082c0598b81095e2dec89f85bd0e360a8413c83771f721a74143881f107a0c0c59744d796b207542f284d111d63bec0588c6d092e19c425d828918d5110657c82fb15a623ac8628efb0162031c09f87150d622174421905685f70ddc13c8af906460bec09c8b1a83471b142208d5303450bee0e882a102a21c6c2e78d7715b220fc42280c70d8a1eac45084a30b0e1fca163d07d1e61022e07b806100c61aa4045806e8547217484e84ac851303dc3b185bd1f52047a124c1d511d60eac77d80b11f06) (ReplayFast.packedGroup 6 0x9140d04065801e0474055900700ca235c3ca81d91f8a0ddc198848b10aa3cc447e8af915a60acc844808716410196055811d00ca1e540ef820f1685077e00781d9968630a46038087112a308c51b8c2080cb074c007838b0ec601943be83ad099217c446c8fa7034b0b4c31a4065801e1324382870105f20192055c0ab0f2a003c1228c288157003c122917d023a02ac46b8795021b32ec59080e1868a3cc2055c00f048a132438287010f2a01960078b87068a083c198885511fa460c66580138b8a02d40d9841e801f004c007818317be017c03290eb0d5a405c07084d11df626f47d4873480cb004c007818300be38a45728bcb17be02fc87589bd01fa1b9c5f88d7d09122f4c0aa8bf480bf2f7c0348be88027017c61d801300ca03f437c40659876003c0c180691885017e00780131b56017c03281a5160a316c0e7810d0156326a0d2c00f00ca017c83e80131b56069435680e1069603248a3879506fa30a46388b21177e09e415081cf0466340414a41a5830602ac0d0c795007102ae0ea81770bca3bec05888eb0d82125c144406580be003c0098dab2116019462d80ab01fa326c086cc13058e2ea2055c00f002636ac0328b05190a02cc02f8c5b05422d9483e837d0306304c13c834b00b608cc123847b0936212a032c013001e017c055806501fb1ab407b8dbb00c20d8436084410f0901960078183002636ac3ca8b2100ca30a2055cdab0306041c0348b75127e1e54566803902ee32d202fc00f21ba017c0558c128193090c8ba40ab8f2a017c009808b1851017e02f833f06762ea202fc00f0306004c045805f00ca02ac0078dab0116355c5b280c904f20df45d482330d5a16f43b1810f08b6029c08680af1476324c1418c7b104614f434287b522de1d72064cc85016609e41be80c9103e0a0c1198ba8819302cc2e889df0ec209e40e7837d11fa1fbc10e810d0f021ad43598ba904660a0c4118827103220d43da87b709b203ec15d80c903fa04fc07e81c711ba039c0728d9081fb14b42b3875d0d0a31ea065c8dd1241032606580c9052603f43418270821b1c5438b9133192502ae0c1808b0f2a01960e7837d19362e1c01c833b04160cc4055885680bf003c0098dab160a022c877401b84f202cc1c1828706b2135c40f4013803601940098af318761be402f8ef51699017e61d8c2f07260fac8a08c428027019483e801b001e0df4009805f191a2c1462d86fb0216073c15082c9057220c464984d11156326c1c88c130ec209e410e405f801e004c032907d0036017c8738795001e006c032907d0026017c87781cf04f2451c1be818318e2331401c82a1095e12a435680af1062123410e834b177e090c1198d0080bf060c07b84d11df602c44758fa90d621b04063805f0db626f40348caf162630740ec8cb480270df4032907d0036422c009810d191a326c5828c5b0df6042c3b0839f05420b24418821d04f2304a086c01300ca006c87790ed04161e5463882c31989004e0098c130026019400d8aeb1686082c13e8c068027006c845837d00ca41f413c8013191a2d945828c5b0df616ac085839d05420b242618831107202bc156821d110632142c381a109b5004e07b907d021a004c5ac8b7b095e0b0c05780b3127e1ab44de8dbb13960d840d3401386fa082c4d6885720261fa41b081a3002504367e282fb15a501960328c3b202a1be2032c00f00ca043480b90e8821b019400d90e902aa2bac6098c211686308c075c20b0911019600d800f0306405403288f71f122ab40d286ad01c6346a032d0150036003c84581df0ec2095c2e086ad1b761dcc1b183610dce272c0758795191a2d94582810b0ba204346498065015e07fc24c406582d6346c246848f00ca166418f830b0a5504362d584bb021a12e4057888d044222a212bc01b202a077c3ca8c8d190a2c1437d84ad021607fe3f588351bca2ea20d2c0390f2a32340d28c8483c7176c1b380b883bf355c1be8c9b16422e1c662820b06763e720d4cd5302ad069e68d848d00ca1e1a0d2cb05055a12fa00dc00f1c52006c0d28c3b18860b7c60041a5801e060c714801b020e41f47d380af11b203ec1be82a105f243a426486e7084e0b22083cc5b00d2319a00dc00f0036041c1818c3a820f060c7148fa711b2016c00d8039015e03ec1be913d04f208cc19f8283104620d416680918dce132202dcba900d22eea01ccc9b00d232ea00dc3a904ad003e007803900362f7c02d8ef521d5016e1a68a7517962b940808bdf042a0ce45e98b37028e417a00dc039001e024461d8a8d15e630bc0838c4500361e545798215185e0e4c1bb8c4f01c2300434e86ad00b610aa00dcc3b151a30bc5798107188a085415486f915e608541bb801b18021a74356805b090d041e10a832d0c361fa442b8331180102460838aa10072003c62d8091034a077c64d8c130e320e7c3b08b050202073c150832706fa09e413d821d107e1f9c418862b05fe13640ff8c93027e321437385df04060d8487841a5820e003c5508039160a316c1508327191a100c2618839015e0ab44418c85034e068635683b6820f024401c800f034a06a4803834d0342041c10a90ef03bf16f405882b707a5041e08e86ad020d0686150839306fa04dc0ef821522962c5c66e8cdf034220c410e827915d5077e150839306fa)))) (q (q (q (ReplayFast.packedGroup 6 0xb45c2901503a2015c34e80c9001e309c5fd827920de40fc63782a106963404425847680f701ec6a881079e2a099c76d402d867e015c016800f020e32645c28bfb184e41bc1198279050a208c410883510ae0cc4107820b15762c7c2598f0b01f63134166410780ae00b43af83810f362f7c6098b65046609e40e883a11bbe01c6150901518b500b686280ed1df6034c8988071205e0324016405780ae03e6007819e81eb0d8c4714077802200340c0407180ee01c480e860d047902a605480f481db039447540579dea015a069c6cd016101ee03d826104da356a03dcf2f04be362203bc07b00ee09941378d5880ef3cb41318d8680e301c403b826904d6361a03bcd6504da3d0a038cee71e2209bc6a7405780ae039c071800f20ca01c407c8f6f00ee034c36886cf01960cfc76c90e504661a7c6ed8ee91d9a0a4c61340d39a8a1b14065407b9e8635941338f1c80af015c007807101a6088c07c8f6f21ca01ec03b40d380ae1b1436940cb861610b4251407b867e08cc1518dac80ef32e43cd8c8480af015c038d0150695015e0078cd700f6047400786cd0da2233c06980f900e201dc02b901280ef21e446b825c80e3003c07c88cf01f6032c871807700e203a2065cd4504ba0fd415785bf03de0d848b980cb04662cdc5ef837517e9034e3878c4d01f244d47758f4504da09846b384cf1e3d01ee069807b001e233c36886cd19ae03e407680571a8a027404b80931e0e041c69f855b022613c2083c0e5121103b63c487850b26162c076809d012e3c1c08984f281a7003c46786d119ae1c3c80983a900ae034a076c8cf020d01ee36686d101da003c46786d119ae03e4086836b00ae351404980e5037e01ec05684650b32163c794410d919e1b4436687890f0a164c2c5810d02271924829410d820e02740df82c081db233c0078cd701da3fcc3c287890b16003c07c8107012e024c0d890e301a60c541b182ab03de04ea083c0e90cf2351207cd157177903b64678cd70752015c7f980d3a0fa31347758f1f1e8a40fc1309156819f37cc7c780e8803f007c1d98fd0819b0bb418a408d81c623aa03ecffb040501a633684a280bf024c2b082e680b7236c403808c8073033c2c6858b040608041b480d7011a044c07c401382be1492007c00f071636ec0098bdf0072003c8758183048a021c02d889517a62fd459b8bf1041e28da01cc01300bd007e2e6816e8027003c0098069190a00e40c1805b19362254646854d003e316c803871900fa01fc5828383020613643f3883d019a304c10f8ba8819b036c09f800f00fe2c141c184d90fd622443db81cf00b6326c1cf8761182609e41af82f7001e2254646838b03ba31ec2ba83c91ad6420c37391ad0eee1dd43e18f2280fb326c62d8719191a15342d3876103061cc4649856f0b9a052c25c8d171b1a226c7d8884f120611547e886b101b6178c252401f801e2254646854d0306016c64d801f074e2c141c1810309b21f9c44c914d0b9a1c5c25c82b50a09016e12280cc807301a4009800f023a225464691851826324c299800f023a01f41c580390e62316c64d871900b602ae12383331ada41fc79081bb1e5501a63ca80ab0306003c00980d300d203348a38b21042a0432066c38b0162021c36080cc80d3076c864806881a7003c00f8245164232ec10a8c41068a1fa442b8331185102ae009800f023a068403ec38b01ee134412440698306003c65d8b21068a171400f807f0e8a236420f8c710e62332c8918cc50ade010408d854102961ae47a08e651952221c03e844c80730a9447b8163026a0d24069811700dd004e01c8c13007201a462d8b6501563214007838b0ec60eb4076801307ea23647d381d3099206942f840138156326c38c800f2112041c3fb8b0510823ec426484930026324a076c039001e125401c8b65190a01a462d80ab19361c64007811d08d22c1408385d1073a0e2c0768c93100e04c43c086b1036605c406a81170052025c0a0805b00361a743ba8fb90da6327c2659045223a35520a0c4c7190a05041998ba882e300e45b2806918b602ac64d839d0ba21c643c086b1190a003c08e8469160a0e2c187805b1f721a7400d4131975224144178903108204461ce83ae820f0e0c13c85d1073a003c1c58c410fce23f43f78e2d0f02031c358830f074503b62628ba88157003c04388951926323408c8091818e0226362808880d300e45b2809100d20fd4007824519362c146428c410fce23f43098c930ba203b463d8553092a060c2638103079215d470087df1d4102466098c8500d22c14156811d001e13f464683490706091464d83a50ec20a940e8838b04f20244649816b00de03ec26c87e70fda1fac10e8825112204443738d6b02e231ea048c279001e13f46468349160a0e0c156824519360e942e88761054a07441c5809101f60bcc0378231027e390c45088270505024658285af07060ab426c87e70fda1fac10e8825112204443738f9680df424c0e24069801e3214234811d11b203ec2e2800f083e04c464685a7048a326c0348c9302ea13242f890d30e0a1c04352830504a201ba034c5d102921c5c6c6889b111e02447cb4065874a1c5c59940138e0a1c040094039801e01940c1846900d22dd405581070f2a01a4589800f007222540438caf05c232d2055c00f0306) (ReplayFast.packedGroup 6 0x338a101c3d5062646648b1819c80a7014c08a41ff822a00540de84f70bce014c06a81450ae63d640a4901503fd08063cf8af0822b100408a81c5028904563cf816f0402045480a804f089606f43cc8c8f098a2eaa08acf010229080620084f70bce056c80a9013103a3ea41b081ed0ad60f8c3cc8c7d0612323a0ffc17b032a0d3472f415d82ba05320fcca73043229020f8ca4504322a1a0f7c0d50156294a0f5cc7f175a14dc6a5416982d2305c1cd8c5e805f169c01741738f3e05ca0e6c39b03d504ce2dd8132834303640d041c78422344a06ac2b101a900ae158802a82c70ac40b141c588ce08b204cc183013101663b3805880ab08ec832828f00a901de03b81c4829f172c10691cd12a1049616a85c8822b027409288790ace07340e381c9069500961ff8025089d041e37d91648187171c2e58b6280bf053c125404191b23e9c0c78dab0082017a04ac3951689004e2ee8e290eca074c2ad903710c234dc1f0905108be004a029cb5706ca12cc08a80c301823c2c68e8107012a014a08dc1d102a2046a0bbc20d02ee022c0bc8af705420ca456c41a58ab606920f4c5671f81078605784ba817f07742f380bf22ee46f476e41dd83ba2d2c1068aee82f305e41068213160507761098219158d07662218c5480ab0f74278834f00a9047e24b811e82370e6c15085c7065214e438d811b05fe161c6a441d785420ca415c41bb96a2086456441ab96d2086456b417983762d8a099c1d7098204ca0bad0db15ed05c61c98b5a82a7466c346414b88a63222062c2b1018905163cf82e4817302e4246414393f2465a022c0451da904d638b813481ab02ac06a80c481df03bc0f440d58286051406a8213087505160a28213028628f43cc82f9154505161f98143843608442f38171045a2d7a06ac79314c100a62dd845b01b2035405c82c5005104ce3b285e1094d03163cf80c5005602ac52b87990f262a8c5528895048a2a7451b8a90818b00ac0ba80ab0f3e031422384f70e8e179c0d5819e818b03141d08eff0fea1fa422387470266050c77f87f5111e2ccc0b991990871050e6478b01070e052a099c0c5088e1e642e187470742323c59987150712074c2f3819f146e1d0c225914302f23f8c07d814503e103160ec84468177201c0918de3016e02f4099815f0126071204bc097096900ae3cf80c5017607740ba80ab16c6172c01582d70f3232542348b03041a04ae19283a1012207ea015c02b153d031605d81dd084902ee3cf81e103ba01b40ba81ef018a3c041de8173041a02ec3fa87e9188204c205dc5e7077a067c2ee812b0ab612f41d085cb03f607e4063813f214a1b1438f830f01761c2427740c580da0314106814302e6021c0794143900e179c7c884691bc6163c0cf81330d8a101485540c583fe07bc1d085cb00da201c2f380c5033e05cc0988c410fce23f40fd80c70d8a404c40e877b0366054c1b483610286118c6a98117005208e417540c5a34207bc1c580870b961e4c64884530a8a1f9c3f488fd117203148d385f683ff07bc03685e71f2204842348de30b1615840cf8b5304aa112c0038799191e31f42408baa83df1004043894883c31e7c05581bd0f26021c5b441dd8f3e07743cc8747192906ae36290130bc2165c1b78783075206ac7e541dd83ba05d43a381e1041a084c010817283c307843cf85e70e8e067c1d085cb076205cc09880370d8a2074809822b018e1c7c1b5806b03f61a9c36987f502861fa4322912b238907ae13c8ddc80a7170c02980c1081907863a385e7033e17743b285c303a600dc362881d0a2e0dba0efc54f18f9077605581d98e8e06f63cf83f88377086456841a5897a176c1fd809d089a0f7421b846301aa12820cbc19718e906862ed8df4805f0f2c01784d482eb058c0ba4181839201ba0b2c4ab05b1058e3cc81650156058c0c08213041a30542348ae883032cf45a282190301058e0558163034205bc44a879f0f2630446078c17146e0914601416382de021c0b141a18f3e2cf20c0c469158905960b281758f3e2ffa0b8c02111ad05960b2874702df1e7c1ec41658f3e29ec1168c0c81573bd405581638f3e0782055cef501561e7c0b0c793187d052e209819c81573bd405541318f322f82055c79f029604c43c991850e62325c29c8c5f230a325c38d80ab1759056e29c8ff882971e7c120838b028336ec02ec3990875014602e8140802b12cc00a805101a647620a0c13b01bb0e3c054404f81b6178c77e8d6d06c2056c0b08133011e013c06e413b81623bec33883ab01ee26f4356808d034d04d615e871b17ad04c61d382a506923be2093d18501b6178c6b6815b02c204c201ccf911bc602f405b803880b7016c093805b02ca025c0e34131a0c202e485881eb1fc903261cb80c8815307543b283ab01623bec47580a92189046e150839b22be1242038c7270e4201ac038411386fa16bc23d835b2241002e04b81bd0015043600288cf14c5041e68e84cd01d1032610788ba805b03e40168c3b001e454a038c48d1fae0f7c1e6405781ca00da016c02d1752003c83d402d867e015c016869d0192003c0868bdf193208cc3b680710756431404680ed1df644c405882f50ce21af40d3810723a101c60078c990ebe304c5ef827906fa08cc5b281d1074201c46f3410d9dea003c3cd8bfb0466)) (q (ReplayFast.packedGroup 6 0x17c46d580411f4e2364373869d0122467c05780fb079235ac1df847880271e7c002801300b204e403040138096001400981392282320c17c8b031dea030c5b1812b1821004e002812d02aa112c0098173002a051460587e711fa071c0274015802605cc0318005025a05bc0aa844b07360a84158804b0eca01440de881d006e0eec05380171de20c4c387819d102245446a6814e8027018c002812d02aa112c025876503a600540de8013028a09dc776819c80270554158801306960c4c38783291d31018e002812d02de0554225839b0562012c013840109a206f40e8806302e61b1440e81b3208e01b40d28201010e077c1ab8130810f172c07e813080db0a84002812d05620c4c387819d22a2053c09f82f107723c94255820080c7001409680270802012c809836103da0c4c3878eb70bde12ac75e85610401012e002804b00b2018c04382d50115018e002804b00c300ac61c405980560162025c5f50562012c030813b1c5202fa030c2b100c20e3c0b980a9041a06f2030c2b1009604c403085dd0bea00540608b57037a0d841b2821122e61e1c35381450d821c7c009806b034e0c4c0868f6b0502371a030c005025a04ec714817880970ac42fa85f3000a009c77a86c520260d8403081a3036606f4200820d02e607b404783130e1e0674025820107ca21fa030c005025a0be40bc404b8ac23da2013c06d153e071464140258356083458440058f3e0184013804b000a1d1c44a80251622171c27b8091232603cc25c83db112a02443a38949070602cc62087ed0fd2209445c85f700c631043f588910fce073c37384d31a3211b41ae847e80c70e2c3ba869d1c9e058a030c027004a01843cb821907a1018601380050562009407980ab018900163cf804b004e00942e380050a7203cc030843b0132085c2de86ad0ee601a48cf83d71ffe3de403186890da6039c339844e80c3009c0b0802501e6001429c84f70bce04dc2b7809100aa01842fa8e2480c312e429c82be80ab1174044816c800b012c013809b00aa17bc0024055804e012c04d80b50ace018404e83db02c2035402a88b2816b012c04d8027004a03cc2e384f702b6467c07b80698b7a0f6c07e89490d5a1dcc37f87031b760d9408780b51fbe038c369806900c503f62d2813c81ef009c025809b00c317d4002c16107b603541198005047a233c306860f00c103563c98bac8137012c013802509ee026c2e086ad0ee61b9c8c9809101e612e40b083c5024e031204dc02701360f6a062c20d0f2606aa04dc025004e03cc048894901661e4c25d8c3e81231e4c648408b81560772026c10b0099017608583c9009b4794256404b8bce067c013c02500960134013879f03e628f406285e709ee14e402e80fd0ade04dc700845d01122bbc48a8c36811304040828b0080bb07cc51e80c50132291c5438acd00ba022c54840278096009402681f3147a031401380598f3e0f52013c0250096051402681730b4a009c0b7404d8f3e012c012804d009e016407e809908f9016606a8059023e026454e848903dd01662f3821711ae07c454e813b097607e40598a9a809f3bd40de404d948e2b2c04c813b02e5012e3cf80590096009402691410a7208342d285c700ba022c44a804f0bee022462a8acd186902262de80f70b8e12ac8098089103a026c1c880c700c607ec33586770fea1fa407291a9032d017680a820d00ba114462a405d841a171c02e8c030742022412c844280bb08347b28a370fea1fa46208bda809b0164025802501222ba429c83a10d8a207402e8ae30e2a2bdc026811b112a2bba048c02500b2012c0f98091022a2c0444a817703b904560488119202a2bda02ec3a901ee1e240d481570b161aa43b940598f3e01640258025022a017408fc747027603f45a5848916c10176012804b022a016427b811f011616f444a805d16962cd421f8b3d16a2310438d832905421f9c41e82fd1651047e012804b022a016477a843f167a2d842448b4b023e09145a8411f81122cd415380c70fce20a40e68b28822b3bd456540598f3e012c07b802500b236ec3568747137a04ec1b080fd1696272c5658b6103c2069a02cc04b004a016480b8245011610fc4998b611596066c5a540598bea012c0128ef50112207421f893303762cf45658ef101662ca412380e31b79012e3cf804b202a112a025c131004a016402581bd02e608342d285c702a23d943fa87f70fd23ec40f291b1015e03ec08a81e90f32447c647411589ee1784362881d006e0dbc038c677165901663cf8059080101763b281d50bca0eac77d80b1202e3e0430f8fa90d82047a02cc02502e604c402581bd041a31043f3901511fa3d94225404b809602aa029cae315de08cc56d404f916e22e447e87e91eca0762026cb0108322bda025c2b101b900963cf8053004a38a4038805c804b013c0f9807100a617c42e28e29099219241c681d309ee179c6d584691f4e2364026804b0e22272c301818f00b2024c1d681c9004a15ac34681cb060e1e7c27b85e70ad61e4c0f5404f8f3e014c038804f071a0502027c79f00e2013c222407185f2014e2f3819f022a030400a816f03fe014c06a879f037a0e840a282111dfe1fd4447814909ee0f54098827906fa080c7fb8595032a0ea40388786832b0f540de81d102f6112c0ca834d0542) (ReplayFast.packedGroup 6 0x1fa40538c41039a062c07d40b181fa02fc075818111d643140588efb018e04fc35887150202024407f82988303017405f4179800a02fc0bc80691dea017206bc5df01ae41da0bcc005033e001400f820f01d60cb407e817910aa0cc40534179828e083c1c9800511fa20f48c181f70186031c40e86c50e2a40e4251830100c6147c28882930aa6398a005c093001505de308899482e716dc00241718f1a2dfa02ec79500b902263c68c8880ab01540448aee82df2c243c68b0682db382c0b5c79b1c1d05968229072809708540254163883607320b0cf431e7a11c46e14145828a2b3c10a8b5e82b716342244157868a0c4209ec13d051628941e141519a4e34ac2108d2e829f03943f082d1061d020e79b8f3f08de3712027c04f01050516107820915fd05066568c650e3a32ca09ec28b027a108c2058d78827b35c420b8f4c818b01b406d80c501821314079413b8f2a2de209cc58f0a3904ce00a83128263163c3d1412f8c1a1862096ce410042043a095c0ad012d04962ec87128247307c3cd8c0c80b7157c02d408f811e2b8c6db879b15cd047e1c18dd1050d02e61528de302460e240c04029826600a401b406b80d602e2019c03301f1047603480bf041603e208dc33301e50466048879b01290456036824701e5002e0db800a81171e6c04840338f36022a007c0330846328a002c005001d043e002811c821b00141564109800a0fd2083c00504b50406002900081ff001481f40fd800a309a07dc005197103e60028b1e81ef001463040f3800a316a075c00518dd03760028b7a81b7001464640d5800a330a062c0051925030e0028cc8818300145b240bf800a326205ac005190902ae0028c7a8153001455d40a7800a2fea04dc00517d102660028bde812b00145d44091800a2ef2047c00515c9022e0028b04810f00145864071800a12c2036c005182501a60028b8480c70014653405f800a326a02ec005199d01660028ca880a31e54591404f8ac627e2018c5d7009e17fa017c01f041e085456a401f800a007c64c8031005e32542af8aa300ba2c1c1048b670ba635b406d84090bf9007e5d58005193200c40178c950aae323c00f8c7d00ba2c1c2af8aa3010a0d1c4af8e0c805f001400f8c9909ee00bc5b3802d8bb200b2027c5710b6617f2017c005193200bc02c8a3e805f00140288c5d073a3264643802f193a00ec0278b071546017c1f4405180a200bc80a8c9c805f321c0028c99005e2a8c03183f710e22c1a031c005005e2a8c64c805f8fea223c47680310a5a007c63e8c8f00ba12e41e485a7045e2c1a018c0050bfe326200fc0051932017c2d98c8f00d232540318b6722fe3bd4097803118ba3274358801f1545018e002805f00d2325464c8c150b66323c02e8b07074200bc55181030412018a034c005125e3262031c005193216cc647859d0b9e052429a8b330d921cf4688405f800a41cc64c405d800a21c464c4059800a175464c402f800a32640288c87003a00ba028c00523ba3262017c00518fa32642ea8237191e30540278c9d074a173c0e883c9005e0fb41f883ef20e600142d3853309721c5c4f38c990b72411458386b10f021214480845708b2223c26a84d3021203fc37586f7045100be0028c990baa08dc64783c90b4e14cc25c83a50e2e1d842e781d113ce140444d889f11463ec4447884f10ee1fe4481810709aa134c22b84590f0230f437586f70e921ac435a8e41046a10cc2fe830f160e00bc06380ff00be07f2027c00509ee326440d85ff0ad21b1440e830f00e24112018c0051932176427b803080970de44048a1a8083405400280f880630074016c4730bf900560028015005a003c3cd8cc8805b0054020802d1dea36dc2eb803100960cec3cd8b83184a082c19888570fd208dc148404b8f36312a018c79b163900b66db80150f360a3200ac015004f00140164015802a3bd400a802700961e54018879b00a1012e3ca879b00622c8a013c0150062009a00ac041009e012c02c85d70bfe206c6ec905d046e0074296859d0f360054031820b01a22ddc5be84b900b9018e19d84891e6232c202cc04f0f36175c2ff881b20ba08dc00e852d0b3a1b9456a8b19161e041c446883d1aee405457d404b8f36013c02c804b0f2a36dc5c4404b84161e542448db7009501863ca8ad680b31e546db8b22809f013c2eb879b00b236dc2eb8b4f046e311c17090151861016682e8af4809f1e6c3ca8db718a1010601f80410f362fda020c005005a1e6c0208795007e2b9c02780518bb2214411b80dd18e6075c663404f809e175c11b8bf301d62ce2027cb8904161224025ce09198d010601f879b179900fe0028db7001d009e3cd8026805700ac3c68795175500ae5e0879b1759009e3ca8c50804b1e346484017872e05c200ac3970129004e4e59086800b1e7c00985e7033e001416b80150b821d8c087845b0342078a00ac005002600540158160802b0014013801312920b5c2f3819f002a1e4c00b8b09004a46142e481a5233e153c03440258f262c2404883c105860afc62f84b70b0205ac19b83e7233d005e002802700260b5c2f3819f007e049400280270026252416b85e7033e17c46d580411f4e1a74048919f015e059200ac005004e004c16b85f50f2600548c28024802b0014013801312920b5c2f3819f0992))) (q (q (ReplayFast.packedGroup 6 0xba48d7807c803b00140008aad0306021c1a888650bb203ac028870f1fe600740128063215206440484025800a0004556835110ca00f40ed85d901c63c3c1028f8106d24494328401d800a17640758051000221947f98aad010e0d44073804700c500068bf8005005a0494028803d0bb203ac77a8001003e00cc2b4810f01120094081878d0de623e45f14001805a3bd4077803d000a0494028801d0e62043c0438215009600040a08f31026a2fba016c02d000901466b78004807b001401e80050bb2417477a816f0f360142031c0830162018a022c37906ee023a017c361062d000e01980050b6a16cc04c8173054a05540178003008a1444289830b00e20c7c18d803107220c84024879b16323cc45f9404980620122038c0d50112007a022c3c700890126012801e800700bc0028155013616cc2da81730006011402787a707ca1f0c18c800d0da6195469a802a808b025401ac6cf02c9000e15285110a260004185831b063e03d405a8e331d06089c0018dfd05ba1cdc75340039d3e043c0c38d3b01ce03940398d9f1baa027c01a80a1008a000c7f98885009201c205ac04f07c62c943278ed6805f00140aa8aad0b6a026c087809902e600ba057c0270412083c580402f805e028e3cd878d161208245b4409b9c0e001204ac09501363a8c07e8eac813704840868e9c813316e4002406f86920a940378361019902567558e9f01fe3aca048c55d02fd00a66408ba3190e2bfc1c38028811b37bc6f880ff1bd902066bd80fd1b0101d63c68bac80db157c7d5406b91c20c6a034c09b0f2a1e6c5f68e1317d5003e059800e80cf21c4002405da3ba001202bc673093a101c020d1c301d100e60638037861e41ca019c5ff000900a60618085035d009e0138171007e2df2013cb6101ba384c0404021870e0e14047400f8206047a002c005033e003c80a805c801f00140cf9015000a0464010819f004e003c08780951dea0422007c351000a04640198021033e00a446b80571d2234e401b8f471d1a003c74b86d11d9e033c8504037921a10f4833402981da023489880d302b206642464027806e049c01b8005033e00a40134037800a0464019802100e900ce080811a804f009c0028119004200cc4af8039100e16c40cf879b013203cc06d80c10de600dc4778b2b0ede02d434e85dd0d8a20740d9822b06de1b4c38f911d00d500de03680990232067c414883d052e073435880c71a7e1c5401b8111012900e608c879b01890086013874500420c8408380bb017200e408080c48043009c0208021004e1d14002819f00ba02f404c80f3016a01b406d82790b5a1a7c3798b2b20b623bc0578829107a378c14b810f00d21ac406080c5028e019c69f4075800a01747f4803300ea067c05e8091013203cc05a806d04f21a7c82d82870e6e207c00d8829107a0614060409580661e6c04c80b5025201b2045cb0100622c1c05185a90a5a12e4269888d0f1a2c2444c8ef5202a05d456540818f362df2003c007038617fa02fc10d01fe3d52005c1770499001e0038349004d001e002809d011606dc1908081000e007c079809900da045403a827901f209d440b8829039a0a5c358805f0016030202fc005047d002e063839b0ebe07443c6821d00be0a7c2f08273094a118c0054007869600143cd800681170254002808a8047108c01141218842008a08ec41d0045044e20b8022821b1054011410b8822008a07fc40f004503f6205802281f710bc01140f98d0a008a026c5af0099015602a845c81ef060c1e740ef981205a2075d05d0009006e1cd801a81ab1e543cd8cbc808716e472480430595030e2a5802280332e9456d810b171d00460088019013d02fe33d866f00b102c62388dcc81570d1c27d40a9804602a446f8d2880ab060c02a40a5966a29cc5f1806517b5021e043834706860ccc548408782ae2992042c0850045018e0418dbf08da370202cc44f027a008a018c3c9004700c40118059016202aa02cc03118ee008c63c80c300b2021c0318c7d070e02fc63f80ab01aa02940758a99053a0db45ae40eb8062008c63c8e0701550356018802318f202fc0aa8c7e804700c405f8c7f202a02940618059010e00c40318c7d070e02ac06a8a991526008c63b85b3006202fc63f881b015503560618031015602fc63f85d701aa2d7451b823718ed035601880bf1dea31fa068c2072199030e01880bf18fe3bd406840bf8efa05b4031c0311b6e02aa02cc871015600c63ca80590062384c0314031817e018c0b580310f362f9c01d80871bb232847988343176d00c60318395072e301459f8aad10a200c205fc0d11dea1e5402c40bd8f360172031c0050f36018a05bc4e5000902c64328c7880b301640588db7195502c63cd8c7e815305440548e1f085e3882054c4290846389a053cb6304122c0a043c0a7161e36dc04340a78f362bf2052c0a518c61e6c62940a59b6e03da048c10d016901fe119811280d30e2403f8765218a0eac034817d1f3e28bc07780a50d3210d203ac37b070a0262034d0c500ea23aa02ec00502f202a4013800781fa017478080d51bc602f405b8f910b161f3c07d803900d203ac04880ff033e131400380c30242057c2b08063133e0f247418e5903ea038c6f5405d817e03e4058811d00ba03f4075809106f20cac42a88571052) (ReplayFast.packedGroup 6 0x5e0038001002e007c010c0110289007e07380e5000a018c3668036802f001c00f8021000e060c0008017000900860428d5d024211b46b186d11ac9007e0038001000a392c0a2401d9abe3ccc0c6810b1cba006e2898f3a8033008c7464011800e060c00280e70022010a001c3530006347a00ac009000e060c04380f7001e2e9c0aa8bad000a00245d385d3000e060c0008015002f392c27d4015800a2e2c5c6827900ba21c45d18adb08fe1e3434e80139f76007a007c345000d00260048067008a001c00783450191003e033805d0012001c000800f01be04ec030821501c21e5459d400f8002001c004806709ee060c36290152026032c593817b06a20e44005802700962b0456281ad159100260028871000e0024007820915d2023c000818309f60524002801316121b1480a881d006e2bdc38a80c702c5004e0028db70025003e019805d001e14b40058009000e001443881490b9e005c1d0917b0fea1fa40a5881d0e2a42f400a401795d22f0c60b8c0f07064134068401596022f6c6208c80801f019c00380090292446c3fa87e90efa002c0c1800100ca02945808c4100ba3202005c8ed00090026000800916d2003c013800b016e004e3c6801e80170004002800b001e009c59480090b66001c01a8563010a2cd427b81830156028c00f889516960d4c14d82331242351a007c00100122da42e68761166a2cf413c80070a6a12e402e8b5f0b4e019c56581cf0706040c059811f001e079a005c05d0002001c59a8b3d04f200245b487610b9a002c013853509722d7c03385a7166a2b2c15381cf020611fc007c7e70fd622a4448846b09a9002e000800b00ba2d7a005c00700022ca41a3800916d22cd43c6801f112a02dc5a5807f159500260008b35167a09e4002803b159600142eb8001166a001c70985fd147e007c2ce85b316be009c34f800e800f017400285ff000a043c2af85650ad2006c00b800705b6002a003c10f002e006c00480050abe00740b380070ad200b4002855f0aca15a400988df002a1b4443581328013043c00b801b0012002a00ac0251ec236040858f548017001409c80070abe15942ea8871205600fc24f80150e1e04cc078801f202a1b3c02c804f00f601d2004c00510e200142b4855f0aca0b6c4708007002a00ac01084070c1a19dc4e5823d06360704054801900f636dc0994007800a157c2b285690a5a03940738007012623740dc81bf06320024724801500a6011c01780cd06d600f41d4800b00720c74035400b9fba002c18d403982661c3c04a8039011a07d4733403d81d604e42c9814d025500e6387813300be02340fa8e60805f039c1b882ab1a3a025a00dc017021e006c049802f037206fc037402f8126039c072800502b604c40178097022e0572017c349054a02b41b58365212606c4859401b8066043c00b8349000a04b42b485650abe42a401c802d0aca15a41a482a5003600f4335802f025d00f61a482a502a61a341b0910f036a0c5201cc8e1017e0164871830d008100ae03c80408043001446f85d5005500760da81c91c91005e01f801680371b447dd401780ce043c00e8033038200142af85650ad20c8400d8021002a00f43cd80210002005c0248039163a2e0c1058054809300040138b1917e6082c79840398f2a000401885a700922cc45ad8b8901f21c6c5a28247007212e42968817111a09c426982310dce3b5c809403980022ce401c80048093000400b804d00922b82026c20b05c2014201ec10f000a00cc2b2855f003a019c00d8021000200f458a8b77196232dc1708c68807b043c00280330aca157c00e806700361e6c010c001003e008434f8c8316be31546408ba3098a048a010cbdd17b62f3c59a8b8b098a2f0a00dc0050abe15942b4852d007a013400d8b0301162bfa00dc04d003e008400f85b100ae01b400d805b174901b662a8c8121b61bcc478889a8037007c2d8801b00b62f6a00dc01f0b62016c62b871b0036303a02dc4b900621bcc12740578b622f746418c8b0de602cc82d8279182101361908045072e013410583b510aa23f43cd820b072e01447b28055996e3cc45fb405197aa3cc4634404d8f362c745708b1900932bec2628aec807b00142af85650ad214b41908001004e00f4024879b15a9012600280010f362e0c5988b3916ee2d6c059871b168a222c40f80399052294414b86b1007100f6000801f16c62b2c5948b51004216c407c871b0de61d74218876e806b400c002402b801a036401a401d821e007401e802a808f00040138b3516be2d2c5b180310972013201ec09d000a053c839403581d2015c8e3402b8002043c002801d006615a42b28035005600b60168058806b0f943ef8076805b0014438803f20e6015c369830f19ae2cb2015c005021e00cc2b4801d0d9e00ac0c98036805700d40024025804a3d3c0898d72804b008c040401d8136043a000c00500a20004556801d021e016c46d834b01ca01b200ec03d000a1764075800101ae2ab412988651dea03bc028818306a2021c00e821500963a040128f310f362fca012cc1b18ca091c5dc401d800a17640758ef500a2007c044800500022ab40c1808706a221942ec80eb1dea014401e81db003a011c012802d00c61b44497802b009203e479a402d9e8e00b2023c055026e0c4c70d402d8286)) (q (ReplayFast.packedGroup 3 0x29c107821515a10046798805d195900365f7804b011d000e00285ff00ba001c00183470029000e0028007030600341a8855d0005003600285570aba001c00887a7063242a459283e507c63c345a9800d0c1a193c00b81610032357c0c4811d0035006607d8d2108e2359200bc00721c606645dc8b93020a1bec70d4011800a155c2ae85d3000e005c00e801901ce00447488e8d01d6367409080fd00523a5474780690da223a478d4019802e00142ae8018803b005c002855d003a006669c80191d2100760738e911d1a11bc6ce4017800a155c2ae85d3000e000400b8f33003a007c0188011015d007e00380010041) (ReplayFast.packedGroup 2 0x160014438801300060024007800500021e6c6db8b1c8003004c0008003001208940228007002a0ed442b87e9001a286c00840138002001c0048003002a00145ee8c8b16062e9c608833504f2017461c8c8308fe1a7434f8012802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29705 : (runProg 6 (evenMask 217) (s29705,get4 s29705 0) p29705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h60 h64 h72 h80 h88 h103 h120 h124
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u104 := (R u120 (R u103 (R u72 Z2066 72) 103) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29705 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z772 u80 80),Z4583,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1800,(R Z5516 u87 87),Z1800,Z1800⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),(R Z7195 u80 80),(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z1114,(R Z4977 u87 87),Z1114,Z1114⟩,⟨Z1957,(R Z5718 u96 96),Z1957,Z1957⟩,⟨(R u60 Z2637 60),(R Z7412 u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z471,Z3882,Z471,Z471⟩,⟨Z1384,(R Z5141 u96 96),Z1384,Z1384⟩,⟨Z2210,Z6359,Z2210,Z2210⟩,⟨Z2979,(R Z7539 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z564,(R Z4274 u84 84),Z564,Z564⟩,⟨(R u29 Z1507 29),Z5298,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2302 45),(R Z6860 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z802 u8 8),Z4675,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1830,(R Z5567 u87 87),Z1830,Z1830⟩,⟨(R u113 Z2516 113),Z7251,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3722,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),(R Z5007 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5759,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2755 u56 56),(R Z7446 u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z496,(R Z4080 u96 96),Z496,Z496⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨Z2236,Z6720,Z2236,Z2236⟩,⟨Z3038,Z7586,Z3038,Z3038⟩⟩,⟨⟨Z581,(R Z4363 u86 86),Z581,Z581⟩,⟨(R u29 Z1567 29),(R (R Z5363 u84 84) u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2331 45),(R (R Z6938 u80 80) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z933 u84 84),(R Z4906 u86 86),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1854,Z5612,Z1854,Z1854⟩,⟨(R u113 Z2549 113),Z7307,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3767,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1323,(R Z5057 u84 84),Z1323,Z1323⟩,⟨(R u109 Z2116 109),Z5841,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2818 120),(R Z7476 u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z513,(R Z4126 u84 84),Z513,Z513⟩,⟨(R u60 Z1429 60),(R Z5229 u87 87),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2252 60),(R Z6790 u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7716,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z607,Z4491,Z607,Z607⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5417 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2363 109),(R Z6984 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z993,Z4936,Z993,Z993⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5667,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2588 49),Z7367,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3830,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1353,(R Z5086 u84 84),Z1353,Z1353⟩,⟨Z2176,Z6239,Z2176,Z2176⟩,⟨(R u113 Z2933 113),(R Z7514 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z543,(R Z4211 u96 96),Z543,Z543⟩,⟨(R u93 Z1484 93),(R Z5261 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2277,Z6832,Z2277,Z2277⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7773 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z693,(R Z4534 u96 96),Z693,Z693⟩,⟨Z1756,(R (R Z5462 u86 86) u96 96),Z1756,Z1756⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7087 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z778,Z4602,Z778,Z778⟩,⟨Z1818,(R Z5531 u87 87),Z1818,Z1818⟩,⟨(R u49 Z2497 49),Z7204,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3691,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1120,Z4981,Z1120,Z1120⟩,⟨(R Z1971 u104 104),(R Z5724 u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 Z2660 120),(R Z7420 u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z477,Z4050,Z477,Z477⟩,⟨Z1393,(R Z5147 u96 96),Z1393,Z1393⟩,⟨Z2214,Z6507,Z2214,Z2214⟩,⟨Z2992,(R Z7543 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z568,(R Z4294 u84 84),Z568,Z568⟩,⟨(R u93 Z1532 93),Z5312,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2312 45),Z6871,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4691,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,(R Z5580 u87 87),Z1834,Z1834⟩,⟨(R u113 Z2521 113),Z7285,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),Z5014,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2029 103),Z5782,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2771 120),(R Z7451 u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z500,Z4095,Z500,Z500⟩,⟨(R u60 Z1417 60),(R (R Z5197 u84 84) u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2240,Z6755,Z2240,Z2240⟩,⟨Z3044,Z7615,Z3044,Z3044⟩⟩,⟨⟨Z585,(R Z4404 u87 87),Z585,Z585⟩,⟨(R u93 Z1592 93),(R (R Z5368 u84 84) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2335 45),(R Z6944 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z957,Z4911,Z957,Z957⟩,⟨Z1864,Z5638,Z1864,Z1864⟩,⟨(R u113 Z2553 113),(R Z7312 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z314,Z3793,Z314,Z314⟩,⟨Z1330,Z5061,Z1330,Z1330⟩,⟨Z2144,Z5855,Z2144,Z2144⟩,⟨(R u103 Z2830 103),(R Z7484 u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z519,(R Z4148 u96 96),Z519,Z519⟩,⟨Z1442,Z5235,Z1442,Z1442⟩,⟨(R u60 Z2256 60),(R Z6798 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7733 u104 104),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4507,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1723,(R (R Z5432 u86 86) u96 96),Z1723,Z1723⟩,⟨(R u45 Z2385 45),Z7029,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1003,(R Z4942 u84 84),Z1003,Z1003⟩,⟨Z1925,Z5678,Z1925,Z1925⟩,⟨(R u113 Z2602 113),Z7390,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3861,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1357,(R (R Z5104 u87 87) u96 96),Z1357,Z1357⟩,⟨Z2182,(R Z6309 u80 80),Z2182,Z2182⟩,⟨(R u60 Z2947 60),Z7518,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z547,Z4219,Z547,Z547⟩,⟨(R u93 Z1489 93),(R Z5267 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2286,Z6837,Z2286,Z2286⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7800 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4546 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1762,(R Z5476 u86 86),Z1762,Z1762⟩,⟨(R u64 Z2443 64),Z7093,(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z784,Z4615,Z784,Z784⟩,⟨Z1822,(R (R Z5536 u87 87) u96 96),Z1822,Z1822⟩,⟨(R u113 Z2508 113),Z7208,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3710,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1166,(R Z4991 u96 96),Z1166,Z1166⟩,⟨(R Z1976 u104 104),(R Z5737 u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z7436 u80 80) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z481,Z4055,Z481,Z481⟩,⟨Z1402,Z5158,Z1402,Z1402⟩,⟨Z2223,Z6562,Z2223,Z2223⟩,⟨(R Z2996 u124 124),Z7552,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z572,(R (R Z4326 u86 86) u96 96),Z572,Z572⟩,⟨Z1553,(R Z5342 u84 84),Z1553,Z1553⟩,⟨(R u109 Z2316 109),Z6887,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z4706,Z883,Z883⟩,⟨Z1838,Z5596,Z1838,Z1838⟩,⟨(R u49 Z2525 49),(R Z7296 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z256,Z3739,Z256,Z256⟩,⟨Z1307,Z5027,Z1307,Z1307⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5800,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨Z2787,(R Z7459 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z504,Z4103,Z504,Z504⟩,⟨Z1421,(R Z5206 u84 84),Z1421,Z1421⟩,⟨Z2244,(R Z6764 u80 80),Z2244,Z2244⟩,⟨(R Z3048 u124 124),Z7625,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z593,(R Z4427 u96 96),Z593,Z593⟩,⟨(R u64 Z1622 64),(R Z5375 u84 84),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u45 Z2339 45),Z6950,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,(R Z4921 u84 84),Z982,Z982⟩,⟨Z1868,Z5652,Z1868,Z1868⟩,⟨(R u113 Z2557 113),Z7316,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3811,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1342,Z5067,Z1342,Z1342⟩,⟨Z2156,Z5989,Z2156,Z2156⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7492,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z531,Z4170,Z531,Z531⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z5247 u96 96),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u60 Z2261 60),Z6803,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3067 60),(R Z7741 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4518 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1735,(R Z5448 u86 86),Z1735,Z1735⟩,⟨(R u45 Z2398 45),Z7054,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1011 u24 24),(R (R Z4952 u86 86) u87 87),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1940,Z5701,Z1940,Z1940⟩,⟨(R u113 Z2612 113),(R Z7402 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,Z5117,Z1368,Z1368⟩,⟨Z2186,(R Z6321 u80 80),Z2186,Z2186⟩,⟨Z2953,(R Z7523 u104 104),Z2953,Z2953⟩⟩,⟨⟨Z556,Z4235,Z556,Z556⟩,⟨(R u93 Z1493 93),Z5275,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2292 u124 124),Z6842,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3201,Z7835,Z3201,Z3201⟩⟩,⟨⟨Z722,(R Z4550 u96 96),Z722,Z722⟩,⟨Z1774,(R Z5489 u86 86),Z1774,Z1774⟩,⟨Z2453,Z7160,Z2453,Z2453⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z793,Z4656,Z793,Z793⟩,⟨Z1826,(R Z5546 u87 87),Z1826,Z1826⟩,⟨(R u113 Z2512 113),Z7243,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3716,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1171 u24 24),(R Z5002 u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2020 103),(R Z5745 u96 96),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2720 113),(R Z7441 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z489,Z4074,Z489,Z489⟩,⟨Z1409,Z5176,Z1409,Z1409⟩,⟨Z2231,Z6681,Z2231,Z2231⟩,⟨(R u60 Z3006 60),Z7559,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z577,(R Z4350 u86 86),Z577,Z577⟩,⟨(R u29 Z1557 29),(R Z5353 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2322 109),(R Z6932 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z929,Z4731,Z929,Z929⟩,⟨Z1847,(R Z5602 u96 96),Z1847,Z1847⟩,⟨(R u49 Z2529 49),(R Z7300 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3759,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1316,Z5042,Z1316,Z1316⟩,⟨(R u45 Z2084 45),Z5809,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2809 u56 56),(R (R Z7466 u80 80) u104 104),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z509,Z4119,Z509,Z509⟩,⟨Z1425,(R Z5220 u86 86),Z1425,Z1425⟩,⟨(R u60 Z2248 60),(R Z6782 u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3054 60),Z7695,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z600,Z4452,Z600,Z600⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5383 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2359 109),Z6956,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z986 u84 84),Z4927,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1880 45),(R Z5657 u96 96),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2577 49),Z7322,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3821,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1347,(R Z5076 u84 84),Z1347,Z1347⟩,⟨Z2160,Z6131,Z2160,Z2160⟩,⟨(R u49 Z2902 49),Z7496,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z538,Z4183,Z538,Z538⟩,⟨(R u29 Z1476 29),Z5253,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2270,Z6813,Z2270,Z2270⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7752,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4528 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1750,(R (R Z5454 u86 86) u96 96),Z1750,Z1750⟩,⟨(R u109 Z2412 109),Z7082,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3658,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),(R Z4965 u86 86),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1947,(R Z5711 u96 96),Z1947,Z1947⟩,⟨(R u113 Z2616 113),(R Z7406 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,Z3878,Z455,Z455⟩,⟨Z1380,Z5133,Z1380,Z1380⟩,⟨Z2197,(R Z6341 u80 80),Z2197,Z2197⟩,⟨(R u60 Z2961 60),Z7532,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z560,Z4251,Z560,Z560⟩,⟨(R u29 Z1503 29),Z5284,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2298 45),Z6850,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3208 u128 128)⟩,⟨⟨Z747,Z4567,Z747,Z747⟩,⟨(R Z1791 u39 39),(R Z5498 u86 86),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7188 u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z773 u80 80),Z4587,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u103 Z1808 103),(R (R Z5521 u87 87) u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2490 49),(R Z7199 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z155,Z3677,Z155,Z155⟩,⟨(R Z1116 u24 24),(R Z4978 u87 87),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1967,(R Z5719 u96 96),Z1967,Z1967⟩,⟨(R u60 Z2643 60),(R Z7413 u80 80),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z472,Z3883,Z472,Z472⟩,⟨Z1385,(R Z5142 u96 96),Z1385,Z1385⟩,⟨Z2211,(R Z6370 u104 104),Z2211,Z2211⟩,⟨Z2989,(R Z7540 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z565,(R Z4275 u84 84),Z565,Z565⟩,⟨(R u29 Z1508 29),Z5301,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2303 45),(R Z6861 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z803 u8 8),Z4676,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1831,(R Z5572 u87 87),Z1831,Z1831⟩,⟨(R u113 Z2517 113),(R Z7257 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3724,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1261 29),(R Z5010 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5769,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2757 u56 56),(R Z7447 u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z497,Z4083,Z497,Z497⟩,⟨Z1414,Z5192,Z1414,Z1414⟩,⟨Z2237,(R Z6749 u80 80),Z2237,Z2237⟩,⟨Z3041,Z7590,Z3041,Z3041⟩⟩,⟨⟨Z582,(R (R Z4379 u87 87) u96 96),Z582,Z582⟩,⟨(R u29 Z1568 29),(R (R Z5364 u84 84) u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),(R Z6940 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3577,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z934 u86 86),(R Z4907 u87 87),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1858,Z5620,Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z7309,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z291,Z3769,Z291,Z291⟩,⟨Z1327,(R Z5058 u86 86),Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z5845,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z7477 u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z515,Z4138,Z515,Z515⟩,⟨(R u60 Z1431 60),(R Z5230 u87 87),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2253,(R Z6791 u80 80),Z2253,Z2253⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7718,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z611,Z4495,Z611,Z611⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5420 u86 86) u87 87) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2364 109),Z6986,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z997,(R Z4939 u84 84),Z997,Z997⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5670,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2589 49),Z7379,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3854,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1354,(R (R Z5091 u86 86) u96 96),Z1354,Z1354⟩,⟨Z2177,Z6251,Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z7515,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z544,(R Z4212 u96 96),Z544,Z544⟩,⟨(R u93 Z1485 93),(R Z5262 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2279,Z6833,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7776,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z694,(R Z4535 u96 96),Z694,Z694⟩,⟨Z1759,(R (R Z5463 u86 86) u96 96),Z1759,Z1759⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7088,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,Z4603,Z780,Z780⟩,⟨Z1819,(R (R Z5532 u87 87) u96 96),Z1819,Z1819⟩,⟨(R u49 Z2505 49),Z7205,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3696,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1121 u24 24),Z4985,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1972 u104 104),(R Z5732 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 Z2666 120),(R Z7421 u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z478,Z4051,Z478,Z478⟩,⟨Z1394,Z5148,Z1394,Z1394⟩,⟨Z2215,Z6533,Z2215,Z2215⟩,⟨(R Z2993 u124 124),(R Z7544 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z569,(R Z4295 u84 84),Z569,Z569⟩,⟨(R u93 Z1533 93),(R (R (R Z5316 u84 84) u86 86) u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2313 109),Z6875,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3263⟩⟩,⟨⟨⟨Z35,Z3538,Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4702,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1835,(R Z5587 u96 96),Z1835,Z1835⟩,⟨Z2522,Z7290,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),Z5015,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z5788,Z2041,Z2041⟩,⟨(R u120 Z2772 120),(R (R Z7453 u80 80) u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z501,Z4099,Z501,Z501⟩,⟨Z1418,(R Z5198 u84 84),Z1418,Z1418⟩,⟨Z2241,(R Z6756 u104 104),Z2241,Z2241⟩,⟨Z3045,Z7616,Z3045,Z3045⟩⟩,⟨⟨Z587,(R Z4414 u87 87),Z587,Z587⟩,⟨(R u93 Z1595 93),(R (R Z5371 u84 84) u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2336 45),Z6946,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z959,Z4916,Z959,Z959⟩,⟨(R Z1865 u104 104),Z5641,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2554 113),Z7313,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z317,Z3794,Z317,Z317⟩,⟨Z1331,(R Z5062 u96 96),Z1331,Z1331⟩,⟨Z2150,Z5856,Z2150,Z2150⟩,⟨(R u120 Z2867 120),(R Z7486 u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z522,Z4155,Z522,Z522⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5236 u96 96),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2257,Z6799,Z2257,Z2257⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7734,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4514 u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1730,(R Z5438 u86 86),Z1730,Z1730⟩,⟨(R u45 Z2386 45),(R Z7038 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1004,(R Z4943 u84 84),Z1004,Z1004⟩,⟨Z1930,Z5688,Z1930,Z1930⟩,⟨(R u113 Z2603 113),(R Z7398 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨Z1358,(R Z5110 u87 87),Z1358,Z1358⟩,⟨Z2183,(R Z6311 u80 80),Z2183,Z2183⟩,⟨(R u60 Z2949 60),Z7519,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z548,Z4227,Z548,Z548⟩,⟨(R u93 Z1490 93),Z5268,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2289 u124 124),Z6839,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3158,(R Z7809 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z719 u80 80),(R Z4547 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1763,(R Z5479 u86 86),Z1763,Z1763⟩,⟨(R u64 Z2449 64),Z7097,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,Z4619,Z787,Z787⟩,⟨Z1823,(R (R Z5537 u87 87) u96 96),Z1823,Z1823⟩,⟨(R u113 Z2509 113),Z7209,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3712,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1167,Z4992,Z1167,Z1167⟩,⟨(R u103 Z2015 103),(R Z5738 u96 96),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2713 113),(R Z7437 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z483,Z4056,Z483,Z483⟩,⟨Z1406,Z5160,Z1406,Z1406⟩,⟨Z2224,Z6564,Z2224,Z2224⟩,⟨(R Z2998 u124 124),Z7553,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z573,(R (R Z4327 u86 86) u96 96),Z573,Z573⟩,⟨(R u29 Z1554 29),(R Z5343 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2318 109),(R Z6902 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z894,Z4707,Z894,Z894⟩,⟨Z1842,(R Z5598 u96 96),Z1842,Z1842⟩,⟨(R u49 Z2526 49),(R Z7297 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,Z3741,Z267,Z267⟩,⟨Z1309,Z5028,Z1309,Z1309⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z5801,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2802,(R (R Z7462 u80 80) u104 104),Z2802,Z2802⟩⟩,⟨⟨Z506,Z4104,Z506,Z506⟩,⟨(R u60 Z1422 60),(R Z5207 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2245 60),(R Z6771 u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3049 u124 124),(R Z7689 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z594,Z4442,Z594,Z594⟩,⟨(R u64 Z1625 64),(R Z5376 u84 84),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2356 109),(R Z6951 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z4924,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R Z1869 u104 104),(R Z5653 u96 96),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2558 113),Z7317,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3813,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1343,Z5068,Z1343,Z1343⟩,⟨Z2157,(R Z6043 u80 80),Z2157,Z2157⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z7493 u104 104),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z533,Z4171,Z533,Z533⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z5248,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u60 Z2262 60),Z6807,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3068 60),(R Z7742 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4519 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1736,(R Z5449 u86 86),Z1736,Z1736⟩,⟨(R u109 Z2409 109),(R Z7068 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1013,(R (R Z4955 u86 86) u96 96),Z1013,Z1013⟩,⟨Z1943,Z5707,Z1943,Z1943⟩,⟨(R u113 Z2613 113),(R (R Z7403 u80 80) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨Z2187,(R Z6322 u80 80),Z2187,Z2187⟩,⟨(R u60 Z2958 60),Z7524,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z557,Z4236,Z557,Z557⟩,⟨(R u93 Z1499 93),Z5276,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2293 u124 124),Z6845,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3205 u128 128),Z7844,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z724,(R Z4551 u96 96),Z724,Z724⟩,⟨(R Z1787 u39 39),(R Z5492 u86 86),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u64 Z2454 64),Z7165,(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z796,Z4666,Z796,Z796⟩,⟨Z1827,(R Z5552 u87 87),Z1827,Z1827⟩,⟨(R u113 Z2513 113),Z7245,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z182,Z3718,Z182,Z182⟩,⟨(R Z1172 u24 24),(R Z5003 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2021 103),(R Z5746 u96 96),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2731,(R Z7442 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z491,Z4075,Z491,Z491⟩,⟨Z1410,Z5178,Z1410,Z1410⟩,⟨Z2232,Z6682,Z2232,Z2232⟩,⟨(R u60 Z3009 60),Z7582,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z578,(R Z4351 u86 86),Z578,Z578⟩,⟨(R u29 Z1564 29),(R Z5357 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2328 109),(R Z6933 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z930 u84 84) u86 86),Z4732,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1848,(R Z5603 u96 96),Z1848,Z1848⟩,⟨(R u49 Z2530 49),(R Z7303 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z282,Z3761,Z282,Z282⟩,⟨Z1317,Z5049,Z1317,Z1317⟩,⟨(R u45 Z2090 45),Z5810,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7468 u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z510,Z4122,Z510,Z510⟩,⟨(R u60 Z1426 60),(R Z5221 u86 86),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2249,(R Z6783 u80 80),Z2249,Z2249⟩,⟨(R u60 Z3055 60),(R Z7697 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z601,Z4462,Z601,Z601⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5385 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2360 109),Z6957,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z988 u87 87),Z4931,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5658 u96 96),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2578 49),Z7343,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3823,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1348,(R (R Z5077 u84 84) u96 96),Z1348,Z1348⟩,⟨Z2161,(R Z6175 u80 80),Z2161,Z2161⟩,⟨(R u113 Z2921 113),Z7498,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z539,Z4187,Z539,Z539⟩,⟨(R u29 Z1477 29),Z5256,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2272,Z6815,Z2272,Z2272⟩,⟨(R u60 Z3072 60),Z7761,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z671,(R Z4531 u96 96),Z671,Z671⟩,⟨Z1752,(R (R Z5457 u86 86) u96 96),Z1752,Z1752⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7084,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z4968 u87 87) u96 96),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1948,(R Z5712 u96 96),Z1948,Z1948⟩,⟨(R u113 Z2617 113),(R Z7407 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,⟨Z1381,Z5136,Z1381,Z1381⟩,⟨Z2198,(R Z6342 u80 80),Z2198,Z2198⟩,⟨(R u60 Z2962 60),Z7533,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z561,(R (R Z4254 u84 84) u86 86),Z561,Z561⟩,⟨(R u29 Z1504 29),Z5293,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2299 45),Z6853,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3209⟩,⟨⟨Z748,Z4571,Z748,Z748⟩,⟨(R u103 Z1796 103),(R Z5501 u86 86),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z7191 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z774 u80 80),Z4595,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z1809 103),(R Z5522 u87 87),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2493 49),(R Z7200 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z161,Z3689,Z161,Z161⟩,⟨(R Z1117 u24 24),Z4979,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1968,(R Z5720 u96 96),Z1968,Z1968⟩,⟨(R u60 Z2648 60),(R (R Z7415 u80 80) u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z475,Z3884,Z475,Z475⟩,⟨Z1388,(R Z5143 u96 96),Z1388,Z1388⟩,⟨Z2212,(R Z6372 u104 104),Z2212,Z2212⟩,⟨Z2990,(R Z7541 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z566,(R Z4276 u84 84),Z566,Z566⟩,⟨(R u29 Z1509 29),Z5305,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2306 45),Z6863,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4686,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1832,(R Z5575 u87 87),Z1832,Z1832⟩,⟨(R u113 Z2518 113),(R Z7265 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3725,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),(R Z5011 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5774,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u120 Z2762 120),(R Z7448 u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z498,Z4087,Z498,Z498⟩,⟨Z1415,(R Z5195 u84 84),Z1415,Z1415⟩,⟨Z2238,Z6753,Z2238,Z2238⟩,⟨Z3042,(R Z7609 u104 104),Z3042,Z3042⟩⟩,⟨⟨Z583,(R Z4402 u87 87),Z583,Z583⟩,⟨(R u29 Z1569 29),(R (R Z5366 u84 84) u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2333 45),(R Z6941 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,Z4908,Z936,Z936⟩,⟨Z1859,Z5633,Z1859,Z1859⟩,⟨(R u113 Z2551 113),Z7310,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3773,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1328,(R Z5059 u87 87),Z1328,Z1328⟩,⟨Z2133,Z5846,Z2133,Z2133⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z7480 u80 80),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z516,(R Z4146 u96 96),Z516,Z516⟩,⟨(R u60 Z1432 60),(R Z5233 u87 87),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2254 60),Z6793,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3060 60),Z7720,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4496,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5422 u86 86) u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2365 109),Z6987,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z998,(R Z4940 u84 84),Z998,Z998⟩,⟨(R u109 Z1917 109),Z5673,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2590 49),Z7381,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3858,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1355,(R Z5097 u86 86),Z1355,Z1355⟩,⟨Z2178,(R Z6295 u80 80),Z2178,Z2178⟩,⟨Z2942,Z7516,Z2942,Z2942⟩⟩,⟨⟨Z545,Z4213,Z545,Z545⟩,⟨(R u93 Z1486 93),(R Z5263 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2281,Z6834,Z2281,Z2281⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7789,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z695,(R Z4536 u96 96),Z695,Z695⟩,⟨Z1760,(R Z5468 u86 86),Z1760,Z1760⟩,⟨(R u109 Z2424 109),Z7089,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z781,Z4604,Z781,Z781⟩,⟨Z1820,(R (R Z5533 u87 87) u96 96),Z1820,Z1820⟩,⟨(R u113 Z2506 113),Z7206,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z165,Z3707,Z165,Z165⟩,⟨Z1160,Z4986,Z1160,Z1160⟩,⟨(R Z1973 u104 104),(R Z5733 u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7434 u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z479,Z4052,Z479,Z479⟩,⟨Z1395,Z5152,Z1395,Z1395⟩,⟨Z2217,Z6535,Z2217,Z2217⟩,⟨(R Z2994 u124 124),Z7546,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z570,(R Z4296 u84 84),Z570,Z570⟩,⟨(R u93 Z1536 93),(R (R (R Z5329 u84 84) u87 87) u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2314 109),Z6876,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3539,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4703,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1836,Z5589,Z1836,Z1836⟩,⟨(R u49 Z2523 49),(R Z7293 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3737,Z244,Z244⟩,⟨(R u93 Z1293 93),Z5016,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5796,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u120 Z2774 120),(R Z7455 u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z502,Z4100,Z502,Z502⟩,⟨Z1419,(R Z5202 u84 84),Z1419,Z1419⟩,⟨Z2242,Z6757,Z2242,Z2242⟩,⟨(R Z3046 u124 124),Z7618,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z588,Z4422,Z588,Z588⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5372 u84 84) u96 96),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u45 Z2337 45),Z6948,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z960,Z4919,Z960,Z960⟩,⟨(R Z1866 u104 104),Z5645,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2555 113),Z7314,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3799,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1333,Z5063,Z1333,Z1333⟩,⟨Z2151,Z5862,Z2151,Z2151⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7490,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z528,Z4162,Z528,Z528⟩,⟨(R (R Z1462 u96 96) u124 124),Z5242,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u60 Z2258 60),Z6800,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7735,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4515 u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1733,(R Z5441 u86 86),Z1733,Z1733⟩,⟨(R u45 Z2394 45),Z7039,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,(R Z4946 u84 84),Z1005,Z1005⟩,⟨Z1936,Z5693,Z1936,Z1936⟩,⟨(R u113 Z2604 113),(R Z7400 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,(R Z5113 u87 87),Z1359,Z1359⟩,⟨Z2184,(R Z6313 u80 80),Z2184,Z2184⟩,⟨(R u60 Z2950 60),Z7520,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z551,Z4231,Z551,Z551⟩,⟨(R u93 Z1491 93),Z5271,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2290,(R Z6840 u104 104),Z2290,Z2290⟩,⟨(R u64 Z3169 64),(R Z7810 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4548 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1765,(R Z5480 u86 86),Z1765,Z1765⟩,⟨(R u64 Z2451 64),Z7134,(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z789,Z4651,Z789,Z789⟩,⟨Z1824,(R (R Z5540 u87 87) u96 96),Z1824,Z1824⟩,⟨(R u113 Z2510 113),(R Z7240 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z176,Z3713,Z176,Z176⟩,⟨(R Z1169 u24 24),Z4997,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2016 103),(R Z5741 u96 96),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2714 113),(R Z7438 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z486,Z4070,Z486,Z486⟩,⟨Z1407,Z5163,Z1407,Z1407⟩,⟨Z2225,Z6589,Z2225,Z2225⟩,⟨Z2999,Z7554,Z2999,Z2999⟩⟩,⟨⟨Z574,(R (R Z4328 u86 86) u96 96),Z574,Z574⟩,⟨(R u29 Z1555 29),(R Z5347 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),Z6903,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,Z4708,Z906,Z906⟩,⟨Z1843,(R Z5599 u96 96),Z1843,Z1843⟩,⟨(R u49 Z2527 49),(R Z7298 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3756,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1310,Z5036,Z1310,Z1310⟩,⟨(R (R Z2056 u8 8) u56 56),Z5802,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2805,(R (R Z7463 u80 80) u104 104),Z2805,Z2805⟩⟩,⟨⟨Z507,Z4114,Z507,Z507⟩,⟨(R u60 Z1423 60),(R (R Z5211 u86 86) u96 96),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2246,(R Z6779 u80 80),Z2246,Z2246⟩,⟨(R Z3050 u124 124),Z7691,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z595,Z4450,Z595,Z595⟩,⟨(R Z1627 u24 24),(R Z5377 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2357 109),Z6952,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3333⟩⟩,⟨⟨⟨Z87,Z3614,Z87,Z87⟩,⟨(R (R Z984 u84 84) u87 87),Z4925,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1871,(R Z5654 u96 96),Z1871,Z1871⟩,⟨Z2575,Z7318,Z2575,Z2575⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3818,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1344,Z5071,Z1344,Z1344⟩,⟨Z2158,Z6059,Z2158,Z2158⟩,⟨Z2893,Z7494,Z2893,Z2893⟩⟩,⟨⟨Z534,Z4172,Z534,Z534⟩,⟨(R u29 Z1473 29),Z5249,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2264,Z6811,Z2264,Z2264⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7745 u104 104),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4520 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1737,(R Z5452 u86 86),Z1737,Z1737⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7072 u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1014 u24 24),(R Z4961 u86 86),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1945,(R Z5708 u96 96),Z1945,Z1945⟩,⟨(R u113 Z2614 113),(R Z7404 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z5125,Z1370,Z1370⟩,⟨Z2188,(R Z6323 u80 80),Z2188,Z2188⟩,⟨(R u60 Z2959 60),Z7525,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z558,Z4246,Z558,Z558⟩,⟨(R u29 Z1501 29),Z5280,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2294 u124 124),(R Z6848 u104 104),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3206 u128 128),Z7846,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z729,(R Z4552 u96 96),Z729,Z729⟩,⟨(R Z1788 u39 39),(R Z5494 u86 86),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u64 Z2455 64),Z7174,(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3514,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z798 u8 8),Z4667,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1828,(R Z5554 u87 87),Z1828,Z1828⟩,⟨(R u113 Z2514 113),Z7248,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3719,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1173 u24 24),(R Z5005 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2022 103),(R Z5752 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2734,(R Z7444 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z492,(R Z4078 u96 96),Z492,Z492⟩,⟨Z1411,Z5181,Z1411,Z1411⟩,⟨Z2233,Z6683,Z2233,Z2233⟩,⟨Z3018,Z7583,Z3018,Z3018⟩⟩,⟨⟨Z579,(R Z4352 u86 86),Z579,Z579⟩,⟨(R u29 Z1565 29),(R Z5358 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2329,(R Z6935 u80 80),Z2329,Z2329⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z931 u84 84) u86 86),Z4904,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1852,(R Z5606 u96 96),Z1852,Z1852⟩,⟨(R u49 Z2531 49),(R Z7304 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3763,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1321,Z5050,Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z5816,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2815 120),(R Z7471 u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z511,Z4123,Z511,Z511⟩,⟨Z1427,(R (R Z5224 u87 87) u96 96),Z1427,Z1427⟩,⟨(R u60 Z2250 60),(R Z6786 u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3056 60),(R Z7706 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z605,(R Z4470 u96 96),Z605,Z605⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5410 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2361 109),(R Z6963 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z991,Z4932,Z991,Z991⟩,⟨(R u109 Z1905 109),(R Z5661 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),(R Z7345 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3824,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1349,(R Z5078 u84 84),Z1349,Z1349⟩,⟨Z2162,Z6189,Z2162,Z2162⟩,⟨(R u113 Z2927 113),Z7512,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z541,Z4207,Z541,Z541⟩,⟨(R u29 Z1481 29),(R Z5258 u96 96),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2273,Z6829,Z2273,Z2273⟩,⟨(R u60 Z3076 60),(R Z7769 u104 104),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z682,(R Z4532 u96 96),Z682,Z682⟩,⟨Z1753,(R (R Z5458 u86 86) u96 96),Z1753,Z1753⟩,⟨(R u109 Z2420 109),Z7085,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1101,(R Z4969 u87 87),Z1101,Z1101⟩,⟨Z1949,(R Z5715 u96 96),Z1949,Z1949⟩,⟨Z2628,(R Z7408 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z465,Z3880,Z465,Z465⟩,⟨Z1382,(R Z5138 u96 96),Z1382,Z1382⟩,⟨Z2199,(R Z6343 u80 80),Z2199,Z2199⟩,⟨Z2965,Z7534,Z2965,Z2965⟩⟩,⟨⟨Z562,(R (R Z4258 u84 84) u87 87),Z562,Z562⟩,⟨(R u29 Z1505 29),Z5296,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2300 45),(R Z6856 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3211⟩,⟨⟨Z750,Z4572,Z750,Z750⟩,⟨(R u103 Z1797 103),(R Z5502 u86 86),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R Z7192 u80 80),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z776,Z4599,Z776,Z776⟩,⟨Z1815,(R Z5527 u87 87),Z1815,Z1815⟩,⟨(R u49 Z2494 49),Z7202,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z162 u8 8),Z3690,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1119 u24 24),(R Z4980 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1969,(R Z5723 u96 96),Z1969,Z1969⟩,⟨(R Z2651 u56 56),(R Z7417 u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z476,Z3885,Z476,Z476⟩,⟨Z1391,(R Z5146 u96 96),Z1391,Z1391⟩,⟨Z2213,(R Z6503 u104 104),Z2213,Z2213⟩,⟨Z2991,(R Z7542 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z567,(R Z4278 u84 84),Z567,Z567⟩,⟨(R u29 Z1510 29),Z5306,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2307 45),Z6869,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4687,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R Z5579 u87 87),Z1833,Z1833⟩,⟨(R u113 Z2519 113),(R Z7266 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3729,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),Z5012,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5781,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u120 Z2763 120),(R Z7450 u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z499,Z4094,Z499,Z499⟩,⟨Z1416,(R Z5196 u84 84),Z1416,Z1416⟩,⟨Z2239,Z6754,Z2239,Z2239⟩,⟨Z3043,Z7612,Z3043,Z3043⟩⟩,⟨⟨Z584,(R Z4403 u87 87),Z584,Z584⟩,⟨(R u93 Z1591 93),(R (R Z5367 u84 84) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2334 45),(R Z6942 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,(R Z4910 u96 96),Z941,Z941⟩,⟨Z1860,Z5636,Z1860,Z1860⟩,⟨(R u113 Z2552 113),Z7311,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3774,Z300,Z300⟩,⟨Z1329,Z5060,Z1329,Z1329⟩,⟨Z2136,Z5852,Z2136,Z2136⟩,⟨(R u103 Z2827 103),(R Z7481 u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z518,(R Z4147 u96 96),Z518,Z518⟩,⟨(R u60 Z1433 60),(R Z5234 u87 87),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2255,Z6795,Z2255,Z2255⟩,⟨(R u60 Z3061 60),Z7725,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4506,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1712,(R (R Z5426 u86 86) u87 87),Z1712,Z1712⟩,⟨(R u45 Z2383 45),(R Z7013 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z999,(R (R Z4941 u84 84) u96 96),Z999,Z999⟩,⟨Z1924,Z5675,Z1924,Z1924⟩,⟨(R u49 Z2591 49),Z7385,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3860,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1356,(R Z5100 u86 86),Z1356,Z1356⟩,⟨Z2180,(R Z6307 u80 80),Z2180,Z2180⟩,⟨Z2946,Z7517,Z2946,Z2946⟩⟩,⟨⟨Z546,Z4215,Z546,Z546⟩,⟨(R u93 Z1487 93),(R Z5266 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2283,Z6836,Z2283,Z2283⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7797 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z696,(R Z4545 u96 96),Z696,Z696⟩,⟨Z1761,(R Z5471 u86 86),Z1761,Z1761⟩,⟨Z2435,Z7092,Z2435,Z2435⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z783,Z4614,Z783,Z783⟩,⟨Z1821,(R (R Z5535 u87 87) u96 96),Z1821,Z1821⟩,⟨(R u113 Z2507 113),(R Z7207 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3708,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1165,Z4990,Z1165,Z1165⟩,⟨(R Z1974 u104 104),(R Z5736 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2682 49),(R Z7435 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z480,Z4054,Z480,Z480⟩,⟨Z1396,Z5155,Z1396,Z1396⟩,⟨Z2220,Z6541,Z2220,Z2220⟩,⟨(R Z2995 u124 124),Z7550,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z571,(R Z4306 u84 84),Z571,Z571⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5341 u84 84) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u109 Z2315 109),(R Z6886 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4704,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,Z5593,Z1837,Z1837⟩,⟨(R u49 Z2524 49),(R Z7294 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3738,Z247,Z247⟩,⟨Z1304,Z5024,Z1304,Z1304⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5797,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R Z2785 u86 86),(R Z7458 u80 80),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z503,Z4102,Z503,Z503⟩,⟨(R u60 Z1420 60),(R Z5203 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2243,Z6758,Z2243,Z2243⟩,⟨(R Z3047 u124 124),Z7620,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z591,(R Z4426 u96 96),Z591,Z591⟩,⟨(R u64 Z1616 64),(R Z5373 u84 84),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u45 Z2338 45),Z6949,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z962,Z4920,Z962,Z962⟩,⟨(R Z1867 u104 104),Z5646,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2556 113),Z7315,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3800,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1335,Z5064,Z1335,Z1335⟩,⟨Z2152,Z5868,Z2152,Z2152⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7491,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z530,Z4167,Z530,Z530⟩,⟨(R (R Z1463 u84 84) u124 124),Z5245,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2259 60),Z6801,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3066 60),Z7738,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4516 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1734,(R (R Z5443 u86 86) u96 96),Z1734,Z1734⟩,⟨(R u45 Z2395 45),(R Z7053 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1009,(R Z4947 u84 84),Z1009,Z1009⟩,⟨Z1937,Z5700,Z1937,Z1937⟩,⟨(R u113 Z2605 113),(R Z7401 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3873,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1360,(R Z5116 u96 96),Z1360,Z1360⟩,⟨Z2185,(R Z6315 u80 80),Z2185,Z2185⟩,⟨Z2952,Z7522,Z2952,Z2952⟩⟩,⟨⟨Z555,Z4234,Z555,Z555⟩,⟨(R u93 Z1492 93),Z5272,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2291 u124 124),Z6841,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3183,Z7825,Z3183,Z3183⟩⟩,⟨⟨(R Z721 u80 80),(R Z4549 u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1773,(R Z5488 u86 86),Z1773,Z1773⟩,⟨(R u64 Z2452 64),Z7142,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3508,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z790,Z4655,Z790,Z790⟩,⟨Z1825,(R (R Z5541 u87 87) u96 96),Z1825,Z1825⟩,⟨(R u113 Z2511 113),Z7241,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3715,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1170 u24 24),Z5000,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2019 103),(R Z5742 u96 96),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2719 113),(R Z7439 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z488,Z4071,Z488,Z488⟩,⟨Z1408,Z5173,Z1408,Z1408⟩,⟨Z2229,Z6645,Z2229,Z2229⟩,⟨(R u60 Z3005 60),Z7555,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z576,(R Z4343 u86 86),Z576,Z576⟩,⟨(R u29 Z1556 29),(R (R Z5352 u84 84) u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2321 109),Z6918,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3568,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,Z4730,Z907,Z907⟩,⟨Z1846,(R Z5601 u96 96),Z1846,Z1846⟩,⟨(R u49 Z2528 49),(R (R Z7299 u80 80) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3758,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1315,Z5037,Z1315,Z1315⟩,⟨Z2083,Z5805,Z2083,Z2083⟩,⟨(R (R Z2808 u39 39) u56 56),(R (R Z7465 u80 80) u104 104),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z508,Z4115,Z508,Z508⟩,⟨Z1424,(R Z5217 u86 86),Z1424,Z1424⟩,⟨Z2247,(R Z6780 u80 80),Z2247,Z2247⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7692,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z599,Z4451,Z599,Z599⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5380 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2358 109),Z6953,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3337⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4926 u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u45 Z1879 45),(R Z5656 u96 96),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2576 49),Z7321,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3820,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1346,Z5072,Z1346,Z1346⟩,⟨Z2159,Z6115,Z2159,Z2159⟩,⟨(R u49 Z2895 49),Z7495,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z536,Z4182,Z536,Z536⟩,⟨(R u29 Z1474 29),Z5252,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2269,Z6812,Z2269,Z2269⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7748,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4527 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1749,(R Z5453 u86 86),Z1749,Z1749⟩,⟨(R u109 Z2411 109),(R Z7080 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1015 u24 24),(R Z4964 u86 86),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1946,(R Z5710 u96 96),Z1946,Z1946⟩,⟨(R u113 Z2615 113),(R Z7405 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3877,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,(R Z5127 u96 96),Z1374,Z1374⟩,⟨Z2189,(R Z6331 u80 80),Z2189,Z2189⟩,⟨(R u60 Z2960 60),(R Z7531 u104 104),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z559,Z4247,Z559,Z559⟩,⟨(R u29 Z1502 29),Z5283,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2297 45),Z6849,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z745,Z4555,Z745,Z745⟩,⟨Z1789,(R Z5497 u86 86),Z1789,Z1789⟩,⟨Z2457,(R Z7180 u104 104),Z2457,Z2457⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z799 u8 8),Z4671,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1829,(R Z5557 u87 87),Z1829,Z1829⟩,⟨(R u113 Z2515 113),(R Z7249 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3721,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1254,(R Z5006 u96 96),Z1254,Z1254⟩,⟨(R (R u103 Z2024 103) u104 104),Z5756,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2754,(R (R Z7445 u80 80) u104 104),Z2754,Z2754⟩⟩,⟨⟨Z495,(R Z4079 u96 96),Z495,Z495⟩,⟨Z1412,Z5185,Z1412,Z1412⟩,⟨Z2235,Z6684,Z2235,Z2235⟩,⟨Z3037,Z7585,Z3037,Z3037⟩⟩,⟨⟨Z580,(R Z4362 u86 86),Z580,Z580⟩,⟨(R u29 Z1566 29),(R Z5362 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2330 45),(R Z6936 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z4905 u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1853,(R Z5607 u96 96),Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R Z7305 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3765,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1322,Z5056,Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z5838,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z7472 u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,⟨(R u60 Z1428 60),(R Z5225 u87 87),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2251,(R Z6787 u80 80),Z2251,Z2251⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7707 u104 104),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z606,(R Z4471 u96 96),Z606,Z606⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5411 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2362 109),Z6982,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,Z4935,Z992,Z992⟩,⟨(R u109 Z1906 109),(R Z5662 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),Z7346,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3825,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1351,(R Z5083 u84 84),Z1351,Z1351⟩,⟨Z2171,Z6191,Z2171,Z2171⟩,⟨(R u113 Z2928 113),Z7513,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z542,(R Z4210 u96 96),Z542,Z542⟩,⟨(R u29 Z1483 29),(R Z5259 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2275,(R Z6831 u104 104),Z2275,Z2275⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7770 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z692,(R Z4533 u96 96),Z692,Z692⟩,⟨Z1755,(R (R Z5459 u86 86) u96 96),Z1755,Z1755⟩,⟨(R u109 Z2421 109),Z7086,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3674,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1105,(R Z4974 u87 87),Z1105,Z1105⟩,⟨Z1950,(R Z5716 u96 96),Z1950,Z1950⟩,⟨(R u60 Z2636 60),(R Z7409 u80 80),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z466,Z3881,Z466,Z466⟩,⟨Z1383,(R Z5139 u96 96),Z1383,Z1383⟩,⟨Z2209,(R Z6344 u80 80),Z2209,Z2209⟩,⟨Z2978,Z7536,Z2978,Z2978⟩⟩,⟨⟨Z563,(R (R Z4270 u84 84) u96 96),Z563,Z563⟩,⟨(R u29 Z1506 29),Z5297,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2301 45),(R Z6857 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z771 u80 80),Z4582,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z1798 103),(R (R Z5510 u87 87) u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R Z7193 u80 80),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29705 ok29705)
