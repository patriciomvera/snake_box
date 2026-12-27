import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s38869 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 127553416003606) (lf 57349)) (node (lf 127005875298439) (lf 6641602564839673528336) (lf 1153055658179723332) (lf 127005875298439)) (node (lf 140750441922744) (lf 7896161326730020814902) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564517) (lf 138005084799024) (lf 7852564517) (lf 7852564517))) (node (node (lf 13355901063) (lf 3383707) (lf 127556503011396) (lf 13355901063)) (node (lf 26941189349415) (lf 95668115193886) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147973) (lf 10402988040) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906480301) (lf 1099005862830047336) (lf 15906480301) (lf 15906480301))) (node (node (lf 26939175854093) (lf 954857684640227372) (lf 8560172045895129923620) (lf 26939175854093)) (node (lf 101716973625493) (lf 7822230229749414133804) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 1130504671069667342) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1112522164304265398) (lf 1098953083654111240) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12416376981) (lf 1135012667535654947) (lf 1062958370958917680) (lf 12416376981)) (node (lf 1548467) (lf 116559910174766) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 16846323828) (lf 1826971) (lf 1826971)) (node (lf 3244303) (lf 1062926485121531916) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3408215) (lf 828744800177422358) (lf 1335431)) (node (lf 3825606693) (lf 8264925050528321617936) (lf 9076897071433748742214) (lf 3825606693)) (node (lf 97926681115941660810297348) (lf 116561118134336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1130534360702631992) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 864770297789153296) (lf 15972810832) (lf 13624254603)) (node (lf 1071961176664260774) (lf 7527091324072197799966) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13758980235) (lf 1130522262853320712) (lf 13758980235) (lf 13758980235)) (node (lf 140753462198504) (lf 81372987424776) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 9731948680) (lf 819754099167117364) (lf 91264834207782) (lf 9731948680)) (node (lf 65424767508519) (lf 8265006130714777223212) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 1130538755930636302) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693417238545760312) (lf 1153029265873731592) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1269907) (lf 13691543628) (lf 140753461166128) (lf 1269907)) (node (lf 4362575925) (lf 9297978767246163886132) (lf 4362575925) (lf 4362575925)) (node (lf 794719) (lf 1130531060825522212) (lf 794719) (lf 794719)) (node (lf 3440927) (lf 91268994875406) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 17181212708) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 7527136352371890192400) (lf 8707908156658962727000) (lf 90068884478223274941366282)) (node (lf 98531217821732469624815622) (lf 117661166649416) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 1130538759554515012) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835723) (lf 819744752982736926) (lf 135255903092846) (lf 112711552835723)) (node (lf 1466419) (lf 7896107270340352737310) (lf 1466419) (lf 1466419)) (node (lf 1062970472097464516) (lf 1130493675819008012) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389566579) (lf 129751499767816) (lf 8389566579) (lf 8389566579))) (node (node (lf 12147925139) (lf 864791188308672547) (lf 9002893904764476096550) (lf 12147925139)) (node (lf 135801968418983) (lf 7896161321232462676012) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348821) (lf 1130494776001740822) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513899808129212) (lf 8781623031379431981064) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 999903581552459926) (lf 14227767363) (lf 1062950674377605176) (lf 999903581552459926)) (node (lf 1135012671898681516) (lf 8265060178308352278580) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 123709958095064) (lf 1130512369261789222) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506479) (lf 7305739393590442262542) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 15838576688) (lf 1543577607)) (node (lf 90673421238059478307651620) (lf 123154966773776) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874311) (lf 117661971955796) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792478765) (lf 138004547862608) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961448974183116652550) (lf 1134993975838007326) (lf 891802890870849572) (lf 9961448974183116652550)) (node (lf 64324987412517) (lf 9298122870339612098590) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 1071941932861472780) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980596) (lf 747672308155727880) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429642899) (lf 900825483422728227) (lf 101160438923312) (lf 14429642899)) (node (lf 4362543157) (lf 9297978763947629002798) (lf 4362543157) (lf 4362543157)) (node (lf 15101272277) (lf 12349300792) (lf 15101272277) (lf 15101272277)) (node (lf 3293443) (lf 129751768203276) (lf 3293443) (lf 3293443))) (node (node (lf 55528894341157) (lf 1008923977362178134) (lf 9076689904751377694788) (lf 55528894341157)) (node (lf 12819292319) (lf 8265006136212335362102) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 101165472088112) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 107762072190996) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548871) (lf 3375433) (lf 6125057705276382412822) (lf 548871)) (node (lf 1035927981061849222) (lf 7527046280379342618640) (lf 1071965570347958342) (lf 1035927981061849222)) (node (lf 581699) (lf 9298122883533751631926) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 17181925424) (lf 15638241477) (lf 15638241477))) (node (node (lf 4899086345) (lf 3539327) (lf 17181474884) (lf 4899086345)) (node (lf 61026049810471) (lf 9297942726354516951070) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147913) (lf 1130494775062216712) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298226494919463764140) (lf 140754334580840) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44533509398543) (lf 810743601377476654) (lf 8560262117887677497380) (lf 44533509398543)) (node (lf 134702859460757) (lf 7084369473998944649260) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311307415701) (lf 1130512367651176462) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913337) (lf 828737103596027912) (lf 7986913337) (lf 7986913337))) (node (node (lf 14564139159) (lf 918844288233209928) (lf 127550328799280) (lf 14564139159)) (node (lf 1564851) (lf 7896161322331974303790) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 2097403) (lf 2056395) (lf 2056395)) (node (lf 3162391) (lf 8707691942095406694412) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3391835) (lf 891795194960723990) (lf 1597579)) (node (lf 7046897701) (lf 7379508356586416799760) (lf 1071975465952673872) (lf 7046897701)) (node (lf 125908377247941) (lf 7896161332227578953792) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 891820488761327684) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 9663963152) (lf 127557845188696) (lf 1155085)) (node (lf 8781505959233624260750) (lf 8264961087021922041886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162635) (lf 1071941932593037320) (lf 59928820162635) (lf 59928820162635)) (node (lf 17181802728) (lf 7231799291609604079624) (lf 17181802728) (lf 17181802728))) (node (node (lf 10134659219) (lf 12080144436) (lf 1107976775717486630) (lf 10134659219)) (node (lf 65424633159703) (lf 7822320301741961707564) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038389123694614) (lf 747682760227078164) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 9002902895471056437256) (lf 2072701) (lf 2072701))) (node (node (lf 19059408916) (lf 954875276826345539) (lf 882806687403638840) (lf 19059408916)) (node (lf 4094074925) (lf 7822284277342989189172) (lf 4094074925) (lf 4094074925)) (node (lf 778271) (lf 1130534359360454692) (lf 778271) (lf 778271)) (node (lf 3195173) (lf 118756785979406) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 127554489745446) (lf 10000343173)) (node (lf 11745452171) (lf 9298023783451228373008) (lf 9076897081329353392216) (lf 11745452171)) (node (lf 127007083520135) (lf 8265096218100487585864) (lf 127007083520135) (lf 127007083520135)) (node (lf 860233) (lf 972886381565771846) (lf 860233) (lf 860233))) (node (node (lf 112711552835717) (lf 864777994370547742) (lf 747687701318516772) (lf 112711552835717)) (node (lf 7717969971) (lf 7822338308443889827870) (lf 7717969971) (lf 7717969971)) (node (lf 8707854107422429315212) (lf 137998104920076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566517) (lf 17180983304) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295408773) (lf 12214362166) (lf 1098969576328790054) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 9298122878036193493036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 891797948437413910) (lf 5973401673) (lf 5973401673)) (node (lf 210014103650366) (lf 9076842994153359736840) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 303139) (lf 14362894422) (lf 140749837041720) (lf 303139)) (node (lf 4362592287) (lf 138550545711156) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652184) (lf 1130522264866586662) (lf 140752589652184) (lf 140752589652184)) (node (lf 3277107) (lf 882783597659455502) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764852231) (lf 3449251) (lf 2097200) (lf 4764852231)) (node (lf 130303739125925) (lf 6641602572536254922782) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 138552827412566) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845590604) (lf 135250333057104) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 96216999387271) (lf 810742501865848876) (lf 1071946878650023972) (lf 96216999387271)) (node (lf 64325255864341) (lf 7379481350381815316524) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 1130538755796418572) (lf 16309215443) (lf 16309215443)) (node (lf 1135041811574325428) (lf 7969741112153366380552) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12282159239) (lf 918841539252813888) (lf 1098979471933243440) (lf 12282159239)) (node (lf 106115288719541) (lf 7896071250339426730030) (lf 106115288719541) (lf 106115288719541)) (node (lf 778323) (lf 13288824902) (lf 778323) (lf 778323)) (node (lf 3449251) (lf 738667307924226060) (lf 3449251) (lf 3449251))) (node (node (lf 810742502000967812) (lf 1135030262339436640) (lf 1062957271447371844) (lf 810742502000967812)) (node (lf 11806208975238779568176) (lf 7896107283534492270646) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 108862053597232) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 135249863294996) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 6789149499130388987926) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 9297933711458680799248) (lf 8560262136579375169606) (lf 2617548809)) (node (lf 1630403) (lf 7822320312737077985344) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1130512370469748792) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731907717) (lf 711647910458277904) (lf 129755660517446) (lf 9731907717)) (node (lf 91277957943850287122169894) (lf 7527082316872943042590) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107668906121) (lf 1130504670667014152) (lf 128107668906121) (lf 128107668906121)) (node (lf 1648378493627318318) (lf 1130538762775740532) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 44533509398537) (lf 918829992434565166) (lf 8707908128071660404772) (lf 44533509398537)) (node (lf 9002857885867424759956) (lf 7896026213243641315372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 1130522263255973902) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852597337) (lf 1153022668803866632) (lf 7852597337) (lf 7852597337))) (node (node (lf 14564139145) (lf 954873077803057219) (lf 1044953867785797680) (lf 14564139145)) (node (lf 1466539) (lf 9298122879135705120814) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 137999715532836) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 8707754992490189996044) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3318163) (lf 107763145932836) (lf 1089541)) (node (lf 7046832137) (lf 9297969740255699828752) (lf 1062977062656868432) (lf 7046832137)) (node (lf 7822338331541218279556) (lf 9298122889031309770816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 1130522266879852612) (lf 16577798375) (lf 16577798375))) (node (node (lf 5167521805) (lf 954870333050617872) (lf 17181638744) (lf 5167521805)) (node (lf 4362477615) (lf 105563719991326) (lf 4362477615) (lf 4362477615)) (node (lf 59928551661581) (lf 1130538755527983112) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 91268592222216) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 954870335466537012) (lf 7969822193439333613606) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 7822338316140471222316) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 85222083919892) (lf 135804116066455) (lf 135804116066455)) (node (lf 208915598770236) (lf 1044909887320621064) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 1288063580368977934) (lf 1008918477656555596) (lf 1153029269094957112) (lf 1288063580368977934)) (node (lf 8389107757) (lf 7527172400960118521908) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 140754334023716) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 17181032462) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3309933) (lf 135251071254566) (lf 11074117765)) (node (lf 26941055131661) (lf 8265042144118633463824) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486466154191170060422) (lf 116561923440716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 1130533262130511942) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891648401546) (lf 918841536971112478) (lf 7969741127546529169444) (lf 918828891648401546)) (node (lf 16308936883) (lf 116558836432926) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 1130511268005314572) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664576213) (lf 7231862342004387381256) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 963870381587324982) (lf 1153040263003439142) (lf 1237015)) (node (lf 9076653868811560468630) (lf 98967723868206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 1071941933532561430) (lf 6510288969) (lf 6510288969)) (node (lf 17248821441) (lf 675616913140924428) (lf 17248821441) (lf 17248821441))) (node (node (lf 1351843) (lf 16912449603) (lf 9003056044246666379320) (lf 1351843)) (node (lf 516151) (lf 8265105214304626065460) (lf 516151) (lf 516151)) (node (lf 843811) (lf 1130533259983028262) (lf 843811) (lf 843811)) (node (lf 3506485) (lf 972855590743834638) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 118759604551736) (lf 9597689991)) (node (lf 130303739076749) (lf 94568603549726) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745221) (lf 9298167936022699835476) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726061) (lf 1130531064315183192) (lf 15906726061) (lf 15906726061))) (node (node (lf 6420178585566483398790) (lf 900814488306286627) (lf 7305739405685070168100) (lf 6420178585566483398790)) (node (lf 93091568025198314593337364) (lf 7895990184446622285868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 10403037198) (lf 1744981) (lf 1744981)) (node (lf 974903) (lf 9076545756577952743432) (lf 974903) (lf 974903))) (node (node (lf 118208171532435) (lf 13087801408) (lf 107757508788272) (lf 118208171532435)) (node (lf 105565532897460) (lf 7822320302841473335342) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827037) (lf 14496784472) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 9002749775282748817420) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113556504708) (lf 6715326490739862650896) (lf 140750642348100) (lf 8412526040113556504708)) (node (lf 1441187619047669808) (lf 7822338321638029361206) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1597603) (lf 138003205521456) (lf 1597603) (lf 1597603)) (node (lf 3547567) (lf 1044916484390125588) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1098960780235505686) (lf 1335429)) (node (lf 7046832167) (lf 7527055287578597376016) (lf 8781695123058330501190) (lf 7046832167)) (node (lf 46734412161093) (lf 112163071557696) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 1044936279022436408) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900799099506311300) (lf 783715955024183312) (lf 17181491270) (lf 900799099506311300)) (node (lf 131404458746023) (lf 8264952079822667284510) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044953874296258696) (lf 1130512367248523272) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960233) (lf 8559919828922833928200) (lf 16040960233) (lf 16040960233))) (node (node (lf 79724123619464) (lf 963865988708352046) (lf 9076897052742051069988) (lf 79724123619464)) (node (lf 1499191) (lf 7527136367765052981292) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1130534357884059662) (lf 1761367) (lf 1761367)) (node (lf 1693418338862825560) (lf 8560172030501967134728) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 972878684649324680) (lf 1135017068199903304) (lf 140751984590896) (lf 972878684649324680)) (node (lf 2056363) (lf 100067638165556) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 891802896575283236) (lf 16980353229) (lf 16980353229)) (node (lf 3490077) (lf 1153040261258608652) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 127554355527716) (lf 4630585349)) (node (lf 10920940896786848202760) (lf 100065222246416) (lf 140753058463824) (lf 10920940896786848202760)) (node (lf 1630279) (lf 7896125307828606435400) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1130533261996294212) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167751181) (lf 774708756708950046) (lf 17181769832) (lf 5167751181)) (node (lf 3288702993) (lf 9298023791147809767454) (lf 3288702993) (lf 3288702993)) (node (lf 130305886871693) (lf 1130484879725854732) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880243) (lf 108860778528776) (lf 16577880243) (lf 16577880243))) (node (node (lf 3556941829) (lf 1008905283517022260) (lf 9076626837863919976486) (lf 3556941829)) (node (lf 105015777091751) (lf 116559775957036) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 1130533258775068692) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664527037) (lf 1107960283043332104) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10551960982613777367054) (lf 1135019267223158860) (lf 9076689898154307928120) (lf 10551960982613777367054)) (node (lf 16980123837) (lf 9298059832039456702516) (lf 16980123837) (lf 16980123837)) (node (lf 193520556769360) (lf 1130504672680280102) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375405) (lf 1153012773601722382) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13288128560) (lf 13221798021)) (node (lf 59926672416805) (lf 8265060158517142978576) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166964805) (lf 7896161338824648720460) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 138003205521488) (lf 16040943819) (lf 16040943819))) (node (node (lf 25839664226311) (lf 954849988058832926) (lf 9076545771971115532324) (lf 25839664226311)) (node (lf 8929043885775664726162) (lf 7896161313535881281566) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513262256791060496) (lf 972862741059141644) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 139104664461493) (lf 8707601867903835865096) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777031044682629126) (lf 1135007169977434147) (lf 1153052357631524902) (lf 10256777031044682629126)) (node (lf 3825655861) (lf 100067235512366) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509769) (lf 11141341222) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195139) (lf 101164465455116) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 1008922877850550356) (lf 1153055657374416952) (lf 1351717)) (node (lf 12953575607) (lf 7527136373262611120182) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 1130537658029604902) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 1153052356020912142) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3473789) (lf 17181376568) (lf 10134610055)) (node (lf 1062952877763674252) (lf 9297933719155262193694) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933703852041) (lf 1130481580922486792) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676941) (lf 1062977065811017832) (lf 15906676941) (lf 15906676941))) (node (node (lf 783713206245908614) (lf 11544059948) (lf 9002839860469435924516) (lf 783713206245908614)) (node (lf 99517816152213) (lf 7084360466799689891884) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 1130494775464869902) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805189939383) (lf 891787497708060680) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782210711) (lf 963875884313002048) (lf 140750642249776) (lf 118209782210711)) (node (lf 516139) (lf 112161863598126) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 15838961772) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 882782497342357516) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120685952352403462) (lf 86871082516496) (lf 1153040265016705092) (lf 88859811120685952352403462)) (node (lf 106115624304824) (lf 116560447045686) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852630117) (lf 138004547862576) (lf 7852630117) (lf 7852630117)) (node (lf 3260741) (lf 90170020102166) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 134150485868566) (lf 90117)) (node (lf 819750800901554310) (lf 6715389541134645952528) (lf 1153056757691367492) (lf 819750800901554310)) (node (lf 140750441906360) (lf 8265096208204882935862) (lf 140750441906360) (lf 140750441906360)) (node (lf 6778560549) (lf 135250333057072) (lf 6778560549) (lf 6778560549))) (node (node (lf 13356032135) (lf 3408255) (lf 129755526299716) (lf 13356032135)) (node (lf 26941189316623) (lf 7822203200455068467230) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 738675560167014408) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590605) (lf 1130537662458789992) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898509) (lf 1008900880973791267) (lf 9002893903664964468772) (lf 44531361898509)) (node (lf 134702591025317) (lf 7896017206044386557996) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308436063486509076) (lf 882790748645785614) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 135805122822326) (lf 140746615554056) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14563860629) (lf 1135012670153392192) (lf 1098987168514752560) (lf 14563860629)) (node (lf 1548459) (lf 117659421818926) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 16510050422) (lf 1728715) (lf 1728715)) (node (lf 3457297) (lf 1098955282677366796) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597575) (lf 3424599) (lf 8560117995003019984918) (lf 1597575)) (node (lf 3288637449) (lf 9297942718657935556624) (lf 1153055658313941062) (lf 3288637449)) (node (lf 97926681115943859833552900) (lf 117660629778496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986864231) (lf 1130537659237564472) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 878307490117713936) (lf 16375513168) (lf 11476787339)) (node (lf 1071952929991475342) (lf 100066161770526) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15772246155) (lf 1044920334828765192) (lf 15772246155) (lf 15772246155)) (node (lf 15973843176) (lf 666607514862911496) (lf 15973843176) (lf 15973843176))) (node (node (lf 9731932296) (lf 864790095440904244) (lf 972868784883105830) (lf 9731932296)) (node (lf 65424767508503) (lf 9298023798844391161900) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 140754333843470) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072827) (lf 891787498379329544) (lf 2072827) (lf 2072827))) (node (node (lf 1269899) (lf 13690830915) (lf 140753863868464) (lf 1269899)) (node (lf 4362575917) (lf 7379562419573154644020) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 1062939682415673380) (lf 6510338079) (lf 6510338079)) (node (lf 3473695) (lf 9529851918) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 11140464678) (lf 4630683653)) (node (lf 11745468587) (lf 105562780467216) (lf 8781695132953935151192) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 123158724870216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 140754334285892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743109) (lf 819741998096760862) (lf 135256305746036) (lf 95117487743109)) (node (lf 3691421747) (lf 8265042151815214858270) (lf 3691421747) (lf 3691421747)) (node (lf 990904631520952460) (lf 747682759690207244) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679221) (lf 130851011411976) (lf 7852679221) (lf 7852679221))) (node (node (lf 14295408787) (lf 864791194952532022) (lf 891803991053746214) (lf 14295408787)) (node (lf 135802505322663) (lf 8265096202707324796972) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 85222217875478) (lf 5973401685) (lf 5973401685)) (node (lf 9335178535360133824700) (lf 1153040260990173192) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999903581552459918) (lf 14228676692) (lf 1071957873766563896) (lf 999903581552459918)) (node (lf 1564735) (lf 116560312827956) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 91269867634726) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178801) (lf 828740402130911246) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 15972810800) (lf 2617319431)) (node (lf 90673421238059478307651596) (lf 138548129792016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453641) (lf 123159530176596) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792429645) (lf 130852286480464) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 87420906365067) (lf 1135014319085289502) (lf 972867685371478052) (lf 87420906365067)) (node (lf 64324987412501) (lf 9298167906335885885470) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430150867) (lf 1130534357749841932) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513849524) (lf 6789149491433807593480) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10671546503) (lf 900825483422752832) (lf 972878680487821360) (lf 10671546503)) (node (lf 4362543157) (lf 7379562416274619760686) (lf 4362543157) (lf 4362543157)) (node (lf 14564368585) (lf 16845832248) (lf 14564368585) (lf 14564368585)) (node (lf 3326211) (lf 134149814779916) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414894044026257412) (lf 1135024764781297750) (lf 1153030369411907652) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 9298023804341949300790) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 138001057775664) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 108861583835156) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 6789140491931134230550) (lf 155659)) (node (lf 8486322024707295297670) (lf 94567664025616) (lf 1098987168514834502) (lf 8486322024707295297670)) (node (lf 614467) (lf 9298167919530025418806) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 882806692436803640) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205138888510980100) (lf 107214061027363) (lf 13288210502) (lf 9740205138888510980100)) (node (lf 61026049810447) (lf 6715425577628246376478) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906181) (lf 85221278351368) (lf 128107668906181) (lf 128107668906181)) (node (lf 1957999) (lf 1130534364192292972) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 819750800632234030) (lf 8707836070477622345764) (lf 26939175837705)) (node (lf 134702322458773) (lf 7527091331768779194412) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 85221681266702) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986815065) (lf 8560117987306438590472) (lf 7986815065) (lf 7986815065))) (node (node (lf 12416360585) (lf 13422362691) (lf 129749620490288) (lf 12416360585)) (node (lf 1564843) (lf 8265096203806836424750) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 747687708499165220) (lf 1663131) (lf 1663131)) (node (lf 3211543) (lf 9076626823570268815372) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3440987) (lf 91270471270436) (lf 1335443)) (node (lf 7046733833) (lf 7527082309176361648144) (lf 1098997064119550032) (lf 7046733833)) (node (lf 117111747289221) (lf 8265096213702441074752) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 1130512371275055172) (lf 7986798631) (lf 7986798631))) (node (node (lf 3020005387) (lf 10939924496) (lf 130856380121176) (lf 3020005387)) (node (lf 3288719405) (lf 9297978755151535980574) (lf 3288719405) (lf 3288719405)) (node (lf 59928820162629) (lf 1130534357481406472) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990771) (lf 7305586267904576503816) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 13087703092) (lf 140748628820006) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 8265042159511796252716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 1130494775867523092) (lf 135804250415303) (lf 135804250415303)) (node (lf 208915598835820) (lf 9076689871766028861448) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 19059408908) (lf 954875284275494988) (lf 7969876246530466807864) (lf 19059408908)) (node (lf 499765) (lf 7896071253637961613364) (lf 499765) (lf 499765)) (node (lf 15101321431) (lf 1130537657895387172) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 130851414065166) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 129753513033766) (lf 11074084997)) (node (lf 15772016811) (lf 7527172381168909221904) (lf 1153055659521900632) (lf 15772016811)) (node (lf 1035945575462789314) (lf 9298113886230101524552) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257865) (lf 1130522267014070342) (lf 15638257865) (lf 15638257865))) (node (node (lf 774698310208405636) (lf 900806791725080606) (lf 6789149506826970382372) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 7896125284738862252062) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1062970472097415308) (lf 828747552983023628) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7852564533) (lf 6125057697579801018376) (lf 7852564533) (lf 7852564533))) (node (node (lf 14295670933) (lf 13087719478) (lf 8707836071577133973542) (lf 14295670933)) (node (lf 9076653869361651925142) (lf 9298167914032467279916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 85222218137622) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249050849) (lf 1153049057083326472) (lf 17249050849) (lf 17249050849))) (node (node (lf 319523) (lf 15033172035) (lf 8560262128882793775160) (lf 319523)) (node (lf 532543) (lf 7896161325630509187124) (lf 532543) (lf 532543)) (node (lf 843877) (lf 1044926383417786406) (lf 843877) (lf 843877)) (node (lf 3375413) (lf 891790796914212878) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617434119) (lf 3539321) (lf 107764488110136) (lf 2617434119)) (node (lf 130303739125901) (lf 6715389548831227346974) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933703852101) (lf 138553498501216) (lf 48933703852101) (lf 48933703852101)) (node (lf 13429720636300764741676) (lf 138005219033168) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 96217938927759) (lf 819749701120606252) (lf 1098968476816900132) (lf 96217938927759)) (node (lf 64324987297813) (lf 7527055302971760164908) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 140754333827084) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 8560036922513145774088) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 12885426211) (lf 1107986671322202160) (lf 14429642887)) (node (lf 12416639157) (lf 8265006131814288850990) (lf 12416639157) (lf 12416639157)) (node (lf 778315) (lf 16845946950) (lf 778315) (lf 778315)) (node (lf 3482023) (lf 6789140486433576091660) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631049378) (lf 6346391609265000529936) (lf 1071964470836330564) (lf 1026919682631049378)) (node (lf 11806208975238779568176) (lf 8265042165009354391606) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 138001997414448) (lf 1925283) (lf 1925283)) (node (lf 3473729) (lf 17181081620) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 9076545764274534137878) (lf 1106053)) (node (lf 7046750245) (lf 6715398548333900709904) (lf 8781623065464292442182) (lf 7046750245)) (node (lf 1663171) (lf 7896107289032050409536) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 101165472284728) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499205) (lf 878288798419763216) (lf 130855172161606) (lf 110510650499205)) (node (lf 96218744414351) (lf 98966650126366) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044953874296258756) (lf 882790748243132424) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943791) (lf 140754334679156) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035244958226898321416) (lf 11678277678) (lf 9003056033251550101540) (lf 10035244958226898321416)) (node (lf 9002839869819446395028) (lf 8264961094718503436332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 1044920335231418382) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852597305) (lf 7305793433487435923464) (lf 7852597305) (lf 7852597305))) (node (node (lf 101165137297544) (lf 954873085252239432) (lf 1062968266563715120) (lf 101165137297544)) (node (lf 1466523) (lf 9298167915131978907694) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 828752501791981604) (lf 16980386013) (lf 16980386013)) (node (lf 3391773) (lf 1062926485121794060) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3375457) (lf 108862657576996) (lf 872488965)) (node (lf 7046897673) (lf 7084369458605781860368) (lf 1071984262045827152) (lf 7046897673)) (node (lf 8412634141899923931268) (lf 9298167925027583557696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 1044942876092203076) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217707533) (lf 1008913528579162128) (lf 129757942218856) (lf 42334217707533)) (node (lf 3288719377) (lf 7822284265248361283614) (lf 3288719377) (lf 3288719377)) (node (lf 12248998395249496195084) (lf 140747891343368) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16443662547) (lf 9127198728) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 963869287243235380) (lf 8560118003799113007142) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 7896125292435443646508) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 972862741596012564) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436585663037500) (lf 1062924286098538504) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1288081172555022350) (lf 1008918473160097859) (lf 891813886658396216) (lf 1288081172555022350)) (node (lf 1024061) (lf 109963242962996) (lf 1024061) (lf 1024061)) (node (lf 1585320401457315920) (lf 91269867372582) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375401) (lf 6125057700878335901710) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13221601413) (lf 3342701) (lf 17181229094) (lf 13221601413)) (node (lf 59926403964965) (lf 9298059812248247402512) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575395639430) (lf 117661435084876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960491) (lf 1071965573368102982) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891447050372) (lf 10603749406) (lf 8560036937906308562980) (lf 918828891447050372)) (node (lf 12282388627) (lf 117658348077086) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 891797947766325260) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576181) (lf 7305649318299359805448) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650327059) (lf 963877534855512118) (lf 8707908129171172032550) (lf 30238650327059)) (node (lf 1515577) (lf 7896017207143898185774) (lf 1515577) (lf 1515577)) (node (lf 123709622509781) (lf 1107970730551590934) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304157438144) (lf 90169349013516) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1368227) (lf 16913031292) (lf 9076843020541638803512) (lf 1368227)) (node (lf 4228243487) (lf 9298122882434240004148) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 1071947981182058534) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522869) (lf 1044913185855504398) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 127555697705016) (lf 10134560903)) (node (lf 846771849111306380) (lf 7822194193255813709854) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933166948361) (lf 9298167937122211463254) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639757) (lf 1130533263338471512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 711647915559436422) (lf 918828892922937388) (lf 7969822192339821985828) (lf 711647915559436422)) (node (lf 93091568025198314593222676) (lf 8264925065921484406828) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610181) (lf 16845488142) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986667575) (lf 1153012773199069192) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 954868685058244672) (lf 972885277557686320) (lf 118209782145171)) (node (lf 516157) (lf 7896107279136445759534) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 16846094424) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 1153011673955860492) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 7084261372214724771856) (lf 8560262135479863541828) (lf 1368103)) (node (lf 1441187618913452080) (lf 7896125297933001785398) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8929278100447367282850) (lf 127553751547952) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 140747420860436) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1107967979624464406) (lf 1597573)) (node (lf 3825524745) (lf 95667175669776) (lf 9003056051943247773766) (lf 3825524745)) (node (lf 97926681115943860034904130) (lf 7822338327135587500096) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 1130531062167699512) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 819734300642795536) (lf 14496235600) (lf 1006739467)) (node (lf 131403384938639) (lf 9297969747952281223198) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296242312) (lf 85221278613512) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 17248936173) (lf 78074452492296) (lf 17248936173) (lf 17248936173))) (node (node (lf 79724123619464) (lf 1008901980485435427) (lf 1153055656032239652) (lf 79724123619464)) (node (lf 31339772796967) (lf 105564659515436) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254343) (lf 1098963530759962638) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862825528) (lf 8707745983091911983112) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118759605059720) (lf 1135017065582231619) (lf 1099005860212703280) (lf 118759605059720)) (node (lf 2056347) (lf 7822239241346715402292) (lf 2056347) (lf 2056347)) (node (lf 1135030266232471756) (lf 1130512369127571492) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3522845) (lf 1153049057351761932) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 129753378816036) (lf 1409392645)) (node (lf 10920940896786848186376) (lf 7822239221555506102288) (lf 1108019656671526992) (lf 10920940896786848186376)) (node (lf 12027736550504451858498) (lf 8265060189303468556360) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911015) (lf 1071964473856475204) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 783715955963707422) (lf 134156257230956) (lf 81000834017446539126980612)) (node (lf 35737416605713) (lf 7527172388865490616350) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960629957) (lf 10403020812) (lf 130306960629957) (lf 130306960629957)) (node (lf 16309182643) (lf 9127460872) (lf 16309182643) (lf 16309182643))) (node (node (lf 5704425477) (lf 1008913530995081268) (lf 1153022670817132582) (lf 5704425477)) (node (lf 101717107859607) (lf 117659287601196) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 1130537656821645332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131228) (lf 140746615816200) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 105014031999119) (lf 1135019264605519939) (lf 1153030368606601272) (lf 105014031999119)) (node (lf 12685058221) (lf 112162266251316) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490649) (lf 882796796832153638) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391789) (lf 828740400520232974) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 655408) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 9298077826646756917264) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 8265096220299510841420) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 127553751547984) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603766799) (lf 963857187447791646) (lf 1153012775078117412) (lf 25840603766799)) (node (lf 1482805) (lf 8265096195010743402526) (lf 1482805) (lf 1482805)) (node (lf 1513262256791027728) (lf 1044920335097200652) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 139104664330421) (lf 9002749773083725561864) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777044238822162438) (lf 1135007172595253302) (lf 9076897053841562697766) (lf 10256777044238822162438)) (node (lf 4362543159) (lf 7822239238048180518958) (lf 4362543159) (lf 4362543159)) (node (lf 15101272279) (lf 16845684774) (lf 15101272279) (lf 15101272279)) (node (lf 3219847) (lf 107761535320076) (lf 3219847) (lf 3219847))) (node (node (lf 3557138469) (lf 1135023665269669972) (lf 891820483728162884) (lf 3557138469)) (node (lf 12953575599) (lf 105565330604086) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 1130538757541249062) (lf 1876163) (lf 1876163)) (node (lf 3506487) (lf 1153056754067488782) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 108864805060676) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 6715398556030482104350) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 698139315229851656) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 1130533264412213352) (lf 15906676909) (lf 15906676909))) (node (node (lf 783713206178758790) (lf 13087637548) (lf 9076626836764408348708) (lf 783713206178758790)) (node (lf 134702322573477) (lf 7379508371979579588652) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308436063486623812) (lf 85221681004558) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 135805928259798) (lf 74772159791112) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118209782145159) (lf 963875879145463872) (lf 108857020432432) (lf 118209782145159)) (node (lf 417835) (lf 7822338317239982850094) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 16846258284) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 891789696731316236) (lf 3244301) (lf 3244301))) (node (node (lf 100617059360903) (lf 7822131135164449013776) (lf 8707908145663846449220) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 117659958689846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 130852286480432) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 10066722838) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 135249997512726) (lf 286725)) (node (lf 1035927981531652258) (lf 7084324422609508073488) (lf 972886377069412422) (lf 1035927981531652258)) (node (lf 1597507) (lf 9298113876334496874550) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 138005219033136) (lf 15906709733) (lf 15906709733))) (node (node (lf 7305658333200028598407) (lf 3441023) (lf 134153572876356) (lf 7305658333200028598407)) (node (lf 61026184060967) (lf 7895990176750040891422) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906183) (lf 1130493675550572552) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307497500845) (lf 1108013062084804712) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 26939175854089) (lf 1008900885470511148) (lf 8560181053094384680996) (lf 26939175854089)) (node (lf 134702591025301) (lf 8264952087519248678956) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007239381) (lf 1130511268139532302) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986913385) (lf 7231952413996934955016) (lf 7986913385) (lf 7986913385))) (node (node (lf 12416376969) (lf 1135012667535679552) (lf 140750776483888) (lf 12416376969)) (node (lf 1548443) (lf 123156980039726) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 16846340214) (lf 2056403) (lf 2056403)) (node (lf 3178773) (lf 1107962482066325516) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3490135) (lf 7305793441184017317910) (lf 1204363)) (node (lf 7046832165) (lf 6715425569931664982032) (lf 1153056757825585222) (lf 7046832165)) (node (lf 117111747322053) (lf 123158187999296) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927751) (lf 1130538758749208632) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 918813493921341456) (lf 16509747280) (lf 13624270987)) (node (lf 1071961176664260750) (lf 7822239229252087496734) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1053954476615417994) (lf 1130531058946473992) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17181819116) (lf 8559955857719852957704) (lf 17181819116) (lf 17181819116))) (node (node (lf 1543675923) (lf 900818892459933748) (lf 1044926379994775590) (lf 1543675923)) (node (lf 30239992635415) (lf 7527172396562072010796) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 10403086356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056435) (lf 7969885227341442498568) (lf 2056435) (lf 2056435))) (node (node (lf 156134677839884) (lf 13691805772) (lf 140753998102576) (lf 156134677839884)) (node (lf 532541) (lf 7527136372163099492404) (lf 532541) (lf 532541)) (node (lf 778327) (lf 1130533259848810532) (lf 778327) (lf 778327)) (node (lf 3490079) (lf 101164599672846) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3260771) (lf 101166210285606) (lf 4630814725)) (node (lf 11611234443) (lf 7822284257551779889168) (lf 9003056061838852423768) (lf 11611234443)) (node (lf 127008023060679) (lf 138551887888456) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 108862053679174) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787525) (lf 878301993499017246) (lf 17181868148) (lf 112709673787525)) (node (lf 3557187603) (lf 9298059819944828796958) (lf 3557187603) (lf 3557187603)) (node (lf 1062962225558880396) (lf 1130494775330652172) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727329415253) (lf 134149546344456) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117110136283283) (lf 900819985864507427) (lf 9076689888258703278118) (lf 117110136283283)) (node (lf 135801968320663) (lf 9298113870836938735660) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 137998776008726) (lf 53332287348809) (lf 53332287348809)) (node (lf 210014640652350) (lf 8707908112678497615880) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 8191210140077751713934) (lf 14362632278) (lf 1098979471933440056) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 117659824472116) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 137999850012710) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211569) (lf 7969822180245194080270) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764803079) (lf 3408249) (lf 16375513136) (lf 4764803079)) (node (lf 90673421238057828838834188) (lf 9298113855443775946768) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745223) (lf 138552693194836) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792429613) (lf 138004682096720) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96216999387275) (lf 783720904101576748) (lf 1044925280483147812) (lf 96216999387275)) (node (lf 31339638464533) (lf 6715398563727063498796) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 1098963530625744908) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 7231871349203642138632) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282224791) (lf 918839882200645667) (lf 1044936275599491120) (lf 12282224791)) (node (lf 466997) (lf 105564793733166) (lf 466997) (lf 466997)) (node (lf 15101272265) (lf 13154607172) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 135249326424076) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499013) (lf 1135024762163740739) (lf 972885277557784644) (lf 99517413499013)) (node (lf 864796144030826654) (lf 7527172402059630149686) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892515) (lf 107762541953072) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 118757188632596) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548875) (lf 3440973) (lf 8560027923010472411158) (lf 548875)) (node (lf 3288653861) (lf 7822194185559232315408) (lf 1107994367903793222) (lf 3288653861)) (node (lf 680003) (lf 7527172407557188288576) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 1130511270958104632) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731907719) (lf 98966985793588) (lf 118760544075846) (lf 9731907719)) (node (lf 61026049777679) (lf 7084360459103108497438) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502109321) (lf 137997836484616) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960495) (lf 1130537662727225452) (lf 7449960495) (lf 7449960495))) (node (node (lf 44531361882121) (lf 864786796906020910) (lf 9002983975657512042532) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 100067101294636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 137998239399950) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986815033) (lf 8707691939896383438856) (lf 7986815033) (lf 7986815033))) (node (node (lf 14563844233) (lf 13423370312) (lf 134148203872304) (lf 14563844233)) (node (lf 1564827) (lf 9298113871936450363438) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 1130494776941264932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227927) (lf 1153022669072302092) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3490139) (lf 11006246948) (lf 1597587)) (node (lf 3825606665) (lf 98965710602256) (lf 1108004263508508752) (lf 3825606665)) (node (lf 125907840311429) (lf 9298113881832055013440) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 107762542051396) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167489035) (lf 13087408144) (lf 134154915053656) (lf 5167489035)) (node (lf 35737416622125) (lf 7379562407478526738462) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388872717) (lf 1130537656016338952) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986913395) (lf 675614716265152520) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 954862082686615587) (lf 7231952430489609371686) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 9298059827641410191404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 137998641790996) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711436585663037500) (lf 1153030365385375752) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 156134677839884) (lf 963882476215304259) (lf 8560172056890246201400) (lf 156134677839884)) (node (lf 8389107765) (lf 8265006135112823734324) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 1130538757407031332) (lf 15101321375) (lf 15101321375)) (node (lf 3326245) (lf 134149948997646) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 130853024677926) (lf 13221568645)) (node (lf 15771984011) (lf 109960827043856) (lf 1153056759033544792) (lf 15771984011)) (node (lf 963880284776317062) (lf 8265105225299742343240) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241481) (lf 1044943975603830854) (lf 15638241481) (lf 15638241481))) (node (node (lf 918813498284261508) (lf 900827138461597726) (lf 7231871364596804927524) (lf 918813498284261508)) (node (lf 12282405043) (lf 8265060166213724373022) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1130504670935449612) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852433461) (lf 738665108900970504) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136283269) (lf 954863187500105782) (lf 9002983976757023670310) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 7379508373079091216430) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 972862741730230294) (lf 6510288981) (lf 6510288981)) (node (lf 17249050817) (lf 9003074032256896827400) (lf 17249050817) (lf 17249050817))) (node (node (lf 352291) (lf 15033983072) (lf 9002983986652628320312) (lf 352291)) (node (lf 4228309039) (lf 8265096207105371308084) (lf 4228309039) (lf 4228309039)) (node (lf 876645) (lf 1130531060959739942) (lf 876645) (lf 876645)) (node (lf 3391797) (lf 7969885230639977381902) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 108863999754296) (lf 4764917767)) (node (lf 103915460010125) (lf 7084324430306089467934) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874309) (lf 8265105231896812109908) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980484331) (lf 17181139024) (lf 16980484331) (lf 16980484331))) (node (node (lf 96217938911371) (lf 864785690750451747) (lf 1107975676205858852) (lf 96217938911371)) (node (lf 93089501971846011145191444) (lf 95669054717996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309182611) (lf 698140415144149006) (lf 16309182611) (lf 16309182611)) (node (lf 974963) (lf 8707610875103090622472) (lf 974963) (lf 974963))) (node (node (lf 14429905047) (lf 12886237248) (lf 140749836845104) (lf 14429905047)) (node (lf 12953526455) (lf 7527172397661583638574) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 1269840) (lf 680011) (lf 680011)) (node (lf 3514795) (lf 7305649320498383061004) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284114751620) (lf 6420178585559972954128) (lf 1098986069003206724) (lf 1026915284114751620)) (node (lf 1441187619047702584) (lf 9298059833138968330294) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 10402529328) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 738671705970737172) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 828744798566744086) (lf 1138821)) (node (lf 3825606695) (lf 7084333429808762830864) (lf 9002983994349209714758) (lf 3825606695)) (node (lf 1728707) (lf 8265042170506912530496) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 138001057972280) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490004101) (lf 774708755769425936) (lf 134153707094086) (lf 13490004101)) (node (lf 131403384971431) (lf 7822230222052832739358) (lf 131403384971431) (lf 131403384971431)) (node (lf 972888033719779464) (lf 1130511267736879112) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911023) (lf 76974940848136) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389090457605750796) (lf 13087653934) (lf 9076843009546522525732) (lf 10035389090457605750796)) (node (lf 9002857884217955877012) (lf 9297978762848117375020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 1130531059349127182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852466233) (lf 882780299124572168) (lf 7852466233) (lf 7852466233))) (node (node (lf 118757323341960) (lf 963880284506996808) (lf 1098997064119550000) (lf 118757323341960)) (node (lf 2056371) (lf 7084369478396991160372) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 1130504672546062372) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 140746884251660) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 11006509092) (lf 1409359877)) (node (lf 10920724719606016802824) (lf 7379517363785671557136) (lf 1099005860212703312) (lf 10920724719606016802824)) (node (lf 8412670170696942895236) (lf 112163608428616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 1130531062973005892) (lf 15638257831) (lf 15638257831))) (node (node (lf 3020005381) (lf 1134986279256612880) (lf 134155988795496) (lf 3020005381)) (node (lf 35737416622097) (lf 7896071241543333707806) (lf 35737416622097) (lf 35737416622097)) (node (lf 12249124496039062568972) (lf 140754333794312) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443662515) (lf 101164197019656) (lf 16443662515) (lf 16443662515))) (node (node (lf 3556941843) (lf 963869282075697204) (lf 8707691956389057855526) (lf 3556941843)) (node (lf 101717107957927) (lf 8265060173910305767468) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 1044920335634071572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224719085) (lf 1071931485487497224) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1288081174635470870) (lf 1008918479804039244) (lf 7969885253729721565240) (lf 1288081174635470870)) (node (lf 12953559221) (lf 7822320306140008218676) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818520) (lf 137999849750566) (lf 193520556818520) (lf 193520556818520)) (node (lf 3457321) (lf 7305658328797149446158) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074183301) (lf 3162479) (lf 12348489776) (lf 11074183301)) (node (lf 59926403964941) (lf 112159850332176) (lf 59926403964941) (lf 59926403964941)) (node (lf 1646665) (lf 123158993305676) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1107994370387132486) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401540) (lf 13087522846) (lf 8707610890496253411364) (lf 918828891648401540)) (node (lf 16308953267) (lf 123155906297886) (lf 16308953267) (lf 16308953267)) (node (lf 1513262256791060552) (lf 85221547048972) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 134706483601589) (lf 7969732104954111623176) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832447049751) (lf 1008906378532012067) (lf 9003056034351061729318) (lf 47832447049751)) (node (lf 35737953558581) (lf 8264952088618760306734) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764553) (lf 11007123492) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162371) (lf 91268860657676) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 963886874261880899) (lf 1153049060304551992) (lf 1400995)) (node (lf 516143) (lf 9298167918430513791028) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1130534359494672422) (lf 1892581) (lf 1892581)) (node (lf 3359031) (lf 140747018469390) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 134152767569976) (lf 11208302727)) (node (lf 1062952877763674276) (lf 7895981169550786134046) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729259970569) (lf 698134917183275016) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900154029) (lf 1130537661385048152) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 783705509597364358) (lf 918841537910636588) (lf 8560118002699601379364) (lf 783705509597364358)) (node (lf 101716973740197) (lf 9297942734051098345516) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 738675560569667598) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 828737101985349640) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488007) (lf 954868679756505152) (lf 1044942872669356080) (lf 100615985488007)) (node (lf 499763) (lf 8265042160611307880494) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 15570526312) (lf 1810635) (lf 1810635)) (node (lf 3227913) (lf 747674507178983436) (lf 3227913) (lf 3227913))) (node (node (lf 3691372583) (lf 7379409277394614468624) (lf 8707836088069808390212) (lf 3691372583)) (node (lf 141300197744825) (lf 8265060179407863906358) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 138004279394352) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 828743700665794580) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 140747555078166) (lf 1138823)) (node (lf 7046897703) (lf 7822203192758487072784) (lf 9076843028238220197958) (lf 7046897703)) (node (lf 97926090784102505085681668) (lf 7896125303430559924288) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449944167) (lf 1130533261190987832) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 864770297587589136) (lf 15570108496) (lf 9597722763)) (node (lf 131404458745999) (lf 7084369466302363254814) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663051) (lf 137997836746760) (lf 1663051) (lf 1663051)) (node (lf 17248936169) (lf 639585917098639368) (lf 17248936169) (lf 17248936169))) (node (node (lf 79724123619464) (lf 1008901984982138926) (lf 828753594659766310) (lf 79724123619464)) (node (lf 31339772796951) (lf 7822284272944942678060) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106488855) (lf 1130537656418992142) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862694456) (lf 9002893888271801679880) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118759605043336) (lf 1135017070347386952) (lf 1108013059601662000) (lf 118759605043336)) (node (lf 9224227824150015983770) (lf 7896026217641687826484) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 972867689868099620) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 675618014800035854) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 134151425392676) (lf 2483134469)) (node (lf 1400875) (lf 9297978747454954586128) (lf 140753863868496) (lf 1400875)) (node (lf 12027664485213765386246) (lf 9298077857433082495048) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781959) (lf 1130534361507938372) (lf 16577781959) (lf 16577781959))) (node (node (lf 95117487743115) (lf 810737553727979550) (lf 135255768875116) (lf 95117487743115)) (node (lf 4362477585) (lf 109961766567966) (lf 4362477585) (lf 4362477585)) (node (lf 121509793800333) (lf 16845471756) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 118756383326216) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704687637) (lf 1135006073083625524) (lf 7305793449980110340134) (lf 5704687637)) (node (lf 135802102669479) (lf 123156845821996) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 16845553686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131196) (lf 8560262102494514708488) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 855771350710796430) (lf 1135019269370642508) (lf 972878680488017976) (lf 855771350710796430)) (node (lf 16980091061) (lf 7822338320538517733428) (lf 16980091061) (lf 16980091061)) (node (lf 141302345474265) (lf 1130511269750145062) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457325) (lf 1044913185855242254) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3309935) (lf 14496235568) (lf 1105927)) (node (lf 59926403915789) (lf 116557896908816) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 8265105227498765598796) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 138004279394384) (lf 1941613) (lf 1941613))) (node (node (lf 25840603750411) (lf 1008895937332641822) (lf 828752495148138532) (lf 25840603750411)) (node (lf 31339638579221) (lf 9298113863140357341214) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396644407632368042000) (lf 1130531059214909452) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 134705544077493) (lf 9076536749378697986056) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671546515) (lf 1135007169977540662) (lf 1153055656166457382) (lf 10671546515)) (node (lf 4362543159) (lf 7896026214343152943150) (lf 4362543159) (lf 4362543159)) (node (lf 14564384969) (lf 1269808) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 9395896332) (lf 3227907) (lf 3227907))) (node (node (lf 6778363941) (lf 1135023662652096579) (lf 7969885260326791331908) (lf 6778363941)) (node (lf 12953575583) (lf 7822284278442500816950) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 140748629696550) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 90169885884436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13153992772) (lf 13355835527)) (node (lf 1062952877763625100) (lf 7084333437505344225310) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 57730333745161) (lf 698140414741495816) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484301) (lf 1071984265065775208) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 954857684640038947) (lf 1153022670682914852) (lf 1187857)) (node (lf 103916265447589) (lf 7527082324569524437036) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544182333624451366932) (lf 137998239137806) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 135805928259766) (lf 972852292208689160) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 7896026205551422750854) (lf 1008911876090232867) (lf 972886377069330480) (lf 7896026205551422750854)) (node (lf 1414164371881738282) (lf 7896125293534955274286) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827019) (lf 15973179502) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 76971183046668) (lf 3162383) (lf 3162383))) (node (node (lf 127005875364007) (lf 9297870661063897497616) (lf 9003056050843736145988) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 123157516910646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 138004682096688) (lf 7315693605) (lf 7315693605)) (node (lf 3162439) (lf 108861718052886) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 17181098006) (lf 90119)) (node (lf 1035923583015338118) (lf 7379472327789397770256) (lf 1044943972181082182) (lf 1035923583015338118)) (node (lf 565315) (lf 8265105215404137693238) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 17181138992) (lf 16443580645) (lf 16443580645))) (node (node (lf 1122313) (lf 3506559) (lf 135253084520516) (lf 1122313)) (node (lf 61026184060943) (lf 8264925058224903012382) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502125705) (lf 747682759421771784) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127393965) (lf 1130538761970434152) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898505) (lf 1135001675037114412) (lf 8707755005684329529380) (lf 44531361898505)) (node (lf 134702859460773) (lf 9297969755648862617644) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771141) (lf 891797947900542990) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913369) (lf 7305739390291907379208) (lf 7986913369) (lf 7986913369))) (node (node (lf 14563860617) (lf 918844280247222307) (lf 118753162035248) (lf 14563860617)) (node (lf 2056381) (lf 138550143057966) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 2097307) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 828739302619283468) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3359067) (lf 882787995705966614) (lf 1335435)) (node (lf 3825508361) (lf 7084360451406527102992) (lf 1044953867785797712) (lf 3825508361)) (node (lf 117111478853765) (lf 138551351017536) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 140749837656120) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 918841536031588368) (lf 2097232) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 7896026205547059920926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679437) (lf 1130533257969762312) (lf 1679437) (lf 1679437)) (node (lf 17181819112) (lf 6051207670890045292552) (lf 17181819112) (lf 17181819112))) (node (node (lf 3422740499) (lf 918833290969448500) (lf 1098969576328527910) (lf 3422740499)) (node (lf 65424633258007) (lf 109962706092076) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215052822) (lf 738675560972320788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056427) (lf 8560181037701221892104) (lf 2056427) (lf 2056427))) (node (node (lf 19059081228) (lf 954875282128011340) (lf 7305793459875714990136) (lf 19059081228)) (node (lf 8389140541) (lf 105565196386356) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 1071946881670430756) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 9530114062) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 11140726822) (lf 9463472261)) (node (lf 15772000427) (lf 8265006115321614434320) (lf 9076843038133824847960) (lf 15772000427)) (node (lf 118210990497927) (lf 7896161336625625464904) (lf 118210990497927) (lf 118210990497927)) (node (lf 860261) (lf 138001997496390) (lf 860261) (lf 860261))) (node (node (lf 112711552868493) (lf 864780749256523806) (lf 17181884534) (lf 112711552868493)) (node (lf 7717953587) (lf 112160789856286) (lf 7717953587) (lf 7717953587)) (node (lf 1062970472097464460) (lf 85221546786828) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389566549) (lf 135249057988616) (lf 8389566549) (lf 8389566549))) (node (node (lf 12147925125) (lf 12215148598) (lf 972868784883367974) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 8265105209906579554348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288983) (lf 1130511268676403222) (lf 6510288983) (lf 6510288983)) (node (lf 210014640521278) (lf 9003056017858387312648) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1335331) (lf 14362001475) (lf 1107986671322398776) (lf 1335331)) (node (lf 4362592303) (lf 123157382692916) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668568) (lf 972868789379727398) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195187) (lf 9076626824669780443150) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1543626759) (lf 3424633) (lf 16509747248) (lf 1543626759)) (node (lf 95119232770189) (lf 6420241643651337650206) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964745) (lf 123159664394326) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792233005) (lf 138005084799056) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87420906365063) (lf 878297596391964716) (lf 1062939679261065252) (lf 87420906365063)) (node (lf 64325255864357) (lf 7084333445201925619756) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 1130537656284774412) (lf 14295916691) (lf 14295916691)) (node (lf 9298262528114529304756) (lf 747672310303211528) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429708439) (lf 918839888039215168) (lf 1062950674377408560) (lf 14429708439)) (node (lf 532537) (lf 7822284274044454305838) (lf 532537) (lf 532537)) (node (lf 1008925627905638600) (lf 16845930564) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3416479) (lf 17181016076) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 1135024766928781398) (lf 1044942872669454404) (lf 125906229502117)) (node (lf 1581121) (lf 109963377180726) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 138001863180336) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 134150351650836) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 747680004737122326) (lf 548883)) (node (lf 3825524773) (lf 8264916043329066860560) (lf 140750776565830) (lf 3825524773)) (node (lf 1614019) (lf 109964048269376) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 891813891691561016) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004103) (lf 105564055560256) (lf 127556637229126) (lf 13490004103)) (node (lf 91276186993368266130636814) (lf 7379508364282998194206) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595131529) (lf 828747552714588168) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927727) (lf 140754334613612) (lf 7449927727) (lf 7449927727))) (node (node (lf 44533509398541) (lf 900815593925050414) (lf 1153040262869221412) (lf 44533509398541)) (node (lf 9002857885867424759972) (lf 7822239236948668891180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 972862741193359374) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986683961) (lf 9076626821371245559816) (lf 7986683961) (lf 7986683961))) (node (node (lf 14564139157) (lf 954873077803057187) (lf 17180524592) (lf 14564139157)) (node (lf 2056383) (lf 8265105211006091182126) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 90170355744804) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 9002893890470824935436) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 101166076067876) (lf 7158066364012550996100)) (node (lf 7046897713) (lf 7822230214356251344912) (lf 140751984590928) (lf 7046897713)) (node (lf 8412670172896167502018) (lf 8265105220901695832128) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 138001863278660) (lf 16040927463) (lf 16040927463))) (node (node (lf 3020038157) (lf 954842291477438480) (lf 135254426697816) (lf 3020038157)) (node (lf 26941189365777) (lf 7527136360068471586846) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928820162573) (lf 1107970729612066824) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679251) (lf 90169080578056) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 954862087988478004) (lf 7305739406784581795878) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 112161729380396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 891797948303196180) (lf 135804653068487) (lf 135804653068487)) (node (lf 208915598835772) (lf 972852292208951304) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 1302559) (lf 963882483530252364) (lf 9002893914660080746552) (lf 1302559)) (node (lf 499757) (lf 9298023803242437673012) (lf 499757) (lf 499757)) (node (lf 14967038111) (lf 140748495478820) (lf 14967038111) (lf 14967038111)) (node (lf 3309863) (lf 135249460641806) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 134151559610406) (lf 10000375941)) (node (lf 1417261) (lf 7822320286348798918672) (lf 9076897090125446414440) (lf 1417261)) (node (lf 1035937878814244998) (lf 9298167929425630068808) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108541542600) (lf 1130531063107223622) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7527046280383705464964) (lf 918821190502998046) (lf 7305658340891777351716) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 9298077834343338311710) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 882790748511567884) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329169461) (lf 6789140484234552836104) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087049461892) (lf 963870386754863158) (lf 9076770953051996094502) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 7527082325669036064814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 1044920335768289302) (lf 5973385289) (lf 5973385289)) (node (lf 141304224555201) (lf 78074720927756) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 417827) (lf 16912769148) (lf 9076770962947600744504) (lf 417827)) (node (lf 4228309023) (lf 9298113875234985246772) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 1062940781927301158) (lf 876647) (lf 876647)) (node (lf 3424565) (lf 8560181040999756775438) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 12348686392) (lf 4765048839)) (node (lf 130304812884133) (lf 7527046288075924013086) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 9298122900026426048596) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726093) (lf 1044953871208480856) (lf 15906726093) (lf 15906726093))) (node (node (lf 96217938911367) (lf 864785697394393132) (lf 140748494602276) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 7822203208151649861676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929188018558074372242) (lf 1130485979371716622) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 974935) (lf 9002758780282980319240) (lf 974935) (lf 974935))) (node (node (lf 100615985488019) (lf 12885450816) (lf 891820483057057840) (lf 100615985488019)) (node (lf 12953526453) (lf 109962840309806) (lf 12953526453) (lf 12953526453)) (node (lf 190221820510282) (lf 2056272) (lf 190221820510282) (lf 190221820510282)) (node (lf 3547567) (lf 7969732107153134878732) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682161262724) (lf 6641539514444890226704) (lf 1107993268392165444) (lf 1026919682161262724)) (node (lf 1441187619047702576) (lf 112162400469046) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990819) (lf 16844980272) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 828743699055116308) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1044917583901753366) (lf 1204357)) (node (lf 3288653833) (lf 7379481334988652527632) (lf 1153040265150922822) (lf 3288653833)) (node (lf 1613893) (lf 9298059838636526469184) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1130522266074546232) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490069641) (lf 878296495001272336) (lf 135253218738246) (lf 13490069641)) (node (lf 105015105872015) (lf 7896017198347805163550) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044945627757707400) (lf 891797947497889800) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407344877742) (lf 630578717843881992) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 79724190736521) (lf 954858789453594670) (lf 1153049058962374692) (lf 79724190736521)) (node (lf 9002857885867424645268) (lf 7379562415175108132908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 1071941932995690510) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7047159865) (lf 7969876220142187741192) (lf 7047159865) (lf 7047159865))) (node (node (lf 118759605059732) (lf 1008916274136809507) (lf 1108004263508508720) (lf 118759605059732)) (node (lf 1400987) (lf 7527091336166825705524) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 882795697320525860) (lf 16980353237) (lf 16980353237)) (node (lf 3473693) (lf 8707836057283482812428) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 118758262374436) (lf 2483101701)) (node (lf 10920940896786848202788) (lf 7527091316375616405520) (lf 1108013059601662032) (lf 10920940896786848202788)) (node (lf 8412670172895966150788) (lf 7822338331533634011208) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 1062957274601717828) (lf 16577847527) (lf 16577847527))) (node (node (lf 5167489029) (lf 1135014318145765392) (lf 135255500439656) (lf 5167489029)) (node (lf 4362477613) (lf 8265006123018195828766) (lf 4362477613) (lf 4362477613)) (node (lf 112713566560397) (lf 698139315498287116) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 107761266884616) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704425491) (lf 963877534721294388) (lf 9002839861568947552294) (lf 5704425491)) (node (lf 101717107957911) (lf 9298077842039919706156) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 1130531059751780372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719037) (lf 1098953083654373384) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1288081174635470862) (lf 1135019264605519907) (lf 8560181064089500958776) (lf 1288081174635470862)) (node (lf 12953559213) (lf 8265042163909842763828) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818512) (lf 828753601303609382) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244331) (lf 7969741115451901263886) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13153894448) (lf 13221666949)) (node (lf 26941055082509) (lf 7822338300747308433424) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453701) (lf 138552156323916) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 140754334302278) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 954852741804097566) (lf 9002758795676143108132) (lf 1171471)) (node (lf 16308920467) (lf 138549069316126) (lf 16308920467) (lf 16308920467)) (node (lf 1513254010118275088) (lf 137998105182220) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 139104664461525) (lf 8560027915313891016712) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256632915856606773254) (lf 1008906383028650038) (lf 1153049059096592422) (lf 10256632915856606773254)) (node (lf 3825655861) (lf 7084369475098456277038) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 16845668388) (lf 14564384981) (lf 14564384981)) (node (lf 3187075) (lf 9395634188) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 963886881576763476) (lf 9076897063737167347768) (lf 1466531)) (node (lf 516127) (lf 7379562420672666271798) (lf 516127) (lf 516127)) (node (lf 1925349) (lf 1098969578946330662) (lf 1925349) (lf 1925349)) (node (lf 3408183) (lf 8560262105793049591822) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355786375) (lf 3441021) (lf 135252279214136) (lf 13355786375)) (node (lf 1062944631225090188) (lf 8264916051025648255006) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57730333810761) (lf 1130480481410842632) (lf 57730333810761) (lf 57730333810761)) (node (lf 16980484325) (lf 1130538760896692312) (lf 16980484325) (lf 16980484325))) (node (node (lf 783713206245908618) (lf 11543085091) (lf 8707691955289546227748) (lf 783713206245908618)) (node (lf 134702591025331) (lf 6715425585324827770924) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610133) (lf 747682759824424974) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805995245751) (lf 882780298319101960) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532423) (lf 963875879145439267) (lf 1098986069003108400) (lf 118208171532423)) (node (lf 516147) (lf 9298059828740921819182) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 16846225512) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 828739301008605196) (lf 3326217) (lf 3326217))) (node (node (lf 6912598055) (lf 7526983229984559317008) (lf 9002983993249698086980) (lf 6912598055)) (node (lf 141300197728441) (lf 9298077847537477845046) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 129752774836272) (lf 7047258181) (lf 7047258181)) (node (lf 3227973) (lf 1098959680724140052) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 7231952421693516349462) (lf 1204359)) (node (lf 7046750217) (lf 7895990169053459496976) (lf 1153049061244076102) (lf 7046750217)) (node (lf 97926681079912863791333380) (lf 8265060184905422045248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 1071957876786708536) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 864780748316999696) (lf 15838576720) (lf 11476770955)) (node (lf 855780147877691534) (lf 7379517371482252951582) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15772262603) (lf 972862740790706184) (lf 15772262603) (lf 15772262603)) (node (lf 17248919785) (lf 6789041405042750504968) (lf 17248919785) (lf 17248919785))) (node (node (lf 9731948684) (lf 1135002774548742190) (lf 882796790993518630) (lf 9731948684)) (node (lf 31339772698647) (lf 7896071249239915102252) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 1107970730014720014) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338057388088) (lf 9076680864566774104072) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1302683) (lf 13690830883) (lf 140753058463792) (lf 1302683)) (node (lf 1548349) (lf 8264961099116549947444) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 1044925283906158628) (lf 6510338135) (lf 6510338135)) (node (lf 3408159) (lf 90169483231246) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 135250937036836) (lf 4630618117)) (node (lf 3154485291) (lf 7379562399781945344016) (lf 140753998102608) (lf 3154485291)) (node (lf 12027736542807803314182) (lf 116561655005256) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 1130537660042870852) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787531) (lf 810734798842003486) (lf 17181802604) (lf 112709673787531)) (node (lf 11215908654132681342992) (lf 7822320294045380313118) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130305886822541) (lf 738675560435449868) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 127552476479496) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 1135014320561684532) (lf 882796791798988838) (lf 10182981059645083369476)) (node (lf 135802102669463) (lf 138550008840236) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 747682760361295894) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345000124) (lf 8707836055084459556872) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999886538786652302) (lf 14227767331) (lf 1044936275599687736) (lf 999886538786652302)) (node (lf 16980091053) (lf 7896125296833490157620) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942040) (lf 891803996086911014) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359023) (lf 140747018207246) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 15570108464) (lf 1006706695)) (node (lf 90671650296583557193433100) (lf 117657408552976) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852103) (lf 9298167931624653324364) (lf 48933703852103) (lf 48933703852103)) (node (lf 68726792478797) (lf 129752774836304) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 25840603750407) (lf 1134996726899245086) (lf 882795691481890852) (lf 25840603750407)) (node (lf 29140480991253) (lf 8265105202209998159902) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 1062934733606715404) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 1153011673687425032) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 882806686598234160) (lf 12282159251)) (node (lf 466999) (lf 8264961095818015064110) (lf 466999) (lf 466999)) (node (lf 123709622493385) (lf 2056240) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260675) (lf 118756651761676) (lf 3260675) (lf 3260675))) (node (node (lf 29140078338053) (lf 1135023667417153620) (lf 9002902928456405270596) (lf 29140078338053)) (node (lf 12819292335) (lf 7896071254737473241142) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 140754334040102) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 9932505108) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 118760409858116) (lf 11208417415)) (node (lf 1433647) (lf 7379481342685233922078) (lf 1433647) (lf 1433647)) (node (lf 99135164195684672269221896) (lf 1130485978969063432) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16980484269) (lf 1130534363923857512) (lf 16980484269) (lf 16980484269))) (node (node (lf 9346855575561) (lf 954857689941966892) (lf 7305793448880598712356) (lf 9346855575561)) (node (lf 134702859493557) (lf 98967589650476) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308436063486623764) (lf 828747553117241358) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 135805928128694) (lf 1044909887320358920) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10134659209) (lf 1008911880586788928) (lf 1044943972181000240) (lf 10134659209)) (node (lf 1564861) (lf 8265060175009817395246) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 16846274670) (lf 2056415) (lf 2056415)) (node (lf 3211535) (lf 972854491231944716) (lf 3211535) (lf 3211535))) (node (node (lf 127005338427527) (lf 6420241635954756255760) (lf 9076843027138708570180) (lf 127005338427527)) (node (lf 140750441922748) (lf 138550679928886) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 134150821412912) (lf 7852564549) (lf 7852564549)) (node (lf 3211591) (lf 118757322850326) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p38869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7a3fad3450fe94ea635886faa747015c9d153a78c6a4c229d2c62f0d2d4e8e2458434a7434b5c3ff47af90621eba9cfc57d098114ee2f386968a7314e42bd853aa73b015c0c952f381064bca9cdc5572733138c29b53978d62184c2f953958c26141c99940f9881e03e29c9c6290a4211021a7c63d00ee11421a6c34d07120d3a067c047022e033a9c8c6070c9d4e3e36f82d10dc51e06430878088971044225478f90b61e3a18bc07d089d0c4e18b838106254e362d083d727171d1c9c4d26303694e1e2c793858b56170296ac08325a94e0e0b385af0a6d4e06295844aa6ff4dfc5d783b115f14dfe1d383a107462c1a9bed37d26fe40e41139072a6ff08ac119902ea6fb3afc75a82291d5d4dee0e8805103d14de61e485a326311ba62c7855f0b811b8e37485d90dc54dde2c9874b0b894dd62c884caa6e721e43dec85f0f794dc636486cd185907c630b81f0a6df0274065536d8d621b829b5c6b10c261b829b4c6970d454d9e1ef8346a6cb4d9491a92270e2a46fa9b2d36524561c4c8de53658e2e1c448e240cf813a033a381c7230ea51bfe37f85e10e05082e31f820aa6c70f6c97445c9881e163c2c884368b8f17242b885c6a6c322243f0c37d0fe21f829afc32f110a1f6643487d8a6bb1bf437d83450a690cfe19f8534a6b716b42e05359813a03329abc1a301994d5627286bca61b02740795197a32e4c329a9c1d5048a00ba9a8c3db07f1492601085f2a3af18b421fc409087d473e8eb87130e22473a8ebd1d70e2e49229a7c40900de11029a6c2cd07394d2e384870723954d260e9863b0be54d1e31d8075040d28be9a38a310d8e28ba9a3c6c90d9a29929a2c86f0ee54d0e99788108ffb1ff4436877090ff21fc44088169de308641188ef0a683007c01280f2a67f380499ec7051c094cee73387051cd54ce623d846119314cde121829e9a7704f43638d3aa66b13ec43b881b90d2206a999c40f091a013421a53318be61c9435b858c8f5707243d581e290e70f1c1f5476790e61d9c41a85b490cf21dc38e87698ed2219a20fc407083d10ee204843aa65f21b43fe532da65a4cbc824820d20714cbe112821920554cb6816905f0426410a995c5790b16130a992c72526494ca66c18d710e1635d2993c4070bee11b420f53258d661632991d323021e04047d353239e9e04247ae53218db61cfa06ac1670b5e0712068c0d1002a035293ac3e124e94c6698c85b4a63f165421284c2a6030f1c98046d78dae1b442f9531d8762199c398531b8b6e4c661f79317907220ec3f641c1833e070298ac5b509ee06a23a0c5990e81100e0e8804b0c2a0c0c0f7440188060dfc200475b80ae10c23acc0110eb61d62989c5b726231d24987d26110654c368c891650e1e46728cbd30d22c61c348cb530d8e2e1c2c8b5530b8c1210ba984c1d306760822983c63504114c1616a839ca60716542635301874e0fba916d22d237a46fc38591c6a45b48b4913870f246d48b638b870d24594bfe20781d100b200ba97ec4810f5912ee30784bb086d3466121827290ab21b442a4d179a32345c2c652fb8c2e016421947fb90621fea3d4c86f0f514b3e35887008f5b18cc97c412b82560e723b2c7650f59029e0d180a68f3b4b3c3ce444d8822113297cc411089d4bde31c864105414bce20892f28edf1e9c2db876f10794bb6976879ca5eb1a2c15252f38c82113a978c63f04114bbe0e9820aa5db220441952eb8286052401752e984860a92973c5950a1d114e2088452a5cb10443208452a5c7074c320820a8ef71fdc430877aa5c30ee41ff47f98ff21e1e42d8786909f218442752df8d621b7a96ec59109851f4e3b787d2a3131a7c8c452db8b260ef496cc7230e814b5e43787f4a5ab190410452d38f2620d23ddc8750f754b469368834a59f2204438482590762092966c76910454b2e412883b0fb51eae3fd88310f554b261db929ca58f1f3c4348794a58b059c0cd52c3833e068c0794b6387960f545b152c18f9e21a443b52bf84860a8295ec5d50df94aee95d87110e2641c295dd0730e2a42a295cc70f216d4ade3859076a56b41d4856871721694ace1f9887aa56306ac39880a90cba4a72957c6370df94ab61eb8a9ea5571d1c954d26110e14a9e44192a5a4da4a42951c3b707f14a461d59290a4bb0dbc92e52a186a20e44154529f83aa075c1ce5299a5320fb294ec24304f14a6e0b68194a5331e643a452978e460efc3438742a52b1c1c38290a8a52701c404c801501e54a46364872e8ed749f41f641158ed61e0c08a528f8fce1e4e43a8792a51b49f41f547cd90ea1f32945c413082a1632944c54309c213fa943c4e10a494a1606481e504f54a0e0d4872f02661afc2885281859a49fe12183bb073949f693687e6a4f70eec13c527985860cba93bc14b033949d60cf8165038103e6309843481ef03dc00e80f8907f22241f587ef8ede1fba3abc757107e174a939c5a90e911efe44087bea4e304a401741c3833e070a937c4e30a2149b643a8872a4d706dc934c7e524cf22043ce5265836e498e44387a590761e92930c88110fd497e0548278a4bb0ed41fc525b877609d292cc3ef0f3321fc44087e48edb0f1c1d282ad07de02bc3f681ab07e71db43cc43f187e60dcc1f85257874a06a292ac5a3079206d2929c49f0981494632d83970b19) (ReplayFast.packedGroup 6 0x437aa2fd02d042a40baa2ec4f100861082993c4ab264d516e8159449a06e0644a249038a8b3433c24390d0a88b21b429f8417092640e4388870b207e511481e53efa3ae200c3c7843900d214fc81c870b1ff240c47ee903f27de4efa26dd03509b6151c52f5457a0721c5c817545590da120c81954538b261ceaa28c60f086d513e3e48790a89b0f6c1fe544b8c72114aa24c21d205d511e2c7850ea88b18f49d454438b2213020a2c14502614ad601f92b4a88317fc210543f86fe0d42a18d43101c150f602694238c1210caa0ec10920594aee318864e90db50740c8818d10da50f495d863527220c4ca1152bba57640baa1ec191285340bca149038a8770f740de5429845e40b2a0ed41910da50a2818d41d206521b681a886d20614f2e31893caa6432e0c0aa8b58a4a301d404c486f8c624ea2436d035283221bc0c6886c90df4c849288191272a0c4c43793c71ff23f74817902b207a0c7c1748b99069a50e631893c4a86f28b41b18a42a86b0b4c0985251a832494242fc85f21ea432c10c90dca86713e461b5031a83240cc22b9030a8631e043ae542f8a1e50b62c184c2a85715f42e05429a6423fe481990370a3a3102a13c8150fed50963d3856ea8472ecc8178fdd05d240f2a10c5ad037d507e04d8758a83b40dc28e8ff8a837142c07c541980ee1132a0bc077108d4946436903490df40d4928807710dd505625080a6a82736646cd858ca8231e3c00852a187be4a829cbc35f06ca2a2a9c9c4ad083d172e20f85cb087d4c869908185205d49469289034a6bb187c21f534b8c721142990c187206a01cc226903710da40cc620851b207e0d1495dd02b042a40b295ac4ad264d4946226886e9103183c219487587be0d22437d03908c240ca436d03708be40ca434c751080121862d681c290bf217c872821521a5217e10e822f2191216e31d82068f0f1e1c00848498c821142423c63308a1211631f935c908701c497c483b8e4e494241cd2bb256920c62079396905f10249c9482d8e0a4d2a3f8c7232641078e0e481e28837101c20d441d880e1072211c407084507e60e581f8887b102421e44438812110a3d3c7f10f4d1e6e3f8879a8f8f20ec3e3481d907620e23f1c83b10391d8e3f187628eef1f8c3bb476190621d82402c8311009203e42f880e8f6b217c3da478390be1e0a3e7c8690f9d1ede43a87b686fb21d41be480b90ea202a3e4c8810f911f5644087d48ebf216c3af424190c2090240ac86110290b2e43782ca8ef321bc3bc475590da1d522e9c8490ba520ae42385d2905321142e948279086174a2b7c82f0add1f7e415856e8f93209c2b747c7905a15ba3dbc8290add0df63ef837c85971f1c165475f8f920b2a120c7b7048100463af80108ebb1d7400847558eaa00423b0c76100211d8e3b18010a81f18e422553d980d24f629c3c553270d0d3e208834e862f104418b41f183a207c29aac72526a9475e03791d681ab067c06a47418e461d023adc40f0eb550361ed92a28977103c25d530b881e4c2a098c1a102611af639286bc840f074c103420583a60812252c413094907be0e881ee83d707440f541ed83a207b2101c1d3040510c62078430886f103c21b465b8e4e196a39fc7230e7d1cf6391873c8e771c8c39d44518822114216cc1d705b113be20a84ee83d307440f441bf833e06fa0e2c19f038906f60cf81bc8e871c8c3a1540b87661cba219c40f086510be207842e868b01fc1a253eb8c7a4faa9d3c07f274d4b8e04192e2a5f7103c97d52978b324a5a7d9c06900de3eca13ec15d005d09de13b838304f9502624192f8a80f01dc22954058c7a4be29a3c63925f14a0624384110a560d3a25ec60f09790a561ef9280841301d40e993470c760a5414c8208a80701d49d647b18fc61ec2a00c4a1098d08261048335866a0e729ffc5ef0bca1bea29dc6370a764aba989c6370df54bc62d09312868b074c1a292f0a7fb1d643ff53fb83a60cf431f8204a75b074c9d653818c7a4e0240cc87510314fe694783e88883102422053f781064b92210c40708414fd61de839c841701fc0e9834504154eae30693aaa5ab074c96a44418a3a11029f9d2f30699208e2b7882310d220aa96ac33b25a94fc603e8452a7df0c6437f53ad8c7e4eb29f6c6b10a5f18fc37d452d8a5e14b29f5c411010214c422848418ba6215c4378840a7d31654288400b801603829f3c633089f104403b844ea7cb1944348484d90de21323bec86d0ef921664308858a7c7096c2fd84b127814f8601280faa747182428493a28fbb22043ee837ca7bf18c432785d90df94f761dd8314a7b70ba427c813ea7b3189421f53d78d621bf29eac4110c661224227530783a64b5228bc1d3260d144e28985730a2d10d62078434a7a710fc9e8c0e10f0220029e7c5830afa14ca9e6c5f304961a4c15253cb8c9e176437d53c987b20d1c1c083f8a78f18d49e2c48f27654f0e02184f5024a10840ad87f30f1321b43c444bd881e014c25e53c18ca219aa9dfc12502b54ef62f185e5005d0cde19b839c8f5f1ebc40244bd897e10ca25bc4bd096e1632296c52d0b194eee0b6819a86870d041a1839ca77321bc42085d2a76f074c10453b58c6612049d9c6090c9d4ec64028691106221729d7c2850d214eb619e8208a747103c9d153ab8d621cd436f53458f26)) (q (ReplayFast.packedGroup 6 0x46aae0c67d0981557e2d3955eab7f1bac1a455bd81ae06e2addd26d29d156e63cc8746ab6f16ac2ad85c0ab6b1b243668c4aab670aac8b494c521b956c63ea87caab5f1a2c0f983db054156b631f8204ab57437c09055a989d604c2ad3c049013156961dc874f2975568e1dc92d8ab430ee43a783feab3f1da438d559d876a0dbc1fe559b80f6080aabcd57910ed49ce1eb9272ab330ea40ed836505e5565e30881ecaa2f04cca8b559587b64972ac9c3af299e1b3c3cd887d2af94d8637882c326c21d1aac8c6ef2b1f219ca0552f581ae4bd2ac6c61103d51f063d287c0ab1707d41475589876a52eaac3d2c105dd532e2c794caab0b0dec17755838e9a1002ac0c1eb0c2a18443a1557f86de1002abec6670e6555ee2a186c70e3921ae3e9886aaaf3206c27f557783f64d9aabac67b2ae719c42f955718122048aab7c3cb2a531694a94556d8d7e502aab5c6ef2ad30f2c3a3503787b240daab3c87d29d154863649520aacb4984ab1c5a129ad21fe27085430dde13fc43f8746aac3169c930955f87ae54a2955c5a707ae1bbc95594e8aa5f0efca97555d8b221702aacc0c32ab1556e42d834caab302f40175557859a0c42aaac57d098d554e26195518c1e10d2946d28d0e5d553e438954da4c2552e2d494d6aa930facaa3d27d0e6154861619520aa8b07cc1965521875a54823d0c7d90f41550e2ad85c6aa5f164ca9755418c2610caa9fc63b040954f603d82a4a9df0764a77553b89ce04c2a9cc211224954de40f87d305e554d63cd881eaa671c841f595318fde21aaa97c74b2a0554b63a585c6aa5749b439755298dde1d1aa93c8712521549613995238c2207baa90c2f10f9e547e43b872eaa3b0ecc32e8730aa370edca6e551989c614d2a8bc6bf062154560fa832caa270b0c37881f5065a1f6444294d697d31bbc3788be8aa2316ac2ad85c2aa1f023407d550da856131aa85c3b30e6154260a58310aa0f01ec01755058d8e1b245da428185020cb2a81c67f25b1540643d881d0b6553fe34094fd818e09e2a7dc3050dc553e62d6927494ff0f541eb8a7ea9ef151c2dc54f587ae49943a354f38c7a112aa78c56909f553be0548276a9db1d1c954940aa9d71b1c39754e98d8e502aa73d2a90e5d539638e94e38ed22212a70c7c7110d537e40d84faa9bb0f6c1ff54db87b60a92a6cc6f50e8d535e1e894d58de21d1aa69c57b0a19534616187dc85c30b8413254cb8b56532a407c80f0965533e1d480b9299b04f40d654cb8aa6170aa64c0eb0549203e4078796904b209444354c78c7a113aa62c61503d5530e288850d00ae2202a60c05503d152fe0a886eb069552f630581eaa9770f641b683fc8f071e0c3d154b98c1652de02581eca82f1224a0b527180f249c29fac6e50dbe0b349fa50df80f6437a9f0c07927c205f2a5ac07d268d510627c944090b701ec42d54b380a207b29d0d3a123ad527e30b949ea9370154a4d54b1802607baa57c04f029d52b61038295276d4c2603f9308a957015430a830b03dd52a60298430a94f185c02c8436a94b0f6492e54a38fce0fb2a50c5e70bae1b92a4fc0590869527602c9458a837015ca0d54818c125202a4dc60b29330c040f7549781064bf2a4ac0810f59524e301841ea727180c9c95491893e196aa47c2cd069552363198316a9171824a44c48b0c9d521e31984812721121631984850c9d521631a864ea90701fca2c5481890210caa3fc641040d51f6312806500660434a3dc7fd087d4f6616d81e280bf017c9ec547988aa193a9ecd3d90ffb1ff4045426d85fa09b2a3bc61503dd51d616683df069551ce28694718ae214daa37c5d525f151b62ea81eca8d70eec94e5469818e1312a33c14b24dd51960b08130a8c7012c03a9458a8c3182c0f6545f8b1e143ca2dc57b0b8109b613681e8a8b318d43059457a76e081c0f7829503d9515630b81eea8930edc1fc9445871609e2a0ec61703d94ff6092809b007610249fe8440a7df012c0f453ed80ee122404c53d180ee4f52977c04d091e0262972c353032d132e3eb832e898b13142ba84caa56b1a0435150df853618ec977485b8536216a867c3e106953e7e27686b902611106036844089b7136c7cf503786da0fe2805c51d201540ce01f84ad0b9540c62da87b71069172e26b881310224b5c99785ca9ff301a49ec828727a13f76166830c90db18fc1034803849617ca26dc4db00ea21b422a9033087201a486f9403207e18a421f88030f1e40dc2488635274e4edc8188ff906324efc0c58fdca06f433c0c89036a1bf40cc21c84db00ea074c436902f21be124431a9037040e4edc38a870f07be40f481f86070d620d149e690311391437e81790390e1a1c4c81f93ed20791cde39b86e2a1b3142c21b5033a1b240ca867d0cf2071436626d807525c9433ea2b870b280640fa866c3dd07fd136e26d8f9ea013509c95a477b8bf6026c01f825b01761dec20f44db90da025c81a941d21be136c248848921a2433c52f851d0a36402486c818521961c5443790d689b7437c81a941d10da025c22a90d3219a01a430f843f1002205426d945aa19b437c43690cf28b2120ca2290cca1bf40d4a0e886d012e1154a2f819121be1224819903723ae200440a84daa1bf517c0c5818510da115486f93ef2891437ea2f8191206e5114a2a91010432) (q (ReplayFast.packedGroup 6 0x362c2568257164957ce9de8d5d1946085c6e54e19845a3862a43c0330072333a9e6c037006632fa641cd5d0462089464153bd9aba08c46404e0b8bce1a226e7c111021633526d3c09b02023fe2699c655269134c61098d8e9a5f0cf437e47fd8ffa20ba693c06500c601846f48db325aa350a685c1a103464ef2672c28d1b6532be34f8e06907720ec6ae47ab882e115465787ab083d32de08784ad141131f650380b1164920ee6bc8dcf070a0e5c13c858b0af2161c41d8c7d196e096c6728d0b009a0124264850f1a4e024c6978e2d2bfe043c5044d2f84b612c45988a091c16043c6984d278b0e15e402680490a1e162c2648cb704b6369c2588b311c1634cc69393471a5d382e27a8d709b4f01346b24d938136040405d4d278b1615e420b845909922c92685cc7d190133961c2839704f2373c41d8c7d190232dc0268d650af2162c02684c90092012c12d84b119b2349c698810f1412024c592820d08ae34a4697863b2be6081a66cc04b19b2024c2488a091c6e0404087885b1a15336666c804b1c6e216c048932314113366026804b00923364317939099b30e142bc83930b0e0c5428a8afd027a2cc265bc58b0af231d4026804b0092132466f8cbf044a336c3178ce52bfe32dc2489390996f32dc66785790b0e336428784f51661339665b8cbf199e0e142bc83930b0e339418a85152c2531f663e8cba99ff042c22e877a98fb31f467f84af0462396a67fc58b0af2131c085825b010e0e141cb82790246282263ec22318f932be2bc8587027a2cc42b1850e98fb31f441d8caf04b6373c1c2839704f2162c0d085790b0e068c97f80550c1613241168cff2bee145410b8dbb1a52375c25884f9166133fe10b8db698fb08b463e4caf8d3a36ba63ec83b0c5e042c12d8dcf0032006c1c2839704f20e3442d8207195e182c63e85e727991dee258877a995f216c0438c97870a0e5c13c858b0af2131c08e9035095e282263ec85b0c5e006c0d081a325fe182c9a48c7d19fe382c25894790ef531f61c98587275a32ba41dcdcf0032006c1c2839704f2162c2c0838d0af20e4c2c3883b2c120a8463e8223046208b4a438c971b4e39f46c98e1ea90f0e4c2c38cbf19b6332c6c9c60b0c6a4eb46c94c978af2162c6e785810b0e20ec1cb838d2c120a8463e8223046208b464b84c9070a09e4aff825b165d214642887fb083d364e2f98cafabee1af264bc01900360e4c2c38059197e367c6c986350c124eb42f986bd2722521c22a8d9928fa40d263ec397071a582415085790b02162c2c3883b1b9e006400d838504f20e4cb0a8c7504b6582c20b960f044a08846518c8f0c6a18249d393ad0be631f465786bd2722521c2458c970a6a148459d560bac2a31d412d8385072e09e42c585790992582c6495615870a0e5c13c8dcf0b1615e4026804b0992337caff8b2eac2713e41758b00ac1f583c02c804d1905583e649804b1b2d5826b04960f1aa958462d195c8ac1f583cb048e5f0446089410386351945583e65d85790b16373c02684c9070a0e5c13c960919be0134b07960b1b2d583e0268225041a2cbc2588e331b76583631a8206ac1315e42c581a303424bfc2648dcf00960e141cb82792c1231d410b8cc3040e18d41188cdaac13096cb04960b89622cbab04cc93042e36ec10386352bf308c47194cdfac0e57e466f560784ae096c6d14d179a2e0a1c1418dd29a2f162c2c085790b0e33dc1428d16ac03068c0cf80fa9b9f0e141cb82790b1615e46e78df7198e581c2638d8f04ba58042578decac0f0e141cb82792c0b06840d19604abfb330c1068219197e518466d4dcf9b9e162c0d08579034657f412c825b197e074497f802f099257fc4d255fd9b9e0e141cb82790b1615e4afe84c92bfe5802b02c1ed03a2176c017560387920fb2b00c1a1034623cc47a802eabff57fc25784ab199d57fe66a84b11c5957f61c2839704f206840d1840f11f200baafdce37091e397e72f820d0446321a72fcd8b042e320a71bce37044a08646c54e379b3e08346e54dcf870a0e5c13c8e370342068c6e78e5f005e0744afd4e5f870a0e5c13c8e371b9e397cafdc20d1b45397e2ed81ec9c6f162c0d085790346074c017840f0bb61324afd8cdf1c6e07b46d14e37881e38dc12b88f5095a397aafdc5790b16103c26495fb0af2162c20784c904b223d4afe8ccf09563352afec40f2bf957ee2ed840f2bf6096c47a95fd896212bc71655fb83da32fa473c1a10346239c472802eabf3096465f47f18b2e0ef43f855f7860607aaafac0b9035557ce34a92f88cdf19bc33c85f2abe31dac39846598e4e19642c655ef83aa074c14f417782e205dc01755cd8cfa16642718555084a573428692530dad57b62d087b6abd7138c2aa850eabd309241524677881e104c260466d8cee19b42f955e78da61b642f955e58b42578eab1930f0b6957861f085af02f20702aefc5e10baa1b92aeec49b092a18cc22955db87c205940de55d98b5e059c0df55d78b5e059c0e0417587c205d40de55d58cfa1322ae9d5c525a616d2ae8d5c52b9f4b4c2db55cd8c96111424955cb8b0615f429b55c9836e571e97685b4ab8b0ebc05781aa8bbf17542ef86890d45570e05480d7023d4e3e32b84a4a5834e3c18651119db2444410f90d4854f4b0417942a3854e0e2c151411b8152) (ReplayFast.packedGroup 6 0xe5c488838d054a1214049808d19461a7c7038ca99a2e286a651c075192f35746ba82191ab1324e6498db30462372a649c217043e37ca488c69b1b0d243e0498013042e088c1188d9f1b96336c73c941d00f6020cafc8d1319fe39323d5cc81090a024c00982230f56518465f8da300f6325a41dc22d1b6d1e1e3c3813e8f57518472f44858126357465d8101021633c40388c80817752949db409381262444242883a812702ec48781d319a6024c64987ab193711842368e288f57324c049890f122218ec103827f1aba32ec087868b0176074c66981f30f5638a4654861f00d2026c9e947ab8346068448781d30f5600bc6ae891110b632ec087858b0af202ec66984c3095a047c45347ab9aba024c41d890f0176074c66989110d3232ec08787ab095a244a649cd5d0126243c05d81d30342068c208802f009608946aa47ab8096328a049c83b121e162c2bc80bb03a6334c26189110d32357465d810f072e06841c281a31c6612b401f8093082200bc025804904e6367c69a82570c061eac66c8b2508d639ba049ccd31c6606840d18e4d08ae269461a8a55012600ba488cd6d1aba02ec48789111936074c669839703420e340d1819f199e012c685802f040e0a9407980fd0822324a667cd5d0176243c4888c9b03a6334c1cb838504e6162c2bc84c3165e328c2568cce994738cc1128d969937093c6598c9b194532ce02596049937074c6698c9b196611b466d82571b3d32ce0e98cd3193632cc667ccbf044a336a659c10f04ae12b46cf8913a012135a488c0bb1aba244c12794b91221328e66a82572069326e6598cce92270e5c1c6890f0c6a02ec10382a503a6334c0d1819f122603cc07e8c939ada32ec6b48d65000f12b400349a18d3e0ffa4c4cd5504423582489c4891085243e649890e9223338465d490f9312357441d8c9b1aba244c1c68397053e243c1c2898904e602ec4d085e511ca095c05c8d991222502499549a19aba243c4c480bb19a6328c22a8e370b1616042bc85870f5a2682669c1a10346103c026802e994735744898397121e0e144c482730176162c2c085790b0e130c71b8ca3091226864d08dbe994738dc2c585810af2161c3d695ff13430834a0949139312244c6ae490f9312357448789139986083465f490f871a0e5c649829f0b16328c1c2898904e635b405d8d5d107615e4489890f0986340c25689a119a6095c5928093196d334e0878d8b1f6633d4316809b05064f4a4d0c1a103462684017490f871a0e5c14f89130342068c0268d0b005e17ac48786971a2d243eafd890e922706840d184571a0601340178cd30d32345c4894d039b2e340c6dd825705062bb2692c4571c65292e52580b9140d338612b8d5499a70e141c9845508c2117caa88d9f1cde141c28482571d0234d418a82eb11d1328e6518c93872e262441d8d5d071a580464982a09967095c6cb4ca3872e262441d8d5d071a0a7c48a8c9b9a2e324e34c8e36931335b40d181a125fe162c2bc84c303a202ec025802f1926357465d81a303420744025802f25fe35942bc8587095a115c4c48d59043208546ba8d610922526c2878d711a4a13d44d54c93882235a24c3c1d1009600ba242c69b1cd902ee6ae8397071a068c0cf80bb1936373c6948e63090a0a846e180fb050a1fd608e8a1a890b02ec64d84851c8a261c6ae8dcf277a1fd403281a10346088c11690351c264bfc9d393ad1c5a352c734845d0ff902ee64980bb130f06840d193cd25fe521a05dcc93090a02ec66984631aba373c41d93bd0fea261c3128ce0930f0194a3d40bb9926261c6ae93bd090a1fd441d84ad017638a42318699194502ee6498d5d277a12143fa883b072e06841c281a325fe09cc0d181a125fe162c2c085790b0e32cc34f81a303424bfc23180bb04ae36ba05dc1a303424bfc20785810af223e4593802f0916109c2df8b3904462cf42a68d9c800f115c01f84d72066204c00387790175261e4c38c939aba12149de8c930fe934a66ae883b277a121434c87f4930f3574242858b034216042bc85870346261c231846f1c524bfc659c2232825261e6ae8dcf090a06840d1898719a601941118cbf25fe521c2e58cce995338ec681885b1b75328ea3e8e3a930f35746e789870eea205426b49879aba4ef424287f5130e019403180611b7e35249d38c9f845a383a4c3cd5d0066373c04547f58b1606842bc81a319b6328c72d8e4d0066373c231840900ca327c3fa82571b3e074497f84c3092e38cc4c38989015600bc02a8d3519521dcc0454ca9a5ae1d6409b841c8feb336c6518e5b1c9a373c64f806508c600cc2c581a10af2068c1118d9f03a24bfc26184971c662c944c4802f00aa079469a8bb1027a022c3fa841c993f06840d184ad1c664bfc63ac2231b3d12169de8d751076181463a85810b0e4bf464f92d5090a4eb429b95dd108d327e6ae883b19261a7c1168e26992731ec41d4c8fa57614da643c16d033131ee34f8cb298eb34a46438c9b18ea57cc41d86051aba162c1cb81a1071a15e42c381a3042a397c64792ff293612142618c9318f6143c64f84ad09ea1a641508ca9050a2dea694c83b2be618146ae858b034215e42c381a31b9e085c1168e5f1986370c6db92ff293612142618dbb0a1e34a46e384ad09ea048c52b4ce18d323382affcdc31b76)))) (q (q (ReplayFast.packedGroup 6 0x501c2494de580ea080a6f0c37b0521377621284c09ba7079413b4dcf884a158c2894dcb85ea0e726e3c2b52601370e12394909b7f1fbc1f64dbba81604cc35f85129b6f0f240db4db38f260cca6d7c3e10739368e123865a9b3f05542d381b49b3b160c2604d998486496a6cbd2b32b89364e1c8827a8d8b1b149dc4d8f859a433a6c5c3bb03ce35f612182749af31a4c34a85f29ae3115c8194c9f874e57c24c4c59f193d1fd63fa89888ef704043bd4d618b3257526acc5a929e9354e231947c807b00f49c9475f839e1d7a165c1cf059509060e682409aa30ebcafa4cf18b5233c2672c3d119c9353e1d981aa9a9b0114a494d4b8c2a57da69ac0432881349e1d8957c84db01441364d2588224e02417c06d105d21861ee88609a3f189414393e49a2f473c382870d0e16473263ac61318e9344e02c941c9a1f123ca1e4849810621220f8c05903e1340e1eb926724c2340a683c3dd2bad340e2d48cf1036a1bac0a8853699ff561412f4cfb8b5a15842e14cf787da4a3cafa4cf5a5f612f41394cf187ae1d1a676c3b30f2649b40d49517281533962d294d899bf16a49339261036a0c8c3a34cdb8b4216d266ac8330b69332e2cf85b48f0f026c01d8786998f0f449564cc38e9a4b82659c5b5195f4c3c3a34c9f8a824a1a64dc16507c20d1a649c2a1054a0274a834c8f874e53aa640c68104f131ee3438740866702c40d5433186660ddc198426f8c2209bc0f64c7580ae43624c3c48f27cd187e0d081a30c3d244603c80fa907735946b884591ad11fd664d8e4508b638b23bfc68101991de601192488c3f0744028802e8ba317dc20f42a99af200ce3fa82a9192617442bc809301061fd415485d10af2024c41d8c9300f601fc1cb8581071a161c30f82311c9a353c6898033191e0a9473e853d1d0a0a1c67f461f8c3e0aa22e8c5d11be608ac6c745d1846231d2154c2a9190100ce32a87f50726161c649863b10764c2430f8231044639346898d4f1b3e102403281050c2215e40498cdb0046004c019809b269207bc0f683010606093c69a86bd024a4fec13f80e10efe1e043bc875910021dd46c985d1130e022c2538e3308aa4bea30fc7f5107633546f48df31a4e08ac30f8d8f087e15e44038485198e1ddc019808a907720ec11982311bc120ee70c8df28feb1a641548c810fea20ec6fd822d1c3d20ee1548c7b0af232043fa80931076020c64f8caf1966244264fcc9f1bd132ce318860528f1244631282a918f615e464087f5122200cc049805d090a51ea488ccc7045a332a3faccaf0c621fd43028c7b0af2024c00981ef00ba0aa464084850b02161c34c92bb191e244422a83690dfe111c29a94891966085c6638de91bda40cc6f24cb39986370c6df90331b7532be65787f5855231ec2bc8c81012601fc03c869919e21fd467d821719ed1fd60498079071a01fc1cb829f090a1fd468b8ce4995f1a7c1548c81195e18d467a483b996620ec6d94cb3842e086c6f04caf98f615e4049801328c218140f78023055232041c68393195e0d2c659869f19e932ce1cb838d00f6081434c82a4995f074430283930b0e0c0c35e95728af301442bc4c7b855231ec657869f1b5d32be1118cae991f0e5c1c693fb2a7a4eb2645ce5f1b66363c1088c8a8017002c0ad49899a4a396a3d5c16d032d15e6308827103d90aa62bc8d5900ea0aa46ae8093196626222bcc2a91ac208546ae42a9832233b415493ad26520e5c1c6819f0c0a18d49db820706da1a643278579012e4c3415242a9830a06442c0858705521eac3028489191e505a3d5cced055210443d58cde855333b415492c3022e024a154cced192e0aa404b80950346340c04942a98c0a06142c08587032214d41cb838d07260aa2676c1850322023c038807500ee325c2c085870a6a0e5c1c683930c0a0aa634c92bb05520d446768d591a1e341c72a8e531c920a34194851f16b9343e6be819f1a7e343c68f8d498a3a0ca45fd4d3f851a4c845404ced8b020e5c1c682a90b0e14d46a68ced1a7e35246a88d530a360a345c14cb384e232ca692cd251c9934c600980470125340e9ab8681019533fe2908b8299bf38dc6f98d311b6532ee06b811899530e5c1c281a3019a03440288274930f117421f490f808e02623d5c1a10346261a2c5c5650ab6112a2bccd03023e024c4888385072e09e42428d030b1615e4263838d1ada1eac03a829f197612146548cc68f57024c0098385072e09e42428c810f56331c6fb8033095e282412e8d8f19fe50746f247ab9902024c0098385072e09e448787ab28c2337a681c911072e0e14049827900e201ec6814d438b5206da694c01301f5340e04980131a0657f46634d039902024c0098d031a52581ca30890e9a5337dc12e8d289a07320404980131a0636cc1088d299b1e51846494d0399021eac4874cff8bf611bc26b8cd9a84e107a651c07b01f52446651891119b133d670382171bb933c66fd82171ba5338693483ec99b30e5c1c6809300f60a84038819f024603da66acdf308d237a2669c08328fd333e3f383e8997f4eb429b4ca9941602e452a4ca392220e5c1c68093090a0a94651807500fe020c9fd811d195232ee50d82b1148532a62c085870a7a350c6f48e030a42297a651c39712220e341528485194604746548cfb1bf636cc1468a1a9947) (q (ReplayFast.packedGroup 6 0xf644d982af047e3bac571938b1c0e07cc3e04eeba6ae57124d9c2c916964a1c4d941b1acae1afc16483d5284e37dca3f96371dd60ec411f82af036221c4ab65637ac6e2b8ab2dd32b04bd51fe4d987a5110e51fab2bc6bf0592595ab2cc3dd24b944961149124ac7f1e6cb1f565797264d5ca1e5487a90e0d2a775d35728811f063e0828e9d973b8c76582291dd559562b8850eaca716142bb850ea84f509c55496518f22593e1ea964da4ce381ab12d6251d6a411410f9072ac9737dc6a15539a51e0fb2164c2c92c911d763ae90e52a723bfa3aec75d043e08ac864563d8c961a8ab17ceb5022241bab07c07100ea0a7aaa6d54d0f2155de0b4957685f70e4417d82749e070af41598b6a9dc33c0c895821121dd0bd61dd82f52c791d7676682131dc10b26b17960f0eba0e2c1fa867f07760b2439e564387760794b0f560fab061d729c5c5a907ae0b341a496450dd605449c5475dac1e590c3ae83db184958561d98332a6470854772475dac1e1d746124e9d876606a23aec36f2c860f643ae83dd1bca3a723aed64307ba0f641e1838b18d60eec3ae8b5f1552381c3cf87930766353cb2593228ebb590c1ee9614848309043ae564b81523202b0ad61506be4154084906eac2b58dcb0a5643ac865926b078c24ac8f1bbc603561387ae584aa49c3b32925590e1b7940d2c8559161668346ac87583cb178b6b056641a4b178752a9eb0ecca7a56418152541ab1fc87d0e6558f6134839cac5f0dbcb17477f8efe09cab1dc87124c23392831d0431f460a3483156398f3a1caa9c9cfc7192208bc6524fc7991a378c1198df49d3b07cc10295ad2b3618d474e8b5f06be1bc46fb8fc69d3b0acc6fb8e9c9f7b1b7c1874e9d9d3a4e4c1198fbcac6f1bc46ac5635872209cab17d60f2c5d58ce3a990b0ac6304447d3562f87760fe461254878c7e521ab16c6310df9559e1d981a90f36559a078c071013200540785615ac2a2a1ab15c14b0aae065a277c4ef0b1958a627b8786a713169c1eb8ce502aa4e22b13d627044e086c81556279d62083c7575625ac4a087410d8ebeac4b41241198eb0ac470f54a94561583ea5852b10d13b1de6089c86d54d981525362b0fc04704e5584e121829f257e035c34596131a8558761ee83f8ac3701d44365619854a0a7c31d961780ea4edab0ac35f2089584e9319272ac1f0f9c06c55f989ee1cba6c5c67b1b154ee62578730a5c756b4971820300fe14e2994c3a70e5d4c863a990789c071c0c6c449b394ee381c579464784860ef433f874305930c0c13a40d9857a03620acc6eb1ab1036606c83a507960fbc3f3879302b108d63758cf082b3571459e40d9857a583c1a995f9077a19fcb0a83f10fce1e4c06c824304ea0c0418187430b2e529c8328fdf20ae13e41d28e0281b30dac1a983bd0796584c1f887e50fce1fac3f4926724c21f543c987b50ed20e94991932119ca1bc40fa93291c0e54543a2833101b20b040e7812705921a3434781590f1608d418a86bf0e36191c9dc8333136508d61a981d9046a03fc0d55615abf219fcb07929706060d4c1f887e70f260e9413b80a90355584e1b3813307e21f9c3c99256ac1f0d9c82a560b85121d12994c7e507964ca2b04c14b06254e063f287e70fba1e4c3dd82c12bfa4e0412f560786d61eaaafcd5f918d5581634082768363036c0d85601a39e0ccaaffc0af1ead57f609981a88e8319f43a055fb874a0ccaafcc2bd0e5257de3a99068a6531bc499455f580a6143aaf8c07100f20652aeac189038156166df8888a8ff51fc589557da60e14e2ab9c7530d5155560b584470a7152fe67894bf036954f63c982bb0f45545e0ec83129cdb075c73652f5a4e64bd46a1550787e6353aa7ac73129b34acc6a75493a4da1e4c6a7873101521974a3554898ae25552a43c07b040d06c693387bf03621f72a3fd54b14ed381e2d48e06a8fb1a2c351547b99be36fa13ec16304f951e603880988f471f9c1f74115822a1e8aa20d5c514ed50f6ae28af2a84f5714589541d82ba54ea994c7d50f7e07d41ad9328a82706740cb80730131501e0549302a7cb0b043ee428986f60a2419653d387a606da93fc1a1059e49fa9e6c3b326ae06a29dec55d03353a160778e84a7273eecacd911ca70307641865357a566502a995c7bd0f2d4ca6a8a837b051d4c8e1998bf4a6430ccc5bf52fd83ca4d62961c4252bd54ab60e1809d1be54a1e676879ea4931b7c18851cfa51e0fba8e6c5951bb9436621284c4a19f0c4c6898512a06707d41ad911ca0130d745544fb387220e0c1cb88029d0b03b40174e81828200ba73ec2d10d7939e618783111cdf01540f64e6d859e00ba734c3bb24fe4a7c16885f2864b16542128d9d0a1906c614783250361397e72f87909cc70ec4ae292b30e61397e93381b69cb71f9c72ac7932b89394e052809d098539360a58dce9c930a8471482a49c8b014c24d4803a53e200c1ce4e3b87920f145544e37856a0aec5794e3380a2518270cc3c71c3138b69368c8e9c5301ec9db4e27a51e0fc270fd3231eae416c0818fa29c330f145af4e13821a3d5a707c2d10739381e06d81b69c070ccc62d47018bb217543804d939b260c526fdc39d253e091c2f94df79bee2e120f3c1e704ed37de06d8ad49be707040e1807901e937b602984368d6f1adc2f94de98936) (ReplayFast.packedGroup 6 0x48e63899238ac3b0054b0e5761802a004c079575f83de007c2ec82d88d6f4a2c35b858ca99b0eaca664de183ea0d7c6f09514aebb080c6f2807f03255d6e2cb850cae775ceca935759a4fa21cababc36d08015d560aa9486aea70d5c1ea9512ad7f0edc1ed96be8d970eac3654e0787aa381aba8c5af27315b061ef96c0ae9f5314ac6937b03e25d36a609678ae971b1c5e6574983b64102ba3d0412e8b5314ac6873cae87076c8165741851a44aa178c3a105e15cfe1d083a316095cf61d38730ae770eb4b855739a7ae1ac4b5253318c7a4cc2b7ec5d52df95cdeb888870ae6b08fc1d4837c8e670eb43994c7b877e31eab82c4e32e0957be01380212bdd5cce1df839cadbb0eacb6e52a5a54a1f9c1b183f0ae6304f47f3572f87565acc199572d87565a5cb56572b8856016ab94c6cd18e15c9e32e8276a9a30f34a6846b58d6a1b82b92d28f2de15c8e33f96950e795c863cc954aae3f0b541a4571d85860bba94cc3cb25311af627686bcae373d64837810f20a95c66aeb86feae2f41a4b8acfb10212429ab89c025002e0332b88d26724c24bd2b87c5a518cd5c361d096f0ae170b0ca8b5709856a41a2b83c2b52c030e94b0056df874a5b7ab82c5570a215c0e3c996acae035accb5656ffa5665852b7ec5d70d2d5a5e09e9696adf7011c06656f985a60d2ab7bc8710f220eac0d482e328155bd61ee96f3876e0ffaa8bc6f12a2d5b1eb6387e4ade30f2cb6d56ef8cfa1ceab76c7e52dd74984a9446cb8de21b2aaa2c2550fb91b2e1e88359058616a46788d5926c2221406b823d0fb2551414f46c38d861b2c2e956e9827a1b3417856e78c6617cab5ec6bf2d795b961c0834a84170f8410556e38d62577c37e56e187ba330a16fc2df04bd5b7e1e596dda54a1f9cb6dc36307d90ba61d982e8adb30e0c1fc56d782ca4f22a43c3d10dea4d7c6724763826a04e43b14c9babb60594a438c9aadab1844b6256d383f60a7ab68c2d307395b3e13a96cd80a25b2e30581eead93057ca9d56c7a4ce350ab62c04b03dd5b0e9a28d42ad83499c9308e7907224bd2b5fc2432562220c3cf92f4ad7b076417756bba5224aa4a9456b9ad3a09dab5bc65d09895ad6b358583263d5ace3cd96b190fa4a42174c79324da06a4174940aad5f18d471456ad875604f40d456ab878a0fb2958c3b30f2649b495852f587ae4bd26cfc3cf1b3d5aa63648eeaad4f1b1c77556a58baa1b82b51d2a72a955a869ac8272ad3f1e4c0d4569d80b25152b4dc6070dc15a66b4c8b9f06c22f82b4cc35706b62eb2b4bd2c705e158fe1d9963f1a9d5a5613c82752d270144a3b5691804e0064066568f8afa130ab46c051009e0c32b45c0d11ecd591e3789646ad13041c7595687ac161f92b42c3db19855a0e1ed874d2b391e0e1de87830e855a0615282a100f64c3266fc3d119be1e42b3fc5a907ae06d2b3ec3bd0db6165c3a1567b87ae337a6a1c3d71a850536215814d25cd59e62ca84c90b061452b3bd66500960c32b24c3b526a10366b24925d01b20f6cb244ef3843a3bcab3ad26702a206cab39c60b0c0e0c4ab38cd13098959be34580d7054559b62aa84e32cd71094973566983aa074c15047a1a2ce437412e8f7686571e841955667a4e649961eb85a924c957be07995eeaccb0c3471b81eca6e74dcc132566389c615542ca84250a19598693096610d1649cab30c3cf24ce49846a1965b01ae1f7411e82a4acbf37dc151565dac9a01fc14f565b87a216a467883270369383e3928e0eacaf013c0288312ac9b0a9414f964b8c764edab1bcebf1d62084c757561d802603d206cd64906de0362afec6b1257a1b7aa5fc8250a4552ce1d183ee936326c44da802ea87b38dca59830c9cf316a41eb8e78a84f21c4a754e79a4ce4984a5f4e37861a18541884daf859a36ba4d9ce372bfa2daa3dcc25506f91e0e18786111cf10b261d894ea83631bc406d8d5882271e0c08940d9a87a06c44d980d9059257f41de87b9284d51fe2cc947eabfb0ad41578b2081b350f406c8b6aa8ff19f43a147b9875e02bc11f87b92bfa51fab05d26119e150f64d983bd03621d3439e865d170a582c1d780af055e08fc995d5c504c74cac13149b3936650f43b6960b85922cf2a1ec2c91c6e0e94a1e87930fce51061e583ee8f730ebc3c887b9034a510412f55fd85820f543ee5517879a49843ea960b0fb951060999516936706c416489b318662dac59083b12b8a02bc157823f0f2e1e6c3de887d04be0764189814b29d230aa4d9c3b5288258740d883d513660abc11f95fd058208fc1d787dd0f225712afec0af28ff0ebc187831103b2596cafe49b3859226cc166947ea8830ed40d882c9172650f43c8879b24c221f4a748b8b02960c441668b5f2a9633945438d07171d509e16480d916414e2e93e83ee836306c4b245287a4fa502a7c2c4ab1a990c6e2ca84c0841716bc0bc81c483630ed4b0e81b1250e4e2c1da82c90e9a1d041fd83d901fa03441ea823f055e0ebc0578f59041657143c887bf051e5934554831b0fb9082e1ea80db1552510437887910fba0c6c18e8f751f0a082c7a8538ba50e57143c89267150e0f5cb2545258de613842a181550a494a1e16483b50e9a2bcc53b83d307f60f64a3f4df78c7e1bf20d8c3b52c3a06c23e0c3f3110d06c61da86bf2cae0f546fb81b1059a))) (q (ReplayFast.packedGroup 6 0x3fd2c37d02f208a084475a586d910649b4a85586ba39e495aadcc3cb0b4a56e4a20582bb05655a2c34c58f0a1944d62c185750a19243ec19890e9e1b44d476c8f0d041e3bb289ad135044e086c86a5135a1ee084489a58298b4260a2c33c5950a1961961dc873cb0c71d3c39f526f8b1e154c93758618b664b44a0556b7906a1e4c9368d4f2a1602a4b5b56c7ad8e0fc2c2fc3a719b65ed441a883d24da1fbc994870907d95426166836b2a1161764339328b0b70edc81b585987721d343a058578c66112ac2ac5b9262e5bc2a48c363107d19ce3399490adb70e84b6d58538b3e151c2da5579a5221b3cabc5851875606a2c27c07b2c1961361eb81b88a4f1bbc293581187aa5ed2a58c20504061754a5856d786da5b5a292c5a70a495c3e1d29810a83b1684b874cfb8286507235ec58f19f50b5e16b86bcb0970e5c154865d070a09e201bc0372069324eb348c9299ff0ea467f487f8b4a21fa9b0c3d126c14ff603493fc8b97115c2e553c3880e4f0aa9cc3d116ad448e1d295389dab3b5489153118b424c442da4f179e2e11b479e5849861e506c186584787621cbac22c3af0355610e3c997fcb0830dfc1a55811875e6042c1fcce5153960f600e801301a560eeaf28b08b0730e941e59539aa7206aaa32c14128c94c8e77d821122413c16991912d042e3c12991c22d2645447e77b911f0436457ac1bc613086d60d62838310af0f036cbc352b3a5664c7292fcced1a9e0e4492f4cb38b460f5c6594a1f943e27b29e9c0db27a560ce00e801301954bb697685b6afab19042f956898b461e443c99267106a06dc08485b69bdb12fc6f65631868a14ca74dd6892faa58c474d424d849a196ac18c3a5263560be2c185750a2160b61de8742b0575e8c4435829995e16da7c9c6671f25609e2d09568b04b12c482b58238b420f2c98d5821a62e0fc2c0fc4b11eb9607610682231dcd606e1ea92f0afa70744be952fd877609d497e8278b0330ac441f58178ac61262c0ac75d1b9637d4646821f1b694e4e1e592f09f8f4e4c7e3581387220b34724581187662c8abfdced52ff5603eaf289f0b01b08ac816414589ce0512c05ceb320be087c821535585a24d52c04c47523c936be0cf8daeb00f19fcb3e5393a72608b41188e1ab00b33b441a58038ede350ac00c4150bda178c37e853cafff02a4bfec3a503555f4e0ea8274af1b5e3415e97d2aff7458c77e822721c551061d39440aff3184434457f7a93e1312a32c4eb28c95fd6acd886d291d5fce1a98198afe305b4b2257ef84b2095c7c957ed89a613442a68c36afd713b4924475ba5f610bc3ad861306255fa6303860b061d5f9e3048434afcb579454e4d9380b2364abf1c5470a9a2b6217dc3bb05f533de1d78cf6afc30ef4af38742af6b16846594e13af6a384a891d0e32246084477e50d18b321302277c2cf09dd382e2ec8e0a89df0e5416884ee9dab4344774820d1da94346111821721a15f7e1d2960291335f7c44c82ad11295f7e15d82b511c9304e2a88c12afbb03140174145859e0512bedc5dd0bd61a22becc611296d51961679464943f284c6cf8a1eafaf5a3406657d5ad1204140848ebaafa727ac15b978ca6ab1b549aa57d19a26143c185850c981b134460657cf87760c426fdc3bb1bf55f3636a85109d03013c74057cb8f263542be4d205244e11a479757c7af0a327abe2c60f085d37b63078decaf870b3c18a578586ce5e12bcad7792f293d3e7d2906f02063d62083cf4f020e3d7407f8eba820f040c0838e94af8301dcbdfc04b01314bb697681b49e9f3e9c7a7810d1d355a267d1968920b5571e2d195c703695ef605797b8af770f2493557b9817227dabdbc04b28f1372e17e8dcaa1eb2c24ae98a32a1a70654180819a9d97434cbdb90f5042608ac76557b7a1a608cc10e8ecaa1eb3b3c10f90caa1a7434c87a820f044e3b2a87ad13304223c2a869d0f521a6086c76b4d938776014c02b8d92af6b5ed47ae810b1d755ed608781111d29384e82d8e131d655ece2a3854d18515ec6167814102615ebe0b3855d0a695eb612d8cb6af5701e403d9644af53083c81657738aa2285a50ad77314295e9e2698c3caf4b01dc090504d850e0a0c82657a3903a16dabb7c54d0aa2293a50ad76f15ce0ae450a5773857a5dcabd0c5e10baa1b7a7dec1d103ae3ef2bcfc64d086d5e7603c807103315e6e2a68adca7170e9c9c59328af3319243905797af320af4bcb579993da0ac44f95797856629f27dec5ef0bba3ef2bcaca7d055629b23b5cc8f074e1daabc9d79314ce0ad44f55793855a0aec4f64f7f9efe097487157918b460f24bc7c5b725da06dabc6ca6d057227cabc5c55115595e2667081b6af0f0f4cb08578586be2a72bc1c35d14d54c061e39301296629e2bc0c4d309a22db2bbfc5510a9a3042bbec3cd2a295dee2a68ac8aef30ac415b8a66ab93168c1e495c8aeef0c4435892499c6e4922bbac81d0b715dce15882b713fd5dc61d183a714215dbe15982ab14094bd6930926704860f7c97a576d803e004c0a7576b9aa24a3ca59483f879620fca9457698bda176c3724291855608fc148551386ae544abb3cd132b1a5d969bd84c4ae4f0ecc3c9926d1a9e1cc40549726ae5b1b34b96576385865cd2ba5c6150dc14b3e35886e10baa4b3ab94d74b2e522f52ba5c6c92e95) (q (ReplayFast.packedGroup 6 0x341472088011a3e379a720c0690e4a10fc21e861b0c52146437d8e409a3f216468f8e3d0d3a390a706cde7045e08c410c8e0d192a36f403a93ad2559594e04c94998322124a99cc06926b94ab671f8e409d271c9c39281d10af218447258cdc9d13043c003486f9cf621bc85e4e4b8c9617ca718c03f3115388e2bc869f19d534e625584ad1a7215e465c4e21994e08c46fc4d7f9afe38d2697c7250c7e34ba6bfcd350fe64cbc6bf863f23ae37326bfc7250df61bf428c833d269e3732310c6150c4134fe02a94989a233a243828e929a1b34b4a558e008c431c9439194ab0c4132066ef82171c111886b2986de810711543108c8125f6020c679ccf308c611747174cf3993a115c64a40838c42115464092fb01063264c478e2a990333cc310808307320e1c2bf838f1a12344c76186350c5e3204a7f82a1255a03dc6b58399071e0a846868c9d195632346448c79050a5fd2686c4631add34262c48577098615e42604c818b1215dc6408d13098532061cc8387190133ce6bb80830c424ce464e84691c8d1886041804b0c425b2cb4e8cf32f7e393a679c6212d3a012cb6580832f7e392a310c0831a125efc1c783990c4201c403a829f00e6008c6ad8cf31a7e34f2684c455070e0e54a4f814b1a1234346f7845f1be206447114d0d8c4201d420b84550c2e3b0c6848d11293e01c40398d7f1a1934466e2845f1b9206447184d0d88aa0e3c1cc829f0afe07141ca8cef1a1a117c2308d111aee064495d85570c5e0d1c7104d7f88aa188468992fb1afe0e3c1cc807100ea0a7c14197f514360af410a8b6506de3852684c4550106188468992fb1afe0e3c1cc807100ea0a7c7238d091b8237ac14197f58212286a6bfc399070e53fa69fc38f0afe07143938725072a16140e88d770c1617cc318862f06a214f469f8d7e9c630e1c1ca8dc91b7a0634711d395062138867108cf9042a3402710ce211b72376c6ea852106460a1c5ae4e219a7e085471046218096020c711840f0bb6178c0f78455070e0e5471897bf0c424e447278e4b9c6a115c72e4e23870e0e547118e4b31465a72711c45500960264711802501060e1c1ca81d11c6206340c897f52ab250f40f457f5809611540418589073202647118e310322061c1c780a701ca6204bfa98851ace115c6b558859bde385410a8dc49c47012c1ca858503a200bc7118e4b88aa012c04c808307320e1cc528e319c62621472584571cb1621623584591c8d38c67158e2f08be38c2c40c399070e07a40f7861104f1388e0c3818d0261020e0418e2331225f54c53988503224a04c4058a788aa388cc4897c107320e1cc52cd1329fe4beac51d3950c41388e04196e71c4638d4c50d6e703a2185c362989f9b9a626e10b8df49c47020c23d847d31363b0cc4f870d0e0a388cc498e66b13f15fc20881d10aee1c9c2c4839b0c2e4cc4735589b8e4a38c471f989b1c8138fe38687051c1a624c71f589183a2020c64a86170afe10442bb87270b120e6c9988cb12dce329464e8455293e11dc65087b18a0e1c146564083afaa020c23687b098ff322410c8c8c8f6307443628def04323712310c18d051b06441884083afaa11c423a84550c2a18442ea85f7080e0c5ca37805d0102020c03b8c7f191232846538cad18f21884c488cab0ca20a342e9989d1961174e0e586ad0652174c3d881f8afab35dcb73c1d10c165b9a362c7270e4a1044bea4669909a1b14334452f8e4a14bac4ec725313718f429586fab1331c1485e58938e4a1c8cc49589780fa03d2c4ad2ad1c25624e181974ab1231c9c1cc838f0c7252d414f8696b11f11bc72356e78e4e1c9420896e6b11b1c9c2c4839b0afe15dc7208e2b08224cc2c44c7131ccd50b630b87250e466222711c7230e0a50b471185072f4160d6c1a949eb11712c420f58898a0e1b7ac43c6ef16b9254e3778952ac5b1c94b165885b10a38c42368e58b10b11c423b8e2eb10739ac3868e14b10339043868e0cb0c7389466c57bfaf7e11842368e2aaf7f391c22d8e2e99b3336470b57ad8b821c0aa16c70d0e16385a7b7c5d50df53b0e393872503a2103c30b85f29c4b1c5c3858e2499b31c3473b44dd895617ec66c84dc9d430ee4c314e9584b23dba65bc0752f7d2686309926e90af01b429084428003115c25585fb087e000420f40319d66182c01894851d6100c634e8ec3050a182c34f8ec11d7600c475c82fd8c66193a018c6510c4e01bc348885710ba2134402843f042a115c22f8eb51d6e3af401892fb293e093c25385070cd617e476240319a963b146898eb729363a8427c8e33297a3a54256946100263acc70981231342096c76082b7285a0da417e820300623ac24d0ccb713422832a16ca45148226862ca942d0a290bf6a5e82fd07b62682018cd131d6e38cc74a84ad28c200c46a58ec50bfe526c75084f908461fdc42797ad1d863a5475993e31d821a7c76457ad9a263adc75982191d7e38cc74a81230d323b0426297acb0ff58dc115821f2055617e1e5985eb0fb153466d587b8d021a92c3cc3c90b464c6abc7c5a32f1d61de3f387ed262b1e4c936881d262a502ab55c35d2d5518062d683dd0381078e020860103c55a4e1819692b0eb0e4c1c68346ac43588410d820f1dbd61ce107912aa69f18b49a74851896200fc42893e2b0e340d48e28ff585d6) (ReplayFast.packedGroup 6 0x2174bfa8109050627e452f81551a81217667c8cef06523482426cb59056628e2409c38f072a0d446f88db51c0a35246a248058cba186c351466b807e5a7402c840f072a16140e8866a900300fc68984832f82031c97d466b80e2045c04e930d25fe09f474081308c3700fc689865d07320e1c13c80651d86186c02c80830afe0e3c1ca96e70c5e18c431a866b091e343ca4f80c701325edc039939b038a0d44386cc4117ce4e2455e466b993232346558c890ca20a149d891d68c4315fc2bb97ac8b9f34fc288439b810e0e641cd838f1f8e08c4c0a45cd9ac636143868d7680cb00fc32e8ec300ca173431a86a28b9b356c10b8d5e80cb00fc761862f0c76019219ec6310d4500fe2e696e71aee07442e685cf0d8a185498396e7007e021c1188e011f8e0cf499e45cf807e1734b738065b13e087c1188db480bb085c6e6403f80ba342401f80830e4e1c940e880650c165b9c71585cf1ca212ac68f45cf807e5b9c34f8e5680cb17340e885cf0cd6019465386110d8a31fa20fc2191911019601f81d1083e20042088d090e4a074431088050e221c2c7468e9100ca18f4aba480588221c9c2c4839b0afe15dc0e88e731cea184438293311ced200602e8d0901060e3c1ca8487250220144008187260e12b469e8be51ab60ca46c248019af615e465e466b8b9e104402e8d0901061c9c1cc8725071e074473d8e35194a15e43088cdd0d8a17cc6fa84ad1b9a18e40878e7f05420a145b680971431173e2e78d771ace0e3c1ca866b260e2004402d281030e06441a548018cd620040e886c50c2a3602400c66b00ee190422988010e2237c41178e16900315fc2c292d5197d19ae02e84ab0cba104468480830e4e1c940e886a30c7217cc30a866b1bb220043888dc8900337642bb8585090e06346958515286519ae10c821d1c02378c38881911be1173e2e784110e4e1c940e88ca5195618e42f98615195a174638287111962627465045cf8cba51f22e6c03f1ad5172e10c8d5a883f38e43088e3f3119017601f8e472dce397402e803f1c8e5b9c72e84110e4e16241cd857f0aee074430a93313126620a032c7270e465fe202ece670e0a1c44735989d1cb100fe6b7805d1a12020c393872503a200fc20f860b0c5e17cc00d94610d32006c1cc83870d3a09e42e684ab1c12172c691885b1902019465a45cd8d3a3a3a20fc05d083e12ac25685cd1cf615e466e45cd807e017420f84ad0b9a15e434d8cea8b9b017420f84ab1bf2388411782191c3a3744a018403217a1c14746441f807e107c21fc69b1b11107e20f803f00ba10e4041843f1cf637d466e85cb1a2a216c6e68217042a329470d811729325eda2e5c5fb00d2042426b85cb10262044001884d25ae4cbc3be800101c2173c155866a887f00fc20f805d1a12020c39185f70b9a10fc99c8c570ffe200496b88150ba2106c26b804302121b1c686443f887e33f4118822f18f23404a0184031a421c1468e45cd8872216c2e6805110ba36d4118822f191220146dc485d80a210e410f8219043a32346f1880580e2045cb2945cd99920864662441f807e017420f88050b9a020c3928df91bea33f42fd8e3110b61fcc6da932f043e08749a78c8d1bc614642019313267d201620f805d0b9a00fc041810f12261c9473d8d150bf638c442d87f31b9a4cbc9a785190dde4c4c743441f807e1a6c6848611007e107c6ef8805043e626a402cddf1c12086465280830432085470d84031a7e3a0c6888d371afe3a1a2e6c069020635c221fcd1519fa086467c441f8e4a2694699403f80ba34243938723007e107c74585790c221a24671824f1d1237f220fc05d0956197468486a301061c9c39281d10c16347a032c11726b100fe684805d0872019404187270e4a15dc391858503a210fc2bc86110d12093c3538805007e55d44c689a5092e12b4664822f199a34fc20185151a72339c27c89c2807f01742bc8d090e4e1c8c3088689049e20142f1803f095a332411782310432333463b8cc5080618fc673870519d100fe02e85791a121c9c39186110d12093c40285f70872020c61a8497007e012c20f81ef25ae1732402ccdd1d1237d201fc6110af2010c01f8cb91d26332469f822f19991736041838f0e46204c26a85b124ba1d4a21fcd0900ba1a8c032c62501061c9c39281d10c1601942f98779134a12ac2568e23087e081c13f85cd08761464377852f21791736255801b03de020c39287230ffe200496b88590d2217344028e8d29561b7ca2e8d38900b1c8c4e980831a6a1b1c69c814b138510fe6fc8399071e374415082851229019631a860b01061c9c1cc8725071e07443258d1f095612b47118dd11bf20a841428b6e80bb383471a805d1c721a7c721405d9c9638f43128d051c1a38d43058e2f1a12020c393872503a2347c72084af10ba3344402809d23ae10fc6de805d00ca01b431a8e29192a351c08b816501e5392e682865d1c1a38d4305872707321c941c381d10c5e17cc00d81ed04f2383471a860b03a21c94393862f0be6006c0f781ed10b636f468483991bce085c64a811725f939067068e350c16342404187270e4a074468f8de71c82186c31786351c7a36f432893ae9c831c9c39287230be61de44e9865f1c861a7471e86250d2209fc142960d1b79347e61a89a51c9534167068e350106))))) (q (q (q (ReplayFast.packedGroup 6 0x422a4d5c4550bc6176c327493b805a11542f185db0c9e1044207893b20f61184840493b88ae11b484749158822103c8448457213122ce4598f1308be3c52459c46b08b23c8a458d2b31aa11ff61b597f089e707340e7837c805b1ff433b84f313b222cc01687292ace27642ed85ed09f21b7c85144f3805a13cc426cd6d1ade26c485344f3931a13cc402c411081e2012279c4f3003600a45f280cd0ffa00b44d588b101623d72279c5ed0e521ff42ed86df116613cc36390ac8ffb1ff433b891513191ff633b87fd1399201604b84948cef00b44c68805109a19dc20796b6909b22cc42688350f2649b46a784b12a152136016898d100b16dc2ce85a30b3e104420a88d52f5e272233bc02d131a19dc459898d081e20d440289ab0ac62132407c0b1101d22ce016831a8cef16dc2ce8411082a16dca7b85a3135e5ebc468431b881e41f2016c98d0cee0c6c016840f116624ec4ec8d67211235944d8c5bd0b764a2a49dc02d063624562af89cc91671ca42ed85ed09e21b7c20786c721090c6e016853f063621bc41a855d11650c6e0168915106a219418d89b0922b00b4207879324da353ca8580a90cba1314a7489b48cef26340168813122a24ec33b89b1106a49b4a85840f0f26353c054865d098a26d62b189aa936314fc4598555138524ee016855f17ca26aa33bc9d9136a165433b4915931a201441a886506370c6c016855d0d8e00b429f8411081e22cc63b89e1092e19143778718916724542da431b8aca00b6208840f092a00b404b831a90bb0f2c1f6431b8bda1ca42ed87fd0dbe2f94207831b10ba229c3638813210921763fe831b0bda1ca42ed86df0766103c36394eb10f60fcc6a7810f22ee13cc8ca431b803600a45f280cd081e22c44d580b110263d6a016c40f0822217424a87290bb600b4011801b0bda00a463b89d9063626c44098097116624ec06680b101b21b243708f8e98ef5c0404b893a97cb164433b493b9166036449d49d7895e420a42ec40f0b42217441a879324da21344378d4f2816542c054865d098a1b1c4d549158b3e2722489c54713ad21762da885d0a9a270a437c3b30f2649b49dc8d4e90bb0c6c208840f092a26942688097115921363c9926d1b763a72409c4ad095653d2402c79324da3a7427c940a8ffb103c20a858f0ffa143c400c6bf02664f323fec40f082a61a233bc413081e19dc261865d0f6302a4a7a44f389e613d49e6431b8826103c20a85950a1a0c6c26186bf0cba02a4b1f470d9e0a447a382c47908ce476a211c4f908450ce60238e44866b0ce419a46c589c65954a8c466b80c21ff230dc5ad0b85185e36d95088ba353e4b8c45cf8bf638c2146c28d2152426c230908c8a37146c7fe851f212d146e28e851b200913de27b8fe109e63f9a27bc4f709ea42122e6c50f2a821442284c5090b9a4ae483945cda56e08bc38790668a1342a482e822f20e1108684e822920dd107e97d80c71a250a36146909d08ca422a146c47708be423a0e2c58f0b81020e041905f04524152041c225044241ca032c45727423e1202ec045084100fe2c98ea0806300c402e8e59007e3b0cb4e80831c2a0c0c73387110e0e0192041c70f0e2e019673586311cb900c6018805d00ca3972018c031007e5a741c3839509164e8cc1a40658062017470a9889285a00fa018c05d007e3b0cb4e8303006218fc99d803f1d8600c431a805d1cb900c602e803f1d86344c6f78dc500ca3974317848b25f61a043528191042e00c2032c06500ba00fc735969d06061c147334065807e3b0c318805d1bde371410c8e5c80bb00fcb4e8387072a01740328083272a14241464083810600fc76181c5083e18fc1cdc39b1b6a08746f1441f81060714712808319b20716032805d007e185c2bb85850806173a032c03f294e185c02e933300ca344c0e286811ce5071601f8617294e020c0328d130e4a1c8c36f81c4873708641178db8838b1c443408e8c8107017401f8083091e35da041c05d2faa019401f8ec32d3a344c97d949f0106052c1c3857f072a16141889395038a18c4299868110de38743878e72838b386c6fa8e71042a373431f870f1d0d020e01f949f25f6017430b8585080634fc0c893e880bb00fc02e8083038a628401f8ec31c9e18d46f582171b810716041805d038a08c46f541c5807e5a7404181d10c2e1b14322839a810700fcb4e80830606017464c8cad2dce1744652408380ba00fc30b81d101063264b7386c518fe3292041c05d007e020cc508deb045a3842041c6451f8d017601f8ec300ba18d47e3803f2d3a0c0c02e8ec30c7e18d46bb933f046210e401f805d1d8618fc31a80651a26329c6528cb10d024beca5387b109310176032803f1d86020c0e2841f00ba37e46fa85790c5e33246a98dfc80bb020c01f8ec3038a107c2e6862f00b9173603282171ba237542bc8d531989107e1cc838f191a3224652862f054232ac142864b16dd071663f8645007e0e6cb4e406580ca186c0e28ca5191a107c30d803f0cba185c20787270e4a4d2435141c58c3600fc689865d07320e1c13c8ec31002201431d81c51c9e37ac10c8dc0838b00fc76188050c6e18ec689865d07320e1c13c88010c36020c33581c5018e025c97d41c5838a06142e641c5871e0e6414f857f072a16140e2853d06a21c342468813109a) (q (ReplayFast.packedGroup 6 0x1e4c41985e30bda1bec1d28e2324ae06ac1f7835302660d2ca47819703260b041c097690ace025c3ee874304a219f433f868880370c6c4e68d3f12e2006c2ed85ed0796244c3a986df2f6a43143848e2290a325c41e5891310a10c6e721802d13be0c6c4ce48058aba2012723c0eb2bb539161668e78901b206c4064e438aca32524b8c01b12e13906363887e9c7f0d4c42e4cb9a4ce498492a8cb92ad138d61f194c89c4b57249bc82872621388e66d883d0fde21761d2885c9c430ecc0d64cc981ae33226f8c373035526f61ec89bc9b933efcba091a09a3f0f6c95f484d8a9a579200dc01b109933268269062995b16846564413994a558a00dc01b082619fc3a686a4937b0da4a4748939caa20d242fc85f11260884112820d2265224e449820f224926be2ed85ed081e3322489c54d122526960578f6692a703cc15149318a8e574a453d2910a8e540244bc5a32ba5215e364986090a3254cbda45f18322061429c45e9906a336a00dc01b30b2213205dd6e5206d006e00d85e30bb6193c05d402984ba095c8c540238b42574a00dc0230176006c01480d30be22012011c5e90e9a006c01185db03da40d400d802901a63e548c782570d1326bc44b45e9803600a4069802308aa229c05d8491297240d449885e90bb61a2442b88509263178c2ed84110bda103c0c2836d06de062c37e86e10a2614e4498895324752146209840f23823e1c8b091c3235217f442848578bd2176c344840f134a08847be885722e12696110918a914f008c453801b0052034c70945fb8bf6214247dc293066917c62488122804726f44e680231c4622b2011c0230176124471a81228177104c2f485db0d4e1a8c3a68688804711544de89cd0822006c2078029092602ec1dc85f10e9a034c08f8023005253741ff83dd01f502ee2f485db0d12103c2088495092652e422a89bd139a17c471889a50bc6008c8c9910b11f6076c106892b0176452a2f8c5f10bd2176c2f68d1f09a222b24e9c7670e6126964e989a50cce23ea4dec751137936ce1cc8df0937b325401180291b9226f4a8d96f501f610040c88120937b26f42c985db082616442f48db29b9326f42c88029003603342c98dc9004600a4a8d80f51c3e22b26e4c4130bd2176c6d9c6890d4926f62e285ab109a56942f185ed0df6254c863498d86da21a24b4d035303a4c8a471d2a92639104e20989cd116f32542b2831b1319228e86590dd042e3b3a449d11d04264592209c68b1c4a4e4c34584131c4a238c44988a312d2168497885b706e636ca451d3931145229e014801b019a22dc45385e90bb6225c34480b91f25224e2f485e30d2e224c1ee88e31c4a104c2f485db2d0a26f434d96f30d1126f6014801b019a00b44de489391c63894209868b1125238e3458e25082638fc71085e90bc6006c01492f107ae238c34b8d6f01d6047c0908dc901a538fe710874d1c4a429a710ce250b4238842db4e3d86da503271ac01b0052034a712c4130bd2178c7128e350d2e38f40758d629c6b104c71a8e3d934a13344c64e359c4a1a2c71888d507ae4c42718c53f1009389645684131c4713444d24e218d1620cc9308749079625c270ed0ef222e086486d4e1b81ae599a41dc0eb1075104e209884c9c2f02a408f49b1895a12ac7b04931926226c24dec40f1c1a26f270ac0d7023537261db8d6d1b9119de33b899c9c230f1c1f74e0da0fa607c84f49538de2254a6f8c03104e9375605481a69b932784104940c9b77573c6a84db9875e096c0d54db39b6620d2468c03107320e1c13a48938b424bc42db837307ae20d44498db311a135fe1d298789afb0b34b324d71856e52ca6b4d31707d93596be588349ac7025c0904d538b4623526a4d11b234608348ae4d4786d20ff2471c02d11c5351605498449a8300c4a2b4d3f882216bc0b395e1300134f636692889a730efca814d3783521e4c3f3885c9a57076c15b90dc882716642094d23ad5a54d427f4d2189ee3f9268ec5971a2b1d3433f95a29a2319fc6be4d0d8e9a1fc2684d27d2c0533ae1e58cea9a0b0ca48dc4d01877a0c4267ec45d1d7d33e63638cd899df3ad4835845d20d933ae1d096ed2de133a616183592ea9339e3778ce3a54e33c266ed0eb21ae085c76d4cd9874e4a32666c5af2f5d33262898cbf0dc1331604b819c997f103c20a8cbd8b2e143a498c6c71261257eab1895e8e7b0efc33f873c92631b244984cb982a232d637585389963589cc374cad89a216da655c3d92de5329698785b28827104c20795c099430d9cc0c4c958b8e1d2c42649df8b261c8c209841513bd322637789c893bf067c4ef4c818a363ffa63fc5ab0a6931e61ee80d498ef4604870825d1ef52f961c5827293c30f6c99b45bf8b2616ac2df49df8b5a16324ecc3e32bad215e12e8856936b08548a348f584ae3e5a42bc4b111e918a631488569363277c366893e8f5f103c20a975a88871ebc22149af816223d24d5d07f211a117475e49158b460f3c976484d805a274a41dc3e303850c6e208840f063626ac48a883b1ad2115c42649ab882235ac22d89ab1aed245648a8413082a24ec2dd85bd0b1924ee20889ab0519245618d84112132245422c884d21610c6e18d8411081e359c844907b1aca117c4d8907e805b103c49d907d005a24ec4d589af08b642724d7c93b0822) (ReplayFast.packedGroup 6 0x35ae2d6827d01ce06fa6b3c60725bd357ea948d5b8f3221726abc0af2655354e1d3954707dd34fe1d280af2a7a611233bc24325d20a7c94e867704e534de1d28d369a7704cc3c98e9c9a670544697d26724a934b63c9926d2505348e1de873e99e70f2cbda4cd7827a348a668c323063e44a2190d01b0642403a660c095011e00ba027c46109aa4d0c9ae401b813a013c00d4cbf9a265f642624ca78626344cb3c4c9d8576389cae2405d8c0613d402e4c9980fa113218ec127063a0b2c3c5815a992b21c443d926707e606dc3c3ce9d0f0e353a649c5910b89195e0af8169116d028632b80a10949006e00d92709923006c6fd4c8d80365f82644c01b1cd9321600d8e8084fb006c13e4b3180363a124f3c01b1cd1200e00d880293bf006c7d949d38036324a4e6c01b2ae9272600d8d7882ef006c0bb49c380364baa336c01b0cd926be00d95cc8cdf006c33748b38036579a422c01b2ab11c1600d93528daf006c36b45f3803617ca017c01b005d0436257810d09ad188603b9408873722cc2398704819f033c31088450735257e2d089d2908b21143108645019e3f1a422cd89019e21143108031070e0e3c1ca89af07f21c0c0c6830d0ac2257a4d7d2f31ad611846b74995809a10c24b8c86d0696080a422c9710c42033c4ca87250afe16144229862932b4bcc4b84993a55233c24b8c0cf07361882425d4c70a69210e371936b0a1d2106a3c84da8ff715845174621819e18843fd80311bc636441138c8c8ff700c43fd8c91044232123fdc031044608b46ca46219b12033c6bb8621030e1fea310cd89019e0e3c1c383f90c420e3c3918d89019e0e1c1fc8753108218240268561086921066c493e7108618c431a884090873624067838f070e0fe49f387230e4a1d4c1ca88430696156c37d4843ac5a585c420c3990d3a1a7c018838704ea265442089af00c91fee1c7838707f21882032c0651bd51d5e31a9616819f033c6af45f5844a08346e640cf819e35dc11280311aad033e00d8d8900621c9c1cc85890e4a0e1c2bb897103a618d469785f30d3e4e442fa86090d3a09d426089930ff61d5c6b38d7b0062355c12c8b25044612ac2588c9d019e335a3abc5770b1213043ab8e2f1c72210c06789c3095e3342421ccf325e638aa3abc01b0aee162426087250e4e074c2f985f51a5e210c7308e671cd61ab47328031206a072420386510c461d5c42593e319ae088c0678c9c9087115c23789c9194e210c72849c98956270c9798c98938700c42bb85850316033c28a89c304b2096c66049c380620e541c383150e462cc459b8d3b15f91fee0188def1b2237f46fc8de71c0238140e480450ca212ac20386230d5a20ac3fd8f85084611bc696818b1919264e00d8d8912e218d434f85770b121c9439381d30be6182426092f3138637bc6f589931bf2379c2558c34938725c431a8d8907321a741c782a5040a583403a8031070e1a7c13a8121206e28524d7c5770b1213041ca838f06a208346e28ddb1ba236f412c84ab0de22c2a032cdb51bde37e40328de6908300c41cc838704ea0e3c15084090e4636446d48d8d1b4a36b431281cb050a19445768b870d221bb43328840933b00c46da8d91042232324cacdc10062366c1068dea9327379c22b8dee92e300c46ab8d5b041a357a4afc7230dc636044a5d5b52a0a2ee249fc3c9074a06ac3c996890f4524ee6e392691c0d24ae00d83df04860b3414a927f0346612cb46802f2f565b4a46ac39107060c32466c0591a2651aca2a48b7803602fcbee4805b04a3d5a33bc01b0c2234ca30fc01b0c3e024a208cc1f178233ac62e440f989a150c6244405b016101475f82172091101611882191d610dd61ba83ec803722dc4e6801b12e210446a9840f100a101429f893b119a153465c89930f2219dc4d7888b8266495a202c93f0dd623544b888b7139a24ac1e595c702a21bc420288ad1295101640288d512e222dc4e695c90796571c00d8d530b6a20d43c980672622146420283a524ae06ac98c81250076026c143815b1116504233bc805081e22dc4e68557029624ec65f8676927f25c41e588b72f6a2732495c92b116e27344b8893786c6388a46ac01b11a9244e1d09854915b0daca3a480592e222dc4e6801b1aa63224ab48887103a201466588b70a8e2732402c8b7139a25c420783cb132a1544bda44158a8e5ed2207c971079622dc4e6840f082a38c464497b4882b006c45b89cd1aa625c44e488ad0f3255aa207c8b7139a25c400d8d530822103c2ae8805092a1054ab488890fde22b64b888ad118b0d9c428c2bd07e1105600d88b7139a354c4b88411081e105437585390a6605b40bf857110a2143c65c89c3106661f2428c01b0de22312344c13325c900b6290908c8037006c01689cd0ac23252016c971005a0e943448cdb106620f493087ef10a2257c71198272de20f840b283530dd6523c49f485192e21a2400d8cdb106a1e4c92b8133197e155c4e48723033e006c2cb928b0b3a25c434487af99b620cc930956a8d1314fc49d801b033e25c41d2802d0a8e1a2439185970f5e32fc94586db026616bc49b972524ad1a26208841513ce333433b45ed8fde178e1d296aa8bb70f840b2831b86d6523a00dc31b139a34fc00d885107c249d40b28571139a21444b883cb1226336c41e87ef106a))) (q (ReplayFast.packedGroup 6 0x16262ee85ef07ee1ca4370802107b2179437e803f07b607442c488e51212076c37891188b1317742f787290dc2074c0fa86f122b50fde01083db07b20f741fb88b9117a230445d81d303a20aac0fa81db21911616378835905865cd43eb951487ef16a401f802107b60f641e183f711ca242448583a90586076c1ab82ef0f964984a6a890a87ef16a401083d90b1224841fb85848b1317bc01083d90bca1bf41e1858911d21bc415590668b1316a4a89458583a223ac25fc1db055643ba1fbc02107b20f0ca89874d12b501963458dc9050e0a147dc403f8d7e00841bf84bf007e23a436688ff0b2e1d3439f403f897e008435f803f07b60f641ee83c306fe0fdc3a6873f0b2e16840328921125e1bc42a697b480cb0ea4366891700ca25321fbc8dd12ae24741fb8938897f00841ed83d907ba381425f85850cba0f641ee8927133a16a4c3694d68b0b0f741ec83db0b0a162449284bf0bd627a4482899d8d9224822f5c5eb0bca1d4434b86a4924f1b2445e49058aa257922c2ce2b0b2a163c4f48585127a256c48f85a10beb0ea403245858bde179437e85848b1338ac35f8589084a37742b191348b1317bc2f286fd097e16162c28667217a1b2437889208b0b1b2449344bf927a237c4ad891f07ef0ea42d48065847e4d82010c0210e46273c01080650bba17bc39186e107ee0e1c1ff85f50d920ec471580cf0b1215dc2c281d1097e24144ce8da4897f5f6c25f931e920b1b243918e2b019e16242bb8905133b199c6ee8926920b074c6fc820d1ba112fe0e981d50cba5f6c34d8731097e0a84438850d121249842aa9623126517d60e88dab1c020964746869f044a3a0a1fbc1d100ca17742f780210e461b847028dab1c02074c1068dd880cb00841c383f907ee0da403245cb8de2256a032c0210bde179437e81d303a201942e58ddf041a36c22e5c1d303aa074434e869f0542172c6d48d8d1b5a0a14378890a8b97074c1068ddb1ba21bc412c88ea80cb17942ee864f03a607446c8899d1c124f14244869f00c90fde010809383a607440498df51b22084c6da409383a607442e585f51b41008600c81d50042075c01383f707720e74049985901a5239e2da92d330890fde71889051a360ed40c583f711ce39a42f285dd03a617bc0e881910dc235247158513278a4cb26a4c5dd0bde1b8432e85e5003207440138e7b0196025c32786a89a37239c73481d503ae0e740e88d5504b23572473c90506de241471885dd03a600640ea80210bde075c6a4839d012639843708117053e239c7028dff1bae0a0c68d4d498bba17bc1fb86e11c0a074c0e88d48920b0fe473f83b511d2241c48281d303a2217a482c1d303aa075c20088690d3a241494882a110e21684472926107aa558c3a395bf11d539fe71883f9076a39a40e981d50bde074442f84012d361a741508e7f127a247c0ed82ab06ca437273fce7f12120aac6fd4e7f83a2074c42f85e50bba193c00c8027012e032c3648e7b9cf6097412d90ea9cf73dc412c8f829c6339a47188e7f1cf53a060e981d11eea3a5c1088f689cff0ed473f85dd03a617bc0e886e119b939fe0e981d11c0a3b8412c8edf042e436a73dc3ff1c6307540eb8e31073a07440e98c8a9c630fdc0e881d3196138ae7158e309cef074c0e897fa9c571b247154e5983a6074442f869f1e19337666e8e59224e08447804e7581d60a7a734c2a91cd24a7a70ec1d303a23872739d1130432435a738d0f722ce095c7c44e69876a39a2736c8a31cd73bd4108911c9cd3074c0ea81d1265a39a44748e6b207640b434c82ab05422422735c8e903a2074c996801903aa00ac735820d04ae0aac8258f5512121a644e94e6b83a2074c99690610d3e41a2734c1d103a64cb42ee81d50bde1b8473386c91c0a076c81d902d0d320aac150891e9ccf074c0e88e65a09e4194106903c9cc3006401080270196024a019c1d503ae0edcbe98033073927a649c86c913d1397634383bf2fa53966111820d1ddd26ae07981068eff0edc00c81d503a2009c3bf97d287370e6c4d54e578b22543272ad87f2c6e412410890389ca30544a43487583a6075c43a4e4f8b4a55a4b938882999f0df4667499984b23d5a492c9250d922662702c8e90d92241a6fece4f01fa37f472883531c09394672a8e569bfb394415c8dfb9bf637f272bc1d303a23d4c7aa820f1eb1394607e83191ca1395600c80270195394615c8e269c9f02bc47c4e4baf760fc2721ce392076095c8304e3984ba096c8164e31927a1b344ed4e2f86fe0d1a715c6c7125d381607e81d3063237f471382bd1c0a5b5c4774e2783a6410c0e8902d03a64cb400c802104223acc0c2819101324fb49778ffb20ba11540c5905920ae01ac28e8fdf0c064f0a702c0fd057a0acc47788e507b657ba6fec1d303a240bc822820d20a937ee0e981d12f52410a6f7c6db28cd37ae31993f09bcf03645284de3b02e10da6e6c2a52cd22cc26d9c031073236cc139869b13a5007600e8013019937161ee95a09b8305541ac86f3079e49e2670cce1036935ae00e80131ad536f6166836b0621366e05891229b2b12cc2b684fc9b030f1c156976a8ce70f241d28883110e22243c987a50fde06ac6a1810107dd092e12586729af70f8c07581bc9af3153c20c85029aef0e84a484873855a21ca6b7c6cd10fd) (q (ReplayFast.packedGroup 6 0x19d46e144ef879a37821c9c39309dd24761c4981285eb00c417a4289879a0a2248cc0311b950e661cc89de922f0f6466148e5a95609da46fd6c10fc92306ab08832917735a42da48b985a6057c9b345cb877e1a1ca7e443f8ea25bd21adc3bf12790a0e0639604805722e401583b72fa619fc1ad406580ca3f64141915886b7273c0ea81d1076e09cc05497d30cba53d2015c35b117207540e8843f2fa609dc92d83bf015200ac2e588c11305172e01580a90562230448f443f86b622e421f85cb06fe07540e882730152197433f94f50562247a2e5c65d055207540eb81d111ba172c158891f123a53d4b9380a9106a09cc1dd802b1a12614c45d95d7123123763919732915702c4a7a487586a636fa21fc65d117210fc054867f29ea260a21fc8b903aa074413988b9077e260c1dd89230bba17bc37086c91ccd0d6e45c835b087e21d40ea81d1113e03344c188ab04ee496c054892311835acc6a748ab913e07540e8865d0d02259c455969104e522ae0668983073e5bfc398443f9172074c68f8933087e234243ac8e9118e21d44c181d303a25c9c441879f133921d60e8827a86b722e415e88ab074a074447488e504f6237c2e583cb2e4e237444187e70b4255a41ad83ed0dd623041a9887491cb074c0e889e3192a0dfc1a9821504425f4c42f869f21b522e601088ef122e0ac444a88e5004223bc47483a51172074c1b38c959b52580a4f1c1d303aa0a8414f868b1c35276e6a1828724e5269e2b2935a925f3324497496d83a638744adc95b2256084c8cf495b841a08948ab494783a60744451820d04463b8a019c03300410bc61aa82c305e124f633f97d292730e941e485a31afe0fbc081926a91f30e94c1148eb857657fa13dc3bf1a21033607e8019004e0334475827b1bfa25b447c8947078a34fa13dc1d503a20efc33f827a92670f6c019492f9f423eac1428fa2822b02c408a4927874a61aa492c3ab066524860e981d11ed23dd41078f76922f0af415c88ee92130d9c67b490783a6075c37586f10dde250c4bc816d07be0d4247fc13d1add23ae47581d503a20ee4139802091d703f400c8027019b032c72e80cc822b381c06d811491af164c9ad402b8056248a049d7d30d3e024a1adc3b306b60fb2015c5cb127200ac49088bd8bc61b9eab287e48057172c49c81d303ae00ac1f0816506a21bac9ff86e7111b1f949309826805700ac27885cb127224f445e88d70b9624e401584f1127a22f449385a3079222341d281c71b1a256c891986b26f2392c09280672c51235e384871519e522f644683a5038e4f34994887110f621f4933881d0fde614cb55893312421b9c45e83c90b4606dc92a8067024a3252373c1d303ae0f840bc8e3f068d00ae2e5802b127224f4497854d30bd00ae0158019029e38ac2ee85ef0dce5cc41b183a513b60f2c65d48998d7e24222e5c8eb270e23ac2e5889906d6235c1a9855b074a17742f786df120e276c64f83ed224619743f380a90f2606a409989e311fe22c472b89a6920f17742f786df11d6172c44c836b11ae0d4c2ad85ab074a0fb43f38793035204cc4f189172aba241a48bc8eb0b9622641a9836b0ed6235e1e195d7124922661a993871c560e9444c89db19760f0c1e495d711ad22661d28899127a5ab4b96879306ee528a44cc3a519765c041e183c92bae22f22e5c5cb11d60f2c44c891706ce256e1d281d107da32ec64f91230fce096cb938e04922f24f41b183cb0ab616ac1d2891707d922661e5855b0b560e9444c893d06c60fa448bc7e50fce1e4cb5689db0b1e138c9ad8d0311bd22661e585dd0bde1b841d283ef27161f9c7158793122d172e47583a503a627141bf97f12bae249444c895b0b96237a4adc89903a623ac4e2837f2fe2575c49281d112b5226647589c506fe575c1dd889903a627141bf97f10776156c2d585e50bba00642f781d1004e1bf4adb93870ae6164436f853701a60c4c0bf812292b70e941f7895b2715172e1f787e50b96582a479c0af016223ca4f1c1d703a24f724dcc0af1d01256e35f87e71a760c4a44cd5ef1131241e4838cf7137123ae47583cb0bde179437d81d303ae256c1a98363069a0d240a8837f07c2271445e89332a52498cb3f49c583ae07446ae495b8796256c6af89e292b70f2c1d281d1129e32ec69b86bf0d9204cc499836b0625253e1e58d5e91d717bc2f286fb079623ac42e87e524c22712475c3cb03a20d744ad894f0dde54a4adc8e4f110623ac3c9903f04ae353a4e2d529138936ae2c8935a9b531f94933926113393696106822522a9368615b883e9b231b1c2a1985c9b1b168c6704d5d861a052c7de4d09874e0d8c68492909aab4b44c294d498ab2171a68dc1c50b1e534a668ce431ec2266671c899892170f141e3892511d2242a4ccc9991ea532ee94383ec93d30e944a6499d9a8659bc93949578a9a16d24a6c5a307da448c3f280a924ce32ec0db492587920f1446049179d3a2426099926e91d3074c0ea83e31ce917ae05781a48b13572c263403f87da54c438f4021807e0dbc01043218b1217ac19090148bd70ca4668911c8b1345ac668901a80430744010837f007e075c186830f0bba17bcac1814b0dbd0fde0e981d121de61cc8b6403f80420f6c1ec85dd0bde074401f83f70e521b842c488eb1242242c15581db21d5) (ReplayFast.packedGroup 6 0x1fcc3ffc1d303a21fde816904304223aca3f9c3e706e20c643bd8e268c2307440e9932c80bb184402e477b8bca17740e981d1012e193c9964773856e00aa3b8c5992ddd1c46010889f056e225202ec05d0042093c015906880bb074c0e8805d0e221dc410a822121b51dc60e981d121fa083489d471186a601742f285dd005625b415b82b9055619143278983113e24341d888e9118e241c6788883110a49b43b494eb263a1c6c4b989670d7e393430e43f787be278a02ec3f700ba074c0e8818b1dc111060e99127041e45a202ecff303a6074477083f712da44ac87785e50bba193c9e28455092212248bc9199230a017431687f3265e11040c2901c8cd3074466846558dde25e230ec6c9124518461ad801903a2009c83490410056095c12c8f67217e19f406945fb8de600022fbc5610389173e1e5889f07ae0f5446388e9121913562d693768973444425c915304223d1225cc22b04263bb2246c9830cce259a245c9b11eb5121e70689b113ad10eeb10913b21fa0844788441d92b6410220dc8ef0172259a20ac6f10001100e1b38cf8866b1bbc00042fd991e21c4930956e85eb539caaf429786c63362149c3e311b90a1e0e981d11146251c735426d9a260154289422da60e58c2104c6a70caa1aa2034c5592709017e0f28c888007019c04d94308003001c85b8003210e000423690a4807b01449ac4001807a0004763403d800e1dc485b4001800e42dc2468001217a00f4828807509aa430400390b71b0636142bc861100965f648338f6503de35041378269045e190483b909705ea0cd46d38de5052e3eba000c007216e000c843906704620864112822f1d8e414481f907700023d943bd85fb1f5e216c86040018806430c02f8007216e360c6c2826d041243040009097090e19a2000d0a5000e42dc0018001210d017e833805f1d8e001c034405f800e42dc246805f000e42dc0019067045e122c83b90af080606140c5851b0a2613dc29c8c4680bf017c01ec0070ffe42da003c00720a2106c1168ec7007a42bc0c88286807b08b476393d1212e00f400390510006421c143949b08063fa48618d350fe64cbc9a781850a350a1e83b8007050e414201ec455007a40fc305829305fa425a149c00308290a1e10a9066845b001c3fb403d8c3a001e0038ec7214a0a1c01e822c850f4294763811120cd00f60038ec7274e40140308003210e11bc1438fe90086022c3b992d71a6a430c01e8f652d26261a01ec003210e12b401e85cf083a40fc85e84f10606352c33f86e2800f0a4c7b28d83097240fc03a9067214a095c0019087021e001c68842938006421c6c184b9207e180c03a960d0c6a585c1ef8319050e3fa4023843b10b60a4c08b89d327da494484b84550922057c857900500da1c4221dcfaf00ea429421d85f71a234f5484b45f7a00a019c00190871b0612e481f86030c6a585c18c82871fd210e422b8711215e06442fb47118a364f0a21dcd83097240fc9d3843a850f1c4414387112936261e4c3903e8e2317dc763822d845a41da2fbcd83097240fc21dd0770442419a001cd111d8e10ec85b8003278e4142001d067000610ec85b820d207e526c2fb443b8876123681f822520cd10ee001843b0e223444763848d0cd134460018771216e261c81f949b20ee360c02b8d3b200a344410d90509a77000c3b890b72746261c81f949b010e05440cd422d845a419a4c3c22320cd1ffe10c90668837106c81f47718462419a388c0032836430c38990770006506c861818f0cd31c44857461d88364142143c18b1d8d000e001906680bf4bcc8284003800642dc143805f091708bc30e405f800642dc14390af091640fc02f84030cd1017e02f90b68cd31c448614287850e3b1a26ac69b218d122e0018225216d0a1e0018069846242da02fcdbf215d000e8338003212e261c76394970cd1000e85284d51f5e01a483386091fd20424001862f0c9e10e46c18455091e122c76390af006a085c828808b0ee24cbc21e851b00fe4e9c69d9077044240fa001d06709aa3ebc08490c1050e11542478ff91d8e000c02f428789aa419c7d78109050e1824a4242879f5e419c860828720a20a8c1068a1b207e048408f848f083d135626a807100f63b1c3fbd051042e419a30ec19120ed135683384d5207e18747638d831a7619a610b90508c3b360c69d905100b252e42478d0f126651e4a4f9067077617dc0c281450e0a53fa2fbc21520ed135620d905120ce4f1c1118ec6883708348334005809a001220ad08708ae4292002c07709060262000c4ab0ca2187423685f7080e105400093271a9a106c3ff8005008640fc3348fe9087752ac86144158ca21fcc3fb932f10aa205421d869109aa0f5420a4dbf8e2e41da433c6c910ce4a42302c6070c0a1cea6dac36d0dfd36c618194769b5b02f442289c32d9136a60d0884530953636b4e84c49aff156c0c68f9f0df5108621090348cef0f7c121829f03f61c8c1df8677108a0684b684677877e1c8c1ef824330964c1433b4d6f874a4c626b4c3a5117500a60148f7c8a4f16942934d5f8aae37ba6aec5a12ad534f609e8d3c8847010c2114d3b80625272688c0312905277e01894588c2f0ef430b49cf8c0e4db20f1c2eb03c524f62d4984c87330e2c1cc44b98062518a050c4b9014124ce30596c4923f)))) (q (q (ReplayFast.packedGroup 6 0x44d432e87b1263d2326479858f26b6243429385231192236a486d38711e7149c1e58523119223cc48689d529f21dac1ae8950921b149c4e095670ed6059c34448f3879623641b3876a91930f2c206840b0b4a22863db88f2904302a486c45279142149c29f888e8a4f20842d688a10dd218040a88dc50a4e1d446a445278a4e250c4e04527881a102420585269043148c48c88e1114220844488407081a24ac46c86c729d2250c43b853f1036140404b8133027a06741b788be9143148c46488a109aa2612450c8211142148c46485ad0dd225d4203840d0aca025c36394e910ee206c280813309f606542a1890c92b71afc398865d0649251e3c996149043148c48c896f104223843008151128e148c47085ad081a102420585912aba01a429f852793ca16944118526928f24644b788210a4623841ee80fd128e26ea410c821111e14fc4a1c407081a53a436393349043250c2d686e90c0205441ee80fd104226a44a3c0b10ea25bccb4548218dd210242c8955d00d214fc4ea85270b4a1b0c41049438a46234a495c55f111d248e3a896f2924354a446d49199232148c26a88c89233148c6e288d2921b059c4bd480f880e102c40795fa9217494c0154907881a102437785288a47148c2b2952c8fbf103420587de91e7220ca9448efa4ce1e943f288872c061c3cab448b790e253a2291c52313a216a4206840b0f921edc4388883116e502a474c7c9284d231e04b8194916f1c1c67848b3874e103420587c90fca21c4b01889f8e2a4ca23efd4250369148e29189d08f4f1034205856f0f4e1e6c0db81030355148e29187df1062227c4e048a3812e066244fc523270e271a43fc4a101991f7e2b287df10fe223e3a885c690ff4e1c4bd47df908a1f7c3a889748fbf16a43ef48458aca171a418c407081a1b1c99a8c8e902b04cc0ca46b78f6e1ada291c5a7081a10243778523259a2214aaf47df880e103420586c729be1f7a35bc8210d6d20162d795188fff099c48c47f3853e28523bfc3cb047e0e8c667421ba3aa3d2c10d91568ef7090c1c082d304ea4a7402880208eeb5e9c62f4773a4ce49844ed475d859a3402388ccad0daf4b4c492428f879a07d4159828e8d87102c20687b68483073412882408d6f1bbc29146778b2a4f34a05813310f65904a17448b80fa211a014d7ef0051121e243848a8cdf083c11091208cdb4a9cab1466987960e9cc2f83ed0e1e1c54a7398268caf16842db465582ca576c0c980e301ce033230ed1cf0355184634092c88be7570c6a145ef9bce2eda2f2c249014d015602a96ca800f001c33b45dd800e36b22e7c0071b51006e003801a891b001c6b54441800e330220dc0070cad0d6e003892a850f001c45b427d800e32320ebc0070d6d07560038c8483a7001c13e41d1800e2cc20ddc007139905de00389c8821b001c0bb40cd800e270a065c0070cd9024e00389ae80c7001c337405d800e22ca019c007108900be00388308057001c36b4027800e17ca010c007005d006602c8db0800f00643b980071bf500660e981d1000e217c02e802b0032008434f97d28033009c015801901fa074c0e8800710be01742f285dd0bde075c186830f0266052c35f86df0c9e1d343a5809712e625fc2e7887f0a9a25e42ae8e76805700640e981d1000e217c02e85e50bba07542f7837f070a0e1c019802b07760ef4477869f0c9e025c1438e5906be12344a183f727ea043466e402b86fe0e1c0198027924600640e981d1000e217c2f285dd0c9e025c1b282868033001c00c80270efe227a013c00700321dfc0038019019a009c1dd89c4804f03344c180070032093c01581d303a2217c2f789232d3618741b2844121f1006600c8027004223bc065889f057202bc490400780ba17942ee801903aa0744013809300c6184434f864f24b6001c06581bb091e13141ad88ef113e106c4b382b91ef23e042558f7c86b7017430885e50d3e018c0e881d524b6006401380070196177432781bb091e13143b990611eae19a440288f3141106ee03181d103aa0174308869f24b6001c04981bb0032009c06588ef113e0ae44dc41bb8ee61ffa003c1d303a217942ee80630c22193c04b8c8b03aa017434f925b06d6024c1a980190bde009c09081230152034c1fb835b0e460ef4a3f929f0dfa0c1432a819503760f943ff80070ee6241a32ac05d0c220d4c049806306d617942ee864f012e048c054869f004e07440ea925b0032034c1fb835b0e96191429f948b0aba434424e86c312e625fc32a89790b421c7c27087690fbd1b0e2f285dd00c61844327853f004e07440ea805d0d3e496c00c80970246034c1a9809306d602a41fb835b077a51fc35f80fd0b9e19143b983a52a650fde0a5856311290d6e2ee81d30bde074436f8cdd021a242c891410d93061b1c4b940638126018c3b9802b0556243415c824f0e2223a446383f706e1024e02e8021076e024c08640638bba17bc03186e10fe6260c30e8e66838f43ac89382132335043602e83f50065018e06687f300ba1d3444f877b03a2228c3f9805d0e9a248c1ad88ef03b63fb40e990c9019a223c2f285dd0032071c2f780270eba3b3434f869d0c9e018c01a90e712d243a422a808b0ca2189c3ba8777102a1b0c87586e5021a158c44a80d31d01228e0c587fe912b47342c1966a8fe7) (q (ReplayFast.packedGroup 6 0x40dc4b749a38762266e2d0889e93235944b0a4947995a251c41a498b816202bc599476f8b461dbc70348598b5a1ba2413c69110b2209a4c3c725260926160988020909f0aec72d94408483213c413400980120902001c00900051e1e00487868ba700242e9476380121d8a008c00900211d560048754904f0024413482b801220aa414c00910511d8600487608eb300243ac49838de22fea19bc3db076e090c19b940c890f121c706497f893a131a4bdc3e3033e1a041dd82431b1651ac70788d1019205dc93f8dcc92f3036c5c14975882e13ea4b9c68b253125be20a8c0692db13446294967a5222f124b1c4151811256e4ad872e92a30f7c5ef4949927e24e4080810f2f21250e9588834926b0da43d34929ad8220ca490d29116a524663788aa6920f0acc15c8af0852f1b2414b4901859a326a470c3811935233eacd820300fe50ea11ad2610469232e0dd877a918753ac9549562917f1f9c2f148a3aeea21ea44fd4eb25a2255a448c70f0b6920c63f2883310e20fb444f85b4901f1afc9f447c787ae499c930965b0fb91e9e1da82cd19da102a136c1e9298a09b23c6c3a729ae1e64b55440dacfe10346a147818f2221c46dc950a8bdb1d4483444158dfe10522b7c3d72246337cbfe4523871639e2206c0090d92019c94893cd10f6049409c83f302b6353ca0f878a88171e7c4418cf12cfe1bac0a889bc851702a489141c58f2220cc4388d4f277216da070c5ed1079003e309842e801b158c4514009838a003c0068009081a102c2d095ed0ade40c4441879f106a16dc48089070f8e203c939852307ae350cb3f8cf102a21bac418956312a2056c1ec836d0c2e0d2c3c6893505821e041d587e10f4e0a2c0704831881a102c0e295ed1106168448387c70b2e2404818853f0ade1e6c6af892930a2558c099894906da1eaa407c9070f8e165c48081c5081a102c2d090310a7e15bc3cd95ed106a220c4078d071abe22fc2a8956330a2232c461813325860db466288cf195a2242407c1c5081a102caf6883530a6271a3e3c907120207142d0840d081657b441a85b7206214fc3e3887b0ade1e6c48c88e11a0e20c41d9880f1a9e502c39893b9026602a435f865d305e4c0cc2989ac91c3241c0e285a1081a102caf688350b6e1f1c43d856f0f3640c447085510766203c6a7940b2772232c09986bf1b9e233a48cc1c50b42103420595ed0f8e21ec441903119e22744486c7072815241e0e285a1081a102caf6883512ae2702480c96f038a1684206840b2bda40c43f38883074a0f2cc13870f07d915be0e2840d081616842b748db8cfa59f246ccd5b2ad1203e206840b101d07160e289ca91af0e940aa85a719c1234e1e49122919313a473e48b5878e5c1a459c7070e5d22be2bd84e7029207440e1489987425aaa418c54713c9208e04b81228a47103420594e107ae148a406c5572c651ede98e82ad2eb11ade67d850103a606f2280c0e70a011806aed81750a03038c01044fd87c607440de417581ce05d2204cd5525210cc60fa8330838b20340e28501081a102c2d284090d6e1edc2a4815111061804aaf88ca838b13f40e2850112c625ec2a484088d6f103420585a51046241a204c40d0812102c2d286b6901b13f44e345c38b56164c2e244fd8ab6170a259c4b3101a13f22e1c88f038a16ac24689850b82071428089630b1e170c4ba480fa89e3a722e1c54f1285149e2c9874f0b8507160e2880f0796149c4e341c58b56156caae81c51345203e280898a901349b43c98e9d1132502a3efc0cd004210ac28746c380a603e2291c7df0a3e33c2203c44b089a17540098432838b071429184068a4f152446445238816103429386c30f8e221c1e58523270e2482361c5a911a511fe29a863d062d07162d684070a4e0712203c5270a0211fc2d688af080e12343614407880e2702246c5931219101e45784070e9611fc293935b115e11fc2d685270a0215cc418880f1232123440489e4880f149c2538501080d203e40788b4880f101c20491f9242e10c4217801328dd22be4e085010a9e262a404d38302ce501429a447f88fe202446c85270b5254b445989dc90131404404854f1195202629388d688ff236c46c85a90a022644203840d0812102c1d2880f0f921edc4578791101221c43cf97fd1aa2350c054890101ae54bc4ee811d010e4ee423f48db9062149c46d495d8d9a42b2486c74b0b85236ea9688e111af16a4291480f899e203a361c99b10622642293c5270d85205618c85fa8f631bfc00046c38a7e156c36185ad24ea1bfc00089190de22542361c91911b51a2621797c50c261cea293c5a9081a102c3e486c30fca205c4418cf10a7e101c206852709f61c2442e45278a7e15842ad891913a9148e1d283c9081a102c3e387c90fbe1fb43c881512c061a240d445018a46234c3d88527080e10342d684d50dd227444e08831191e1b1c29f854310ee271c40d809702ce205428047b18aca1ec429188d72a5a238246bc5650f62148c46b890c9257109caf548d78aca235c29385650f6224ac6d589ba925757ec3c987e70bc653e44ae491987962322486c89111ae22d2479c6cd19ad17ee37f85fa9193103420488f28f63149c2068409119214fc2ac855f07961ec44ea88f38dde54a42d294be8f63149c29f88308cef109433b86bf064a) (ReplayFast.packedGroup 6 0x20f26e1ca492522289a6dfc57328e136b64fd89f3191e27f26d5c54d13f51a1616683508ceb1a1433a80269b07360c01047798df21bdc3bc49bb9376086a648c2cd0df2324227fc6c709fd36a61e58da787aa54e26c2c7230b5e138cba888050da2163431e86fd0056082c251989681ff3cec7ea80ff1f29360e38294149ad7134c2688c349ab7138c2d788050a7a14fc37597b4981b134c6064d55a5e652d495f4d4d8dd633ca6a4d56317b53506ab18bfe9a7705b44564d35995a5dec66d4d1187965b6cab18b989a0320f43f796da995716846554b3382d62cca66fc54d1841333e33f929c99830eb4a9548dd85a62372655ccad0b6a07462a68c50838757945f141718b5e0f8c0e181c102e20742646c4d1183132162a68ab298f71574aaa4c4789a22b1a5bec35f2ef92dce661867f0e9a1cf41c5827508020c0cb4a4b538cda2a92599c16100412cc62238494941319b450949e58d9a1d86ab186f106b253921fdc54d18590c86378935f2ac504564ef81b105be0ee433f873d1956045494e944d2d2609ea08ac1b105be34542cb89df18f6297c3b08a5f13be06c463d8a090dfe0b7c68a85970e7a19fc1dc836f05f60fec1c583c304f24bf400e97d7040600940be811513b627940848fda822b0c8408a8bf293cb276c4f297b4822b0c845ae8115154d1d8659884d10ec12cc65f98bbf120e3162504c2df13be5bd24f2d7e30b4616dc41992671c0e15345c447618ec2195a4efc1b10e9a0b7a3b0c833106a49843c989250ec127762d4975293170ae45a341139c0e036c08942df83620b7c4c589dd0b2654bc33e874b0e76297c2e385c50afa52242609833272a4c3474d49dd8362135416f498b85be297c0d8952f131603443a58f6693af153c366872093ab0ddcb9649d183f64a8216fc2df18cd272e4ef82a285bf0b7c61183cb1396297a43fd0d9239a2254c19887e939734fc59d493f8a9a2d0216fc1b105be19f46118a5f077e272c94e89cd015224fc56949cb8796272c2d0867d11f2134c62083a5124e4c64099853f0a9a2254630461d874a18724e6d29704f60efc33e929d00a225eca3b496da62e336a16fcc2314be0f2c16f898b12da32b44c1d843106925b669f8b3285bf308c0d88a5f077e19fc4b68657106a1e4c16f88f9056a57ec5be4761aac62e7216fd7ff253907863dd83a1078e08fc16f973483bf077c0f087608f1f056c008c78f002125461e58d3e90571684ae84415ad0e178a0d8cc690362297c415841513ae21a41b68db500020ae44e249238de22f7a20ac82b082a25441ed892292a306c44ee84158362297c15e89830486105455a89510f2221c46a79291139a542a4a8c5a924c25c44a6b8950882b105441546738ce633c24c1ca5f13a206c2483c2c306b25cb2415ca5f036227544158983120d278e33b8ac09057319c4ea882b13aa06c44eeca5f076e40dc4ed87b08203168c1eb96891a9e043c080980293b70acc4d744138b42104a4eac1b113aa297a4ebcc2305762cea4eac2bd1845274661189cb856a2e0a0d8c1b118d125e61d581aa822b134408a4939927224fa4aec54d12b917b630992c08ba3007498641b1836217b42e8479d93163d9a2e8c1b114be25e461183a70ba20f2c69f8d5307de19743f287e70f2649b459d97fd2522090c054946b253a2a5c1bf97108ba31e741d385ad07c653e40e181c10ba20f2c07681d300024e2c69f83ef0d7e1f9c3c98e9d0266272c4b3897b1389272e2b0842b0a251e764e883cb139658049c58d3f0f3a2b2c35f8b33029616a41dd878d1b7a2fca4e8c3e329f217441e580012c0226a24e6c0a90cba51ac5d549798362297c61183cb2c0251043f287e724ce27344bc8d4315a5273693685ad29f21bfc00089a92aba15846478c60939758049c586c718b11056a7c841517bd2726054948892df05240cb49678d921b1c5e541b198ce06c452f94410fce49b41e5896f12cd26b62d0987692df0e9c1f787e72c021fb440e926d1aa619746298c8f18c20fdc62084d30aa216e2347c6ad0d1e1a34120c24127811e769528bbe8363297c0d895f70f3a03645e8896f2d522d1a4b7c79d076e25ba3cec79d14be260e1ed925d16765aa45e2479d94be56543ce84d118a618440548d4f0f3621f44b3482b876e565481b8bc50f4f19b45fd479d876e16844a185b68ec31d8441541b1935a308c4c181b114be260c56f8b8f01b22f44948879d1c0d06c63d3836d06de297c6da8001036226ba4e1c66d16b91e9e52f87a713862a1457885a30762227c5c48eeb1cc6574c35f865d0a7e15441928b729243158c33b47a794be1a042d089c9150a1e9c490887110f6499c1f9881d1a86353c08185b68f4f0edc4e387a71106535c5ae49c994be2b4c486c3d501b6243470341b183624a4433688712c9e2a9a0d8ca9703622e724e3c79324bd260e6338a5f130627241b68db5138d27264c183dd14be0fe482a838119361bfc00089c50e123baa4e3c0010b42271477587072ba527163788b1093070edc81b86ff130600024e1cad316762704703497992f22b4a4e0d3452b8926ee1198ef2935b26b4611490d9ab21e7cb08926d121926e6371906493630ec444f49af8de2621a4d6ca5f135a036462e972f17a126b652f89ad01a2262c7ab49ad876e40dc37f8001128e26a63788bf292df))) (q (ReplayFast.packedGroup 6 0x6ec3a986350d4d09f60178179300e16c43a987630aaa601c271827c8ec735ac85344fb8c7a0eec37e93d70bce0b4418a85130d2e0794a4086a684fb0e9413e8dc30ec509f63f29261304e1bac9c14179805e0eec2d8894902f209f470184fb0d0251ac05489ad0ea61664323835b104126b615e906889f709f401783bb02f216c4701894909f6333c33f80a919520a54410c3cb2f0a448a27dc94909f620d43c992b11b4d13ee4a48cad158d09f6462817912921f9c3f6879310322074bfe80a904fa19fc69a92970d7e13ec568427d849e09f2347cad10637323c56b4179833e00bc1dd817904860f8c4bd8d8b1c1e05dc15292fd0cfe208441a8caa82f30e94017824f079609f433f817907de0fb415a835317021534b5597b516b21bac0b38d8e82f31c8c0cf87e50fce1fb4930879310322074afd868f252e1afc36c86d3135a22a41f0817919220c6a4d6d7fd015213ee2a689570ad213ec20b84c49153558c5fc468fb0fa314213ec3cb074a09f41f782b50cd22e1a13ec3cb04fa129c3f6881d30fa1a3a446d563180920863c9926d2bf631446478c568d1f1f9c93687e524c226fc6328b8126525cf42d08749304e17e4347427d874a09f41f782b50ec72de44a38b8684fb0e943f387932bf631444d68c5681ff166413e402f805e03fc521443d92725ab207fc0ff1042155401784550a3228b445483a1286e22342d089f907923424b018ce12246298c3f287e70fda05442cb92670f2620740db92570b6e019c04d81330ec659b4af58195100e2954241843d095e19fc848488d805e03fc410855509c64e0c375888d1b9527561e588ba904300bc52e8a2d2d5a1e4c3f3943713aa5b6a087c4b70126309a017c02f01fe043c4108caf184e1c440498c18995f4a4425b887b1a22306249cc793106a255a410c10f005e3084b568793106a337c2da86cd0ad2335a087cba7005f03fc65784d1005e25245638a9306c6043c56b809315a21534711402f81fe32bc410802f021e24e46c2c7930fce5c3249cc55509c6067c2689257026659b462b859702ce24e46c28510805f13441b1810f005e1e4c3f396db06ee0f1cb968b8118a22734632402faffa5ab40548c5118ca15740b3802e9b870ad4708482181fe32bc2688bbb0d02371c3f38dc30f262f0c41097fc9b8f0e94b5595e11731370e2a6896c805f1a1c2cc92972bbe528426384c5005e572a688c3f3124932be1d282bd3045228e1ae9122900353a42a688a2896f598c400966c81ff03fc25b8a42982316d43bac551149912de07f8dcb0fda207452681018aa2336a07fc0ff096e1dd408085a3182216dc419883524ce1e4c7038caf075606ac05483bf199e2d92657c775174d30462d185b7106a49b45d38805a522309a080c775020203fcbc5855721351dd64a480ff0cae244c54946578aa22af2080c0ff020212de2698c0f12922af2080c1012efe16e441a8793096e3082080c949020203fc33f83bf0cae20d43c995fb2ffa1dd40549297253a03dc13b81070c2a5b123bacac92d5a2a42080c0ff020112deb568ba6852f036c5b240ff819e067c2d7829709c603fc6b584d3176616543408c0d181e1634250810d06c6043c6229297139a361429f8e22821f4a44952887b021e541a07fc29709c616bc0cf80cf0b6212dc2ab816708fe4e0c402820b01aa1bac31e94c70ea60f8c9eb80ff0ee912de0cf867f0b2e0efc3a1855702ce24e46c240ffb0ce12dc07f4c0d885603242624297852e134c5d98c3f181e2dc62a68936852f0a5cbbf8b4d8b7220cc93088f9abc2352214bd5e1052e24e447c853f169a4a5cb7195df1272059c33f85af2bb2587418b80f90a7a160c8684b4d8b7220d43c98b4c92730efc1f189cd04f6333c01e80d491f30a5c0b383bf0cfe23e4105847f0ae613a43a186e52bbe5284303936891f324e447c85b9106620f493087ef1a2124e694b85992dc6572c86886c3098d0a5e2d886e3052e376c3a990c4852f0a5c29f85b9106a49b441e87ef12710a5e37185b1052e5dfc6ed875324950a5e0b3829707c603546aa85390dd62db62d0982a852f16c43a98297245d11fe0b385af08fe4e0a149c24305252d3e2a88a3e820316c43a990a70202370cbb78cda852f15441d285a107960a5c5dc889f17690a5e2a68c4b16e20ad414b4b4d92260e94afd9823056a2d3a47cd7ed0aa216842db88350f2623e415a8b6d124a2d3249cd5e1079624e464796db0bc62e8249cc9390bc6301249ccddd26510406269810118211dd63ba8c0d0b4232ba3bac5a12ad2221c444881d0fde1dd42db4101874a04044a48ac482030f2c2d089392e0261dc547810107dd24e655f81011271369eafd8ace995f16dc6d38cae982330445d19701182d1dd62d884d10eea371cbc04df989a22aea529c04d1101293e5278a292e02294a67ecdf91bf6116c67e4dfba11e11d475c4df9a0f642042348eb69beb1c2491f4def809a015c0ca4de793de27ecb8089fc9b07360c06080209b8720d46e1926d1b59378624c84950c1210da6e1c835107a49b43f78dc307923784b6d8a309bc328bc994417b8a9a2b420b9c17b02e600826efc5a3158d377694883a70d8e5aac5cd4ddba6e22ebc3638ba89bb30d9c15883f09baf0b642f093b69ba3153451d4dcd8a9a29726e5d70d145937161e5883328f6) (q (ReplayFast.packedGroup 6 0x1a749a0930d2c1e07bcb4e85d9169a14dc1b696248a6f090c95782d90a6e161c1ce45378a7a14dc2ae8d548ceb0f6c12183b726c6278431d86750c221a04060827516b212460fd84910c3e0e7263ccb330331121602a84851c7a00ba242c02f00aa1214aca8d0707b6090c1db8c792ec24d0434c968111960b642ec8c9183de1a6c13a4c79a6c627845acc63b2c2e3a6a4ddc1fd137528d656b866d1545247e00b8dd6807b090c1db803c91970f6c12183b7073a1a6c4684485855212143ffc65d1951124616a81fd119508666fb853c82271b3456e40f189c632f202ac02f00aa341c07b405581e200bc1db8c790432134470f8e9b0152011c04381130d02030424883f907120e2c13a855d08822ccca3295a92d2a015441c44918d020edc0238a3507ea06143ff869d09221934247864b123e009c2748b4d091214d25a6c571273d1ffe9968c97256a1ffc51bd6fd03dd044e5bc8113158d08661db8e1f1d36416c0238a35208e085483783f5043128d681b8de4843335b41068219206a427430587ff03dd26d61c881310e0923968c389b523791a1e34388e5252d272e31893ce81e300bc4e580f707ba16bc078989493cf176495e49cb805e3a6c6838087076e40dc70f8de50152272c2698abd16de044e15981129397387c82d9047042a083410c906f206a42741b796cc820b3f0c8b081051e1103c668380f093771be41a649ad89d21bf24c1c63d27ad25ee440941b0e8523e603980772a31228e1c8824706961bdc013482189a22eea042c4470109201e97994c706991dde4258dbe8e671bc45cb403da59200f413a4703ad9e09e233ac7250cea234236ac04d306d086e10d89bb1e22087c89d469984860edca9292c8853b090cb0780990096587a14bcd21215a13e483f412b834204aa0ffc6a704121a5a086d5870e65022e23e84711e2900be38181ff011600bc34c86811b12043414e8296821b1a6408686d50e07022c52146d583fe022c01785b10d321a0436a82971c060a7236ac08b2bc22f6c66f95e48d3307fc0458c8d214d191e1d986d4852f03dc0b88fb083ff00bc2d88b59052e022c01785b103fe29142a6869912f627cc2d0875312ae57942cc88331466191cb604699811607fc522854d0b621c0c14b802f07761d4caf28ccf0cfe28cc654829483ff0a5c121802f0b62362c34c868128d6201c92d80c10ea6166494b86470da60c2c0bb891f004e07fc32592b483ff51945998021032607fca3c82a28d330a5c045802f077616c43818753199e19fc65482950b4232342db883324c2352214bc02f0b622d640458a430b621d4c33f8703011600bc3bb8599252e1b4c36c82970aba208466f869890431574a32819f146a28dc9eb863d04fa333422085830182131a14bc08b2efe1d8c14b808b0ec62d323bbc5b10ea619fc045802f191a1ddc2ae8cdf0b7220cc9308b6510423524c08816d0dd626b2410cc8d0d16606a3bbc08b191a5dfc14b85b91066498404588f88ec7134c60746d591064c54443469981ee05c47d445558b2e357a14bc0f702e23e9a0bccbdd17b210645eb4171852e2ac2045c02f077605e4045824302e21a04a358275100e168405480c116661ddca32853f21a611043ba4171805e022c6488d891b0e0a540bc83bb0ec61a644c18555216205c400e89d90ba20a8ca56863f0c9620840004171930600bc0bc808b192236246c3829507761d8c0a58699114619fc32e8d1903ca05c44e583c913ce06ec48e86d506220d4c64f8a6293cf192c35349cb93fa0f2cbe34983811632440178d87077605e46c482950ec615746e690b08d3332440459069005e362c6c48d870d261a544f3829920a6260c34c82192171260e0bc808b19223624349802f1b0e362c34a89e70b420f0c0bb82d1077651ac05487771b9a052c36a831106a6448a3b1d0a70ec60f141ae85e322461f9c05492b1199e298a451c243077651ac13a92fd0d4200740f289ca900f0eec9424777930616d227dc5731b39022e045853f02f216842da883d0fde0d9c1f882b114350fde05488a2811705e4017808b0d0213ec8588cab07ee1dd227dc02f02f216c43a998070b4237342da88350f2611541b5888b0f551156af28a388397052cb36408b82f200bc28c8c91216232b43758cab09c6052c7f59607079656b482981cb195e115427d9099199a18b49a7806f01ee201c7d8877706ce41e4891803b27fa022c80381851d9132bebb98b6d03ea1d8a656cc91216205e401780011956138c0a587f127061dd46568dbf0a72065424195ea995b16840a883cb14c627e41d3870f19c132ae64890b102f23732648c02f0b622d640bc8dcd181b0d9c7114b59b00e1d4a51bc3e1192128d60b38dbf2b961a04aaa84c7146a51941dd80d51b060e2c9424a35818203d24d6cdbf2b9614e43a9982d088a368c02e4763946a133451b427d8c7a18c424c4179805e16c40bc980704fa1a0470187630ea60a768348d871b161a9485386930d2a04244f3829d1f611d8e0bc827d021a00bc2d880f7300e1d4cb8b410d8b6200bc70186810b2a138c0cf85af12f616342508df3078616bc606810d028a06fc010807d1ab509f613e87630b6200bc0bc98070ea6429a410c70b21711d8e2688949158d09f60178179300e0eec2d8819f04fa090c6c583e31c1e05dc15282a125fa) (ReplayFast.packedGroup 6 0x3b841d28e4707963b3c7a58b0514ee3d4e1b588df86ce237a7a5c3cb12113b3e723827f01fa3c4c4818a7706c63b3a789c3631e09237e46f83ec9dc33b845c24f1195e62d7c1e5835d19ed3c3601080cd12553c161e58cf69deb0f2c5798ef386c633da771c0cd03293b866c08b3c9dbf0ac472c4c9b87c2326a18ed2610fba33c4376831c9d63090c7584dc7817a00cc599808d033508d611a8dc69cb30e9472c49738b5225ca767c5a9074a0f2c42e9123197234dc3f280b7024a499c00181b6917f0e940e681cf12aa0df445f497386ea0d744b945238722148a292c6f306be055429292cb06613b1e1d596e89d870eaca6686cd2d2d3ad6a6695351a793ac672383e31bad3a8607280209d3302340104e9785e24b1ca664dfb877e37ea178c13d05e13a4e0a0814700410bc636682f09d030ac47404e91811a06622e9c35d0ba53a3eb0183ed078e2a1a479c4e10a8623ca746c1cd039e1f72745c3592e753a1e74381229d1334f4a9a94ce9d0f60f404e80fa89ff138427f48e989c223a2742c8e32a513a0e15b8e8186ce0faa140c6f106b2389c16182809cff4d149e944df8b52137c6814e7d8b1e144273dc03304ed0dd62d483c90de20d746ac956901ae221444482a30fb21fbc0f98375065939de32480891d3134b61d98d2c9cd70d4c64f47a387961e443c987730f4539a61e59123016e02b442e8d370fca499c9308e25ac463892733c6d30195398ebe2930b0d51398606592d8914313844504e5dae161f9272dc86f0f3d3966b56836127f1393e11f82e08eff0ab41aa82c30efd39361e58d9a9c7f5c84b864e318f8254a2715d5852ad1389e1d593609c4b59fc6a18cf1024a037c378878e882b1bc420a4e1d8066047270dc001252a42b438590b489d314d429c84e9255e597a3a1c3bf0e8659f4b4a42fb85f65a52708d1e7244e11cc7984e0fa5f20c5cbd248dd84860f7c46e44f59fbe13d482e46398c724bcc1514e0d893618cc24a4e098dc642ea3c3c1250f0d38161e28d689c031bcc4334d47876a351a6ffcb372b8a296a6fec2490041356e1248d5a9bf709d4b5e87429b6709246d94df387220e0c1884de78dde2db2176c37b05d937766a88a049baf03acb2e8d7a9b9b1bfc19a43379af620ec2bf80eb07c6067c4f092e9066e01fc34a93b691671bbcc0847818fca1e04a594669874e0f2c2d0985f0cd220c43f3926124da22ccc1346e78dce5aaa206d29110e2499c2064893912616e26e5c3b111852c362f18b0c89bf137c3e44dc9806617fa6e3d26124ce59fc4ce81512af936ce1ef934c9b4f02e44f5424d849a298a6cec0e501d200826c5c597149d361e56b88b114e1360e49485b49adb558c55541c5876607126afd7112a4d356e08f8121008e034a148c3cd03ea0a4239ec74d07721cf433f82792d2609d26abc2ab2349098e6a880b904c50b861d886671aa202e43c887972c7e1f743de82e09aab0aacba14d359a2653042874d2187aa5d8a68cc38b19853386af28b1483cf19ec0f34ccf9aa2282a495c597125525ee6468a42923f015c4bd48d78026247a190c3d10641174e1e788d68087010c9ed406b80d6174a655ccab25c5205628c88148bff0efc6674115805e0452211c5ff084532ee1d28cba99730f24670462b8b4232e22e9c62b0ba534461d78d5699af0f24ae3435b87760d6a527c3bf0cfe1d0a504c3a51c49261e1d388ba919721bc3f348739832133460747ff8b6257da3facd5116351ede5f1931d161118461a989c68a6f0f1c15694b289470d74ab1879909230e8c4394455874e1eda1a0c033023d09364588a0a819329543338a0a8183128c126405587564dfa01ed70f035500be01784552a3600bc22a83db048601541db8d07007a184434080c111a209d4b40869d01920db41a089e1261a583cb12434184861242064cd070c22090c1ed96810192030459983b70d0209d4468959506824d040f7969d0bb22d3429b43418d3a1a5430880c901822ccc1db82430d0209d446895950e9a0f6c4f0961703de5a7450493070bb22d341ce8497255e4e6c3fa8a4e807b00bc22a95951a0e1d341ed824300aa0edc3ff88cb06da05b44c389bb03764b24468803d04ea02a41ce89e12e960d04b4e8cd709c6155ca394cd79bce5c443c88d4f14c5232e01784550ffe341caca83db04860edc46593412ec236cc1ce82d9197b17642f08c918486324472448cb805e11543ff959507b6090c1db93630d36232c964827500a22826baf964c8fff0aa43ff984a88ab015401784551a3a0edc504836f0296341c2ab8cbd14c627e44e3888319ae33c265ec36f07b205b43fe82cd197a0662504c02f076e40dc02a802f08aa34742d08a63145a2824ba98a3899eb1bc45094cd78de228e24e3d26d138d115601783b7206e01546e68454997b01d44b840498096012246acd172489012602488d52c8532be8cc9151041a443a656c3b30b46227a655ccd327f60cec29c4ca9809a10da4e3d51d138d2d6637b971e935b4bec67a827480ab00bc02a951b135910a62ca84290a1d1a86102953f0c6a1a82032c0651b9126b60178055076e0ffc1ee906901ee5c5233ac9ad0a71161e3828272890b0b9c7fa4055805e015412183db1a0e12143089681090a00bc02a86110182032459983b704861a0413a88d10cea565468383db0536)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c6bc8823182925d633f83bf02ca49d4af081750ae2293caef969507220e2c770491b879628dc5e08b7f1dbe316a0e7c1cf17ea3a5c62d47cd8f9a220a440cab711022b32450c1691141237e61288bf946e3152450c15f006522060e78a9885330a6455b47438b2e1d0a39ec74d0802346439e486b81521bb65f08c2b2d323b0c5d6458590d6275a165d5d928ca14020dfc1d30ae615c40e081bf0712039c28081d502610a661f38acd039e37ea078cb3d0532161407883bd05963d54a3295d90a02024406281228b0b0a64c2c8c250dda2b5428c80f1053219f4b3e8585110210546014881879622fc1d784151101161607882990cfa59f463180f105320dac0b688df063214641de85851141237e1de947f0da61b6433e81771376092c07f48a187960ebc48d8881856e0fbc1d787e50fce499c3c98d432cfe5ff40d48067016a02ac74746ed879603c41de829928fe1afc33e967d0dda2204b2386ff19e242f444188890f261fbc6dc94b2910303c41b588808ddb2b6c56f85a50dd9220607882990cfa59f44408c6d0dde0d9c73448818b520f2c1d780f1077a0a64a3f86bf0cfa161437688df171d1bb62a184e12a522284441849d103225d4868458587960ebc11f82ad0a6e1e8c3f287e7270206a4933926109e602d40558e24853303c414c832f8e9a55fa14cc29918490b2e16695db02ca05d41b580e31d26098a14cc29918a9098eb3b8192834b049c1eb85a92abe1d1c0ad86ed05961e2a078cb3d178e098c2cb81a52dc21d341dc840130b2330ca6e95a3206e1cfc1a983c30d7e2ff416183a90de216145438b7f0172076cb8e87cb0fa21f541f98dc1065e06b45c781510266155c0ca80f10f1f025c0488880834b30944e881a52d32098c690867d06e21e3c69586ff2c8e076c87d4d2b8aae138c04982809a433df414c82c31cba3c444ec8d7b1ca231724e8cc25034a274433e969906e21e3c69549d19efa0a6471f8acc834b098c0d28e4702ca57840ba82d316fa27446124b7d8b2e3dea4e8c2991aee2dfa3c7c1f12ec906960d28c248d4360f406980cd2be9140e07295e8846f155c07841a5834a098c1d4859707960d8c11b867d0a0636840ed82b71d06155c27180930fd634d456187b521c640d432484790475140e1b183a90b5221747348cb925321f9437581510d16499c1698d4303c2035c4e88b84846f0d8c0d282630b2e3bd414c8acd2e1a10447348f790fd6155c27181f30f6a34d40ed82b71eea08da0d2c1a506c630920d2c1a5184912461c08e2e85a70b4c0a1953a834b0f5411f831907520ab441f84910fca1f9c93387dd09e60b1456a82ad0752350c0d2967f01be037405a878e84c7140c3a683b908026164a6e903706a634845cf8bc116aa1bc40fa82ab04c61974c3286a12dc644a2131c2ab047e0ebc13147d786fa1f5c5be4f5da25656b48d24d219a422dfc5af8b8b01723b0e1618ec29a433d741618d210de21f5cbbe4f5d97ea3d746014e69ad0e21726c2d70d1c7e1f9cb818c028a072f1c6c2867d1cd230ac366813d2b321f443f183f3299a02a42628123082e025c281854f182939a61b1885d0fce1e4c7344d859b0a30ac60f8f5d8d9a533c09e8f5c9b0b0a6462d897f9b0a5ab240bceb51a7a1384054881712fe1f226bbc299055a35dc62e4f1196d63c445bf4f7d97c20a645fa4ef596d63bd45bf4e5d875239742484f7b8cfa07827bcc3cb074a325453b8cf71599078614381e082df0f840ba81bd02de047a7bac70b21c53dc69bd93ef02313d9e04b856303393d9609e86cd2a6e34f20b7c16f050d0c962b183249ec31b3409e96ad1ebb4b1cacc4ea19d420a8a7adc2510fb93d2e706802a9d9f07c4ac684c883c31314263842b094200820d2c79303c20692747c1370f1d39a6b568c629c33169c63346838d0603fa6fdc3a51bf6240456a4dfb96aa2a64af08ca117a128de14c81cf12e628dc20a8b5e946f0f2445f8bfd06ba39a24b9c67f077e2f1c1b583a506ce25ca480c36b07c22402178c09727790a0623f95d8839f0b6c0e7969905320efc33f8ecf05e20a023e6c7cd1bf60df2178c59705b65a6433f82f10e860e441c582450d6e030cab842f187422aa4543970b0fca3a3a140c2db2d320bc414095d7071609e4381827501861f6651b86a285e30e845548a8715b65c2c3e582f0850338641d09647283a55a4441888511121e4c3e687d90fde3d2c1f58c0305022e2a6fdc23d1bf53b3e70c83a1077e19fc0d791231d1e02a43f28279047a1f1c45f8e6916bd073e14c81cf1d9e578456a4f4b827a1b34a6694ef05e53b3e1d082db077e19fc767817524ea0594aed83e10ae2038c527969507223b84aef85dd8bba55c435b4f058dde5394b114ee1a752081c1a84ecf950e328456f41cf86320e841df867f035e0f242d4836322463a3c69b8cb9015202b405b87e5026a09e4933823d1a861f7403381cf0eb21e2c675815a92e70f240d791231d1e02a43f2852304f10a667678ee10e460a647828b13160a0ef41ae83a512e629dc0cf89d91af60f8c0758b4702a2521c1608d5b07393c167708ecf1e963c1480489d91eab1bfcb2380009b430e8c6d08ade9e970f2448443758ade2e7a14cc2db2d323d2c58982c3053229dc4ec8d7b1ca22d1a14cc3a10d960dd414c8c949e970b6cb4c8f049d9f) (ReplayFast.packedGroup 6 0x194e2d18a1f2ba62bc46cf8ae4834b0cbc5444009851e00240d28b87150a194c2a3854d1712185c20a8b5c82a7168c933967b24aa06dc8918d3702a6354a542c54d0aaa2e023f0c7910e1e582a0d2ca890a8e15345428555150500261478b6916ca168c2da883d2bca20d43c9883324c257241e495c700ce4c440d283a51ade495cbfe87e1024a00ec04d8008981b0ebcc2280ab035200ec7474b69981a29f2329c54716d119061b5816d0df20d3432085388013194c0044d538076000a652cca52abd34a61de874084d309a413384c49a430db40b290372dae0e044b843f7a06e26ba147c3f7051e2d44b2c8b6499f7151c20948cf8bc25a92147c28f07ee33ec5d383dd1a0e0edc81b83f9119e1bfc2d083d5178a1bbc3a388850ed20d4c5cc85470e3e07d4894914f03223bc267dc28f1a4233ecb708d0715fe0f545e28bbb1d0a2f2267dccfb1a412386470903699f734a469a96e11a0e0a3c1ea8aff178a2f2411f83af2c46220c936837d2a1653ac160865d1786165467d81e09a6b023407381208d7736d419a42d98d760b62694cd2107ba330c6908d07116606c2690c28f07ee2e9a68cc8b302293446ae98b0699e728b42698bb2994f5ecc2138c12993f49b432e872a9907574c59c44efa8c232c2147c3f7051e59642774c138a8e304a277c90109de1ec4491c6ef124513bea328825059614fc2ae80130122151443984ee8a8b0a1c09144ef88262f6a147c3f72cb2151452142898faa1efc159835f09de0a24147454587aa1514636c97302292f965848b738a9a574a2a2c5a10a8a2c6c16f95d12ba615444bd854d181e072c61045458b422c6c11f95d32ba20abc688853f0a8215144bd865d1842303c0a588948f6f1edc5ec4a37a4da1e4c1d98d4f1d3a1cc405481330cba329a50ec677188125d626895d08f5f134cae843f78f5e0fdc5a844a386ba25d21fbc7af078e128c3348bc90cfe0efc1fb88b317890fdeaeb95e107162e641fb827889470f1c57f82ad094616846b78b990a8e57845e248b38a8e22ca4ebc0c70d025fdc14149af8dfe26bc00047af8f5e240451b89d714392cc61568402946f1bfc00086f10dde2fea50ec2cb2bae059c412814707120dfc131853f06a6388a123c68130f653fc35482472749275e1dd82cb2bae030c0f28be486eb031c1dd868106e918761d2861d1aa612bc98d48dd87760f9c2d8868129fe091c46e86970c5e55ca46ec75330f5209616581470596059c04881948f5f20945a8882511ba275c1f387af0b420f2c2aa8167143a15346798d692bca1bac1a98d8f1425275e41288dd0cd2288a46ec82513ae25445764825904a28b441283a511ba370c08a87ed0a8e207466549758de63642412c975104a275c51b49d193a2614a51bc3c7146e16846b782ad141528de1f385470a9a0b7c2aa8a5c93af0f9c01787af85be167c4c487ae93a320cc9308d5c93130f9c4c2c54705bd25d64ba8985022925d641282b5078e25d415a83c7131216846b749898a9a1db459c497587ce155416f859f12e926162cf82b5078e25d62a38d6e92e7614cb758832904b209448dc66914c5237eae28b3e904b0f9c2d887532e111bd637a8ce5104a262246ec76d15fd22fe4e388348483194412048a3818e1a046c6828284cb0ea40d682e504c9132e16183cd2e6a132a440d3e51cf121ae3c08c9f2a8a448a3efc5950fbd1ff620d82d3050d1f8e33380b926e64c723ebc5570f551f461e48e588f9b02440c589848d9f4dec76742a7a5221b3c09e82a68e3b057cb7c442d8cba501a10fc42d004108461088edb2226087c86b45dd8116177238dc497302e5142115c381287d0846108821304563bba108d15504223d1a376cc831ae9022e376808b1c211bb6235847708f23c6231dcf312f92119479145dd9e2e3cba207ca7703b62a6200ac0151a510d1eb9491d8839f030c6e940f192e20d1a02cc0f1077e19fc0e79297050653fc123946900b2601c02e8303293e192c95a863b012e589202cc0f1039e0a0c33f946900b251dc94b41cf81e20efc5b98c2501e2073c1b385ff060b02a4c1c4299811a157459841cf839e3092100c38b06d605b4a3287fd1146080438241cf81e2073cc03867f077e0a6445f836715aa0dd405e80c3037e074c1658a4f2c8e5074ab488850ed21afc38d871d0a7e103c0cd83050329103e04b8649081d0dd613b827903ca0e2c12281d3038206f42bd80e71d2626d214cc0f1039e0b6c48089730531073e078867f039e17fc05480072d323ac41ba859730722eb45f08ab70de20eac1e882c30f9a33c21bac0f1039e3ac400385ff01521bb41ba8a9915523a5c56d43759b0a0dd2003c00701d237242e788dc839f03c433f85dd1b52073c3a1823d0fa22dac5d68be107561bc416187d68fa303c433f81cf0e8609141c583910bba0efc45f888119f61adc3f180130065073e2ee9699039e2dac5d68be118561bc4161977d2b623b1a0e7c0f10fa222042ee867f077e1f8c05481cf178d1f8e13c838b2bae3d523e8c5dd123621ac3e845dd81e219fc3f1874307220e2c12288df053205d42ee47e381e225d4440891b175a307c61586cd027a1f4405480bd11423ad4a668c2f0f2a206c6bc8c15012e157409081952eda03ea3e8c0f112362eb4615813d0d9a0d941d58c1f0cfe09dc0ec82f30fa2)) (q (ReplayFast.packedGroup 6 0x6407f8ad30202168c1e38c6905621872080c101300e091a080cd81167503fe0068c228033003400c8c52801b040407f88bf03a2073c3c3800d022904de20a8c04801b0f4c09b816d06d6079c308814b001a19a434746118a9a19a463241378c22168c2a888010d1e2f9c09b85e3119616da400c3a5012e0d9c4a646118b4616d441e87ef0c22178c5ff47879b0219a459f41cf8f0e045433f81cf077a0f4ca3281e70a7e0e943d197fd24ae02a40998279048a1c14599808d2fe625323c3c55503ce36042a68b3883a3040407f88bf003220040e88829022a0f4c1d2887524ce1e1c40948758fca3a023c3c55707a6168c0db925501ae05443c38551186920a60e884f1074a22fc1e985a31052499c0db9255074a315c4cf8b2f034a4a3c29b48298fca14dc4188b3683a3074445f476f8a9a1dba409c3bb074a0f4c2d185b5117620d41a989c718ad20062aa81d183a2079a3b7c551186d190652d889f14ad03fe00c80ff0202306445f876f0c8215540d385230aae13c41e985a312d6071409d855124ce303c0db81b501ae05443c3476f8c821d7e4588b1a8c8315546134523805e29244588a0482770ecc2d196112b8e16d496981a481ff006445f81010276168c2918cdf07a6168cb0895c70b6a20d43c983b301fe13cc0d24523983608061d9889e827730641008c2719be19fc61085a30b6a20d43c9883324c2499c1e9961101ba0eec4b58d4902760dac2918e251baa09e2100ccdf0b4616d441a87930fe9069e268876e82f728144d88a44826f0eec1d38835107a21d44e34101851e22fc080866915ae15540bd85a10b6a20f43f78dd882030a3c55840ffa9d221dc40d86c70766200444f881329e1006600c8101117e080432080ff18d204dc29f8551143904de1e985a3034e261c1568353026e2cea07fca1f18d2184407f464191b6091e50f81e68403006461141279052049c3af4085847e0aacac540198032040445f85b1010a1d4c123820106321904343c14b0aae581a320c3a507a6168c07f8641036e49543d180dd01be1a1c0d481ab0a6e04949df803b11ee004229dc0db14c5091e1dd8247022908061e982010a7e14ec27185950296072c28886bf0d1e4e2c15688dd8aa22c9a347c551188914ee1d283d30b4619040db92550a761a1e3f3854d0f2626fc0d28c648c830e941e985a324ce1f9429b883109bf15345a242698a9a2832100c0ff09c616542ab83a50b4616d49bc8835055a34b459f40ff87a6168c6b785b5055a20d459f8e2d167102161de867d11b651fc36c946503ce14fc07f811529fe031c13b81cf0e0a091413482010d0e4b8ca4f830316660234bce808481ff14fc2cc867d074a1e8c0d580a9098e522424e849f09be03fc3f286410a7714dc58641e787a6282200cc101117e23740f384f10aae072c29d801916622bb229dc3d313362d3c06d87632f1d079e2d8875328ca2d445b083bb0d0253fc06381cf0d1e1c14c3d81e7040214ec63d4b618b462ba25a8cc210a9a266a46ec3d30b46236c610854d0b6a5844ae38833106a037c0a892610f2625acab18cf11a921bac1b58c0d291e237458d4b318aa2303a576c3d30b4658442da95c7106a309c4b587932e1e0692574cc27184226c458d499baf0e290a46ec38b06fe53fc08a4101917e0a3c080476d818e208c4eb468f93ae0452080cad30d1e138c080876d0296155c9f486bf11ba006408a48dd878e2ba49c58ad68d1f1db4080899b15da2374578868f0a6d2bc62a68a7295db519457683bb0d0253fc14189d728d2091497f8d4d18f52bb61e38ad114e22cc456b499b805e5e4c980868f8fce49b434744b78d2e18bc35441018eda2ae44cd84e30aae12dc2ca8d2d155a20d4080499b8766266c559476d95620ef4a3f867d2cfa1db42d08aed29fe0a0c4eb82450616079418180970aba31e2576c17b15d70f1c6b78ae9855a29c23b6c3c7005e5e4c2d08d6f1b5615343b64ae58122008250fc54d18c1069e2d18d6e827702dc09d81a69433155466f476d8eda29ca4ffc5a30006255a4e0c067181922fe0048b5084ab27046a14137877622fc2da40038792168c419883524ce1e4c92a81b724ae5ff409d81370005002650f836f076a00241478a810b4609544ff814b143240dc92e838907860c3418889af03ca1afca3285571b8e065ca2481510cba58e40da4a1986de052c1da94a524ba26bc1c48557142f59dc93b49ff8b460dbc1da94a524ba0e241d98ced113e220caa58b5a84ab0a3c54082550ca70454199c8c130a509561478009143e2a042d1836f076a1ca4572825513fe0ecc32985470aa206c457481cb15d61344ae783328ca70ecc4ff814b0b4616d4419883524ce1e4c9368ced06661cbc1668aeb0d7e194c2ca970484ab2a04572836f076a1ca445882550a7e151c2a881b1142628640e58a169427052c1b78eeb05831afc86742558762168c2da95d3106a1e4c9368ced03561cc416082cd04aa284c1e7837c95cb2bb42d183b1113e2e02542c55d19890066271946502960eeca7f82830d02165497393e9048a07940f0801916663a4250fc0090cd22d923c3c1450296003404b8cab010a3872308c3bb0792168c2da8d690c2220d20d2c0670f0e06a2004c28f00120dbc0d285a3065e52945b089af2ac61bc4443938d103a05444ab962b1719) (q (ReplayFast.packedGroup 6 0x21461d28cb8901b17ec2d18157002e0dbc1a98ae90b4614fc1d297df0f0732e43f381510f26222c0ca45fb82ae00d400b836f06a61fe42a882190bf62ae45368aad1162072c55745fb82ae14fc3fc801706a60dbc10c814b006a138cbc6823387e21f9c9368ad726521afc9f48d87158d08666428af1193a36aa0abc035002e0dbc2d8880d02ae005c1b783530431055e00b836f0ff20d4c030c5a10f0500d600b836f0ff20b7c2a3836f05be167c1b5835311ee00d4428823321e900d60a584f106de0b7c1b582db2f1a41747ef8eb3031200d47fd812500c204fc3c287890bf6055a47bc59f0f0621442da883324ce367c5ee8be5146521462cf83c91ad11e0ebc685b5107a1fbc1f88a6d2ba627ca28bd87d154908ce1e781552b8d086e2d182bd056e08d4bb88831142108662d18ae90283168c2da883d0fde0f2445d88512ee1005e3fc85b10432066c0ce8141028e086c3ae8723077a05f400b816b11ee4edc2ea86351cde4df210dc219033a051c0cd90b11d9241e410d87830466145a48ed307276e18d424c478387be05b46a389848ebb59243a945ed8e9a5132277cd130bda0c4a211d30712724eda0bec2cd2aee2a14749401782fa005c03f84ee844f46cc29091c6843314fc3fc96490eba08640a8822720f225d4bc242278432060c0a8853f2c921d74509855d02d61fe4b2482272ce61a74327863519620a8cbb09460844f4df4b128423276e17540f680512ec2041c51f8cd713e908660c9814704323b2411390788433064c0a387f90a7e59243ae8953142615741de82190d3a51846588635123a0be6bf4864e84334df4b12830b1cde0be498387830bb215cc2b8821892a716c43a98ec920f25e144a9819302a225d228bc5172171254e0a382278466089c85c946120811d762d896491c061fe41669577137a0ef45428e930eba3f7471b86d302ee0f7c30f880303fa254a542c1a31b6526f629f87f90b621d4c83489bd2f19005e9be962500fe05f49db801728d905ee0bd8a488f6f0f3c3db4a578aba4fc424b47f98ff2295c532cd7b02c6057472380eb07c602443474a578ff2287e0758120937f192438c47f987c626fc16681650bb60dacabb936703fa575c93a95db0af603b47498193026213f402593a90625108e9be96251a264c1c67e4043824a108c3fc8042943b157404a8198942f33945ec49bf937e0f8caeb8a139b9a0b7a504cddd1481271e2a68b1c937f0f8c92e49bd8b46360a380c70125751a160fe8684934729b44d18ab293370cd40d8497587ae571a4b1c24901ca128405f80a692af4c1cb0b89398c7e14e2486c28709891a0e2ea85d70d0503fe07f89fc8db31b644ef48f789de5892260c59530ce44d426088df89ca018a454d69f106922462319210837b06f40e0936f291121d6a4480531699145e03f85168f8307b418a4787b08a353c5a246d98a323732347cdfd2c9910ee3b18a3e8437086ca30843a8ceb0ebc0d4440b9a9e6114508432f8cea14d2131c3bd0cfa51fc36c86d302ee092c15186a30c6a0172123c24928290536271814c83ab367c933883330a5069e215851480331f040d2400d803200341da828f034e0454197836f206e168437f83f912c600041c483c3123233b43cf8835036a06dc2da815101ae14fc0cd811f032e023405e81d4834f006400683b5051e0dbc19781b1294a49744b185a10dfe0e241e18001123227144588ced13521e7c0da81b702a2035c131814111950066006801906de51941da88bf051e091c2d183d3034e0cbca5283f90712102c3c38557029649dc5428197062202440a886bf1b8e06d4ae394490f3e327c34747878b461e1c1d981c524c2227c454478797fe2134632440b86de0ed41fc8389294a0cbc2d18787081621d40e28ced24c21dcc41a8cf11122415243ac4df19c1102e2d1823f116235441d787910f261f1c41a89571809069e14788bf048e102c01781a68a7722c46a8893914c90936532884d1479069e0d3824c881700bc123836f0e9a343425380d107a6069c20582692b8e6044af281510dd626f4501440b8b4602e46a88f8d0f221e4cb3d88350816255c51d424786de0ed41978247065e00bc2d0853b13d6251c53c453b916225d44fe4101906a61f200cc00d06de22fc00c83d30b460ed429d832f24ba0e2408088750aae052c0cb8151036a1e7c6768c5690eb168c43a4101a4ba0e241b7832f28ca0f4c2d183b50202232c06b81b72c221e7c676868e9197048408f808d050d14ee45f8019001a00bc29d88cb14aa168c9e9879f0f2624346ff48cb805e34342d18a5518a22dcc597453b805e168cc2c853b09c616542ab81cb119634b43cf88351c0e3042465c5a314c639fc46f453bb0b214ec4658cad121a2972465c54d18c914ee1e997872c2214ec6568a5c90eb31441008c56905315445944813834a06d200cc00d051e0062407d4eb15911e1e2ab814b142d187626989f88c23024474c401980320dbc1da832f048f52941fc83890202073c2d0980503a3195c2da41cf9556241456241018aba2a1404b88230242006e00d819a803300bc00c89f714de1684ae9853f2ef634345098ace803300642a68ad10396195a00cc019005e168453885b5076220d444f926d15a2611c27185570296203a07fc9eb134627ea00cd85915ad003600688bf051e) (ReplayFast.packedGroup 6 0x105402e824d0137017407f803b8b4616d441e87ef106a1e4c419926705b65a0c0ad81cd07920e94ae4925524ae5ff4bef80e100ce049401d809b12e605020e6c333163d056e2d185b5107a1fbc41a87931066499c16d96830a320c64c1d83c9074a572492a92572ffa5f7c0708067024a00ec04d814182b61e2c3ac81cd063901763fc814101fe08cc10c853f0ff208ccbf19465079634fc6d5805d2ef6354467b879124c21c3cc13405d877a19f4341859928fe098c36980e902ee0a1c12586a3098e017431989ca84331fe410c8247063216842da88350f2635441e5897315950c661de836b0e4605f46de86d3059a38dc7ee957707be05b44dd861f1005091e1d78cdb106a1e4c6a886e7154108663fc83bd0d0651fc3698177049601742d08247059a0dac1ef81fd0431091eb4183cb2f0a35a2119d683190a5a0c2d085b5106a1e4c6a88aaf0cfa5f941de8723059a0dac1ef957702fa36f47ee8e370da6187c401817703fa0cf41a442199a9a0d220a0c247028203fc18c83af04320ef429f85a30e4623bc92a8d4302a2035c00b826307f61dbc1198bf087f70f246a887e119ed0c6620a814084a316d49bc95c91176571c419883500ce49843c9984504a2357418e4247828209fc2a6800392920f241d785a30b6a20d42798002828303fc0a096831841050607f854d07ae5a0c2d185b52f6a571c41986eb02a2498445689230a32558c0a0415392920f240a981cd0f8d08ce04b836b02fa06620a0c5a30b6a20d43c983af2c22571c03384f3181903fe0a0823301fe091a187c3b30f2649b4afc81a884d30f241d985a30b6a5724ae388350f2613cc00181a4849b56544e342478282565459183c92e1e168c26f816b86ce22ea0a0c1410cd256540a0816b0ff2268a0a0c16b02821fe4aca8ab900c30adc030416b828205acaca83af0b4616d441a879324da1cc46dc87fe82d70504aca821902d630b210cc5a30b6a20d43c99845075e20cc93382db07924de4ae48d6924aa094403392612a520c720b5d5950b4616d441a879310664984933898107ae5794b3f8d432a5227020a0c1410ff25e6c0a087f90a9a56543348ab282af4bcc3154019a71a356400c8cf082830ebc07f959507f60f242a68f53026d03feaca866916c1029e749830c8047168c2da88350766227c279813a802f005c0538723077a03fc01185550db21fc2011c14100461fe400b80a702ae36ac39183bd01fe37442a684151489055e05396830046005c0538723077a03fc0ab827f2bca28cc51d889b13fd055e0118017014e1c8c1de80ff0ff2603a011c0a7077a05ac011854d1842252401180a7077a1fe40ab8c8502d70dbc2f64023804605061b780a7077a17b2011c023002e029c39183bd01fe168c4a487828047005c0538723077a03fc01187f902d503fe166836b0431029e0a0814b014e03fc123824d036256545a785232cda2902126c54701fd091e0a080ff014e091c12695950b4614fc613875f2ba2154460c8677087509361238141029603fc29f80a70ff22ac41b790cf0d7e3bac56b4247814e565458d42338ff229c20a0d5950281086e2a6882882f7153458741418282029c5b0414181fe029c3fc9595190903fe0a080a70ff203fc0bd95950b4616d441a926d0f2613c416d8a49113a2824a05813b0d7e0f3c51b836b146505ee4fe89eb13e622c41b789f70bd20536936956d146d03fe0a080a7002e1fe40a683b506de03fc2d185b5106a1e4c0bd8a110cea04ccb3b82cd049905ee2d18793081602a493683b31d3a542c099865d09de05ec29d84c50c8105eea748a0c81ff1fe40a080fe829b05ec2d189f28283050405387f92b2a05320b5d5e514d505360a685a302d6574c2d185b5106a49b43c984f105b623b409d961528160f3c58c86bf21ea0dac51b414d804629b20a0c0a70282168c0a6816b07b60dbc1da85b10eba0ff210cc17d2ced05aeae98b22829b05042d185b5106a49b40538017029a05ac1b783b50b4616d441a8ced07220c641e7961101ae0f6cb0c416b87b60dbc2d185b5106a49b441995d302d5072e187803102f905ae72294e9161d0536ae994e9163905063fc8ad70282005c05387f9029a0ed40b5836f03960b34b3b8d7302f9072e0118a6b06be458a0b5c1912c91053655996a714d905063fc95952f19029e1f380170b62050429f823304322624a3282470296138cb0380a7029a16540e584292fa202640b5807700ea065c2f8875325761072053c2470792168c29f83a504360fbc2a887e50fce499c0db80d70f26034427197fd149611045318249014e15d4696421b879214fc10d42478792168c1d282692ede14ec2208641056e0fbc3f287e724ce1e4c0db97fd01ae02a41234233929208660a0853f07ce1fe4bc6898502ae052c27196072f0a08ca0abc3e706ce08620a0c15706ce05020abc3e70ff25e34030c36712da0fc201ac0b1015e29ba00bc01706de00d40ab85fb1432005c1b785fb00c20dac2d18783abc643d22fdc0610b4600d40ab8555002e0d4c1e485fb0a7e203413483a30f060fb2406c94900c117ee1e485a31ad1018601a81570aaa005c1b783530ff20864030415782ae14fc01a801706d60dbc1a985fb0b4620340a5819502a221444458523169e072c520488b829606540a88bdb122a25ec3b18677184d)))) (q (q (ReplayFast.packedGroup 6 0xeac6d48b0916ae54a405c823f11060df43c981ad05c60b7478241d583aa2f62190d5db02ea05941b680e305a62b9432a431d9aca614a134c119049a002440a85a1117a09a41478e27167608fc5c142699af605440ae8bd32dc22eaa126d5d901ce038c06681670aae231c134415d86b20b0c190415b823200240ae828f02c6056c12687a7023200240b1824d02b6057414789af06334a9cb114219855a35ba0b1c59524ea576c0ba81650afa038c3fe82d30d9e008406680912e55056e004811902ba0a3c0b18b87043209342d0815a849b16bc0b3855709c614d49c182691306598a10cc119001205740b18b87051e2ffc1ea82c319ca220cb9a8b3e82c7002408c815d051e058cb708d2b0b4208641268bdf0bea2c7a126cbfb07421b9a10cc1191a561bfcb7082191246000210cc1190012057410c4163801204640ae8d2b135d05762ca883b1af629944b1824d0afa058c0ae81d303060a1c2158ecf00b509a62718280849b20ec6bd89630af6058c0ae87de84971344628411984d2341c1258119049a3082170c5990cfa1bac2c44269849609a408c42c18b4224c208cc24b02322972134c5a118c2151c641424d92a22ce2125c1190496168421e824d0012341c5d3424d801228b45e285a100121504ae98afe849704644bf8009029a254457f414d801228b205dc36d017504660e6811907c2053408c95e1039a092c6308c21043333ac1474119839a092c1268d0718c2092c0e6824d0232086462841198496073412688b3023109361268c21051e08cc1aa8bf884671684aeb83c30712059caec8d371ad204cc29f95a904660652126c28f184209346008b410efe2e22126cbf919ca1e6444c424b839a0a3c080d6ad0f260402119c0910a0105ee2a3817a843307341478b3917020f5411f82e12dc231920ead6e117ed07365328a1e837b5784611417b86b238020adcc090bea2d2208cc119051e61640bd8b8d02b619b45ad417bb0b2341c08c828f0756056c0de854102f506f65c888c316b905ee09e84e12af22e1a0adc11907ba05361b688e0823329946bd80eb02c60574143811882831334563413f8732196a092c1c110ea06f205ac8e329ad01764b188cb01d20a1cab880208077055437a4017aba627f2004c2db002e00344598008802f017409f868706d602d4092803b002e1fe40ad88b1028216840a6883530a616d429f855113c505060a08aca82b72b840a0d853056e0d9cc10413f824a00ec1d280170ff21b9c04d40b5824a00ec00b87f9016904963fc80170076017430b8555024a0e9410c85470dce2a9a092ca752f0629ac2a3859f1c0902d63348a788077005c3fc95951561005e01d817b074a0f2400b82db00ba13c409280b50f020c7474682c10a7e04ea05ac3c909e20b6c6b880b50fca34cc0a2412580ba005c0bd803b074a0f240a586db2cfa236c0a083c90b460adc6b7403b824a05ec02e803b0c2e0dac18c403b824a05ec1d283c905b6017400b80fd0b4613c413f803b063204fc1a982692fbe214429f87e50582091a01dc17b074a0f2400b805d02961b6cb3e88db0076050629f90cf0a260d4c3c7894c827f05045a4412582f60e9400b82db00ba13c42ab94650aaa1a1c0ad833d016b0f242d18d710fca1f9c933879324aa06dc92b97fd1aa2035c0338125015202d4055813f023a1e14048808d0eaa00844b189b682b70b6c02e85550aae05ec1d283c90b4613c40ad9255083a01740bd8555082a2c520bdc05d2b2a05ec34385a3039a075445882330b6a14fc2058c12846722c402e86172b2a5c3c1b5883524da1cbc35f8a3718310756aca861706d624a411941cd80ba05ecaca8687039905ee00b82db2b2a168c02e814b049605ec126843b116210a41fe81d50b690ff60bd83af0b4613c4419883524ce1e4c93681ab03521cbc39880b50156096c12e86bf07fa144c1e78d1317be151c871442991620ebc16d95950b460174278853f0b6a20cc41a92670f2649b40d581a90e6202a405a80ab1c72197426f83fc849b56540a585970db61fc4b3e88db0d361a7c37f9355019609342db85b510e614fc04b8499093614449838449194e139c750424d906620d493087931aa2285c60e424b85b656542d1805d029613c42ab84e30aaa5c3c58d842911620f5c12685b504961cbc35f93e912ca1c1c00c424b90e221ec93383f304950936b8784f1049a20ca214c5552b2a309a126c835049a10a20eacc130cee2f640ea8c1c89bf0f3cb388bd8887730c40ea8be2885320cc41a926724da34b40da85950f6d0c661d283c90b460b6c0a584f1085216d429f90cf0d7e10ec39782c1063221c221dd853169110a641e87ef06ce5f7a20ec2c10792168c1238830881719dcc298c1c87fb06dc0da8067024a04fc3c28755128205544bb433d85820c761e485a30f020c661238d2e8583052c3c9879b0fce21f4bef932906a60b02131c7e50fce09363c98246849706d4123d267036e3a340d24233b0a630c20bdcb0903aa2c7a0add2670fca0e9441885e3162905060ea8b1481ff2c8c5029615163103865558ce515c1026e3348aaa80bb017404d87f901fe5a0c53683cb15e257944b98a6b063229d204dc05d013603842a3893e81c3017404d821b01fe0ef4391946501c20b341b5957702fa2a140b68a1d0041038602e809b02f6) (q (ReplayFast.packedGroup 6 0xf2c07a80b5012e10942b18e0d2ef2249c099889511be59aa07ac5a1157a03d4533855115d503d6540865702b500ae0048a928017000c01585a301ea1e4c41a85b70b6a1e4413f84a701fa614c2a8800a82af1f940ab8c948057258c05a85a1074a03d43c9879b106a21f42da853f0cae256c04b842501fe125470693f709820a8c349802b0a8e2b82064c1a30191054e1b1894c81ff025c212966d092a111c06640618ac65ad2001c0031842153400180610b4603fc00485b5106a1e4c936815317522c741d581a72ece076c1058db921c5082e398910b0cfa30b20a9c00300c2168c2da88350f265ab40048003174d018605a80090415000e030800302a60e941e485a306c622ec4a680970435054e0048afe82330e941e485a3001235a42da835310663714b608af680070f240018101063a054c055833d01fa0fec1e48118867b3bcc5bd4153863a0f242d180fd094e02ac67596db0aa204e619e87e48157054c1d283c90b4614dc15687a30fca249c0d5926724c23a3409c8135015649540db87470a3e037c00893be82a71dfc0a94119823209fc1e485a324ce498492a87470a3e5b6c2a8833d8fda002cbd14153874a22640a987e4863b0e941e485a31ade35a42da8833106a1e4c0d481ab05ba3d6a001c00917861534001400b874a499c0a9800a8007168c0ad800280170f242d19255036e019c26b88110efa1e2400542198a8e2f2a030c061043202d40808ad0843302d410c4061926e02d403042198012153454a420b951a06f60808ab2834f354433a8c1b027a2e920a4c3631ad103fe29f80ff0b4216d441a879302925ab4610414980122e9a07fc53f126e03fa08cc7e52db503fe29f80b500c2168c07f40618012018453440ff8b6a20d43c980f59c2e5ff202dc4270a26531402d40d58fea3062064c5950b1a12843ef40b5816a052406a80c91a0e034452f89df0f39032608c8149016a0b7c2d781672736035407a80c901fe13446468951165d03fe37585a10b6e2db441a87932ba203fa064c0d50232052405a82df01ea002402a85af02ce4e6c37585a12bae0f0c5318747110649b4064873081eb04640a480b505be069c06ac0d5016a0f740a48d0713be4b840d840d5823202d40a482df2bb203542ab84e30b5e059c29a859508fe01f407a84251ca503562ab84e30b5e059c29a83e301aa11fc03e80ed0379069e2d781672736155c2718535033e1c8c2cb852d034e082c169847f00fa029478641a78b5e059c9cd819f0aae138c29a85970e4614b431e86fd0bce129405295d8829305240d38219063a1344597431d816a282a10cc59f1262052418e821886431e4c41a9852843302d452a41a78292167c05a8009034e0864190833d0e2216dc419926119ca2c2cbab874d114e2cda19ec59f016a151c45384131422245c5014321851e2bf45009685128e2c1a10cc1a7029202d4004832102f633ac10c43219bce2be2132c6d70b6d069e05a859f2ba2069c1ee814d1986229c53141a78b3e57440a480b50012069c6dd8ceb1481069eae88a2b144e02e4ae797fc829302d408c80090292069c13284d315fe0c84c2c8409167d0c861908b3f0cfa09a46758b16864324845934265834e167c08c85b7106620d4930879304ca0c844bc80a9114e3394c2c8595162a588c0b2927515ea0b4c27e857d0856130a190c1a704ca61641ee859f0b6e20d49368519016a0024583950b1b9a1974160c165024909962cf85b7106649840d3800904ca33ac58d42659aba2be20d3c2c1029302d400481491402069cc2c8409142107561b28866834f02d40048a0102f733ac5024149816a04642ca832107ba61640a48a63034e151c377817b2522219c438887910f649843de83f32a52588c1bc8a3902ca49d416981250afa197413280a9098610ac27e8a1a834f146405a811900120a3c2a386ef19e610942b1826903aa19e4370936d0bc2493434f8de88293002408c80b5064261642cf81a7114e61641ee85950b3e14642a384130b6628f4419816524ea4984169857b2c46288c27e80bb2dae0524215863f275214520d3c5950b3e0a3c67d8a310a8e2894c30816524ea1afc16984fd0af605240d34321816a002419089d1144e10245244321801204642ca85190cfa151c66588350f2661140548dcd24ea15f426481f11c8509a62b1887e8433002458c871115f107562b184250b2a373c457850c837b0334b35415d89fa050c0cb415b878e0862071c3590de6132a05ac119049a056c0ea80b502ba038c134828f037a2fcc58889c307aa393a134ce4717f5038e0ae80b503aa056c08c824d04d2576c0ba81650b42038c1e582d3019a00840488655032a0d4c29f898684d32fcc4588b1082bb0734147840903a902d60ea80b50cda0a3a05ac26903aa056c08c824d001220ec6bd859d02a202d40ae8b02816b057405a8bbe84d307540e6817b051d075608c824d04d2075419e8355037b0c840de435598125b845ef433d82b6046412681d504d20e9419e95db02ea05942d080e307960b4c0668021012219540ca83530a7e22ea19ec00917e62e747898b1083ab09a40ad81190b3e27440e681d52bb605d40b2832101c60b4c0668021012219540ca83530a7e158c43985b3106620dc93087690dde54a438f864916c5075614781d50a8e0cf4b708bfe867b) (ReplayFast.packedGroup 6 0xc07183d9007605b41b682f1206e0e7c1c0834b0dd632cc00480ab05a6075406a8adc81572a6c54a8a8f01561b1c43b8769137d038e18780b501c60ba417685a30b6a0404192883285d302d418780e300120ba41d8833d117e0f4c011433d8b46000c00483db0b6a20cc41a926d29d659845cd42e9abca2e82071c00901c60ebc17481db272e0a9c5a94325a4c2223218ed71119a90c3e00180b500120ee4c2c96850e9a40dcba2974904bd0b863b084bf14f5097e45f825f02762a2c37881f505563d7212fc7333021035609e825e807700ec09d82e1007602d400480d485d32b744f28aaa81c72a6c54a8dcb1515035606a82e92b26038c56c42e995ba3a2457042e18076000c05a83b92d0a1d3481b840106a60024187813b0b420c7436682e905c10c76541975315490c3e37f88bf02762a2c54b86f31aad04ee2d180b911cd00ee05a800900760354080813b18de2b64176d2910b461d9a09dc59f05da038e56e86c906ca564206ac3af01aa038c54a8bcf125a0f5c09d40d5952e168c06a40e38b3e038c176c8c10b69038e2cf889f153500ee00180b500120ee4c2c9685206e00ec1768101135e31640718bf085db2b2c1768ac880772e5c5488bbd00762efa176c6cd027a34f440f87d32b310ba61d481db1ec90b863b08aa685a72b14b808abe858b0d940ed82b919fd099630686e084bf1b341b286490b0a566212ac71b0d4501861d481db00c10946176825e81eb133420c854b01ea20d42d9856b0ad212ca07ac80b1032365206acbd3113e2f2a055d4eb153501861ab971c807b155c94d4003816a02ac01e8ab10006035c6a180d50f3d00f601e82510156000c06b8a4304aa2c6a01ec009000602ac2d0825104ca03d402a80d707ae06dcb08879f0f2600f40d480a9026615440308c0e81eb035c33e80f5058a2df403c807d041635642ab8cb4858b043c16283ab07ae350c6ac96110f3e1bac491853f0f2605840d589c927310b165d189051729099612880ab0006099400480ab0006035c02a82c4858f040461642c580120f5c6a196110f3e499c3c9926d007a0b14b568b1d185a5bdc3dc8730858b2ea41878bae84cb035c2cc867d07ae350c6ac96110f3e1e94375853f2efe5ecc4e38793110e611493980a90d16131c26286a309024f3a128c0ab016a2ac210dca8d15665c0455c41df917e5ab45b341a78336064c2b1814e81c7055407140ab83be069c2d1800301ae0f240db92670fca252405580092db628020efc1a70b46000c06b83c9036e499c3f28d70834f02d453880ab000602d4bb0936f11d627e2055c0030156168c06b83c9036e57241d285a311dd02ae05580df816a29c2055c0b50156000c06f8ac71b022a0206fc0b501ca03a406f8a7082f74a4456740df816a00ac1d28009034e052405c81010dce33ac3348ac915422b2c56780cd021e24ac01040ab816a29c405a85a101ba5c343f287e70fda49843c9881d24ae5ff42da8133015202ac0308656815714fc3c997fd015202d4ab197e30156609c28b816d05c102ae3c996ad24ae49b41d28add01be0f2c055940a82bf0174087c15f05a5037e3c982e92d5a2b7206ec0b50055024e2d184d104c9000e049800301ba25ec2d085b7106a03563c980d481bb000c04980b5001203741e4894914aa282ca1b8cf681bb16844fc80352ffa1e4c41a8c470b6d024e05a80030012024c2d08ab114862e9c58d95d12b8a574c3b1879124ce4984b3f8cf10a3e0b7c080810f1841024e05a8003001203742d08a71079225245008b71141a05ec334836305be28446b480930aa2281a06ec003001203742d183c9129228b4a1b810119d6246c6b48a5d05be024c3ba40dd92a202d400189f881570b8c435400ba52215443b34003801602d410d800300122ac41eb8b1b075e2d9460c8ba712d61fd411f80b90f221e5c3ee926724c21dcc3de82c5058e350c678927304be037c06e86230d1a077a001c0ab0016086c1eb85a1000630643fa87910f2625cc9308835184649cc6a485b70aae138c681868b07be21ccaf48097023a15c4350421b816a002c0018ab10436248407a8c2684371684105855709c62c6c1d78c0f0436197433e8c270aa2257a10dc5510b6a20cc41a8d030f263514a44420b87ae304c2da883302a74984a948c2282730f5c4b58c2712e60466336840c81eb025c2b184251c1a165433e890b064902ae05a8ab10017046400580ab012e02d41e580f5074a04e40a98009117e360457f41398272056e1d283cb02a504e60048bba81eb00245638149017229c2055c119016a0f2c00580f50b4604e40558d010b6e13345b78d81164d02ae2d18b79165e02ac0ad4139801204e42a88bb282af00240e88d871576377c56781410aa2215a08ccd6302310526bfe87930fce5c3454941198016082c08c815711ba05220abc3a507920c7429f85511de60f244b983632e1a055c61c41198012086c57d85510231086e10d855107f62ec210dc3a50792168c128420b816a069a0e8ca69152222c454d41a78b4200240e88835107a1e4c3f7970d14d2354454841498792052209cc8bf0b4600240ad8afe8017002c0d383cb100204e20f3c36713d104e6004813903ce15445d980ab164d04e62d183cb094e03f445f8973041604e4b86420b8aa222fc0a4c5a30291069e001800b016a))) (q (ReplayFast.packedGroup 6 0x2e001809701be005c05a800914d229e409194d92521000e00b80b50056037c0ab800b0012000c0558afb11e2035667380dc8157168c26685b7106a49b494880aa8007005c00180b5007600ac06f8157001600245968b07075613342a880f52bca03545a481d11629002e0048b3715fa29bc59285a30015037e00b802b01be282c0048b2f0e222bfa06fc003005602d40bd8017164e000c01580170e9a2cbc065c4cd214d00ae065802b0076005c59385630cee2cfa06ed6a3081900ae00b80cb167e037401540cbb0b2000a015c0df002f00ac0a180170b46002406595c52ba22084268879b2d62315a065c01701fe050c0158009019604644588a62823328ac452811914b5032e0a68547081204ec52d402b8076165c00183b901fe050c06880170056168c3a6873f2b461b44065864b049602bcae281992ba5092e01d801701fe050c00185970e9a568c01583b90e7e1b44065864b01a22954667813b017206663c88f9b24c21c2c6784143802e0ebc004803b0056000cc2c80ff04d219e40cc813303521e543e787970f7a03540a185630cee151c0d884e32cc61afc9b68c7b0fbe128498f80a914c60b145e441998ac6373cb3584e50dc103fe00b803b0056158c2d1809701fe358c09180d7013a02a4c1e9845019a1e44b3a819482f75a1417640ff9ac6208c04e805b812e158c21280ff092a37ac24d402b801200ac02d8a4d2b8a1e6c43e817b188a4a445d9417b8056016c00b85a300062934ae898591ad5016e00b805b01bb168c00580ab8aa202aa02dc0170b461ebc1d7802b0076000c004805b14621544324836501aa16d409988370ed21c7c37585a30b6a20cc93383d72bca25ccb3f8a3d036205441b685570a72201c0cc405b802e168c3d7802b000600ec05a800907721d34c2c85970e7e1afc2a882e90b6a092c41b4029805240d2015c017075e168c01d800901ba00ac458805b05c205ec3cf88350b6a14fc94886c910ee21ec9e687cf07e604ccc2280a9023e035c0d981b702a20ddc0cb835303b60bba170d76704da155c2048c3880b703740048bb28057037400b80030012016c01597490e9a076c1b28d55205e2ddc1b683f504bf1b2c5f6402b81ba005c001803b00120764bb3826d005630f429f813a80b7016c5dc42018aa216d20bdc3af0f2649b4c228e390e61037600b85a30aa216d4419883524ce1e4c2f9984480b71d34b429069055622fa015c3b90e9a5d1a00bc05b002e00ac06e83a9007602d40bd86c9252221c443b887b24c21f3c1f995c506ca076cacc82ef02660dec1bb87e32a5227dcb3681b082f700ac05a8ad68057016c001803b016a6164bde80d10e9a00ac2cb83b90012560412f4017816a2af42a88009016a016c0bd82e10b42005c948820110f50b8602d8003016a00241dc874d30b25d1406897bd04bf076c7b94201816a20742d0861d0b6d05ee547830f13dd016e004803b02f6158c04b80031ac6048c192805b06da038c12f80b5067a08020bdc25f000600ec05a800902f62a3c56286c90cda10249e68a9f15820746099836d0fad05ee2a880b504be00242d085b5106a1e4c9368d5105c205ec0e842e1816a097c2a885a10b6a20d43c99845015249b400497671332542c1708a9a84971da412542e1800600ec05a825f001228d41b6810f00ba2b5c54086c903b60d94ad9425f800600ec05a800907721d34c2c85972d0a40dc200873f1a961afc12f855105da5d24547425f85c2097a187c4d31055016e0f4937b2982016a100c1d10cee2a6a0f8c1f11a9656349bd974c807700ec05a820114e6168c0048b0100060c3c5a28009160223f42048118861f0ee43a6968529762bbcba98b0e84030d54187803b001204042d18201160d0d5608080030e9a0ee4a5d803b0012213457b430f816a00ec004810114d1092e1b2979881eb168c2a38ca4807703d400180b500122b4401d824b2b8a1e6c43e82d398ca4a445e1424bb0b2168c12595d0807700ec52e80f581ea0b4c1aa830f06ae157400486e312b90d5e05a96a700122a6c2d1854d1a210c3e1698009007602d41ab970113de168c1874357820228c217aca2f05e90d56169803b036215042cf95d30b3e0024080830f936228c2169c30f00760b4c1d4854d06a90c3e01d800330b203443a689a5007603d4169800330b203443a680b52f7236ac7cc8eb50aba297a169c00330b202d4004802b05a61534bc39685117d0b4e2a682e881eb153405a800901ea0d5c187889705a50c3e187835781ea00ec05a8009075e27e42d18355113e28c207ac03b000602d400480f506ae6164ae988930b4637e21abc9f514520ebc1aa40f580760c3c0019859016a002417483a901ea0d5609e80d481eb5ee44fb813d01e90c3e269889285a70b4c54742e993de04ec51541d583aa3dfc12d8e9483ab442c47a91928077000c01d853f016a002418781d505d2025c6b1812301ae02a4192836d01c64dec19e8a951736168c1e78e5f0f0d0ba60ea8009061e00ec05a82e90a8e1544ada8abf131e312ca05887124c2552c206401b8036067219ec1db1d5e40ac10b902c864b025c00d8cc4861f000c01d80b500120ee4c2c96850e9a5d14176854d2e920ba2176c0971d0e358a174c551176907562a6803a81c701ec48e40d58b4622a42da40ab87ae008a01dc0b5061e) (q (ReplayFast.packedGroup 6 0x3ac401180c705b6086c011800300163ac40638ab90cda2a74948887b07e60b6c00880970196353a063c0230006002c75881bd016f000c005824302f9008e011810105b6000c0058eb1016e037406340e7823a0a7c0fd803281bb000c0058eb10022025c0a480cb815a046a063c3ab07965b743738aaa816f19a456e40ad81d2039404b8563019a043c6ce84272bba144c24d816d2bd6273c6df402385b6000c0058eb10bfe02a40a4400d90e221ec93383f3036e38544bc400b8022025c001800b0b46008cc2d873d0246048405480d7015a22fc1e981b72c221e7c3d285470f26221c0068d4f2ac62e82056d6c312f1008e00580ad00460f5c06389730cd200345e44023815a002c1eb8011012e008c09c40ad815a002c05b80c7866600345d340b780160f5c0638011001602b405b88bf000619fc1df81af012e228c06580a904f209dc08e8245294e035c07d95c90532153410c40b7917e06bc00198070b2e293c05b80a9174e032e1d287a32ff902de33f83bf012e09e413b811d048a03ec009947680470d8c4f4400b8022000c04b80b70196616c09180a90046002c56b8d4f0f2620d4c29800d1525008e4bc87910f261e6c930883510fa614c94895630045032e05b800301ce002c45f80dd019603fe3348a9a81cf02dc0738ab107965b7456b40e78202004400180970246048405480c3017a039c4bc80670f26067c3f3970d184102de001873d000602b400580b701bb22fc54680cb87aa031a05bc003015a0f2c05b80c792e6003205bc00b152502b60808011015a000c04b81230242030c05e80671842158c2cb819f032a293c03e850b092902b61b18011012e0c14091406783a62442011cc091a0e2aaa00cc5a106390046001802300ce3ac4008985b2b2a5a141ed80192d7e097c5dc4019818e2a3a008c02300ce02dc06580031d6202b42d0801101ba1054ab186f112c2305c32383b3003103765f6866917ad00460018eb1015a0f5c16d88a30021032e0018eb1015a0f5c06783df2c26055c0fe81fb0022173ca568bb2816f008c00180671d62090c00385cb198e02dc5f384150de221ccc1440b7955a22f454f40678046000c033985b0e7a02dc53f8973001a2ecc53f8973018e3114336894501b9031e562866d153d02de00180670e7a616c011800b188a19b45f3401192e6004460b896101b900463348011187902b655686691589019e06585b1015a1d4c011800300ce1a0406389d701fe127c98140ad8046032c001867f00ce0a0c4eb946911b65a72033cb63157a303c61a8973001a2ecc008c41512e60e942d083632e1a448c69b8cb92f121f9405680b7026a019c9df8e8d0021032e0118c0f0006002c1b18ceb04663102011c0030196090c75885a100460edcc2d968507b60804419883525625c440e740238006032c0ab8003019616841008833106a49843c9816b0aa2000c75885a10402077c419926124ce09fc07e95e502824bd44ce83d72abe4bcc01181c312b230244ff81370aae18aa0a0c5a1040220cc9308835000605040f08ab929262a320f0cd5d16da19a457086eb153634ec0e741df907a1fbc41a926d1066154494880031d625c340f092f5157105ae2ff800701525ff46a440cb800605ec06540ff8d0203fa065c0cb117e000c00581df02d6616c2a895e507aa2a8c0118bfe83bf000c39e80cb0006002c0b5c5a10aa216d44199261117e0f54b11800d15262eec5d38773099a60c2065c00305b6228c06540ff896e61ea065c003019603fcc2d85a10aa2092c2da40ff8b4215442da8835107a49b43f792912e1a309a065c0cb000619fc39e80ff0b4215442da883d0fde5c3460c40ff800616841d584cd0b6e20d43c981ab015202dc056827725f60eac2d085b7106a1e4c0d48133107a1fbc419926124ce5c3407f8ab112d6389207fc5a114fa077c11b820a8197000c065985b2dc2341c37f800104aa26a440a8bee819703fc0658293075649d4af0859d03ca0f2c2a8816a819716c43a980ca83c35c340e140ff875615440f080ff05271544af28bee81ff000c33f83bf24ea15c42ce8a4f01fe326c1a989d5183107862a880030cfe0efc1d584cd0b7220d43c981ab015209e41c595d70aa213342dc883324c2244c0f042558b4213342a885b3049720cc41a926124da4a446a041e58b4221cc60985b3106649840f0cb652c46308a0e8c2991b9106ce6b180e90b9e025c09180c31b3a090c06383b730b653741ed81b30d2a1a7434d88d104ea0e74095969d025a295c0ca41b387b6090c68f8e49260e192c12a419f8ac63b8a0ccc36b06b505f633f874282f71a0414180df0eda031c0ab930306ea047c09184a12a1d055e340828301be031ca35414da1a6496a064c0c90fbd050e1b5817c827716540f0412f87560a9a08cc3b10fc503fe1c882fa81eb5f441364085879a0212045c53f0115037e451976681a7079446b40b59c8e2402055c5a31c31024e0cf8292807722fc5aa400d85b60032015c12f05b1005e1df972280173ac414740038012005c05a80df0006002c0158a710b4600ec500929110f60fcc667403b89a2573cb0a402b801229e45088093160d002e00b802b165d000e06f8017007600ac0048003012e158c00585a31ac6048c06b983d013a03340698195084e054428981b30d7e1e7c57f8cc1167d) (ReplayFast.packedGroup 6 0x2fd2269c00317d513460018be0899b000c60544cb80063122264c00318b5131e0018ada8987000c60144c1800630aa25fc003171512de0018c708967000c5a344a58006319a23fc003189911260018ade887b000c62e443b800630ba215c00318e510a60018ac2884f000c566441d80062aa220cc0031531104e0018ab6881f000c4be440d800630ca205c003183d10260018c1487fb000c58243fb80062f021fbc00317990f4e0018bd0879f000c5d643cd80062f521e3c003141d0e860018b128733000c5a5437d800629da1bcc00316790dd60018b3486c7000c590436180062d0a1adc00309b10d5e0018c6286ab000c5fe43478006298219ec00316fd0cce0018b8e864b000c5c2432180062daa18ec00315a90c3e0018ae2860b000c62742fb8006265a174c00318750b860018a5085b3000c5db42c780062dd2156c00316550a9e1d785ea84530a9c15682c70426408c28e91b6843b08a410e90d685a74554889820f23a10b1e897851d20210ab68e5821322610a9e879900b21e10a7e04e81172df50a662ac85ab2ab90a4e3928727004d0a3e6678a5485170dfca22428380ee114206cc00301b1098e07b8e1e84bf000c7aa4255ad4600ea129c003150e2aa454c8e8b15c5092e738825904b63daa119c00303ca08dc55b8b6b07a630bc02c8233175908de00181e5185e000c11b8be100b22eb41e88232846f000c02c8bad1c8e2dac1ea823380065aec619420b80065c0462441e181ae078202ec3df0e3a01720f2c00303ca082c02c8bd12dbe31ca105c1e5178a082c1b1885d0fce1e4cb56952d0ac23182105c1e504162f120f2c23303c908d603e944a84670f2ca9488890fde35c2016c51b005a000210cc3c9074a21741318cb883cb079410c821b00060f2c11996dd18e508ce00183a1079608ccb5d8b4b1d6232845c9423380060f2c37783632d7639a4571421b80062f1a10cc1e504322f1411983cb2a52220c11b8b07046a15842c7821b0bed08de1d283cb2a52220c9368793046e15842c785f70af62f24397973d0d7e19742888d1b026606b405496b8846f0e941e59529110613cc44387a50f2616943778bc905fa2a544098d58846b2c1c17e8b00846716b42fb83cb2a52220c9368bc905fa0b4a10dc57b1a5908660f28ceb04170f2cb6e8c68840300cc09141fd884a473439a850c83f71bbc73441e580060164a97952d0ac207920f3c67d0ee22d34361948883cb2bfc4bf8ceb168107862d48db68227044c54a86c71535044e364811283bf074c46a8d1723a21c3c92741d38d7e20b468b92470e2a474a0e8d2bb0a71022e2ee808b03a2384423791f283a311ecc0441cf80062eb43668c2a838b000c37183468387000c59081db1759055e0ab8003136506f6001840e8367000cb9f416b80062c8415c8a4682bb000c1b383651759056e0018c428223094c4404105820a04240888e9e82af000c5238a0f055a28820a4d5252891050634f8702826f000c63541359b46009a08ec6e10cf65a5208ac00327a62e12080c5a711d103fe0018be119d22ada073d63b0e5d036e1ac970a8013000c00440c78006036c5c2402f8006591a004c1db1625001e6128003800600240638007048600bc07383e3026e0eec6d7816506d6176c297964481cf000c063959501fe039c08089d1102a2a72080c0030012031caca85b11c060662073c33301fd000e003800301fe00bc08081150cd2039c5d3411581ce2f2407f8321018e000c2ff80a901fe37c44b94101876e0402073c0e70a8e03fa073c007026a0474063800301fe332c419883524c21e4c4bc80a919ca050408a92c9147a1a04073414181fe102407f8ccb10664984672883d0fde5c345f14115818e04541db89431995047608e80ff19d603fc2048135184d04e64b7815c826f1bfc19a80fe826b168406380030b6a20d43c98979015217fa08ec0c71c7a000a063c0c701ff000c0038114818f146406380ff00060edc1fb40c7818e0a3c67580ff16c9040681b8dcc81ff0f54001800718d9031e003811d0202031c54488bf01fe000a063c003020204744f688bf022a33ac53e8d1d30b21c44063411d9a32000a08dc623104d0406329800281ff102408a40e7924a2fda06ec6350699032e11f94d0818f23cc5bd40b787420d8415e83e8815b40ac10b8eae8137577c9c84023a9861cea00cc3813081004603186a4801b4f846b1400ba4da1e4c1d9950b035a19740549448800f000c00580110136006400380230006002c1218011015a00341dd94ff018e0f5c4b99563016d031e44192b1184d02de2d18be317b22f7c0e2855d0469003600380ad0022008c04b8ba70b460f5c0068804815b008c008809701fd00662d880070ea6008c001800b0486004404b83df019603fc05680b71752153400c40b79abe0b1a056c3df0486025c08780ad01cd001e05b80c70006002c12185cb0046004404b827b000e529c06e80ff17b60404bd995e4820351940e840ff8792079a06ec0dd172a21345d440dd879227a41ae8b98818f008c00880970202056c05b8c208047000c008800b0046026eaca81b28047000c0058eb11562031c011800300163ac42d8875301fe0eec04d80cb86d636241ad40c78006002c7588007079617fcbc2828a8137031c2f1809a818f1f943f39261256235b2011c0030016))))) (q (q (q (ReplayFast.packedGroup 6 0x76c1bc43b18e9616fa193c751108908162ad819483670f6c6eb40c7826e0dd406381b30e7a0dd407e8137018e03640d9867f0a82081427385ff04f6090c054801d2e2601443a193590d1e0f0c89184c884cf0eac1d283ce840b0dd409b80c701b2150407e81b30cfe099c13b85ff040a5a74a58837122ce457c258861e84cf150433f83bf003a5c4c133827b04ea080c12296fb06e239b2133c5410cfe5a74028826728ee07bc3a185d90baa053c37e83711fde45ac8af916909f20fda102c3711eed06ce1bc80fd05720cda004c00909b1031e09b985906ea06cc06c8541040a4a5c1b8825f076214dc06396e300020af4378861c818f4a5c06c80fd0aae138c193827b01ee031c7d24327ad3a52ac973420586ea04dc07e985901b215041b8816b20a906ce06c985906e210241d88541079606cc0b383fb139a4a5c29d96e32bbe0fc430e82050fca1f9c3c9851f03ea44e48088327074a545a1fdc3cb1a7e0de20d9d85901fa0b7c1fd816b036661642a0883e88130ec4c2c80d90a8203f433e8d2b06e20b7c01786ff217a0fec134974f21f60de40ad825d1f16243c0448f0e87f761642a089cd0a760fc43f2926119ca0d521fbc6f109850ec6c2c8006836706cc1d583ce818f031c18e43ad8b4641e2199c333055e12ca1bdc37b055e0e841ac83fc86f7137c1ac803a84c303f406882611eb10dde88a82311db90dd609b834980060d1a0b5c2bd02d50cde0688f5704c302c4270837483bb0ec40ee866504c10b2636385432b1d0a6e31c844e837b586404881170d3105be046856882bf11f42fd85f50c2e3c92097c5d91edd03ae4c680ea8233233c9d4410d8aca208c04b81a7024103ae075829b02de1baca52810d083233c4441926d02325afc1774119853652940b786eb01d61064678888324da53a40af83f6821b03ac164829b294a04344518119037a04bc0af84c6823305bc3758cf1110649b4948829a821b03ac14d816f0dd604346718426821b0a6c948985b10e24984075816f0dd60434678837c81d705bc1ed80eb2db20462086c2c9053605bc37594a507b640dc1c1811910e249843648cf1021904666bd83451ce9043633383ad037a04341bd811885df0ff498e83fa85930d4ca06829b02de1baca528e4706ca10641fe8cf1110649b4164931d07ee057c1fd429b800604da136c6ef17a505ce2c9800282df0db40b940eb81d609b419b816f1ab509b61ef80eb28760cec73a425183d24dec02581228497233c9c8417384a24d441c194db01ae0f7c1c0834b02a238d41dc840102e61d44187893d0f4a221caaf816d085505ce200875104a24d441c18e3507be0e041a594db01ae05cc1cf940d294a0544364929110e221dc93387cf127a06f41b282ef06ee5aec0b6844882e710043a8825126a20e0ca6d80d707be0e041a581511c6a0ee4a068503294a0f3420c83fd127a1e7c3d2926d110e502ca85931d19e2557c38485470cba0fec1e9974f049603140b9425184a21002125c24b0f4109469a883b7294a0f7c1c0834905363dc434e8083810650a2059c5a3016632741e740b38b463274253824f01fa03442d180b3038605ac128813d0982194c13693ef297a158c73b84088ca703f4059824f038605ac25380d11ed109461d482510359138605780b909c1191e12780af149519061dd83bf119d18f61e583d5064118ee16c86c9060918ae37884d28a3f00ecb5684be89930f3c2688907098106a61d295fb03520fec09e84c8838b1d4c0e244e78a76139c158851e8c3f102c19e903309ad187626c8e590985185e2fd84611e7917ee23e85f508ee117c79345f588f611e4448435181020d443bc94f288fb18ecbe4847d08ce481a2f9c57328b517c6aa88e568bdf4e1c0348434842744dc10982d28bdb334cc2784988bd70dac64345e983ca376a2f0c591192652242be95528aeb15d4a1545dd9b7e56da2edc5912d1e55722e7c14b0fad172e1e58e2a8b731bac0ef45278b56156c29345b78b26348a2d9d5dd07ff014c09143c78732000c1e343978d8e61720e5c2cd0396555a0d3c117003505a6010844102d2069a1cac1431fb909463cb87950f7a1f3c128438599160e54009861e854316cc1b6839707b60e141508e4900f6342c31a861f1a621bb21c2c3db070a0ffc2d9836d21be1a7464b45b58ea253722d9c3db070a0fe21cacc8b2d9657ca186c39500620c322d8c7530dc6151c86245a386ce001a2d0c0d9068d167e031890c8a5f182430786a886630c3c2e984cc84ab00bc0018255099a107426c8ce70a5d0956001833104aa10acb5183d286630c3c28b8e8b0831095600180ab07ae0554198825509e10cc61a981f50662404c3ed81850f4a56f40904599af424e422c4c32103ea1342105c30504160b622c2c4eb2b5226d41c082748ad70e04b1a4569830a1f322acd7eb2f6115561d39548840f0234103448f891e013421a44dd88de13722a8d0a90a3a423a02cc3df0df21a12001c00300b11536001898a8a97000c2f7404f8006013a208c0030821137600184dc8a8f000cb94454180065a6229dc0031e0514de0018e3a8a5f000c603452d80062552291c0031205147e0018a208a37000c579451780062a1a278c003172513be0018c5e89cf000c52344e580063152270c00314b1137e0018b5e89b3000c5cf44d78006) (q (ReplayFast.packedGroup 6 0x1d3c0adc00306b105560968751018e0bec0a0862b02aa10a411e8041116203546ac82e905b2035ca3288ca82ab04b43a880c707662f9c683847f01ce596431d414180160ab2096c751025a0ba400582ad122e0502096c751025a5784214815505f624d406a82d8825b1d4423f8751025a0556c2c8304825b04b421496590e52002c156863b04163bac0b18346825b24d467382d881a704b452680d3164e213c0aa8c4481a7055462280d317ce04b41e5815b07ce0d743c68cbb1a6e1dac2d286bf02660b7c9378c3e81a7058409683cb02b60f9c0dc83bb059a06f43f287e724c21e4c93695291a9e3a74a85940b05be02a4099865d0d7e202418a97f701a506f6462816083730e9c0b083cb057a0fbc09683cb02b60f9c3f287e724c249b4a94940b05be2024a8241b7ac3a51e20b0c12d149905560ad952f02aa04b41e58a4d164e30d415d976a82ab056c2c9874b1a52544409683e705be33ac5d941498dde0b7a096c15502c204b40ad85ab2b6e156c2b98d03029105860ad83cb025a56dc2ad93870ae60a045628abf0ed6559c1a9835d02661eac5f3415582b64ddc3a5952d0ac2079c61a815b0b2656dc1e5815524c254a4620415582b61d2c9bb952d0ac2079c2c995b70082429c3c881e52ffa0dac3ad84ad211105263c887e5082a495c42e8be702660d4c3d5414191620c12069c0fd2bf65ff417480d32a5e57ec07e81490fce1fbc4448c3d24da05046478c36829330f415e9440828330f417483cb07ce2024a9482de825b0474620412b874e0f2c1f687e50b5232e43f387930ed65b74123411d8dde16941b388d8806b00d46d389f681a7191c63e40cf8a3a425203fd49f309100ee9d380d3030a048c01d816100fe048419d90df050e00cc98480cf0006177a069c03b02c2059c0c293a7067601fc0f9815106a6034c01080cf068e384c19c8053011610a42a584d307ae59fc161832a81a7061406983471c26027403340d380760cec067c5ab0be608b2053c433134210c2033c1211d360d1a01dd3f7274e061424c803b067601065f487b080774e9c0c2815e8063000c3a9402b86ca0f32005c00b30b60d62005c3b730b600ac1b7925d07120f0c018808d018e002c14580bd00663a4ca328311005e1afca0e94ec801700c4046802b24ba0e241b783b7001602f413880a6801700ec34f869b0cf619c432e802b24ba0e2c0188097076e53fc4d6985b018e5654046820307860e3c1c683892cb20dbc0018273023e03ec052825f008204cc0c6830b0016220c18e85b919e1010606b83110d7e1cac4389267063a16a40dc81510082065c18b85572f41010618880412eee155c36240418c86009c9aa86b30b3616342ce81b6806300ac1b795952cb200c40339624806300ac92e985b018e5964aca836f0076191434f828b024202f400d89110a7e064c099835506be1bc438f800b10c900aec2d803b076e00ac9519351071600c4020814129625892033c123024202f4651404180564a8c1c583b704ea00c49a8985b00761a7c090959b2c4900c601592a307160edc9a8985b00760234048820302920fdc0a0885e805700ec1fa985b076e228c01582430282019c018827304ea030c33d8c9125ee01040678de3092d010601d83f50056090c1db8067006209cc061985b04ea19ec64892f7000632f408e869b257e37dc32e82a913a6050413f80fd049e0f9c095839d025a034c020980d1d463c0476682eb0435010680b9189233a3bfc7f890e522fe0104231866a81a70afc3e287c30f524cbc0698155044640d48069105222a118c41741559d4a3d1c0f18ed681a7089411883771d4e18a476940678486616c0de4031806200ac01d83f530b6019cad5803104860edca6d8e49054217541ce80d303dd019e01582431d62616c063803b07ea000c1db89e11a3e0e1406b80e90d160e74100812d0256065418e85a907ae1d24441888724da1e9494881b909b20554a0583d30aae151a015c24501860fdc12280bd0186616c451803b00560234308818b1bca061414f943b265a1a7c2c286ff04a900ae12280bd018602a4c2d80c7114600ec00183b307ea0edc090959b00ce0fdc204865d0cf609ac154950b10e221ec93083f3035a04cc0ca847d0aae158c01780cf135a0e7401586b50a2a15c467881c104a5102612280c307ee02f4090806730b602a4063803b00060ecc1fa83b704ea0e442278195026606b43c8879b24c221f439785470d6e0334129807d19e21bac204444f8242566c001847d0aae1bfc227447d8dc6151c66e444f8d6e155c12a44098766000c0ca8539026600bc0d687910f36498443e8cf10e5e094c35b854687ef09c4b6587d8848b0edc122827904e65b540914245848a0e441fb812302df1844275816e87ef616c12f403b87ee0d1c1db94bb00065bd4a6e840106de102401d851709be5a8c2784409876e52ec1aa840106de5bd40018409061e27741e644099d16086a1fbc0fd2dea0edca5d823c86b30d1c06c80c706b21b2410d435986b20d1c063872901b208f43a9825f0b6243142d781672e724e6a1acc23d065b341c12f423d868e03641fb8419083a031c1e883ab25225b74438841301b71bc41e88359058649843ea80db0fba1d141968517047a56ba1fbc3f706a90fee94880c687ef0d1c06380d92a9e4a4410d43f18436) (ReplayFast.packedGroup 6 0x7766ce85e482a700bc0c8955d0b5616042bf857b011a024404b8591030a062c138817b02de184414389632802071c1eb865d0a22047c35f80a303ba0dac0f28055184e1cb40a9887083bb0dc41f282f705fe0e720e3c5f10bb505bebd8943506e1056e8ba917f057646420a2d17305b245ba05bc18b0322061401780870b5a07041f1961d2841021e2d681c10712508404885010be604c2017c353005e0dac1b68087012e02dcaf082df04ce0214003413b810a0f3a05bc02f06d6086c017836d016e001a08ac551200102de043809706a600bc1b5836d04ce062c09d83cb068e0af405b8e590fce131c3c995fb022a109a09dc097068e0af41b5836d04ce062c1a983c90fa202dc3f387932bf60d5c2728115acda039604282de810f00bc1b5836d00ca0d1c07295e106a6021c1468007057a23143f287eb24ce1ed411d831d03b20f2410d96dd03b604dc1bc85a904f60452093c8c50fce1e4cafd84e481cb00bc1b6806505be0644175828d0dde42a4055d3cb000102162d286ef0b950196001802f06da0dac0c8818b00ca1d4c14680030b6242e412580e480cb0194017836b0006064414680850dc6151c922941704b648548fb82ad24550216017836b000602441b6810f0c02079461383cf0876339c2094065805e0db41b582eb03ca10ea017c25f06760d1c017836f00164fbc001808d012e06140c8818b084602140558065119e049c97c86c4824f233c9b586210a7102ae3718547038e36947394085a7de000c12580e50a8e096c055808481cb144c27193e91a1d02ae9f780030dc6151c055824705764f4490540aba21a45341069194810b440c8bb820d2281019627185110ae21dda017c37106760d1c0328003011a024404b81850322062c1dd808503e60514a3297c3283203e401740858322061419d8347012e000c042814528ca527ca0c802f8ea61bfc0179225249a0aec901408586760d1c048808d00ca0eec382803304f2001c1e5865d1cd6031a032c33b068e01940e68003030a0d4c1b88007079602141be830f07460adc20183eb098e1f9c0a2926d0c224c744b18426810b0cec1a38097051a01941b88007010a023404881850322062c1a980c70536039418680ab28ca108c29c868f054618dc1c4837f27ae279c3e040ab85b602ac10c40e5a1521d5ca5c82a30d3a32ba042c185039a000c046809106a6035c0728d9d191205bc0a28127010a107422484a3098d02160558084824f0cc421540859c960adc1d085d30965019619d8347012e0d4c0438de5024e13441b183210b120aac14682390f661efc042829101ae1a2c001875300c9049e0c2833b068e025c046837106a6021c1e5815b02760774093413b8006146c2788403097e15540a2865d0cce04ec19e41dd82b607d41e580c7074e0fac3f587b5051a08e2093c2db000614b426683a109be0e9c201823f051a0fac22a84c30fca1f9c3f584d7028a1eec93687b5050e0774a05950b047608e4360825d0cc207dc3ee81271ea10cee07e8358808311cc020433988ea0102195c471008102260448040862b133c020430d8a9e0102182c46f00810bee236804085df11e402042eb8a920102174c46900810b86233804085b3119402042c788c60102162c46100810b0e22f80408583117402042bf88b6010215dc45900810ab622b8040854311ec020429388ee0102146c649008109162a182448517156c2ee427586d60e52037c62d00dd05ae07e816a807300e426e41cb86d6072a139d377000509c6a96800282ab05540d9426b870e0c3212dc609091d095e2db81b284ab135400141a58766069205dc3df017507e60c38d7e83af0a4c0eb406f80de110c0fc4253a832615c045424f8abe17ccb35424788d601020adc2b70562146a06dc419083a056c005837d0752036c123415b82b61d4a123c87107f61062016c02d1901091672084ff0d8e0dcc40d951e847b17242f74105820a4152118c02b296a1a9a105c2b9057a2c62101c92f135d0806146804083e700cc2c341f1814a047a0f1c4f520ad06f624a81b987360102012ccef0081007e012801f01f5022e045849b008106ce00185a082e705cc2c985a082c7058c22640e9812e358c2b2882301d206ccaee8ded00a65e7c35141b38d3a512c09641ab8dde297a0b1d44b2c7a114a0b0cc7702c23db412c8f9082c3095c12d910682bf233413b4155877a05063a58740825b12640af8040822314bc21a40e7883e38cc01540d387fa33ac1b1402b892e33f4020400981b2002c1b2835307fa02bc00480fd077240dc11e4009849e00ac1af80091b2e0f640ed80fd049e0bbca85865d05820ebc20c83d72b8a53d40888790819716541d9879324da34b40d5950b0b0610b2030c6c701cd01060698c0f025a55fc02080610a4e04b4a6580ca808304b4bab804081971b8c4a590c480c304b40a0806105c216842a580af02c257143cb87950f7a1f3c31d82c480c304b403084292eae2f9c00183052afe5a8c16c406182820ebc09683dd2b3a0b640b08155068e5d5c866863b17ce0e0c03081b30f96032c1634155825a05540b0c729077252ec0634155825a0f74ace82d9060a18ec0aa82e91a0e11fc0a080af1d6a132c005840106da07c45f382b903b61bcc87692cf21d505560a080af1a4e21dc43c87cf0f7a0b12096c12d02aa))) (q (ReplayFast.packedGroup 6 0x7f414e838d038907f62c88681256a494c34b41c5852a02ea0e0c0fd142a02ec9d488ac836f03f41898df32f6e32dc0db837f07761fca0dbd557017505f60778561012603f407f86e3027205f49498fac82fb04248514139857a376a07fc0ef01fa03fca978a1481ff03bc2ad809301fa03fc487810ba526387a07fc0fd077e0a741ef80ba81df064404980fd09ce05ac12180ef0aae0b7c0be80fd02d6139c15e85a30b420f3c07f840d0d920a341ef907520e60a74320939081df05ac07e84e70b42168c07783bf053a0f7c1ac40ef83220712076d2810381024e08580ef012603f40768861064e06da076c0ed0126341c15e82b316c9042e08581fd01de53e42d680930ab657541ee8138821707f407794f90b5a024c07e955d02161d4450a837102720eecaeb81672bb20e2c869961d2d41042e07785ad2aba1234a7c809301fa211430d8573050206c409c843f01a2042a0fec0ef10d2055ca7c80930271042e175810a82af156c96241398dfe26bc00082b51245042e75e810b1ebd046628c80ba81db03b4077c09301de0c9415a800b000d03be04980fd02ae0f7466180ef055e0c92077c09301fa055c68383332cb2146c1fe83190731024e1f180fd0126575c07788692d0a36d44cd40ef81260f8caeb80eda9f202ee07e8a128127276412f81fd02ca576c07780ed0176024c09c80cd019f00d40ca40bb82ca07f44ec80fd0b42002cb42836d01765b5c2a6813902324fdc2a380ce83fb276407e85a103fa0594aed80ef01da08e42b1824f0126002cb4280bb0a8e1b8c097907503d6088481e409381fa16840b585b10cfe1dec049424f8472158c0fe92750af6059407e85a1031e0db4a1a816b0b6213f42ff805104f508e60fe80fd2bb603b407792750ae215ec0b289d90b420f8c2b380cd021e13f411c836d04930af4003423981fa064cbdb8047009a145411c816b2d0a046405d42398ad609ec08c834a83fb276412f41e383c60bbc1238ef683c73bec020917083bb16ac47c41b38d624b7c0d986e4838321241a641a3802610d20d0d387213642a40bd82c52119054e8408153215106160c881870ab105eea0c8c990241045637781b081933d1c91a82c7243502de68994430af24b72053c6e31d89021e212872303fa0324286849f011e3d2a034c55b03c900d6016802f0322223a016c02f0322062c0348035005a16acaae80a6805b01a401a804d010e026403b802f030a06440c582df005a0a44aae857b053602da043c035009a01a40438115005e06140c8818b011a171c2ba85f3043205bc2c8817b050e1844adb94191cae077434f979520be417416c9058806b01a40438115005e06140c8818b28be00d413881f306a6506412e8599052e2acc4a78ad8806b062c0c8802f00d2517c043811503421234a97857d121e5e346b080351ead06860348087022a00bc0c281910316078c1b581a12b6e02da0d0c18b0322045404381e306d601a40178185047602de16f94190dfe00b2034c087022a00bc0c2819103160d4c04b81a1108a1d2c2f9816f088207040d18249288e078c1b580690aee164405b82970d7e57f417b82ff00020a2c1ce892303560f0c6cd8cbb159d01a60c58191022a021c04b802f108a1d2c0e085f3288e078c1b580691425078e3718297156627ec56e8a95057a4a920e0c191005e17cc422874b012e02540438115030a062c241823905be00b409786ff0b920dac4218e7d04f1068e04b8115010e5e5c0c58191005e17cc422874b06a607040d1836b03c61ba408986e3052e2acc56e83cb19b1078e2b8850f0dc60a5c56841c1849e0aaa0d1c1a30b56284a0d1d79706a61ba40f180b79566068c5524087805e06140c8818b06a616b4a7c9421010e0704aae848d01ae0f0c1f180b728f2269c374857314264e0c11c86eb2bfa0a5c6108b81074a0fb43f28a5d116a0a245f8429789ee0a5a155d79703c62b420d1c3c5074a178c3f3926d1b5a366c4078ace8293052400041a18346068422042798226033e85680cf2005097613c908f21520aec84041fb83f60bec195909a83f741fc149907c82a7091c84e4115822a07ec12e81850322054ca0c93cb005904560fd825d283200bc0c281910316054c08a802d04f20134148955d0af61bfc14dc12f0b8e0dac21a874b02324fa2148c12f0865054e12e81531845029e02680a682a707ec0d7802f030a06440c5835302a6035c94980910be607cc0b781e51b3a0dac4d782b12d8d09e613c82d9065641ea13cd08d057e41fa0a9c1fb04ba50640fd81850322054c37f812f06d64aec0f282df051a04520a9c02f079206bc0c2819106a600b400082df011a054c0f285f306d65ec44d4834119ee271212ec1fb005e06140c881f2847f544411dc5731b7e531c63f41fb805e025c11d82df047e0d4c0fd423f908a1d2c16f8c27102a25ac5ed80d506d62e9a11dc02f030a064411d82990b560d4c03493770ae636fc3758e691a061e4460c9615184d08ee0c58191030a00bc04b823b0b560d4c03493770ae636fc3758e69148a309c68188b68477163caf582398b56120c2f98534843301340fa843083ef07dc10c91ed057648aa10cc2c3055a47da0fbd21523be091c90541f58b1e17320eac2c5057e47b20b0d109220a0aec880402980520754161816083e716ac2f9884b0515) (q (ReplayFast.packedGroup 6 0x3ddc8b081031f7508b6116907c83fb07f479a423b84763b9a11cc23922e1042608491f08487194414286270d2108ee89f82c1228507f60fe91ea84733bec160917a845b3aec160908a843f3adc163907a84330c14760421583ca309a108c6a7046a00aa105c5651bd612520b9c38306fe586415293130e3903fe0b980ff1d6e0bec75f40ff854203fa0fec2c1060a482207fd081060a03fa0fdc2c1205107ae6ed86e30421078e0f182ad058e3c820f1cf2d060a478a077c0ef24163cdc16091ec83bb1bbca9494e30e31072e58f8b1d161229b42928ae6838b16ac983822d18fd070618282ef23e906deb3983132f42193a0c1c995019a0862022c5fd0c0647a201bd035006e011478a40ef81de477c1638f1c81df0c14077417381fe3aea020d0892162010476441719cc642220afd3571c41056e3198e0e82a752a44ca812280c7078c8b99187060a3bf2008c0110ab605b41b5823b033501660fd8152802316840b6836b00224bcc403834d0a56066a008d4a502e61d4c02c816d0ae215cc29e85350df21bdc2ab859b00c6004435486970bae193a02cc16d28ca0daca528173059a15c42b988ad2aee01643a986f725f214d42ab859b0022258c2cf821f02ed05162b885730289056616687530c9e0ed41b497e88217042c0ac9081055a423a0acc2fb058a41ea0a6d2a92651051619f8532826f04dc1f08145029a0d1caeb8236829b04dc0a282490165051605a85a0826f04dc18e812b86ce04aa09ac4f11162146a059c1370166086a093c2eb051a1c8208cd1bf23520afc8d9410ba11641f415f909c82133cec160920e81ef056c0a282bf065645f206dc0fd00160cda05dc5a320a901e603c85a3068e02ec093840a8177393400340b3a54a001a03cc00b068e020c19b40718a8e26e2024c3630166102a023c1bb0269006e02380bb0106012400d86ff0b5601c403c409385ca3fda03cc09301fa036a038c6ff00e201e403e827d065d011e02380fd012605c4bcb81590175011e00d80bb01061bfc14c80490176006c74d808f0dfe03dc02382a281ef0d1421140479d3602ec01a801b01ee023c31b964b27ae011c8378215229102ee05d801b01060a642d5810900923a6c2f980350a66011c9e8922c8213042404980fd00f2036e98680da8213020c07e811905160b7a023c0472c5e04247d2829f2e35011e041809302125e1415e810b057a54bc023820a82170d7c5ec8be31cb6350a07bc0f70212024c07e80db0036023c986803500923ea438a8fa481ef00d4024909b0e2a41ba06dc2b9057a03dc04180db02162c6c340815f26e9042e04980fd04c503de15e809301b62ac404180db1832011e15c80b117b62c6ca978c272a9a353a00dc0470036024c07e810a808f384c00dc09301fa060c2e880fd0306024cbb0818301fa0124023801b0306024c07e8049008e4c3407b80db26de090c03c83710d020532023c04728f1060e04180db0092024c07e8e9b006a011c04c807500ee01cc0c1810902e223940db82eb05bd06de2d584e8830701d40c18fb7042a3f120c1c077030601cc03a80fd036e3e747e582bb0a3a3f2416f81dd04b506de1618fb5042a3f020c1c183036e3f4c1618fce836f0a4c16c8fca83073f447e682c51fad05c615e817082d75e840ef40db8106036c434413ba682053a06dc03501061d4419380891d91020e19d824901fa245c041800b0572168429183fd01aa0e62041c2490016024c15c837c809301242b280fd0aba020c16f85a104ce168c09d80490aca158c07e855d01060b7c15e88f30981020e06d80fd009215942d0800b0ac60ae4041836081b701242b2855d00161532041c8f307f90126041855702d603f42d080170016012448b854703063bac06d418385720e6206dc3fd2e020d82024c0830aae05ac00b804901fa168406387290dc6151c0058093080241d406d837b07b64d441cf83832e6e1cba024c16b018e1ca4041855701fa16840c880890091020e0b5801701060db412f40838106000407e8017080205f637789de810705ac00b80fd0b42002c09792bb03d6020a0b5c01710d2156c00b86bb01fa277c0d884011b6a5684ad2800107b6276a0a0cf1f055a3caa09cd1ef241a0b0479c40ffa13a0ce483e40ef9e520ab479b40a79cce095a024c547014d005e07f80ef0ab604e407f80fd01de156c00b80490126384c74d965726de0eec05d81cb01ed04e61b580ba81ff03bc2b08017009203fc09c82bd05720504366952f15f1050615c82bd2a5e2c72077c017009203f40b585a101de03fc15e83cf0d92362c20640ef81fa168400b804901de03fe0448ec481df0af40e7401781fa03bc273816b048616840a086e301fe005a0a0c0ef01fa1684273816b04861afc29f85570a0a050407e82df0b4605ac69c86ef2b1e04da0a0c75301ff0efc39a969481df03f42ad85610092024c0778a15017603fc1b581412f424e440e0818302fa0c1c9be417d859a03f4a1e8d7d2ec2041a0a0c2cd06d655dc07e8723077a2a140a1943d135503feaef86e327221d2c22580ff0e721aa207fc74b0b260504344802a81df1584077952f0dc503be2ad8561009254bcbd080bb06d60eec166807f2722112c015404981fa06340c3819101de15842ad817d04d603fc0db93952f424e440e0804907760264a3c8e1f003a) (ReplayFast.packedGroup 6 0xd1c412825e8093013c1968009068e07341a48233049a16c201ed5232d961aa2017c2ad1d55002606e802f01b2020c07e800b066e6164038974f205a0d641b68008805f0364024802f04ce092407e85a303520f2cafb83e90e5219fc2cb8d39149e1fa406386bf0ed2043c6cd84e5007a000c09382de809300bc19d83cf081e03f40d4804f021e104c06a840d0cfe165c69c8a4f0d7e012401e80788093013c20983d700060a3421d82eb03b900f62cb8563084a13ec5a68086805f03f40d480e506e200bc027803d081e0f3c0e1804908265d3c06a8eaf081a022433e8268807b03f4072837104ce09242d181a907960fa43f387932bf603c401e839901a6139433e82df04d2000a01ec24901fa03941b882670b460f2c1f487e70f2600bc0d482a7026600f441f82de81e3571495283fc81cb03f42d181a904c25d3c1f8902e8013002482a40dd81fa013c1ac40b38c1e32a203fc16d000615743a5807f069a1a8c9d5883880ff05b41a686f930ea000c2ae807f0d2e175c96f883880ff16ac271858f0cb21a5a016cd590225008e109821d05a5006617782471da2083477240118226376c3398a2e80070044aa1807f002200b400180190242048c011804100a60442020c109291a08c2011c123024202740b68557007a0334020807d0a5e07440964019868e020c2d080b2800700b40088019000606a43b884e30aae165c011407f806a00b400883ac805b5d5c008c16d0022156c2ab80dd005a00c41ec807f011a03ac078903680ff00442ad855701ba00b403f803081bb0db4018402d8022156c2ab8031005a00442ab816d01ca0374979802b273a10d2072c0110ab600b42ab801901ba4bcc015949f0c1e1a8c42d85d70baa013c34b874d01d616841a385470106041400490ea81bb155c0b6834d0a5600aca4f8eca805b00442ab855b003205b4018836d0e9a00b403385d502b2151c0778d2527e5019e32792bb01b900b69d181928023019c0b680110a7200b409686f90032138ca8c857127661432033c16d002200b40cd836d028a56dc018c031035100b60b680110a7200b403380bb806a01fc04680eb10da4f2203fc0350016013c1a39293121e1684041810327de00248164067805a013c01a80190ea6000c1a385a303524a4c3eb85971e9e569c5279832805b05b40f9401182da004401a8806802305b49798011069a0db41158dbf05160654033808b0c6600b2033c0190ea651fc48f40118df24be4008802d862e019a008c16d2b6e4e1c0ca80112ed9006601685ab0bee00b403f86e30e96006203fc13d005b0064016800300fe1b8ca52875280ff000c0b685570ea65294075836d2792066c4678206805b05b41a380830b4200b42ab807f0b46415401781950a16018a03fc5a1005a0db41ec801902da1d3403f880725e62d640ba407f8aae05b40e78538805b0064371874d035100660b6816500320db4016807f0352155c0ca850b008101fe00c836d005a0dac0b280030dc6092c46785570d4e07640ff8209025a4d1c2ec82d507be4bcc1a840198176059407280030dc60b34bd0816d02ba34ec1a68019040e4bcc03f810983c604220aec1b31ace183435440e583520f64ace89170dc502ee0b2816d0aae06ac97985392a321bdc37c857101ca0d1c04181cf1cc20ee405d40e582da155ca8c85710a721be437b84e32eae03940a586dd0bd6143c013943904110396001936b2d36057407241ab82da12441a686f70df2155c0d595190ae239840ec82cd26ce0be40ff41d9ad36099435441cf8aae1bdc1a380830b9e4dacb4d80f6835705b42ab8807033505d6b4d974b1d950596a65816506d6170c371416582ca156c9dd41658ab605b411f413d802256da092c3b3068e1d44434836f024a171c2ad856105ea297a092c34710d20dbc1a98327027a1d441a3812514be06ac37f82eb249a1fecac74125868e341ca6589f113de0494568413d931a0d1a09bc2771415049609e9520815f02c40578b2e81cb47548d882bf2375036e1eb83cb0825013e0728175009e0d1c1f081650016020c09280da81cb05d42d080e52b1a0d1c04183f120590396005804f800e04dc02781750b460d1c1e58d9b0b425784208404f82ea168c2d08267009e34ac0724175abc2073c0e683e102ea3482078c38101e102d61ea941d0e8e1bbc252406d8b4a0f2c92c9568809f0f84aeb804f016a59640d4404f83b2059439483e1046e002c81b836d2dae0e0420093f70dc6151c12783470106036c8c19019094e01b4092918d0d3e013c8cd424f839a326a11bc237035107660ec80fd0352093c12a800b0731095607e89170351093e05780fd035252941f095e1198610ac25b8eb5079907661a38255039a12dc27883d503b25784a52842b11fe0f320ecd5e1039f073405a823283530d6400385a1068e020c13381a90436168c31e83e90fce1e4c12741a9839e095c2d0834704ce020c1e581370b460fa43f38793035227340ec96ad193a0d820ecd5c507f9073e2d083cf09825ab43ca879b0f9e21f426085a1079e04f413385a3039e0bcc94881d9038609ec2064257868e03642d88267068e168c0418257079e130420981cf027a5ab43c887951ec2499c3e783631c0e0bcc19081d904f5095e1e583e90fce1e4c10d824fad5a0d5a032c09700c9084e10990f88207)))) (q (q (ReplayFast.packedGroup 6 0x122403f813d03b212040ce819b0a62232418580638106018a00cc0530c660064327406384ee121c6688b2e8033014c082813d003200d403b96730112569a00cc0530006041430493070c16018c4b480191da9014e0b48065020a04f410381ab0a66031c05d8d67016a096ca5380b900f2014c6c98e13012d02d609e8105040e14cc05a89e702d204f408282070a6606ac0638d670c6202f405a86fd0d72193c24a803506260c441dd94b6817b041409e8147040e14d40bf81bd0173182410440b5820a05b4103823680cb041406d869f035605a403280b5020a036c045818b02fe086c9d580b3820a20e2032c10501b61a7c032810501b605a405c803527561422032c0b9006a04140cb81ab017605a405980db0d3e02f4249806502c21c540fb40bd8a62077a05cc105032a067401d8405020a1a7c06d40b580ae12ea04fc36b031e081c0c0813d0a6a111c7498301028e062c10d81d913ce0824045869f00fe020c7098277012f3344505408381a2027c92d407f904602740904065816a08ba02ac097006a020c0468089027a113403280550d1602e40b080f7016a01fc2bc86a28173025c25e86a280cb015434580350106069c0448097012202340328d0f2fce1ff43ab82a3027a080a05ac0b5058602e205ad1a9057646ca051c0b5014501960468097011204f42268065014741fc84682ad21350196044813d011a025c22680b480ab022409e80db00aa025c34e808d089a019202ac08d012e022409e844d023e036c0758089027a025c02a8091011a11340858435025e00d407c81de80ab036c06e8035010602a4044813d0b0215fc2b8857b012e024404680a3017e02f404f81f501ea04cc0a581e500aa0f046138e210f36217c43e964b0686074c39740a3812e0234044813d089a036c34d8035010615f42bd861104aa043c115964b083e217a041c0970112024405182710106036c2bd869f2912508c0fa81cd0296092a041c0a3012e0234044813d089a020a08fc11f030648a416c920883070a4c1629212823f490c90c82c32465028e04b8091038e054c0468089027a1134085827101b6037404b8091038e054c08f818301460234044813d089a1a7c2cc81f70bd249eca308029090e2cba0c1c11f01b6023404b8089027a1134072857b006a024407d80dd04e2095c34f94890306093c2cc81f70bd23a4ca3581b72ce652da12bc089011a025c09e844d0af6024412a8083038d09560c1810a849f03340fa416b869e05ac228422fa36a46f415691aa82c305848f291dd058a47ca0b0c161240a0afc9134161855a0bec908407f844208bc0b0400780fe001a126d543000d09264c68006838b07140034247a5b6001a11fd453000d060e0c18006840b0814003420b8416001a034c069000d02de05b8006847b0c9c003423798fe001a0fac1f5000d08cea23800682af055c00340e981d2001a118c299000d08aea218006838f071c003421d8762001a086c10d000d086e1458006842f149c00342138bc2001a108c5b5000d082611e8006840f17cc00341ff8aea001a0fcc859000d07ce2fb800683c3269c00341dd908a001a0ecd55d000d07460fc8006839f395c00341cd9a36001a0e1cc93000d06ce35e8006835b162c00341abab6e001a0d4d52f000d0686a7c800683275084003417590d2001a0b4d387000d05962e4800682bb4d6c00341598dd2001a0a2d2dd000d04f62d58006826b16ec00341278aa6001a089c561000d04162ad80068207163c00340f18aca001a075c74b000d03962d6800681bb1d4400340db8b8e001a06cc5c5000d034e2e08006819f16f400340c78b26001a05dc591000d02e612391a68113001c044955d012e02e484685f72136054c156907e8173001c044955d012e001c2fb8153016b02d484582bb20f902d6161824720f502269e880072aba025c2fb815300b1021e06781968107001c0d0808321160a4c847408385860b6484e4065a14242ac1619092809f013c0328f3905f63d22032c339060a48da027d1ff1e3e0a848f74031858a0ba479c400b945e3822004ced9042e4352003c031063a001c063800904365a8c29680d48013001c02783b5018e00241a3834900160dbcaca825f24ba51941c48ced11061e7c9398d430d16035c09088cb1bca13946648134800f013ca5280090692013c1a380eb064a0f54003821b0106021c1e384ef017200241a48031061e0eac1ea834706da0194215955f1d6a220c25b87932e6a06b409982e305ba3d9c1758f04810f00c41b68065010e5aec2244087810e393c673843c810f339c2594065801201941a3408380620c740418009009e0d1c075832507b202d4443836d0f4a0fe40438089023e0484465841b01761c72044c381006200241a380d7003e24f40a88491069601ec31f82070a89021e0188009068e208c6b180c5017e007c0b440838012013c1a3836d00cb020c001400780ca616c003408382da0bc2038c6a90d4e04840918235042204b46f68563097901961f3804f8b46021c00483470106001c1d38071009e01941f687e50242499c0f0408780620c72041c00906e901c601880da809f00241a49320806300c40278009068e093412f404980f25f9a018c071009e097c2ae804f04be012400483471a0e576416580310122010403cc04d07fd01c6024804f0012) (q (ReplayFast.packedGroup 6 0x3b60c380ed021502ce0788191022602cc0a9810500e2009c067c043043d01c6090802b00e252d400d86a281670644091811301e2031405980cf01eb037408840cf8166064409080f1017b037402040b3822603c405e949f016502f606780f10322048c25e810501ea009c05e40f5832203ce0788105011d033e0c88123018a0484089810501e202ccbf380c103ca01c435180eb10b607aa060c0f10322048c0628113086a1754bf3812106d638a472a40b3832203c4021810502f6087a021c10501e20ab4182817b0086064475c4043882e02cc021822b093a131406280bf169a13eca3480f1020a05ec18282ad1d72044c082808d031a061c08b8611032604c4bd8943507020e241c881e903ca0fe4b2684db0396076c13983af17522eac5d781011519010e078810502f60bec156908f018203c415680b3020a05ec05681871ffa06440c680cf0c0e3f8c84a804320d9033e078819102ea061c08981050c9e4aec033862f0c6a1a9407580cf01e60c8c18f914481e7341489740cf82f22fc45f982fd17ed03060788105016605ec15684ab212102ce078810502f602cc0788417005602f634f81e2816702cc0c680f1020a05ec048818703220bec156867d0cf21a040ba9597211e044c08280f100ce166495d81b703ca17a44919220816b505c9a586a6816703c400d8105016605ec17d82ad243d02ce078801b055a04140139098815b0c1475c40a5814a0ab41828ef8814b3bdc163916e813b03c40ca401380263b04163909e802742440098219213d004e04e80a5015a004c050924105de48c2009c0ad30ae1eb400981692fcd02b604e91fb0c6602948f481ad0381029604e8f1b276a3d1204ec0ad1e36027479f82931e65027604e8127293e191497984b8813b027428380a51e9902b6150909e814b3494c4c409d889a027422540a1820a044c0d6844d013b17540d1403180623cac150920c812f04e40a08305058e4782027c055009d020e34f81ce809f013c090405980b2020c79682c31e75020e17782e1241d01669178f43058e485a027c05901b601e4091809d097a020c0ae804f025a508c253869d012e028484682c72135028607e8f2f1dfa3cfc7a08f250ca218941ad881110aa090c3488ee904fe328a04bc09700b2048c041804f1d760b84845409780b2048c041804f05de0b0c75c4083820602eca54405980b2056c051404f81a604f40bd404ba7a2028a00dc69f0096006c0328113030e5f1401593eb009e3264090817c8097006c34f80830096025c032819102162124be0885e812f020c04b401d803a113204bc0650d3e00ac02fc8490809012e032817b0036044c03280830d3603ac34f80dd005606440c680910096014c04b8ddb062609bc6de83110dfe0b4402f4097811a06340c880650cba0aa40758135019e025c37f812f01421bec0e885e71c1618441a080a503ad028631f84911b7a079204bc18d0322044c34d80eb0d3e04d4067809700d2017e048808d06265f6413781bb249236f4321838900be140cbae4097811a019470582d70c220d040f280a507265f3a025c1130cba0aa40758135019e183436f804b2649014e029809705f60ab490d4097a3be0b148fe408f82f600aa044c17b0215020e00d81132f89014e91a81d5241501469069237057e47ba025c0a103e24e3a00dc01b0d3e016200dca530d3e04b4045801b2f89009ea0b848b0241006e0b4840704a50066bf3825b00ae0672003c13d01a6081c249816513ce14ca002c13d020a022401a800500a2006c3228027000e0becad38019032e14c42844007820a19142498445012a04f406980c70aee036c0b48035020a142441c853125be1b8c9eb81970c2a0c240258006804f006c0028035020a020c835401b800a006c01390808097041401a819712ae050cb0d402780a6012c0134053a7a2041409e8207000a00d42998535234e43fc1a2820f2279006e082813d01a6031c002820702d200d4044808f012a006c2448533199a14d43758d6702fe009c189817500224252013c0092d95006e0138105006a124c0ff8065045604f4044801b14aa014c0cb8531216612ac9164053806a014a00dc105006a124c00d8053a95602ca00dc105006a05d43d58197003614c48cb4027820a036c01a8493088a025409e80d3018e15dc0ff8065040e05a404b817f043602b437b80072c36009c30c805304ea1b8a013c02702ee04fa003c491000e09d445c814e815b041401a813d01a6031c0b495fd0165025e01a81050f56071442f408f820a0014001808f27a20162049c4850125023e103813d0a664f7c12e4051800a04140398077011e000c028825c81071c5c83f405386121cda002c16900a604f40828089000a00d4836405384b604f40828089000a423c38b813d020a0224002825b2422076436a87132429014629c8631027a0cba00cc16105b20cac8ed4009820a036c09e801903b2014c2448481088e5194032869d00c63a4c0109607032a4c1c0b385310106014404b8e7b12d21fdc00480ad0446083412c8ee509562cba004c00904460834776409781e63a6c1518001125e33d2041c1231c26121c52a4063820a036c34e80190c9a04f40ec805309121204319806500fe03040138083013e065429888c90606018a041c0530c6600643268065020a036c34e80c1004e) (ReplayFast.packedGroup 6 0x8c40b480f1006a005c10d801b0342004c4f3808b1bde10da00dc0f1043a05a401a8017040a53ec06d809f040e04f429a821b0dd608c4032801a804b234c0af8c268037002ca57971301fa048406b802d21463b1485d90650072421424094a7216a089481e400b8246002c08397610275002e5178a550016428c2578f62802f00d4118816901e205b4009808b294e00ec72a4013847a00241b84001802e0284009801b01d6000200dc01b002603c408980252f8a003c11f8000804b004c078811301760184000401b802e03c4037822c802f0644009801701e204140899281025e4ccc085810501e24f2a00bc175020a0522009c0f10226041402180130322024400b8153003601a40128027007a10849e5809b0055009e0d48247014e565c81a842120de18d4337402581e20414009801b00d2044c00b81530322010c0128027279600ae8e48df50165009e033923900a5006e0788113002e054c0098191031a061c021810501d6006c08b802b0dc602240138933279602ac26d809304da00bc8e29021044e259a017c709214500ae009801b002e03c4075811302a60644046818d020a0094044831300ba52e41678032804b03c40898105005d006e00b80f1003603ac0898153002606440ba8091031a010c0828025005600bebd0859900f100ae1898df324f607b4a30812f02f6019c028870900a500960898043020a1b8c2f490a2802f004c0c88175012202340c68187008603c4089810513ae005c0758025197e40d401586e303ca024c5d3402b812206340c3819101e2044c18980f9028a160c25097b10c2100960c680f1020a024404681870322044c08b80bf050e009464497b1030a160c276837f016e05cc4b881b710bd009608b81910086044c08286e30bd209448c691c50442136a00bc04301e2044c08281c3042615ec0f38287286a5ec437f86e303ca17a4491923a802703c40898013002e03ac0f38272802f03c4082817b0246004c06280f1022604140128049086a04bc00b8030804b03c400981050056005c9e58096802703c4082811302a601c40138013006e03ba009c01301e2044c0a9810500e2009c08480eb01ba17a2009c10501e2044c0a98071004e042408280f10226054c03880270086037434e869f03fa004c32885f901e2041401380450242010c9e580970e1200940c4836b005e248cb5782b100d608ea01bc0f1020a044c0a9807102f600dc0758108806f03c40898598802f03c4082817b0086044c052801701de482c79b804905d2032200bc11301e204140bd81210246031400b89d7094e010c38485e9006e527c02480c1011d00de01580410d3a1a7c0738036802f03d405e40018226041405680010dfe0924057810500021bfc0d081b101e2044c00b806d184e2ac405ad2ab184101b61d2806c815f06c45218a5d05fa298a056c1050229028607881050142615c07f40a581e2044c08280ad2f42112c2cc828d014a4272056c0f1022602ec075806183ce036201fc03f01ba03ac61380d507662ac407281a103e62f6c61086f100c253ac611887113b257645b280d7051100fe056803f015e031c05a8c18818f031c563823d0629031e07283dd0802575406d40af93f2290cb7080ce807f0e941e580ad015e02d456381a103662fbc06d81dd02e21bc41ae853f05f600fa05ac1dd062902be4fc80e5034206cc51c80db01b22974378835d0a7e031c1cb8a62815b02d405681a9015e5a2a053c0a7048d02b605680b501ab03541eb80b101da309cafd88b51b3615bc3c88b8706a65b045ff40ed87ae16a41d99615132222ac43787910f36197c254866311063a3443e87c90e921d1ca0586af0235035660c8c570ce624ec20a8d090dd61bbc5bc8bef177634ec0d840ad816a02b411e8315133e315c06a8bbb2b122fbc9c4824d036102b605a81af018e02b41dc821104c502d605a80cf018e3454147879124ce092451c8d9f042e297a067c12514c502d652180b50256298a05aca5514860f5c0d489091415029605282c70542423a059d20124460ab491e4093812661c2017c02f204e07ec756402f805e0b1c1829024811f023c05991b3054246da059c2e9058e46fa018c031246e3d24163921c805f00bc75440adb0b23454068408586ce0212052cebf058a3ae2047cf091e0e0b14785406780ce0462022c0a5047100de009802b206a08e401b81fd0392011412c862304824f0435586ad10a603bc3b2860727b21b82037c21f055a02b2034c0770169019e03482ad05f646da02ec31106260eeca5c404381e204140898043016601740338049004e05d404781870eae1c04000892306ce457c80f91a7225a0ac4194852100dd023e0788105019e019e02e80b3022603c4033808d011e527c99985d5276e217a047c0f1020a022203cc2830215019e07881050226010c059805d0242019c03c95510d46437cb12406780562124386405d80ce02cc089810501e2017404780ed01e5023e03c843480bb019c0598113020a03c402e8123024204bc04781530c1e106caad86a280bb175c2ea8067016603c408981050506042c0a9860f0d461a5c097805c80d346b416291a680cf02cc0ba8043022603c402480f7031a061c03386072ce6182c08080691bb6440c8d7822122ed040606380eb0c0903de0788105019f009c0898049019d))) (q (ReplayFast.packedGroup 5 0x784009886310e20044568831b184e248cabd40118006000411e80f104e20434003800906d6358c06b92650021004e9308011aabe2b4407082fd307d003600080f1000a01546b1810d000e002406d8207104601fc11e8003017603a400782ed0186378403e80211d2605bc00280070012000407880bb021a0dac06d800301d20034007c82301e2015403f8d350b6606fa004c001104603c41388d6301b6015411e80030dc6002405d85e901d217b466e96cd294e022a004c001047a04341b881a101e209c43718d6301b6015400180d30afe160400480e91146037c2f483c111f63372004c0f100aa01fc00a80fb003e053caf84007800203c406d81ff040e208c02a807f021a09c46b1823d0006040c02d86a1000e1934325820b0d3a011c004969d06e207944508c27013a067c63a807b19ba1b245d340098206052cbe6400782060004078805500fe358c02d8823040e000c0fc86a102b2167405480d704e2022cc0b841708724fdc03e8235033e033407d816302a2144495f865d0d7e0f0c377952911062214443880b24da4b343d28529127a15b439584b5159d0016000823d000a001c08e8c26800f001c004400b84d60662004c001047a290a003c3a70109001600080eb03b900060038001000a036c0058035037204b434f81cf1c264bec004400b8006615ca0c800300bd001e0ba80068013013c0148136800f0004001800704a60044003c0070006000402782df0016002497d800f025a01344ca843301322104309807300ea5824011822905ce28b418a8bba801f4bec68793b30c6a32c2004c00b00020804007804d0011003e0008005001604b404180588017000400194f3276a1422003c0030002036c10380eb000e002c0078197046601cc008941702d5004600080a2801f013cad380770145002e0dc808b0336020442340078002001ca0d805726ca002600081ff01b6001400c94230d3e4c0a003c04f033a0134a0940058002001410080032796000c02780db066a277a002c003000a013cc19844c800b000c002940f30ae4ad2002c04f0039000e09e810503b20014001800702d210bc4f38007000a05a4007930b020a386a003c005020a001c00481b9292a001400193df043500260028007020a012a003c1050116005c085400581e205a41188013000a06740cd80070a6200240458057306e077a004c0f1000a004c0ce819b0252081c00d823102d2087403280090dc652bc0054007825a125402b80b8800b03c41038013003605a410e813d047a02540028055087208dc299816d068a2ccc37595fd13ce001c03181ef0022399200dc157199a005e21c80048027) (q (ReplayFast.packedGroup 4 0x169c37783d719ce4aacaaf8d591106221c3c984f30f4a06940da400b801200341eb8003000208f400380050b4a1bbc1ea83d114fa2a740078ab912422acc12286c711e60b240998eeb151a0d4c0058a6c801f000411e8007000a000c05d80fd001d00360038e310019003e0d4867d02aa09a4546881715650036004800d000e5714002400d8006000411e8007001a29b40d48ab92a52248444195bb1565003600385a7000203c411e800d0176001c00280fd000208f40d4867d02aa2be41348817163900363778cf11106309c06580b4801304740034003800e000c0d08dcc800f000411e800305be043400381a103c2003c1b840078002000c11e82df104602a4086835301e2081c138805500fe358c003836b0012079410a810300b61a8455a8bab11421b2404e81330049001e0008003047a0b7c41180a9021a0d4c078820704e2358c02a80e3000e003400888d3184e248c4c994e8802330a420a8c00801b000c000823d05be03c410380551ac6038c0868371104601fc06d810300b61a840a580c3010e14449f08db11b321a7c72a400785be04341b886ff06a603c402a8ae112322ad41e5800715a2040c0ac814b0b3a1444ab486bf0299001e64786c719f221dc778959e800b0004078823d00060014138810d06a6001c004836b001a) (ReplayFast.packedGroup 1 0x1047a000c0048ab100160024000823d000e003460c8007000208f400280fd016200fc61380eb035203447ca400d8766)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38869 : (runProg 6 (evenMask 217) (s38869,get4 s38869 0) p38869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h46 h60 h63 h64 h76 h78 h80 h88 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38869 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R (R Z7301 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z982,Z4800,(R Z7767 u64 64),Z982⟩,⟨(R (R Z1657 u80 80) u88 88),Z5687,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R Z6484 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3881,(R (R Z7447 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1149,(R (R Z5227 u39 39) u103 103),Z1149,Z1149⟩,⟨Z1847,(R (R Z5970 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u120 Z2776 120),Z6662,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z356,Z4343,Z7525,Z356⟩,⟨Z1347,Z5436,Z1347,Z1347⟩,⟨(R Z2161 u46 46),Z6128,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3049 u124 124),(R Z6826 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z594 76),Z4545,(R Z7655 u88 88),(R u76 Z594 76)⟩,⟨(R u93 Z1485 93),(R (R Z5559 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3385,(R Z6977 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3718,(R Z7345 u104 104),(R u65 Z26 65)⟩,⟨(R u20 Z1000 20),Z4821,Z7794,(R u20 Z1000 20)⟩,⟨Z1736,(R (R Z5725 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2579 49),Z6520,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4007,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z227 65)⟩,⟨(R Z1196 u88 88),Z5249,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1906 109),Z6004,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6749 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4422,(R (R Z7570 u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1369,Z5459,Z1369,Z1369⟩,⟨Z2209,Z6164,Z2209,Z2209⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6847 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4590 u39 39) u103 103),(R (R Z7684 u64 64) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z5596,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6380,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3463,(R (R Z7069 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨Z1065,Z4850,Z7818,Z1065⟩,⟨Z1789,(R (R Z5762 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2617 113),Z6564,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z283,Z4206,(R (R Z7484 u16 16) u80 80),Z283⟩,⟨Z1254,Z5271,Z1254,Z1254⟩,⟨(R Z1971 u104 104),Z6048,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u60 Z2947 60),(R (R Z6788 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u76 Z488 76),Z4469,Z7594,(R u76 Z488 76)⟩,⟨Z1401,Z5488,Z1401,Z1401⟩,⟨Z2243,Z6244,Z2243,Z2243⟩,⟨Z3208,Z6865,Z3208,Z3208⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4623 u39 39) u103 103),(R Z7707 u104 104),(R Z773 u80 80)⟩,⟨(R Z1552 u78 78),Z5620,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6416,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3542,Z7119,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z90 1)⟩,⟨Z1117,(R (R Z4878 u39 39) u103 103),Z1117,Z1117⟩,⟨Z1824,(R (R Z5817 u39 39) u103 103),Z1824,Z1824⟩,⟨Z2743,(R Z6612 u104 104),Z2743,Z2743⟩⟩,⟨⟨(R Z323 u39 39),Z4247,(R Z7503 u88 88),(R Z323 u39 39)⟩,⟨Z1316,Z5301,Z1316,Z1316⟩,⟨(R u45 Z2084 45),Z6086,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2994 u124 124),(R Z6806 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z542 76),Z4513,(R (R Z7635 u88 88) u104 104),(R u76 Z542 76)⟩,⟨(R u20 Z1424 20),Z5530,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u76 Z2281 76),(R (R Z6306 u16 16) u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3325,(R (R Z6941 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z901,Z4676,Z7739,Z901⟩,⟨(R u93 Z1591 93),Z5658,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),(R Z6450 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3596,(R (R Z7192 u16 16) u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3652,Z7307,(R u1 Z11 1)⟩,⟨(R Z986 u84 84),Z4804,(R Z7772 u104 104),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5696,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3886,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u20 Z160 20)⟩,⟨Z1161,Z5233,Z1161,Z1161⟩,⟨Z1854,Z5980,Z1854,Z1854⟩,⟨Z2785,(R Z6672 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z363,Z4370,Z7546,Z363⟩,⟨Z1352,Z5443,Z1352,Z1352⟩,⟨Z2177,Z6136,Z2177,Z2177⟩,⟨(R u60 Z3056 60),(R Z6831 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z601 76),Z4556,(R (R Z7661 u88 88) u104 104),(R u76 Z601 76)⟩,⟨(R u93 Z1489 93),Z5566,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3422,Z6987,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7362 u104 104),(R u65 Z30 65)⟩,⟨(R u20 Z1004 20),Z4828,(R Z7799 u104 104),(R u20 Z1004 20)⟩,⟨Z1755,Z5732,Z1755,Z1755⟩,⟨(R u49 Z2589 49),Z6534,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,(R (R Z4017 u39 39) u103 103),(R (R Z7468 u16 16) u80 80),Z247⟩,⟨Z1200,Z5253,Z1200,Z1200⟩,⟨Z1927,Z6014,Z1927,Z1927⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z6769,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4439 u39 39) u103 103),(R Z7576 u88 88),(R u65 Z434 65)⟩,⟨Z1380,Z5466,Z1380,Z1380⟩,⟨Z2215,Z6182,Z2215,Z2215⟩,⟨Z3158,Z6853,Z3158,Z3158⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4595,(R Z7689 u104 104),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1505 29),Z5601,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6388,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3489,(R (R Z7075 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R (R Z7417 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z4857,Z7830,(R u93 Z1082 93)⟩,⟨Z1801,Z5769,Z1801,Z1801⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6574,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z292,Z4211,(R Z7489 u88 88),Z292⟩,⟨(R u29 Z1267 29),Z5278,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1975,(R Z6056 u88 88),Z1975,Z1975⟩,⟨(R u60 Z2959 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4483 u39 39) u103 103),(R Z7609 u104 104),(R u76 Z500 76)⟩,⟨Z1408,Z5497,Z1408,Z1408⟩,⟨(R u60 Z2250 60),Z6258,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6872,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4628 u39 39) u103 103),(R (R Z7711 u64 64) u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5630 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6424,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3559,(R Z7129 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u1 Z101 1)⟩,⟨Z1128,Z5209,Z1128,Z1128⟩,⟨Z1828,(R (R Z5826 u39 39) u103 103),Z1828,Z1828⟩,⟨(R Z2755 u56 56),(R Z6622 u104 104),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z332,Z4318,(R Z7508 u88 88),Z332⟩,⟨Z1323,Z5421,Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z6096,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2998 u124 124),Z6811,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4520,(R Z7640 u88 88),(R u76 Z546 76)⟩,⟨Z1440,Z5536,Z1440,Z1440⟩,⟨(R u45 Z2302 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3333,(R Z6947 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z930 u84 84),Z4702,(R Z7743 u104 104),(R Z930 u84 84)⟩,⟨(R Z1627 u16 16),Z5666,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2516 113),(R Z6458 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3616,(R (R Z7200 u16 16) u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,Z7321,(R u1 Z18 1)⟩,⟨(R u20 Z992 20),Z4811,Z7776,(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5710,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z6500,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3983,(R (R Z7456 u16 16) u80 80),(R u76 Z178 76)⟩,⟨Z1170,Z5238,Z1170,Z1170⟩,⟨Z1864,Z5988,Z1864,Z1864⟩,⟨(R (R Z2810 u39 39) u56 56),Z6704,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z372,Z4386,Z7552,Z372⟩,⟨Z1356,Z5448,Z1356,Z1356⟩,⟨Z2185,Z6144,Z2185,Z2185⟩,⟨(R u60 Z3066 60),(R Z6838 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z611 76),Z4563,(R Z7667 u88 88),(R u76 Z611 76)⟩,⟨(R u93 Z1493 93),Z5575,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R Z6356 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3451,Z7004,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R (R Z7401 u16 16) u80 80),Z35⟩,⟨(R u20 Z1008 20),Z4836,(R Z7803 u104 104),(R u20 Z1008 20)⟩,⟨Z1760,Z5741,Z1760,Z1760⟩,⟨(R u113 Z2603 113),Z6544,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4024,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u14 Z262 14)⟩,⟨(R u20 Z1206 20),(R (R Z5260 u39 39) u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1943,Z6024,Z1943,Z1943⟩,⟨(R u113 Z2921 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z455,Z4444,Z7581,Z455⟩,⟨Z1384,Z5474,Z1384,Z1384⟩,⟨Z2235,(R Z6202 u104 104),Z2235,Z2235⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z6857 u104 104),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4602,(R Z7696 u64 64),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5608,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,(R Z6400 u64 64),Z2435,Z2435⟩,⟨Z3506,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R (R Z7421 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1098,Z4863,Z1098,Z1098⟩,⟨Z1815,(R (R Z5789 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u49 Z2682 49),Z6584,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4220,Z7494,(R Z297 u78 78)⟩,⟨(R u93 Z1287 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,Z6064,Z2045,Z2045⟩,⟨Z2978,Z6796,Z2978,Z2978⟩⟩,⟨⟨Z512,Z4491,(R Z7617 u64 64),Z512⟩,⟨Z1412,(R (R Z5513 u39 39) u103 103),Z1412,Z1412⟩,⟨(R u60 Z2259 60),Z6278,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u120 Z3310 120),(R Z6920 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4643 u39 39) u103 103),Z7720,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5638,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2498 49),Z6432,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3569,(R Z7145 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R (R Z7437 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1140,(R (R Z5214 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1832,Z5845,Z1832,Z1832⟩,⟨(R u120 Z2764 120),Z6632,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z347,Z4329,Z7513,Z347⟩,⟨Z1330,Z5425,Z1330,Z1330⟩,⟨Z2136,(R (R Z6110 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6816,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z551,(R (R Z4524 u39 39) u103 103),(R (R Z7644 u88 88) u104 104),Z551⟩,⟨(R (R Z1461 u84 84) u124 124),Z5544,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,Z6956,Z3351,Z3351⟩⟩,⟨⟨Z934,Z4772,(R (R Z7747 u64 64) u104 104),Z934⟩,⟨(R (R Z1631 u16 16) u64 64),Z5673,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),(R Z6468 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3620,(R Z7232 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R Z7340 u88 88),(R u65 Z22 65)⟩,⟨(R u20 Z996 20),Z4817,Z7783,(R u20 Z996 20)⟩,⟨Z1723,(R (R Z5717 u39 39) u103 103),Z1723,Z1723⟩,⟨Z2574,Z6510,Z2574,Z2574⟩⟩,⟨⟨(R Z190 u84 84),Z3994,(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z190 u84 84)⟩,⟨Z1192,Z5242,Z1192,Z1192⟩,⟨(R Z1869 u104 104),Z5996,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u120 Z2867 120),Z6725,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4398,Z7564,(R (R Z400 u80 80) u88 88)⟩,⟨Z1360,Z5455,Z1360,Z1360⟩,⟨Z2189,Z6156,Z2189,Z2189⟩,⟨(R (R u60 Z3073 60) u64 64),Z6842,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u76 Z615 76),Z4582,(R (R Z7672 u64 64) u88 88),(R u76 Z615 76)⟩,⟨(R u93 Z1497 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z6366,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3456,(R Z7021 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R (R Z7405 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u20 Z1014 20),(R (R Z4841 u39 39) u103 103),(R (R Z7807 u64 64) u104 104),(R u20 Z1014 20)⟩,⟨Z1765,Z5755,Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4194,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u14 Z267 14)⟩,⟨(R u20 Z1213 20),Z5266,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1960,Z6036,Z1960,Z1960⟩,⟨(R u113 Z2934 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4450,Z7586,(R u14 Z476 14)⟩,⟨Z1391,(R (R Z5481 u39 39) u103 103),Z1391,Z1391⟩,⟨Z2239,Z6216,Z2239,Z2239⟩,⟨Z3202,(R Z6861 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R Z750 u13 13),Z4614,Z7703,(R Z750 u13 13)⟩,⟨(R u93 Z1530 93),Z5615,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6408,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3527,(R Z7106 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z71 65)⟩,⟨Z1108,Z4871,Z1108,Z1108⟩,⟨Z1820,Z5796,Z1820,Z1820⟩,⟨(R u113 Z2719 113),(R Z6604 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z306,Z4227,Z7499,Z306⟩,⟨Z1304,Z5292,Z1304,Z1304⟩,⟨(R (R Z2054 u39 39) u56 56),Z6074,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z2990,Z6801,Z2990,Z2990⟩⟩,⟨⟨(R Z534 u12 12),Z4505,(R Z7629 u64 64),(R Z534 u12 12)⟩,⟨(R u60 Z1417 60),(R (R Z5524 u39 39) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2273,(R (R Z6298 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3319,(R (R Z6935 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z883,Z4656,(R Z7731 u64 64),Z883⟩,⟨(R u93 Z1580 93),Z5654,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6440,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3575,(R Z7169 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),Z5220,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1836,Z5960,Z1836,Z1836⟩,⟨(R u120 Z2772 120),Z6654,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4338 u39 39) u103 103),Z7519,(R Z351 u103 103)⟩,⟨Z1341,Z5432,Z1341,Z1341⟩,⟨Z2156,Z6120,Z2156,Z2156⟩,⟨Z3045,(R Z6820 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z557,Z4530,(R (R Z7651 u64 64) u88 88),Z557⟩,⟨(R u29 Z1474 29),(R (R Z5551 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,(R Z6972 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z962,(R (R Z4776 u39 39) u103 103),(R Z7753 u64 64),Z962⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5680 u39 39) u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R Z6476 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3637,(R (R Z7293 u16 16) u80 80),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R (R Z7304 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z983 u84 84),Z4801,(R Z7768 u64 64),(R Z983 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5688,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R Z6486 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3882,(R (R Z7448 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1154,Z5228,Z1154,Z1154⟩,⟨Z1848,Z5974,Z1848,Z1848⟩,⟨Z2777,Z6664,Z2777,Z2777⟩⟩,⟨⟨Z357,Z4349,Z7528,Z357⟩,⟨Z1348,Z5437,Z1348,Z1348⟩,⟨(R Z2162 u46 46),Z6130,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6828 u64 64) u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4546,(R Z7657 u88 88),(R u76 Z595 76)⟩,⟨(R u93 Z1486 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3395,(R Z6979 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,Z7347,(R u65 Z27 65)⟩,⟨(R u20 Z1001 20),Z4824,(R Z7795 u64 64),(R u20 Z1001 20)⟩,⟨Z1737,(R (R Z5726 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u49 Z2586 49),Z6524,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4008,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),(R (R Z5250 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z1917 109),Z6006,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6752 u88 88),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4426,(R Z7571 u88 88),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1370,Z5462,Z1370,Z1370⟩,⟨Z2210,(R Z6168 u64 64),Z2210,Z2210⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6848 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4591 u39 39) u103 103),(R (R Z7686 u64 64) u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z5598,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z6382,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3464,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),(R (R Z4851 u39 39) u103 103),Z7819,(R u93 Z1070 93)⟩,⟨(R Z1791 u39 39),(R (R Z5763 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2626,(R Z6568 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z285,Z4207,(R (R Z7486 u16 16) u80 80),Z285⟩,⟨(R u29 Z1255 29),Z5272,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1972 u104 104),Z6050,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u60 Z2950 60),(R (R Z6789 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u76 Z489 76),Z4470,(R Z7597 u104 104),(R u76 Z489 76)⟩,⟨Z1404,Z5489,Z1404,Z1404⟩,⟨(R u60 Z2245 60),(R Z6246 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3209,(R Z6868 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4624 u39 39) u103 103),(R Z7708 u104 104),(R Z774 u80 80)⟩,⟨Z1553,(R (R Z5625 u39 39) u103 103),Z1553,Z1553⟩,⟨(R Z2484 u80 80),(R Z6418 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3545,(R Z7120 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z91 1)⟩,⟨Z1119,(R (R Z4881 u39 39) u103 103),Z1119,Z1119⟩,⟨Z1825,(R (R Z5818 u39 39) u103 103),Z1825,Z1825⟩,⟨Z2751,(R Z6614 u104 104),Z2751,Z2751⟩⟩,⟨⟨Z328,Z4248,(R Z7505 u88 88),Z328⟩,⟨Z1317,Z5305,Z1317,Z1317⟩,⟨(R u109 Z2110 109),Z6088,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2995 u124 124),Z6807,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z543 76),Z4515,(R Z7636 u88 88),(R u76 Z543 76)⟩,⟨(R u60 Z1426 60),Z5532,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u76 Z2283 76),(R (R Z6308 u16 16) u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3327,(R (R Z6943 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z908,Z4686,(R Z7740 u64 64),Z908⟩,⟨(R u93 Z1593 93),Z5661,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),(R Z6452 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,(R (R Z7193 u16 16) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,Z7309,(R u1 Z12 1)⟩,⟨Z988,(R (R Z4805 u39 39) u103 103),(R Z7773 u104 104),Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5700,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),Z6494,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3918,(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z163 u12 12)⟩,⟨Z1164,Z5235,Z1164,Z1164⟩,⟨Z1858,(R Z5982 u88 88),Z1858,Z1858⟩,⟨Z2787,Z6676,Z2787,Z2787⟩⟩,⟨⟨Z365,Z4374,Z7547,Z365⟩,⟨Z1353,Z5445,Z1353,Z1353⟩,⟨Z2182,(R Z6138 u104 104),Z2182,Z2182⟩,⟨(R u60 Z3060 60),Z6833,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4559 u39 39) u103 103),(R (R Z7662 u88 88) u104 104),(R u76 Z605 76)⟩,⟨(R u93 Z1490 93),Z5567,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3424,Z6990,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R (R Z7398 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u20 Z1005 20),Z4829,(R Z7800 u104 104),(R u20 Z1005 20)⟩,⟨Z1756,Z5733,Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z6536,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z4018 u39 39) u103 103),(R (R Z7470 u16 16) u80 80),(R u14 Z255 14)⟩,⟨(R u20 Z1202 20),Z5256,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1936,Z6016,Z1936,Z1936⟩,⟨Z2893,Z6770,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4440 u39 39) u103 103),(R (R Z7577 u64 64) u88 88),(R u65 Z440 65)⟩,⟨Z1381,Z5468,Z1381,Z1381⟩,⟨Z2223,Z6184,Z2223,Z2223⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6854,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4596,Z7690,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5602,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2409 109),Z6392,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,(R (R Z7078 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R (R Z7418 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z4859,(R Z7831 u64 64),(R u93 Z1083 93)⟩,⟨(R Z1812 u103 103),Z5772,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2660 120),Z6576,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4215,Z7490,(R Z294 u78 78)⟩,⟨Z1278,Z5279,Z1278,Z1278⟩,⟨(R Z1976 u104 104),Z6058,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 Z2961 60),Z6793,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4484 u39 39) u103 103),Z7613,(R u76 Z501 76)⟩,⟨Z1409,Z5501,Z1409,Z1409⟩,⟨Z2253,(R Z6262 u104 104),Z2253,Z2253⟩,⟨(R u120 Z3304 120),(R Z6873 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4631 u39 39) u103 103),Z7712,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5632,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2490 49),Z6426,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3563,(R Z7137 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,(R (R Z7434 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1131,Z5210,Z1131,Z1131⟩,⟨Z1829,(R (R Z5830 u39 39) u103 103),Z1829,Z1829⟩,⟨(R Z2757 u56 56),(R Z6624 u104 104),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z334,Z4322,(R Z7509 u88 88),Z334⟩,⟨Z1327,Z5422,Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R Z6100 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,Z6812,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4521 u39 39) u103 103),(R Z7641 u88 88),(R u76 Z547 76)⟩,⟨(R u76 Z1442 76),Z5537,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2303 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3335,Z6948,Z3335,Z3335⟩⟩,⟨⟨(R Z931 u84 84),Z4769,(R Z7744 u104 104),(R Z931 u84 84)⟩,⟨(R Z1628 u64 64),Z5667,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2517 113),(R Z6460 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3617,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,Z7330,(R u65 Z19 65)⟩,⟨(R u20 Z993 20),Z4814,Z7778,(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5711,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6502 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z180,Z3984,(R (R Z7457 u16 16) u80 80),Z180⟩,⟨Z1186,(R (R Z5239 u39 39) u103 103),Z1186,Z1186⟩,⟨(R Z1865 u104 104),Z5990,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2817 120),(R Z6708 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4390 u39 39) u103 103),Z7554,(R Z374 u16 16)⟩,⟨Z1357,Z5449,Z1357,Z1357⟩,⟨Z2186,Z6146,Z2186,Z2186⟩,⟨(R u60 Z3067 60),Z6839,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4564,(R Z7668 u88 88),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1494 93),Z5579,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z6358,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3452,(R Z7011 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R (R Z7402 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u20 Z1009 20),Z4838,(R Z7804 u104 104),(R u20 Z1009 20)⟩,⟨Z1761,Z5745,Z1761,Z1761⟩,⟨(R u113 Z2604 113),Z6546,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z263,Z4032,(R (R Z7474 u16 16) u80 80),Z263⟩,⟨(R u20 Z1207 20),Z5261,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z1946 u46 46),(R Z6026 u64 64),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2927 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z459,Z4446,Z7582,Z459⟩,⟨Z1385,Z5475,Z1385,Z1385⟩,⟨Z2236,Z6206,Z2236,Z2236⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z6858 u104 104),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4603,(R Z7697 u104 104),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5609 u39 39) u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6402 u88 88),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3508,Z7082,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨Z1102,Z4866,Z1102,Z1102⟩,⟨(R Z1817 u103 103),(R (R Z5790 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2694 49),Z6586,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4223 u39 39) u103 103),Z7495,(R Z298 u78 78)⟩,⟨(R u93 Z1292 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,Z6066,Z2048,Z2048⟩,⟨Z2979,Z6797,Z2979,Z2979⟩⟩,⟨⟨Z524,Z4492,Z7618,Z524⟩,⟨Z1413,Z5515,Z1413,Z1413⟩,⟨Z2269,Z6286,Z2269,Z2269⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z6932 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4644 u39 39) u103 103),Z7721,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5641,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z6434,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3570,(R Z7146 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R (R Z7438 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z1142 u88 88),Z5215,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1833,Z5855,Z1833,Z1833⟩,⟨Z2768,Z6636,Z2768,Z2768⟩⟩,⟨⟨(R Z348 u103 103),Z4334,Z7515,(R Z348 u103 103)⟩,⟨Z1333,Z5426,Z1333,Z1333⟩,⟨Z2150,(R (R Z6112 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u60 Z3009 60),(R Z6817 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z554,Z4526,(R Z7645 u88 88),Z554⟩,⟨(R u29 Z1468 29),Z5545,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,(R Z6958 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z936,Z4773,Z7748,Z936⟩,⟨(R (R Z1632 u16 16) u64 64),Z5674,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6470 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3632,(R (R Z7237 u64 64) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R Z7341 u88 88),(R u65 Z23 65)⟩,⟨(R u20 Z997 20),(R (R Z4818 u39 39) u103 103),Z7784,(R u20 Z997 20)⟩,⟨Z1733,Z5718,Z1733,Z1733⟩,⟨Z2575,Z6512,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z4001,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z195 1)⟩,⟨Z1193,Z5245,Z1193,Z1193⟩,⟨(R Z1870 u104 104),(R Z5998 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u120 Z2868 120),(R (R Z6733 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4401,(R Z7565 u64 64),(R (R Z401 u80 80) u104 104)⟩,⟨Z1362,(R (R Z5456 u39 39) u103 103),Z1362,Z1362⟩,⟨Z2197,Z6158,Z2197,Z2197⟩,⟨(R (R u60 Z3074 60) u64 64),Z6843,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4583,(R Z7675 u88 88),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1498 93),Z5591,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2381 u78 78),Z6368,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3458,(R Z7026 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R (R Z7406 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u20 Z1015 20),Z4842,(R Z7815 u104 104),(R u20 Z1015 20)⟩,⟨(R Z1786 u39 39),Z5756,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2614 113),Z6554,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z270,Z4198,(R (R Z7480 u16 16) u80 80),Z270⟩,⟨Z1215,Z5268,Z1215,Z1215⟩,⟨Z1967,(R (R Z6042 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u113 Z2939 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u14 Z477 14),Z4452,(R Z7587 u64 64),(R u14 Z477 14)⟩,⟨Z1394,(R (R Z5482 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2240,Z6224,Z2240,Z2240⟩,⟨Z3205,(R (R Z6862 u64 64) u104 104),Z3205,Z3205⟩⟩,⟨⟨Z767,Z4615,(R Z7704 u64 64),Z767⟩,⟨(R u93 Z1531 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2467,Z6410,Z2467,Z2467⟩,⟨Z3528,(R Z7107 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z87,Z3823,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z87⟩,⟨Z1111,Z4874,Z1111,Z1111⟩,⟨Z1821,Z5797,Z1821,Z1821⟩,⟨Z2731,(R Z6606 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z308,Z4231,(R Z7500 u64 64),Z308⟩,⟨Z1307,Z5293,Z1307,Z1307⟩,⟨(R (R Z2055 u39 39) u56 56),Z6078,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2991,Z6803,Z2991,Z2991⟩⟩,⟨⟨(R Z536 u12 12),Z4506,Z7630,(R Z536 u12 12)⟩,⟨(R u20 Z1418 20),Z5525,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u76 Z2275 76),(R (R Z6300 u16 16) u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3320,(R (R Z6936 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u20 Z894 20),Z4666,(R Z7733 u104 104),(R u20 Z894 20)⟩,⟨(R u93 Z1581 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),Z6444,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3578,(R Z7172 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R (R Z7444 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1146,Z5223,Z1146,Z1146⟩,⟨Z1837,Z5962,Z1837,Z1837⟩,⟨(R u120 Z2773 120),Z6656,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4340 u39 39) u103 103),Z7520,(R Z352 u103 103)⟩,⟨Z1342,Z5433,Z1342,Z1342⟩,⟨(R Z2157 u46 46),(R Z6122 u88 88),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6821 u88 88) u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z558,Z4531,(R (R Z7652 u88 88) u104 104),Z558⟩,⟨(R u29 Z1477 29),Z5552,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,(R Z6973 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z979,Z4777,Z7754,Z979⟩,⟨(R Z1654 u88 88),(R (R Z5681 u39 39) u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2528 49),(R Z6478 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3639,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R (R Z7305 u16 16) u80 80),(R u1 Z6 1)⟩,⟨(R Z984 u84 84),Z4802,(R Z7769 u104 104),(R Z984 u84 84)⟩,⟨Z1659,Z5691,Z1659,Z1659⟩,⟨(R u113 Z2549 113),(R Z6488 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z139,Z3883,(R (R Z7450 u16 16) u80 80),Z139⟩,⟨Z1155,Z5229,Z1155,Z1155⟩,⟨Z1852,Z5976,Z1852,Z1852⟩,⟨Z2779,Z6666,Z2779,Z2779⟩⟩,⟨⟨Z359,Z4350,Z7533,Z359⟩,⟨Z1349,Z5438,Z1349,Z1349⟩,⟨Z2174,Z6132,Z2174,Z2174⟩,⟨(R u60 Z3054 60),Z6829,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z599 76),Z4547,(R (R Z7659 u64 64) u88 88),(R u76 Z599 76)⟩,⟨(R u93 Z1487 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3412,(R Z6980 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,Z7353,(R u65 Z28 65)⟩,⟨(R u20 Z1002 20),Z4826,(R Z7796 u64 64),(R u20 Z1002 20)⟩,⟨Z1749,(R (R Z5727 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u49 Z2587 49),Z6528,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4013,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),Z5251,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1920 u103 103),Z6008,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6758,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4430,(R Z7572 u88 88),(R u1 Z408 1)⟩,⟨Z1374,Z5464,Z1374,Z1374⟩,⟨Z2212,(R (R Z6174 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6849,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4592 u39 39) u103 103),(R (R Z7687 u64 64) u88 88),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5599,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6384,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3465,(R (R Z7071 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,(R (R Z7412 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z4852,Z7820,(R u93 Z1076 93)⟩,⟨Z1799,(R (R Z5766 u39 39) u103 103),Z1799,Z1799⟩,⟨Z2628,(R Z6570 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z286,Z4208,(R (R (R Z7487 u16 16) u64 64) u80 80),Z286⟩,⟨(R u29 Z1260 29),Z5275,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1973 u104 104),Z6052,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2952,(R (R Z6790 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z495,Z4473,Z7603,Z495⟩,⟨Z1406,Z5492,Z1406,Z1406⟩,⟨Z2247,(R Z6248 u88 88),Z2247,Z2247⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6869,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z776,(R (R Z4626 u39 39) u103 103),(R Z7709 u104 104),Z776⟩,⟨(R u29 Z1554 29),(R (R Z5626 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6420 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3546,Z7121,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u1 Z92 1)⟩,⟨Z1120,Z4887,Z1120,Z1120⟩,⟨Z1826,(R (R Z5821 u39 39) u103 103),Z1826,Z1826⟩,⟨Z2752,(R Z6616 u104 104),Z2752,Z2752⟩⟩,⟨⟨Z329,Z4314,(R Z7506 u88 88),Z329⟩,⟨Z1321,Z5419,Z1321,Z1321⟩,⟨(R u109 Z2115 109),Z6090,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2996 u124 124),Z6808,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z544 76),Z4517,(R Z7637 u88 88),(R u76 Z544 76)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z5534 u39 39) u103 103),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u76 Z2286 76),(R (R Z6310 u16 16) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3328,(R (R Z6944 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z926,Z4687,(R Z7741 u104 104),Z926⟩,⟨(R Z1604 u127 127),Z5663,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2514 113),(R Z6454 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3614,(R (R Z7195 u16 16) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,Z7314,(R u1 Z14 1)⟩,⟨(R u20 Z990 20),Z4806,(R Z7774 u104 104),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5708,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z6496,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3923,(R (R Z7454 u16 16) u80 80),(R u76 Z172 76)⟩,⟨Z1167,Z5236,Z1167,Z1167⟩,⟨Z1859,(R Z5984 u88 88),Z1859,Z1859⟩,⟨(R u63 Z2802 63),Z6680,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z366,Z4378,Z7549,Z366⟩,⟨Z1354,(R (R Z5446 u39 39) u103 103),Z1354,Z1354⟩,⟨Z2183,(R Z6140 u104 104),Z2183,Z2183⟩,⟨(R u60 Z3061 60),Z6834,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4560 u39 39) u103 103),(R (R Z7664 u88 88) u104 104),(R u76 Z606 76)⟩,⟨(R u93 Z1491 93),Z5570,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z6352,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3425,(R Z6991 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z32 65)⟩,⟨(R u20 Z1006 20),(R (R Z4830 u39 39) u103 103),(R Z7801 u104 104),(R u20 Z1006 20)⟩,⟨Z1757,Z5736,Z1757,Z1757⟩,⟨(R u49 Z2591 49),(R Z6538 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4020 u39 39) u103 103),(R (R Z7471 u16 16) u80 80),(R u14 Z256 14)⟩,⟨Z1203,Z5258,Z1203,Z1203⟩,⟨Z1937,Z6020,Z1937,Z1937⟩,⟨(R u49 Z2895 49),(R Z6771 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4441,Z7578,(R u65 Z446 65)⟩,⟨Z1382,Z5471,Z1382,Z1382⟩,⟨Z2229,(R Z6188 u88 88),Z2229,Z2229⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6855 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4599,Z7691,(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u29 Z1507 29),Z5603,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),Z6396,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3496,(R (R Z7079 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R (R Z7419 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u93 Z1088 93),(R (R Z4860 u39 39) u103 103),(R Z7832 u64 64),(R u93 Z1088 93)⟩,⟨(R Z1813 u103 103),Z5774,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2666 120),Z6578,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4216,Z7491,(R Z295 u78 78)⟩,⟨(R u93 Z1281 93),Z5280,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,Z6060,Z2041,Z2041⟩,⟨(R u60 Z2962 60),(R Z6794 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z505,Z4486,Z7615,Z505⟩,⟨Z1410,Z5511,Z1410,Z1410⟩,⟨(R u60 Z2254 60),Z6266,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u120 Z3305 120),Z6875,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4632 u39 39) u103 103),Z7715,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5633,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2491 49),Z6428,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3564,Z7138,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R (R Z7435 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1138,Z5211,Z1138,Z1138⟩,⟨Z1830,Z5838,Z1830,Z1830⟩,⟨(R u120 Z2762 120),(R (R Z6626 u64 64) u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z340,Z4325,(R Z7510 u88 88),Z340⟩,⟨Z1328,(R (R Z5423 u39 39) u103 103),Z1328,Z1328⟩,⟨(R u109 Z2128 109),Z6106,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6813,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4522 u39 39) u103 103),(R (R Z7642 u64 64) u88 88),(R u76 Z548 76)⟩,⟨(R u76 Z1445 76),Z5542,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2306 45),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,Z6950,Z3337,Z3337⟩⟩,⟨⟨(R Z932 u84 84),Z4770,(R Z7745 u104 104),(R Z932 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5670,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3618,(R Z7203 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R Z7332 u88 88),(R u65 Z20 65)⟩,⟨(R u20 Z994 20),Z4815,Z7779,(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5712,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6504 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3990,(R (R Z7458 u16 16) u80 80),(R u76 Z182 76)⟩,⟨Z1187,Z5240,Z1187,Z1187⟩,⟨(R Z1866 u104 104),Z5992,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2820 120),(R (R Z6716 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4392 u39 39) u103 103),Z7555,(R Z377 u16 16)⟩,⟨Z1358,Z5452,Z1358,Z1358⟩,⟨Z2187,Z6148,Z2187,Z2187⟩,⟨(R u60 Z3068 60),(R Z6840 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4568,(R Z7670 u88 88),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1495 93),Z5587,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),Z6360,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3454,(R (R Z7015 u64 64) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u1 Z37 1)⟩,⟨(R u20 Z1010 20),Z4839,(R Z7805 u104 104),(R u20 Z1010 20)⟩,⟨Z1762,(R (R Z5753 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2605 113),Z6548,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4043,(R (R Z7476 u16 16) u80 80),(R u14 Z264 14)⟩,⟨Z1209,Z5262,Z1209,Z1209⟩,⟨(R Z1949 u46 46),(R Z6028 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u113 Z2928 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z465 14),Z4447,Z7583,(R u14 Z465 14)⟩,⟨Z1388,Z5476,Z1388,Z1388⟩,⟨Z2237,Z6210,Z2237,Z2237⟩,⟨Z3195,(R Z6859 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4604,Z7698,(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),Z5610,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6404 u88 88),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3512,Z7098,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z69 65)⟩,⟨Z1105,(R (R Z4868 u39 39) u103 103),Z1105,Z1105⟩,⟨Z1818,(R (R Z5791 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2708 113),Z6594,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4224 u39 39) u103 103),Z7496,(R Z299 u78 78)⟩,⟨(R u93 Z1293 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6070 u104 104),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2982,Z6799,Z2982,Z2982⟩⟩,⟨⟨Z531,Z4493,Z7620,Z531⟩,⟨Z1414,Z5516,Z1414,Z1414⟩,⟨Z2270,(R (R Z6294 u16 16) u80 80),Z2270,Z2270⟩,⟨Z3317,(R (R Z6933 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4651,(R Z7722 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5645,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2506 113),Z6436,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3572,(R (R Z7151 u64 64) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R (R Z7441 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z1143 u88 88),Z5216,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1834,Z5954,Z1834,Z1834⟩,⟨Z2770,Z6644,Z2770,Z2770⟩⟩,⟨⟨(R Z349 u103 103),Z4336,Z7516,(R Z349 u103 103)⟩,⟨Z1335,Z5429,Z1335,Z1335⟩,⟨Z2151,Z6114,Z2151,Z2151⟩,⟨(R u63 Z3018 63),(R Z6818 u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z555,Z4527,(R Z7646 u88 88),Z555⟩,⟨(R u29 Z1469 29),Z5546,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3353,(R Z6959 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u20 Z941 20),Z4774,Z7749,(R u20 Z941 20)⟩,⟨Z1639,Z5675,Z1639,Z1639⟩,⟨Z2522,(R Z6472 u88 88),Z2522,Z2522⟩,⟨Z3633,(R Z7240 u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R (R Z7342 u64 64) u88 88),(R u65 Z24 65)⟩,⟨(R u20 Z998 20),Z4819,Z7785,(R u20 Z998 20)⟩,⟨Z1734,Z5719,Z1734,Z1734⟩,⟨(R u49 Z2576 49),Z6516,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4005,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z221 65)⟩,⟨Z1194,Z5247,Z1194,Z1194⟩,⟨Z1871,(R Z6000 u104 104),Z1871,Z1871⟩,⟨(R u120 Z2871 120),(R Z6736 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4402,(R Z7567 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1363,Z5457,Z1363,Z1363⟩,⟨Z2198,Z6160,Z2198,Z2198⟩,⟨(R (R u60 Z3075 60) u64 64),Z6845,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4584,(R Z7676 u88 88),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1499 93),Z5592,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,Z6374,Z2382,Z2382⟩,⟨Z3460,(R Z7060 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R (R Z7408 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1042,Z4847,(R (R Z7816 u64 64) u104 104),Z1042⟩,⟨(R Z1787 u39 39),Z5759,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2615 113),Z6556,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z276,Z4202,(R (R Z7481 u16 16) u80 80),Z276⟩,⟨(R u20 Z1218 20),(R (R Z5269 u39 39) u103 103),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1968,(R (R Z6044 u16 16) u80 80),Z1968,Z1968⟩,⟨Z2942,(R (R Z6786 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z478 14),Z4462,Z7588,(R u14 Z478 14)⟩,⟨Z1395,(R (R Z5483 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2241,(R (R Z6236 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3206,Z6863,Z3206,Z3206⟩⟩,⟨⟨(R Z771 u80 80),Z4616,(R Z7705 u104 104),(R Z771 u80 80)⟩,⟨(R u93 Z1533 93),Z5618,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2473,Z6412,Z2473,Z2473⟩,⟨Z3531,(R Z7112 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3824,(R (R (R Z7427 u16 16) u80 80) u88 88),Z88⟩,⟨Z1114,(R (R Z4876 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1822,Z5802,Z1822,Z1822⟩,⟨Z2734,(R Z6608 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z314,Z4234,(R Z7501 u88 88),Z314⟩,⟨Z1310,Z5296,Z1310,Z1310⟩,⟨(R Z2056 u56 56),Z6080,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2992,Z6804,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z539 76),Z4507,(R Z7631 u64 64),(R u76 Z539 76)⟩,⟨(R u60 Z1420 60),Z5526,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u76 Z2277 76),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3321,(R (R (R Z6938 u16 16) u80 80) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u20 Z896 20),Z4667,Z7734,(R u20 Z896 20)⟩,⟨(R u93 Z1582 93),Z5656,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),(R Z6446 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3589,(R (R Z7188 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),Z5224,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1838,Z5966,Z1838,Z1838⟩,⟨(R u120 Z2774 120),Z6658,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z353,Z4341,(R Z7521 u64 64),Z353⟩,⟨Z1344,Z5434,Z1344,Z1344⟩,⟨(R Z2158 u46 46),(R Z6124 u88 88),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6822 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z564,Z4533,(R Z7653 u88 88),Z564⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5553,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2319 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,(R (R Z6974 u88 88) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z980,Z4782,Z7756,Z980⟩,⟨(R Z1655 u80 80),(R (R Z5682 u39 39) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2529 49),(R Z6480 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3642,(R (R Z7298 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z8 1)⟩,⟨(R Z985 u84 84),Z4803,(R Z7770 u104 104),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5693,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z141,Z3885,(R (R Z7451 u16 16) u80 80),Z141⟩,⟨Z1158,Z5230,Z1158,Z1158⟩,⟨Z1853,Z5978,Z1853,Z1853⟩,⟨Z2780,Z6668,Z2780,Z2780⟩⟩,⟨⟨Z360,Z4362,Z7534,Z360⟩,⟨Z1351,Z5441,Z1351,Z1351⟩,⟨Z2176,Z6134,Z2176,Z2176⟩,⟨(R u60 Z3055 60),Z6830,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z600 76),Z4553,(R (R Z7660 u88 88) u104 104),(R u76 Z600 76)⟩,⟨(R u93 Z1488 93),(R (R Z5564 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,(R Z6984 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R Z7354 u104 104),(R u65 Z29 65)⟩,⟨(R u20 Z1003 20),Z4827,(R Z7797 u104 104),(R u20 Z1003 20)⟩,⟨Z1753,(R (R Z5730 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u49 Z2588 49),(R Z6530 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z4016,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z244⟩,⟨(R Z1199 u88 88),Z5252,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1924,Z6012,Z1924,Z1924⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6765,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4434,(R Z7575 u88 88),(R u1 Z420 1)⟩,⟨Z1376,(R (R Z5465 u39 39) u103 103),Z1376,Z1376⟩,⟨Z2214,Z6178,Z2214,Z2214⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6850,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4594,Z7688,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1504 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),Z6386,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3467,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),Z4854,Z7821,(R u93 Z1077 93)⟩,⟨Z1800,Z5768,Z1800,Z1800⟩,⟨(R u60 (R u20 Z2643 20) 60),(R Z6572 u104 104),(R u60 (R u20 Z2643 20) 60),(R u60 (R u20 Z2643 20) 60)⟩⟩,⟨⟨Z289,Z4210,(R (R (R Z7488 u16 16) u64 64) u80 80),Z289⟩,⟨(R u29 Z1261 29),(R (R Z5277 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1974 u104 104),(R Z6054 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 Z2958 60),(R (R Z6791 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4482 u39 39) u103 103),(R Z7605 u104 104),(R u76 Z499 76)⟩,⟨Z1407,Z5494,Z1407,Z1407⟩,⟨(R u60 Z2248 60),Z6256,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6871,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z830,(R (R Z4627 u39 39) u103 103),(R Z7710 u104 104),Z830⟩,⟨(R u29 Z1555 29),(R (R Z5627 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6422,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3555,Z7126,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3860,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u1 Z99 1)⟩,⟨Z1127,Z5208,Z1127,Z1127⟩,⟨Z1827,(R (R Z5823 u39 39) u103 103),Z1827,Z1827⟩,⟨Z2754,(R Z6620 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z331,Z4316,(R Z7507 u88 88),Z331⟩,⟨Z1322,Z5420,Z1322,Z1322⟩,⟨(R u109 Z2116 109),Z6092,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2997,(R Z6810 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z545 76),Z4518,(R Z7638 u88 88),(R u76 Z545 76)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5535,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R Z2289 u124 124),(R (R Z6312 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3331,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z927,Z4688,(R Z7742 u104 104),Z927⟩,⟨Z1606,(R (R Z5664 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R Z6456 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,(R (R Z7199 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R Z7320 u88 88),(R u1 Z16 1)⟩,⟨(R u20 Z991 20),Z4808,(R (R Z7775 u64 64) u104 104),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5709 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z6498,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3931,(R (R Z7455 u16 16) u80 80),(R u76 Z176 76)⟩,⟨Z1169,Z5237,Z1169,Z1169⟩,⟨Z1860,Z5986,Z1860,Z1860⟩,⟨(R u63 Z2805 63),(R Z6688 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z369,Z4382,(R Z7551 u64 64),Z369⟩,⟨Z1355,Z5447,Z1355,Z1355⟩,⟨Z2184,Z6142,Z2184,Z2184⟩,⟨(R u60 Z3062 60),Z6837,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u76 Z607 76),Z4561,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u76 Z607 76)⟩,⟨(R u93 Z1492 93),Z5572,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),(R Z6354 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3427,Z6998,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R (R Z7400 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u20 Z1007 20),Z4831,(R (R Z7802 u64 64) u104 104),(R u20 Z1007 20)⟩,⟨Z1759,Z5738,Z1759,Z1759⟩,⟨(R u113 Z2602 113),(R Z6540 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4023,(R (R Z7472 u16 16) u80 80),(R u14 Z261 14)⟩,⟨Z1204,Z5259,Z1204,Z1204⟩,⟨Z1940,Z6022,Z1940,Z1940⟩,⟨(R u49 Z2901 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4442,Z7579,(R u65 Z452 65)⟩,⟨Z1383,(R (R Z5473 u39 39) u103 103),Z1383,Z1383⟩,⟨Z2232,Z6198,Z2232,Z2232⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z6856 u104 104),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z724,Z4600,Z7694,Z724⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5606,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2421 109),(R Z6398 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3505,(R (R Z7080 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R (R Z7420 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1095,Z4861,Z7840,Z1095⟩,⟨(R Z1814 u103 103),Z5781,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6580,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z296,Z4219,Z7492,Z296⟩,⟨(R u93 Z1286 93),Z5283,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,Z6062,Z2043,Z2043⟩,⟨Z2965,Z6795,Z2965,Z2965⟩⟩,⟨⟨(R Z510 u78 78),Z4490,Z7616,(R Z510 u78 78)⟩,⟨Z1411,Z5512,Z1411,Z1411⟩,⟨(R u60 Z2256 60),Z6270,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3306,(R (R Z6886 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4642 u39 39) u103 103),Z7716,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),Z5636,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2495 49),Z6430,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3566,Z7139,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u1 Z104 1)⟩,⟨Z1139,Z5213,Z1139,Z1139⟩,⟨Z1831,Z5841,Z1831,Z1831⟩,⟨(R u120 Z2763 120),Z6630,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z343,Z4326,(R (R Z7511 u64 64) u88 88),Z343⟩,⟨Z1329,Z5424,Z1329,Z1329⟩,⟨Z2133,Z6108,Z2133,Z2133⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6815,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z550,(R (R Z4523 u39 39) u103 103),(R Z7643 u88 88),Z550⟩,⟨(R u76 Z1451 76),(R (R Z5543 u39 39) u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3339,Z6952,Z3339,Z3339⟩⟩,⟨⟨(R Z933 u84 84),Z4771,(R Z7746 u104 104),(R Z933 u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5672 u39 39) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3619,(R Z7227 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R Z7337 u88 88),(R u65 Z21 65)⟩,⟨(R u20 Z995 20),Z4816,(R Z7781 u64 64),(R u20 Z995 20)⟩,⟨Z1712,Z5715,Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z6508,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3992,(R (R Z7459 u16 16) u80 80),(R u76 Z185 76)⟩,⟨Z1191,Z5241,Z1191,Z1191⟩,⟨(R Z1867 u104 104),Z5994,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6719 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z380,Z4394,(R Z7556 u64 64),Z380⟩,⟨Z1359,Z5454,Z1359,Z1359⟩,⟨Z2188,Z6154,Z2188,Z2188⟩,⟨(R u60 Z3072 60),Z6841,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4569,(R Z7671 u88 88),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1496 93),Z5589,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),Z6362,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3455,Z7017,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R (R Z7404 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u20 Z1011 20),Z4840,(R Z7806 u104 104),(R u20 Z1011 20)⟩,⟨Z1763,Z5754,Z1763,Z1763⟩,⟨(R u113 Z2612 113),Z6550,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4044,(R (R Z7477 u16 16) u80 80),(R u14 Z265 14)⟩,⟨(R u20 Z1212 20),Z5263,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1957,Z6034,Z1957,Z1957⟩,⟨(R u113 Z2933 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z466 14),Z4448,Z7585,(R u14 Z466 14)⟩,⟨Z1389,Z5479,Z1389,Z1389⟩,⟨Z2238,Z6212,Z2238,Z2238⟩,⟨Z3197,(R Z6860 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4613,Z7699,(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),Z5612,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6406,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3521,Z7100,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z70 65)⟩,⟨Z1107,Z4869,Z1107,Z1107⟩,⟨Z1819,(R (R Z5794 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2713 113),(R Z6600 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z4226,Z7498,Z300⟩,⟨(R u93 Z1299 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6072 u104 104),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2989,Z6800,Z2989,Z2989⟩⟩,⟨⟨(R Z533 u12 12),Z4494,(R Z7622 u64 64),(R Z533 u12 12)⟩,⟨(R u20 Z1415 20),Z5521,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u76 Z2272 76),(R (R Z6296 u16 16) u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3318,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4652,Z7730,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5653,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2507 113),Z6438,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3574,Z7152,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R (R Z7442 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z1144 u88 88),Z5217,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1835,Z5956,Z1835,Z1835⟩,⟨(R u120 Z2771 120),Z6648,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4337 u39 39) u103 103),Z7517,(R Z350 u103 103)⟩,⟨Z1337,Z5431,Z1337,Z1337⟩,⟨Z2152,Z6118,Z2152,Z2152⟩,⟨Z3041,(R Z6819 u88 88),Z3041,Z3041⟩⟩,⟨⟨Z556,Z4529,(R Z7649 u88 88),Z556⟩,⟨(R u29 Z1473 29),Z5549,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,(R Z6971 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u20 Z943 20),Z4775,Z7751,(R u20 Z943 20)⟩,⟨Z1645,Z5678,Z1645,Z1645⟩,⟨(R u49 Z2525 49),(R Z6474 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3635,(R Z7269 u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,Z7343,(R u65 Z25 65)⟩,⟨(R u20 Z999 20),Z4820,(R Z7786 u64 64),(R u20 Z999 20)⟩,⟨Z1735,Z5720,Z1735,Z1735⟩,⟨(R u49 Z2578 49),Z6518,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4006,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),Z5248,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1905 109),Z6002,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2877 120),Z6737,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4414,(R Z7568 u88 88),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1368,Z5458,Z1368,Z1368⟩,⟨Z2199,Z6162,Z2199,Z2199⟩,⟨(R (R u60 Z3077 60) u64 64),Z6846,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4589 u39 39) u103 103),(R (R Z7677 u64 64) u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,Z5593,Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z6378,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3462,(R (R Z7068 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R (R Z7409 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z4849,(R (R Z7817 u64 64) u104 104),(R u29 Z1044 29)⟩,⟨(R Z1788 u39 39),(R (R Z5761 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),Z6560,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z277,Z4203,(R (R (R Z7482 u16 16) u64 64) u80 80),Z277⟩,⟨(R Z1225 u56 56),Z5270,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1969,Z6046,Z1969,Z1969⟩,⟨Z2946,(R (R Z6787 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z483 u12 12),Z4464,(R Z7589 u104 104),(R Z483 u12 12)⟩,⟨Z1396,(R (R Z5486 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2242,Z6242,Z2242,Z2242⟩,⟨Z3207,Z6864,Z3207,Z3207⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4621 u39 39) u103 103),(R Z7706 u104 104),(R Z772 u80 80)⟩,⟨(R u93 Z1535 93),Z5619,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2482 u104 104),Z6414,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3536,(R (R Z7117 u64 64) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u1 Z89 1)⟩,⟨Z1116,(R (R Z4877 u39 39) u103 103),Z1116,Z1116⟩,⟨Z1823,Z5809,Z1823,Z1823⟩,⟨Z2742,(R Z6610 u104 104),Z2742,Z2742⟩⟩,⟨⟨Z317,Z4246,(R Z7502 u88 88),Z317⟩,⟨Z1315,Z5298,Z1315,Z1315⟩,⟨Z2083,Z6082,Z2083,Z2083⟩,⟨(R Z2993 u124 124),(R Z6805 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4508,(R Z7633 u88 88),(R u76 Z541 76)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5527,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2279,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2279,Z2279⟩,⟨Z3323,(R (R Z6939 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z900,Z4668,Z7738,Z900⟩,⟨(R u93 Z1590 93),Z5657,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),(R Z6448 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3591,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R (R Z7446 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1148,Z5225,Z1148,Z1148⟩,⟨Z1840,Z5968,Z1840,Z1840⟩,⟨(R u120 Z2775 120),Z6660,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z354,Z4342,Z7522,Z354⟩,⟨Z1346,(R (R Z5435 u39 39) u103 103),Z1346,Z1346⟩,⟨(R Z2159 u46 46),Z6126,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6823 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4534,(R Z7654 u88 88),(R u76 Z593 76)⟩,⟨(R u93 Z1484 93),Z5554,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3384,(R Z6975 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z981,Z4799,Z7757,Z981⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5685 u39 39) u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),(R Z6482 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3644,(R (R Z7300 u16 16) u80 80),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38869 ok38869)
