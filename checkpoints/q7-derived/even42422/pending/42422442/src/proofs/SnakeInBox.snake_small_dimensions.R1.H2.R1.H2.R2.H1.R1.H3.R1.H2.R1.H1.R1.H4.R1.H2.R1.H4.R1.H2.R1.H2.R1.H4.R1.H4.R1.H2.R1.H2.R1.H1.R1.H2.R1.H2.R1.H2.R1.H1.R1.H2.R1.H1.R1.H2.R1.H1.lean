import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s33079 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 9002902928456405270596) (lf 57349)) (node (lf 237595) (lf 900799095949033488) (lf 237595) (lf 237595)) (node (lf 106115557171377) (lf 7379562420672666271798) (lf 106115557171377) (lf 106115557171377)) (node (lf 1827031) (lf 6789140487533087719438) (lf 1827031) (lf 1827031))) (node (node (lf 13745036271623) (lf 783715955024183312) (lf 13745036271623) (lf 13745036271623)) (node (lf 57728185999399) (lf 112160387203096) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502125765) (lf 738675560972320788) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 134151425392676) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365063) (lf 86867056287774) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 810734797835272222) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448785) (lf 8559964864919107715080) (lf 5436448785) (lf 5436448785)) (node (lf 16443539636) (lf 16510713974) (lf 16443539636) (lf 16443539636))) (node (node (lf 810731505810817156) (lf 1008923970718318659) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953542169) (lf 105558753935400) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348809) (lf 9003056017858387312648) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 1153049059096592422) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3424597) (lf 8560262136579375169606) (lf 1335443)) (node (lf 8117414155484147122316) (lf 702645110390882328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 1008906378532257846) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191888) (lf 135249863294996) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 84122371432581) (lf 734173610880778264) (lf 84122371432581) (lf 84122371432581)) (node (lf 20133003300) (lf 86871887822876) (lf 20133003300) (lf 20133003300)) (node (lf 119311039013001) (lf 13959913552) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047028777) (lf 13960085584) (lf 7047028777) (lf 7047028777))) (node (node (lf 1224988445433233416) (lf 864790095440904244) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025301) (lf 6715425577628246376478) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 6789140484234552836104) (lf 5839167571) (lf 5839167571)) (node (lf 7852597337) (lf 828759099465728036) (lf 7852597337) (lf 7852597337))) (node (node (lf 100615582834835) (lf 6641530507245635469328) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717040857240) (lf 123151745450024) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622509721) (lf 17181016076) (lf 123709622509721) (lf 123709622509721)) (node (lf 3473693) (lf 972886382975057990) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 9076843033735778336848) (lf 11074084997)) (node (lf 1351843) (lf 10200875032) (lf 1351843) (lf 1351843)) (node (lf 12027664485213765386246) (lf 8265105225299742343240) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892515) (lf 91269531746326) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 963853888912908312) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 7379481341585722294300) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 828753601303609382) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833233612) (lf 17181376568) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 936845489248256140) (lf 918839882200670272) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93696104730989123407855638) (lf 7527172388865490616350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 936845488643768328) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249001695) (lf 7969885242734605287460) (lf 17249001695) (lf 17249001695))) (node (node (lf 7896026202252887867526) (lf 8264852992934283558928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466523) (lf 8265042160611307880494) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 1098975075497836556) (lf 1827037) (lf 1827037)) (node (lf 3326247) (lf 140753059053672) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 1153055660595642472) (lf 4764852231)) (node (lf 88858040197222780681601030) (lf 810731501447970840) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874311) (lf 96767426232328) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 972874286602321942) (lf 15638241445) (lf 15638241445))) (node (node (lf 702640716170477700) (lf 1008895937198424092) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12886352016) (lf 105563585773596) (lf 12886352016) (lf 12886352016)) (node (lf 130306960662733) (lf 1071984265065775208) (lf 130306960662733) (lf 130306960662733)) (node (lf 16443662547) (lf 118761215164496) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801155093) (lf 112155823800387) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 11677319208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 1062957273326321672) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227907) (lf 129754184597542) (lf 3227907) (lf 3227907))) (node (node (lf 84122774184073) (lf 7527082309176361648144) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575583) (lf 8265006135112823734324) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 82472901722126) (lf 6241820749) (lf 6241820749)) (node (lf 3359035) (lf 8560262128882793775160) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1153035866970128452) (lf 1106053)) (node (lf 1269907) (lf 8265060158517142978576) (lf 1269907) (lf 1269907)) (node (lf 869299194305118384) (lf 8265006136212335362102) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600517712) (lf 828759097989333006) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 40133852274697) (lf 864770297789153296) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112224777) (lf 117657945423896) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035271) (lf 10403102742) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 101166210285606) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911367) (lf 95668450738216) (lf 96217938911367) (lf 96217938911367)) (node (lf 11363716797751741530148) (lf 918821190502776862) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510223377) (lf 101164197019656) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 135256305746036) (lf 16577880247) (lf 16577880247))) (node (node (lf 17044108140563) (lf 6420151563962208682000) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825639449) (lf 13422362664) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 78074720927756) (lf 5973401625) (lf 5973401625)) (node (lf 3522833) (lf 936849889374634040) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3408215) (lf 1153040265150922822) (lf 872488965)) (node (lf 10551960982613777399822) (lf 7084261376612771282968) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926090784102505085681668) (lf 8265060184905422045248) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564909264) (lf 8560027921910960783380) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 684626317392527492) (lf 783715955561054232) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 61026049777679) (lf 783712100156768284) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 1933467) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108541542600) (lf 15973351534) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1225023080250834952) (lf 98966985932852) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 6936804533563976614036) (lf 810734799982854174) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1089988771729391762) (lf 9002749773083725561864) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1693418338862825560) (lf 1098975077108449316) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 118208171548823) (lf 85771570872336) (lf 118208171548823) (lf 118208171548823)) (node (lf 516139) (lf 7379508373079091216430) (lf 516139) (lf 516139)) (node (lf 1008925627905540248) (lf 7305649320498383061004) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3440927) (lf 1044949474571255888) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 1062977069904625752) (lf 13221601413)) (node (lf 1351717) (lf 7084333434206809341976) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 963882476215369804) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 114359276273686) (lf 1990851) (lf 1990851))) (node (node (lf 1946263563) (lf 878288799225069596) (lf 1946263563) (lf 1946263563)) (node (lf 7010555477762724118670) (lf 8264925057125391384604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249052440094493458444) (lf 1044926383417786406) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7449960495) (lf 127556503011396) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675923) (lf 963875879145463872) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 112160789856286) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254295) (lf 1098975075229401096) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577847519) (lf 9076770951952484466724) (lf 16577847519) (lf 16577847519))) (node (node (lf 13745439023113) (lf 864770297587630096) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 11677630510) (lf 12953559197) (lf 12953559197)) (node (lf 1827027) (lf 9002839847275296391180) (lf 1827027) (lf 1827027)) (node (lf 3391789) (lf 1108019660563857524) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 1153056760912593012) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 7527091320773662916632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 1044920334828765192) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 1153040261929697302) (lf 16443547845) (lf 16443547845))) (node (node (lf 918820095354028164) (lf 810737553727979550) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7717969971) (lf 109961632350236) (lf 7717969971) (lf 7717969971)) (node (lf 130305886822541) (lf 792710509358055432) (lf 130305886822541) (lf 130305886822541)) (node (lf 16309182643) (lf 135253889826896) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371656237074) (lf 1008918479804039244) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9076653868811560468630) (lf 864790088797028392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 7969885227341442498568) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 7674674288259443916838) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507017) (lf 7084369458605781860368) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564855) (lf 7896107282434980642868) (lf 1564855) (lf 1564855)) (node (lf 6241755165) (lf 11812323342) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 1062977067757142072) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1153040265016705092) (lf 1597573)) (node (lf 1279072873654468628) (lf 1008885487811330064) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1153027620231119024) (lf 7896107283534492270646) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401323098192) (lf 82473304375316) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 79791760533807327459983364) (lf 13087408144) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 8265105198911463276568) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 11007123492) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 127554489745446) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206245908618) (lf 112163272884264) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101716973740181) (lf 1008893184392364062) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556881) (lf 118756383326216) (lf 123709085556881) (lf 123709085556881)) (node (lf 135805189939383) (lf 6789149506826970382372) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30238650327059) (lf 7379382255796850196496) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825541145) (lf 13690830888) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 1062931984826941452) (lf 5973385289) (lf 5973385289)) (node (lf 3211543) (lf 1098979475960266808) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 140753327669318) (lf 1409392645)) (node (lf 999886538786652302) (lf 711652309645639704) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125907840344261) (lf 963875879145603136) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 9002983966861419020308) (lf 1892581) (lf 1892581))) (node (node (lf 900803498022609030) (lf 864774695835664408) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318524510375) (lf 918820090991149084) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262142083443753096) (lf 2097307) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 107764488110136) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015049) (lf 1008905279020490804) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002857884217955877012) (lf 7527091324072197799966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327672045637) (lf 7969741112153366380552) (lf 64327672045637) (lf 64327672045637)) (node (lf 1693418338057388088) (lf 1062950678135504932) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 100615985488019) (lf 6420178585559972954128) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 7379517380278345973806) (lf 1564861) (lf 1564861)) (node (lf 123159866572952) (lf 8781388846397831544844) (lf 123159866572952) (lf 123159866572952)) (node (lf 3195173) (lf 1044953872617767000) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 1099008065946943576) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 783709903683698712) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466154191170060422) (lf 15033172052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 134150485868566) (lf 7047258181) (lf 7047258181))) (node (node (lf 5167620109) (lf 864776894858919964) (lf 5167620109) (lf 5167620109)) (node (lf 8781505959783715618958) (lf 810733700471226396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323595) (lf 936849887965347896) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877742) (lf 17181474884) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013723795) (lf 13423108168) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 10603888670) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 7674674271766769500168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753998954686) (lf 9076843009546522525732) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 48932092846103) (lf 1008885487810969616) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362592311) (lf 7084369478396991160372) (lf 4362592311) (lf 4362592311)) (node (lf 1728667) (lf 9002983962463372509196) (lf 1728667) (lf 1728667)) (node (lf 3408175) (lf 1062957276547547192) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981531652258) (lf 7379562404179991855128) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745221) (lf 828747552983023628) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 101166076067876) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603766799) (lf 878301993499017246) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388627) (lf 918820091528314908) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 81372987424776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958517) (lf 134154915053656) (lf 958517) (lf 958517))) (node (node (lf 99516071190675) (lf 14362001475) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655861) (lf 1008905279020367912) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571222) (lf 7969930263337716285448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 1153022670817132582) (lf 3514795) (lf 3514795))) (node (node (lf 119309428007061) (lf 819734302656217104) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581121) (lf 7896125296833490157620) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 114358739402766) (lf 14832738461) (lf 14832738461)) (node (lf 3473729) (lf 1071986466035187768) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 140753327652932) (lf 1597575)) (node (lf 846763051944411276) (lf 6715317487938654404632) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614467) (lf 8265060179407863906358) (lf 614467) (lf 614467)) (node (lf 123709890961617) (lf 118757188632596) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 79791760605869320014209028) (lf 963849490866397200) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15772016811) (lf 6715326497336932417564) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 13153894427) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274537) (lf 17181229094) (lf 7047274537) (lf 7047274537))) (node (node (lf 9346855575561) (lf 11678277678) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447573) (lf 95668115193886) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912656949392) (lf 135249057988616) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986913337) (lf 8560036937906308562980) (lf 7986913337) (lf 7986913337))) (node (node (lf 84023517438318590189256710) (lf 7895891089861657165840) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288703129) (lf 688168) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510288921) (lf 118756651761676) (lf 6510288921) (lf 6510288921)) (node (lf 3424537) (lf 1044942877501489220) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 9076770976141740277840) (lf 4630683653)) (node (lf 303139) (lf 810731499300388888) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 7896125307828606435400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 140753327259668) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 13087473688) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 1008892084880736284) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053954476615417994) (lf 891802896575283236) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15772246187) (lf 127555697705016) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697043081) (lf 100061195821110) (lf 114908697043081) (lf 114908697043081)) (node (lf 30239992635415) (lf 105563719991326) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632852) (lf 1153012773199069192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 25502318684) (lf 7969876235535350530084) (lf 25502318684) (lf 25502318684))) (node (node (lf 118209782210711) (lf 7379409277394614468624) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 864786791604420654) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 936845488912203788) (lf 778323) (lf 778323)) (node (lf 3211559) (lf 140751985311832) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3408249) (lf 1153056759033544792) (lf 2617319431)) (node (lf 1026919682161262724) (lf 7084360455804573614104) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166964805) (lf 698136016694919176) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 8560027923010472411158) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720901) (lf 89620667334684) (lf 86321394720901) (lf 86321394720901)) (node (lf 12886352046) (lf 100066027552796) (lf 12886352046) (lf 12886352046)) (node (lf 130305886871693) (lf 1044942876092203076) (lf 130305886871693) (lf 130305886871693)) (node (lf 24696963152) (lf 15839313990) (lf 24696963152) (lf 24696963152))) (node (node (lf 29139004465171) (lf 13690830883) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968418967) (lf 1008893184392724510) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 7305793433487435923464) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248813248) (lf 882802295128490022) (lf 17248813248) (lf 17248813248))) (node (node (lf 48932092846089) (lf 783705505637187600) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228309023) (lf 7379562419573154644020) (lf 4228309023) (lf 4228309023)) (node (lf 6510321749) (lf 1153049057351761932) (lf 6510321749) (lf 6510321749)) (node (lf 3522869) (lf 8560226100085774745656) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355901063) (lf 684626312694005776) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174565) (lf 8265006119719660945432) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852041) (lf 828747553117241358) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 118758262374436) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448974183116652550) (lf 918821190502998046) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638579237) (lf 123155772080156) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448841) (lf 82472499068936) (lf 5436448841) (lf 5436448841)) (node (lf 16443654372) (lf 134155988795496) (lf 16443654372) (lf 16443654372))) (node (node (lf 99516071190661) (lf 15033983072) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772715033) (lf 1008906378532012072) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777753) (lf 8560262102494514708488) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 1153040263003439142) (lf 3211529) (lf 3211529))) (node (node (lf 972878684850667668) (lf 864770298930003984) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 21475369022) (lf 123157382692916) (lf 21475369022) (lf 21475369022)) (node (lf 6376054815) (lf 135249460641806) (lf 6376054815) (lf 6376054815)) (node (lf 3178821) (lf 7674737355146901635140) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 1153030369411907652) (lf 90117)) (node (lf 253979) (lf 8265042144118633463824) (lf 253979) (lf 253979)) (node (lf 141300197728441) (lf 7527136373262611120182) (lf 141300197728441) (lf 141300197728441)) (node (lf 14967038111) (lf 7305649321597894688782) (lf 14967038111) (lf 14967038111))) (node (node (lf 22541129293831) (lf 810737552788455440) (lf 22541129293831) (lf 22541129293831)) (node (lf 57727112241161) (lf 918817892505059352) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 747682760227078164) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 135250937036836) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387271) (lf 107212987596830) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864341) (lf 819741997224230942) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 90169080578056) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 2097388) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 5756068777307456864272) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543157) (lf 963875879145439272) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 9076842994153359736840) (lf 6510288983) (lf 6510288983)) (node (lf 3244303) (lf 140753327407142) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3473749) (lf 1062968272603512902) (lf 1597587)) (node (lf 1302559) (lf 8264843990133075312664) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 109964048269376) (lf 1728707) (lf 1728707)) (node (lf 1013431976714764496) (lf 17181081620) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110510650499205) (lf 711652308504789016) (lf 110510650499205) (lf 110510650499205)) (node (lf 20133003276) (lf 711654508668895260) (lf 20133003276) (lf 20133003276)) (node (lf 128107132035209) (lf 14496235547) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 14496956504) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10035389073414974177288) (lf 864790088998453300) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103915996881045) (lf 7379508364282998194206) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 7969732104954111623176) (lf 16309215443) (lf 16309215443)) (node (lf 7852597305) (lf 972874287541846052) (lf 7852597305) (lf 7852597305))) (node (node (lf 118207768879251) (lf 6715317483540607893520) (lf 118207768879251) (lf 118207768879251)) (node (lf 105565532897432) (lf 1008923970718318632) (lf 105565532897432) (lf 105565532897432)) (node (lf 119311441666201) (lf 6125057699778824273932) (lf 119311441666201) (lf 119311441666201)) (node (lf 3490077) (lf 1044943977013116998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 1153049061915164752) (lf 13221568645)) (node (lf 1368227) (lf 1008889885857480728) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 13690896460) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990891) (lf 11812388886) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 963877532842246168) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 95667980976156) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249052440094493458500) (lf 882796796832153638) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15906717900) (lf 108864805060676) (lf 15906717900) (lf 15906717900))) (node (node (lf 936845489248256136) (lf 12885450816) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93696104730989123407757334) (lf 109961766567966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232775721031) (lf 972874285662797832) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249001663) (lf 8560181053094384680996) (lf 17249001663) (lf 17249001663))) (node (node (lf 7896026205551489900678) (lf 783705503087001616) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1400987) (lf 112161863598126) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 7969822179145682452492) (lf 1810643) (lf 1810643)) (node (lf 3375401) (lf 130857722839150) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 1153056760107286632) (lf 2617434119)) (node (lf 88859811120685952419553314) (lf 8264952076524132401176) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120453641) (lf 828747552714588168) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 7674728322658879438870) (lf 16443613413) (lf 16443613413))) (node (node (lf 7526974222789667537028) (lf 1008913529384468508) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 864776895999770652) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 1099005862830047336) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662515) (lf 127557308317776) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465157) (lf 112163272949836) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925142) (lf 95663149137960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 9076680864566774104072) (lf 135804116164807) (lf 135804116164807)) (node (lf 3260675) (lf 1098975077242667046) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462613) (lf 98965710602256) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581247) (lf 7527172400960118521908) (lf 1581247) (lf 1581247)) (node (lf 761941) (lf 6051207674188580175886) (lf 761941) (lf 761941)) (node (lf 3391803) (lf 1062968271663988792) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 8560262135479863541828) (lf 1138821)) (node (lf 1269899) (lf 9664364560) (lf 1269899) (lf 1269899)) (node (lf 9445602264933595545776) (lf 7527172402059630149686) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457348696) (lf 1098975075632054286) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 40134926016521) (lf 878307490117713936) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999369) (lf 123155503644696) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614601) (lf 738672804676984854) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 108862791794726) (lf 16040911047) (lf 16040911047))) (node (node (lf 6420178585566483398790) (lf 107214061027368) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11363716797751741530132) (lf 10603528222) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12396644407632368042000) (lf 107761266884616) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577781975) (lf 17181868148) (lf 16577781975) (lf 16577781975))) (node (node (lf 30238650343447) (lf 6641512492847125954576) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953443865) (lf 109956800512040) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287332425) (lf 792711609138135052) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195157) (lf 1044936280431722552) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1062977068696666182) (lf 1409359877)) (node (lf 86441664369572064459407374) (lf 7379409281792660979736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 12885590080) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214430691536) (lf 7305739396888977145876) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 7379382255801213173892) (lf 810737553325326360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142112669538808283150) (lf 810733698323644444) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560226109437932765320) (lf 16375832692) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638249672) (lf 16376004724) (lf 15638249672) (lf 15638249672))) (node (node (lf 79724190736521) (lf 98961684193332) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 7896017198347805163550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 1153011673687425032) (lf 64327403610181) (lf 64327403610181)) (node (lf 1693418338862825528) (lf 140749300858916) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 100615582834823) (lf 702640712344371216) (lf 100615582834823) (lf 100615582834823)) (node (lf 516123) (lf 98967723868206) (lf 516123) (lf 516123)) (node (lf 123159866687640) (lf 7969732107153134878732) (lf 123159866687640) (lf 123159866687640)) (node (lf 3473695) (lf 129756332163152) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 9003056061838852423768) (lf 11074183301)) (node (lf 3557105701) (lf 7379481339386699038744) (lf 3557105701) (lf 3557105701)) (node (lf 1035945575462789314) (lf 1008918473160163404) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 118757322850326) (lf 1990819) (lf 1990819))) (node (node (lf 1946296333) (lf 89620666974236) (lf 1946296333) (lf 1946296333)) (node (lf 8781505959783715651750) (lf 7379508363183486566428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249052438445024641036) (lf 101166882185272) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449927727) (lf 15839297604) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 1008913531800387648) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 918821191039942686) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 140749300629512) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577847487) (lf 1153040262869221412) (lf 16577847487) (lf 16577847487))) (node (node (lf 48929945346069) (lf 900799095143464976) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 117659421818926) (lf 12685058205) (lf 12685058205)) (node (lf 1827019) (lf 1153022669072302092) (lf 1827019) (lf 1827019)) (node (lf 3457325) (lf 7305793459875714990136) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 100617059360903) (lf 100065759117336) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852101) (lf 1071941932593037320) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547813) (lf 1062977065475440662) (lf 16443547813) (lf 16443547813))) (node (node (lf 918820095555379332) (lf 810734798842003486) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12282405043) (lf 900805693018800156) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 1062926487000285192) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1108019665060905138) (lf 17181573200) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 83418980840614172431630340) (lf 688163) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 900818886352863272) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 8560181037701221892104) (lf 135804116066455) (lf 135804116066455)) (node (lf 3416479) (lf 8560118003799113007142) (lf 3416479) (lf 3416479))) (node (node (lf 119309428007063) (lf 7379517363785671557136) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819226783) (lf 8265042163909842763828) (lf 12819226783) (lf 12819226783)) (node (lf 761885) (lf 101164599672846) (lf 761885) (lf 761885)) (node (lf 3375425) (lf 9003056044246666379320) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1062977068562448452) (lf 1138823)) (node (lf 1279072873654468620) (lf 5829873772398985314328) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1153027620096901296) (lf 8265042165009354391606) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 123710025179345) (lf 90169885884436) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 79791760605864921497911300) (lf 89619862028304) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 385067) (lf 711654505716105244) (lf 385067) (lf 385067)) (node (lf 119311039013061) (lf 11141341222) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 15839051814) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206245908614) (lf 1335336) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 99517816152213) (lf 6641611579735509680158) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085524113) (lf 127552476479496) (lf 123709085524113) (lf 123709085524113)) (node (lf 1112522164304265398) (lf 7231871364596804927524) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47830836371475) (lf 7526956208386795044880) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288719541) (lf 112155823800360) (lf 106115288719541) (lf 106115288719541)) (node (lf 48933972287513) (lf 90169349013516) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277079) (lf 891820490170613828) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 8560262142076933308496) (lf 2483134469)) (node (lf 999903581552459926) (lf 7895918115857467949080) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112713432342661) (lf 1008911876090396736) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 1153040261795479572) (lf 1925349) (lf 1925349))) (node (node (lf 900803498022609028) (lf 918841536568459288) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318524510351) (lf 10469310492) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772262603) (lf 747687708499165220) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 108863999754296) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059465) (lf 1008913530995081268) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424645268) (lf 100066161770526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 8560036922513145774088) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693417238545760312) (lf 9002839860469435924516) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118208171532435) (lf 6641539514444890226704) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 100067235512366) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 9002749775282748817420) (lf 778333) (lf 778333)) (node (lf 3309861) (lf 129756869034072) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3482023) (lf 140753327816792) (lf 1105927)) (node (lf 98967120789636) (lf 7895990173451506008088) (lf 98967120789636) (lf 98967120789636)) (node (lf 1035945575395639430) (lf 123159664394326) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258149) (lf 135249997512726) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321394720907) (lf 10940022812) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 7896017197248293535772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 972878684984377400) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944145) (lf 114362497499206) (lf 7449944145) (lf 7449944145))) (node (node (lf 14161207443) (lf 13422362691) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 117658348077086) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 8560117987306438590472) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140753462083774) (lf 1153049058962374692) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 31337759285257) (lf 6641611572038928285712) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592303) (lf 7527091336166825705524) (lf 4362592303) (lf 4362592303)) (node (lf 1663131) (lf 1153040261258608652) (lf 1663131) (lf 1663131)) (node (lf 3457327) (lf 7969885253729721565240) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 1035923583015338118) (lf 105563317338136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 936833944040112140) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 107763145932836) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603750411) (lf 864777994370547742) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308953267) (lf 7896125283639350624284) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 792714907404632072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852433461) (lf 135254426697816) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339626131) (lf 14362894422) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558569) (lf 864791188308672552) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076770979996205891734) (lf 8560226073697495678984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 7969885243834116915238) (lf 3547567) (lf 3547567))) (node (node (lf 119309428007049) (lf 8264961079325340647440) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926223028280) (lf 8265060178308352278580) (lf 175926223028280) (lf 175926223028280)) (node (lf 1826911) (lf 118756785979406) (lf 1826911) (lf 1826911)) (node (lf 3506497) (lf 1099008063799459896) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 7969930297422576746566) (lf 1204363)) (node (lf 990878240020267148) (lf 7379400274593406222360) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 12214501430) (lf 680003) (lf 680003)) (node (lf 141302345474265) (lf 127553281785876) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 84122371432583) (lf 1008913528579162128) (lf 84122371432583) (lf 84122371432583)) (node (lf 15771984011) (lf 7084261378811794538524) (lf 15771984011) (lf 15771984011)) (node (lf 119310502109321) (lf 13154607172) (lf 119310502109321) (lf 119310502109321)) (node (lf 860233) (lf 12349472824) (lf 860233) (lf 860233))) (node (node (lf 44531361898509) (lf 11677491246) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859493557) (lf 783713202218582046) (lf 134702859493557) (lf 134702859493557)) (node (lf 123159329734800) (lf 17180983304) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986815065) (lf 1062940782530707492) (lf 7986815065) (lf 7986815065))) (node (node (lf 84023517546404981246148614) (lf 8264825971336519286800) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 864792845495992472) (lf 14362001448) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973286937) (lf 127552744914956) (lf 5973286937) (lf 5973286937)) (node (lf 3375389) (lf 1071964475265761348) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 1153040265822011472) (lf 4630814725)) (node (lf 319523) (lf 819738698689347608) (lf 319523) (lf 319523)) (node (lf 1026930679425286276) (lf 13422461000) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 1153055654958497812) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 89620398899224) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221927) (lf 6641611578635998052380) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 972867689868099620) (lf 1679437) (lf 1679437)) (node (lf 1071986469458493610) (lf 15839199288) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 114910844559501) (lf 963870381587218467) (lf 114910844559501) (lf 114910844559501)) (node (lf 65424633258023) (lf 864777995511398430) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726246480931749908) (lf 828759097586679816) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3113052) (lf 8560172045895129923620) (lf 3113052) (lf 3113052))) (node (node (lf 6715326495144419672198) (lf 7526983229984559317008) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564843) (lf 109962840309806) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 1044931879969292300) (lf 778315) (lf 778315)) (node (lf 3227943) (lf 129757942775912) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 1099008067020685416) (lf 4764803079)) (node (lf 1026919682161262724) (lf 7379508360984463310872) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259987013) (lf 10402988040) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 9002749780780306956310) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787525) (lf 85767544659996) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879694480) (lf 8264961085922410414108) (lf 11879694480) (lf 11879694480)) (node (lf 121510062301381) (lf 1044943975603830854) (lf 121510062301381) (lf 121510062301381)) (node (lf 202317522337872) (lf 134153707094086) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 46731190509587) (lf 13691543628) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015642742935) (lf 8265105202209998159902) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 7674728314962298044424) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162371) (lf 936845490657034278) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028832560988180) (lf 8264925050528321617936) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228243487) (lf 7527136372163099492404) (lf 4228243487) (lf 4228243487)) (node (lf 6510321741) (lf 1099008060846669836) (lf 6510321741) (lf 6510321741)) (node (lf 3359031) (lf 1062963873617412152) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 734173610343907344) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 109961363914776) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 936833944174329870) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 127554355527716) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961448981879765196806) (lf 10940039198) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 64325255864371) (lf 963856087936303132) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535388905489) (lf 7231799291609604079624) (lf 44535388905489) (lf 44535388905489)) (node (lf 134706416615604) (lf 135255500439656) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516339626117) (lf 117653516222531) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655849) (lf 900825483422728232) (lf 3825655849) (lf 3825655849)) (node (lf 53332287348821) (lf 1062968268442763272) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 1062977066549182502) (lf 3260681) (lf 3260681))) (node (node (lf 7969822186296669536392) (lf 8265006115321614434320) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 21475369016) (lf 963869282075836468) (lf 21475369016) (lf 21475369016)) (node (lf 15101321431) (lf 17181032462) (lf 15101321431) (lf 15101321431)) (node (lf 3195205) (lf 7969885260326791331908) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 7969930296323065118788) (lf 155653)) (node (lf 1286299) (lf 112159850332176) (lf 1286299) (lf 1286299)) (node (lf 141300197728433) (lf 105565330604086) (lf 141300197728433) (lf 141300197728433)) (node (lf 1826975) (lf 8560027918612425900046) (lf 1826975) (lf 1826975))) (node (node (lf 40133315338247) (lf 819744752043212816) (lf 40133315338247) (lf 40133315338247)) (node (lf 31338833158153) (lf 8265060162915189489688) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 828747553519894548) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 17181212708) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938927759) (lf 963857187447791646) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987297813) (lf 864777994169024542) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 91268592222216) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986667575) (lf 135255903092846) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733705035423876) (lf 5829855753602429288464) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339638497305) (lf 1008911876090232872) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348761) (lf 1153049057083326472) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408145) (lf 882806693846089784) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 9002983994349209714758) (lf 7158066364012550996100)) (node (lf 10551816850382935736334) (lf 711652306692849688) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1613893) (lf 112163071557696) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 7231862348601457147924) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110511187370117) (lf 878288798956634136) (lf 110511187370117) (lf 110511187370117)) (node (lf 20132954124) (lf 7895918118056491204636) (lf 20132954124) (lf 20132954124)) (node (lf 128107668906121) (lf 14496784472) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638249700) (lf 15570698344) (lf 15638249700) (lf 15638249700))) (node (node (lf 1225023080250851340) (lf 918833285130903604) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702859460757) (lf 7527082316872943042590) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 8560027915313891016712) (lf 14430134419) (lf 14430134419)) (node (lf 7852466233) (lf 1044931881579905060) (lf 7852466233) (lf 7852466233))) (node (node (lf 87421443301511) (lf 7084252365015470014480) (lf 87421443301511) (lf 87421443301511)) (node (lf 105565532881048) (lf 6715425586424339398702) (lf 105565532881048) (lf 105565532881048)) (node (lf 123709622395033) (lf 792723703766220812) (lf 123709622395033) (lf 123709622395033)) (node (lf 3522845) (lf 1098987172541661254) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 1099008065410072656) (lf 10000375941)) (node (lf 1400995) (lf 6641611576436974796824) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 117661435084876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 101165136543766) (lf 1925315) (lf 1925315))) (node (node (lf 7453250302387237781643) (lf 1008913529116033048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 783712102706954268) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 891803996086911014) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906668748) (lf 114362363281476) (lf 15906668748) (lf 15906668748))) (node (node (lf 936845489248239752) (lf 13087801408) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101717107957927) (lf 900806792530427934) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 1044931879700856840) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248936159) (lf 8560262117887677497380) (lf 17248936159) (lf 17248936159))) (node (node (lf 7896026205551422750854) (lf 810727101253877776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855787295240175770) (lf 7896125293534955274286) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810635) (lf 8560117989505461846028) (lf 1810635) (lf 1810635)) (node (lf 3457321) (lf 134156257722484) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 140753462198382) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 7084369463003828371480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745223) (lf 936833943771676680) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 8560172038198548529174) (lf 15906676933) (lf 15906676933))) (node (node (lf 918813498284261508) (lf 89620801191966) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691421747) (lf 7896071240443822080028) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 1108013062084804712) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 15839395920) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 963882476215304259) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 963865983540641832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 1153029265873731592) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 1107982276497424422) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507029) (lf 810727103401459728) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292335) (lf 109963242962996) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 90169483231246) (lf 6241820701) (lf 6241820701)) (node (lf 3473723) (lf 9002983986652628320312) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1062968272469295172) (lf 1204357)) (node (lf 1286173) (lf 117657408552976) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 109963377180726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348688) (lf 140753327210510) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 40134926082057) (lf 918813493921603600) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940896786378440712) (lf 963853888913047576) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128107668906183) (lf 738675561106538518) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 114360350015526) (lf 16040911015) (lf 16040911015))) (node (node (lf 711647915559436422) (lf 105564055535656) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11363716797751741415444) (lf 86867056066590) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123709085556937) (lf 108860778528776) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 17181884534) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836387863) (lf 6715299469142098378768) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543145) (lf 963880277192015912) (lf 4362543145) (lf 4362543145)) (node (lf 6510288981) (lf 81373255860236) (lf 6510288981) (lf 6510288981)) (node (lf 3277077) (lf 129754721550392) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 9003056051943247773766) (lf 2483101701)) (node (lf 105014031999119) (lf 7526983234382605828120) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115941660810297348) (lf 117660629778496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 1153022669609173012) (lf 843877) (lf 843877))) (node (node (lf 900799099506311300) (lf 819744752580083736) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11142328850567594852390) (lf 864776894657396764) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262138234951729288) (lf 16509747227) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638233288) (lf 16510222454) (lf 15638233288) (lf 15638233288))) (node (node (lf 97316511015053) (lf 107214463991860) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857885867424759956) (lf 8264952079822667284510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 792724803009429512) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693418338862694456) (lf 7969822192339821985828) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118207768879239) (lf 8264843985735028801552) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 810743596075876398) (lf 417835) (lf 417835)) (node (lf 119311374549144) (lf 8560027917512914272268) (lf 119311374549144) (lf 119311374549144)) (node (lf 3522847) (lf 1098992670099800144) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 9076843038133824847960) (lf 13221666949)) (node (lf 6778331173) (lf 7527055291976643887128) (lf 6778331173) (lf 6778331173)) (node (lf 963880284776317062) (lf 8265105227498765598796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8929278100447367282850) (lf 127553416003606) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 107212853018652) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781442908838841073806) (lf 7527082315773431414812) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249052440094493409292) (lf 127555161251944) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16040943791) (lf 134153572876356) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 918844280247222339) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 7896125284738862252062) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 7231952413996934955016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753999085790) (lf 1062977066414964772) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 31337759301641) (lf 918813493921382416) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565801316508) (lf 123156980039726) (lf 105565801316508) (lf 105565801316508)) (node (lf 1826971) (lf 8560262104693537964044) (lf 1826971) (lf 1826971)) (node (lf 3506477) (lf 7674728341350577111096) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (node (lf 127005875364007) (lf 819738700702728216) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 1098963530357309448) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 91270471270436) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 819744752982736926) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 7896107269240841109532) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 78074452492296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 127557845188696) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371656237060) (lf 688195) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737953558581) (lf 98961684070440) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571270) (lf 1062958372837965832) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3449251) (lf 1062950678269722662) (lf 3449251) (lf 3449251))) (node (node (lf 101715094446217) (lf 7527091316375616405520) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564847) (lf 112162266251316) (lf 1564847) (lf 1564847)) (node (lf 15101305037) (lf 107761669537806) (lf 15101305037) (lf 15101305037)) (node (lf 3408193) (lf 9076843020541638803512) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1153049061109858372) (lf 1204359)) (node (lf 103914386137229) (lf 702645107438092312) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 112162400469046) (lf 565315) (lf 565315)) (node (lf 141302345490649) (lf 11812372500) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 79791760605869319544422404) (lf 79170474893328) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 352267) (lf 6420178592157042720796) (lf 352267) (lf 352267)) (node (lf 128107132035269) (lf 1441947) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 134151559610406) (lf 1908841) (lf 1908841))) (node (node (lf 783713206178758790) (lf 13086916648) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573461) (lf 6715398556030482104350) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 15838806024) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913385) (lf 7305658340891777351716) (lf 7986913385) (lf 7986913385))) (node (node (lf 30238650327047) (lf 83572547584016) (lf 30238650327047) (lf 30238650327047)) (node (lf 101717107974297) (lf 963882476215304232) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973385241) (lf 11812306956) (lf 5973385241) (lf 5973385241)) (node (lf 3293463) (lf 936856486444400708) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 1062968273274601552) (lf 4630618117)) (node (lf 999903581552459918) (lf 8264852997332330070040) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026932878649893058) (lf 8265105220901695832128) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990885) (lf 1062977065341222932) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 10939990040) (lf 1138699) (lf 1138699)) (node (lf 131403519221931) (lf 85767544438812) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980235) (lf 828752501791981604) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 114361557975096) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559503) (lf 864791194952532022) (lf 114910844559503) (lf 114910844559503)) (node (lf 1499191) (lf 8264961087021922041886) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1062940780651659272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 25502318684) (lf 1153022670682914852) (lf 25502318684) (lf 25502318684))) (node (node (lf 100615985488007) (lf 6715326490739862650896) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 8264961095818015064110) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 792724803277864972) (lf 761931) (lf 761931)) (node (lf 3326245) (lf 1098997068146311256) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3506545) (lf 9076897081329353392216) (lf 1006706695)) (node (lf 125356406513826) (lf 8264925054926368129048) (lf 125356406513826) (lf 125356406513826)) (node (lf 1646665) (lf 1008923970718318676) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 17181098006) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787531) (lf 10469531676) (lf 112709673787531) (lf 112709673787531)) (node (lf 106114751783057) (lf 8264952078723155656732) (lf 106114751783057) (lf 106114751783057)) (node (lf 130305886871749) (lf 1044936279022436408) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317522337872) (lf 118760544075846) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 123155906297886) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 1062950676256456712) (lf 119311441748167) (lf 119311441748167)) (node (lf 135255903944894) (lf 140753327390756) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 48929945329673) (lf 7084333429808762830864) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592287) (lf 100067638165556) (lf 4362592287) (lf 4362592287)) (node (lf 999920077649821850) (lf 1062977064804352012) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3391797) (lf 8560181064089500958776) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981061849222) (lf 864774696976515096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 1044920335097200652) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 108862657576996) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603750407) (lf 900827138461597726) (lf 25840603750407) (lf 25840603750407)) (node (lf 8929043885775664726162) (lf 10469670940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 8559955857719852957704) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852564565) (lf 17181638744) (lf 7852564565) (lf 7852564565))) (node (node (lf 86321931657349) (lf 15033720928) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558553) (lf 900819985864507432) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061472918) (lf 1062963870396186632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3383707) (lf 8560226090190170095654) (lf 3383707) (lf 3383707))) (node (node (lf 828746454143238280) (lf 7527136352371890192400) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926223028280) (lf 12080283700) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510338135) (lf 127552879132686) (lf 6510338135) (lf 6510338135)) (node (lf 3522881) (lf 140753327554616) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 8560226107782356140102) (lf 1335435)) (node (lf 990895282651873428) (lf 7526974227183351070744) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 117659958689846) (lf 1614019) (lf 1614019)) (node (lf 141302345474257) (lf 15838904340) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 110510650499207) (lf 734172511369134104) (lf 110510650499207) (lf 110510650499207)) (node (lf 1053937981793255562) (lf 7379409283991684235292) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128106595131529) (lf 13288128539) (lf 128106595131529) (lf 128106595131529)) (node (lf 860201) (lf 13154779204) (lf 860201) (lf 860201))) (node (node (lf 44531361898505) (lf 1008901980485607470) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973625493) (lf 7895990176750040891422) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329702032) (lf 6125057697579801018376) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986815033) (lf 9002758795676143108132) (lf 7986815033) (lf 7986815033))) (node (node (lf 84023517546408279848181766) (lf 5829873768000938803216) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105565532897460) (lf 15033172008) (lf 105565532897460) (lf 105565532897460)) (node (lf 103971162662587912732344344) (lf 15838838796) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3391773) (lf 1098986073030033476) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 1062977069367754832) (lf 9463472261)) (node (lf 352291) (lf 864774695634141208) (lf 352291) (lf 352291)) (node (lf 1026932878448541828) (lf 117661166649416) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 1153056754470141972) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 83568521404440) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 6715398554930970476572) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388921925) (lf 1044925283906158628) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307833233612) (lf 134152767569976) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 114910844559497) (lf 963870381587324982) (lf 114910844559497) (lf 114910844559497)) (node (lf 65424633159703) (lf 7896071241543333707806) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400518164) (lf 882802293115224072) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 25502318684) (lf 1062957275205369892) (lf 25502318684) (lf 25502318684))) (node (node (lf 7895918115861830975622) (lf 86871082516496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564827) (lf 900815588623450158) (lf 1564827) (lf 1564827)) (node (lf 778267) (lf 129754184384524) (lf 778267) (lf 778267)) (node (lf 3260711) (lf 1071984266475061352) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 140753327947880) (lf 1543626759)) (node (lf 1368103) (lf 7527082313574408159256) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 738675560167014408) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 9076536757075279380502) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479126669) (lf 107212853379100) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995960976) (lf 7379562406379015110684) (lf 105564995960976) (lf 105564995960976)) (node (lf 130306155323589) (lf 1044949473161969744) (lf 130306155323589) (lf 130306155323589)) (node (lf 24696914000) (lf 135253218738246) (lf 24696914000) (lf 24696914000))) (node (node (lf 29139004497941) (lf 13690830915) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 819750793317302312) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 7969876220142187741192) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 972874287676063782) (lf 3195139) (lf 3195139))) (node (node (lf 10330573028832560988168) (lf 7084360451406527102992) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575607) (lf 105565196386356) (lf 12953575607) (lf 12953575607)) (node (lf 794717) (lf 140753327194124) (lf 794717) (lf 794717)) (node (lf 3408183) (lf 9002947957855609290808) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7305658333200028598407) (lf 711647910458277904) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 900803493995544600) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 1044920335231418382) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 15839035428) (lf 7986798631) (lf 7986798631))) (node (node (lf 87420906365067) (lf 10603749406) (lf 87420906365067) (lf 87420906365067)) (node (lf 29140480991253) (lf 1008892084881096732) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223437) (lf 7674521149379438624776) (lf 6510223437) (lf 6510223437)) (node (lf 16443654324) (lf 17181769832) (lf 16443654324) (lf 16443654324))) (node (node (lf 702645114753925252) (lf 123151745450051) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825655833) (lf 918839882200645672) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 1153040260990173192) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 9003056034351061729318) (lf 3293449) (lf 3293449))) (node (node (lf 972878684850667656) (lf 7527172381168909221904) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115691389105) (lf 1008905279020630068) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843423) (lf 6125057700878335901710) (lf 1843423) (lf 1843423)) (node (lf 3227973) (lf 8560181070686570725444) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 8560226106682844512324) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 918813494458548240) (lf 1302683) (lf 1302683)) (node (lf 141300197695665) (lf 864791189650931766) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 792724803412082702) (lf 1843297) (lf 1843297))) (node (node (lf 22541666230281) (lf 864780748316999696) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999397) (lf 10201235480) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311039013063) (lf 1044920335634071572) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257831) (lf 11812519974) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911371) (lf 1008893184392585246) (lf 96217938911371) (lf 96217938911371)) (node (lf 11363446580124630417428) (lf 900806791724859422) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 5436416017) (lf 11812274184) (lf 5436416017) (lf 5436416017)) (node (lf 16577880279) (lf 17181818990) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 684626310882066448) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 918844280247222312) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 140753327161352) (lf 5973401673) (lf 5973401673)) (node (lf 3457297) (lf 891813893100847160) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3359063) (lf 9076770970644182138950) (lf 1089541)) (node (lf 10551960982613777399830) (lf 6420178589958019465240) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 918839882737614912) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 7969732111551181389844) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187435657) (lf 783709901133471768) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 8264852999531353325596) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 15570526312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541542600) (lf 1933488) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1225023080250851336) (lf 12080144436) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702322458773) (lf 98966650126366) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 1062939681140015112) (lf 16309182611) (lf 16309182611)) (node (lf 7047159865) (lf 129754184581156) (lf 7047159865) (lf 7047159865))) (node (node (lf 100615985504407) (lf 7526974222785304559632) (lf 100615985504407) (lf 100615985504407)) (node (lf 516147) (lf 7084360467899201519662) (lf 516147) (lf 516147)) (node (lf 123159866687688) (lf 7231862344203410636812) (lf 123159866687688) (lf 123159866687688)) (node (lf 3359007) (lf 972891880533196880) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 140753327751248) (lf 11074117765)) (node (lf 1466531) (lf 6715398552731947221016) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 123158993305676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925283) (lf 108861718052886) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 711654507528044572) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 7895990175650529263644) (lf 131403384938639) (lf 131403384938639)) (node (lf 12248998395249496195084) (lf 972868789379727398) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 118760409858116) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 105558753960000) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 8265042151815214858270) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 129754184351752) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248936127) (lf 8781623046772594769956) (lf 17248936127) (lf 17248936127))) (node (node (lf 1253401) (lf 819734300642836496) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 8265060175009817395246) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 1062950676524892172) (lf 1810587) (lf 1810587)) (node (lf 3375405) (lf 17181802672) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 140753864851572) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 7379517368183718068248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964745) (lf 972862740790706184) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 8560226081394077073430) (lf 15906676901) (lf 15906676901))) (node (node (lf 918820095555379338) (lf 107212987236382) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3691405331) (lf 8265006121918684200988) (lf 3691405331) (lf 3691405331)) (node (lf 121509793800333) (lf 76974940848136) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 130855843250256) (lf 16577880243) (lf 16577880243))) (node (node (lf 83417800140907063963435012) (lf 1008918473160097859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 1008901980485435432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 7674737322161552801800) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326211) (lf 140749300875302) (lf 3326211) (lf 3326211))) (node (node (lf 101715094462601) (lf 8264952072126085890064) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292319) (lf 900818887158333492) (lf 12819292319) (lf 12819292319)) (node (lf 761933) (lf 91268994875406) (lf 761933) (lf 761933)) (node (lf 3522875) (lf 9076770962947600744504) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 9002983993249698086980) (lf 1335429)) (node (lf 10478164980977407000588) (lf 123154966773776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1153027620231151792) (lf 900819986669961270) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1585320401457315920) (lf 1153055654555844622) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79790579942186610048679940) (lf 9664225296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920940896786378424328) (lf 1008889885857841176) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 119310502125705) (lf 1044920335768289302) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 118758396592166) (lf 16577781959) (lf 16577781959))) (node (node (lf 783705509597364358) (lf 109955995164712) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740197) (lf 963857187447570462) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912724066449) (lf 114358336749576) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577650871) (lf 792724804888477732) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 7084234350616960499728) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543129) (lf 1008916274136809512) (lf 4362543129) (lf 4362543129)) (node (lf 53332287332377) (lf 6051198665889813790732) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 1071957878195994680) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 1153049061244076102) (lf 4630585349)) (node (lf 855771350710796430) (lf 86871619387416) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115943859833552900) (lf 123158187999296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 7969885233938512265236) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803497552822404) (lf 864780748853870616) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11142328850567594852366) (lf 900805692213231644) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262142083443769480) (lf 16510050422) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 2097328) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059469) (lf 963869287243235380) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002839869819446395028) (lf 7084369466302363254814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610133) (lf 6789149491433807593480) (lf 64327403610133) (lf 64327403610133)) (node (lf 13872483031964266987576) (lf 8560118002699601379364) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 118209782161559) (lf 711647908646338576) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414164371210584090) (lf 8264952088618760306734) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1008925627905540248) (lf 1062939681408450572) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178789) (lf 1107999869354557520) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 1153049062452035672) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 95667712540696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035937878814244998) (lf 14362001492) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876069) (lf 15838920726) (lf 1876069) (lf 1876069))) (node (node (lf 5167521805) (lf 810737553593761820) (lf 5167521805) (lf 5167521805)) (node (lf 8781505959783715651726) (lf 98966515908636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082885) (lf 882806692436803640) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911023) (lf 135253084520516) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 13422362659) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 8265060166213724373022) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 7305739390291907379208) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753999085758) (lf 9003056033251550101540) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 48929945346057) (lf 9664004112) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 8265105211006091182126) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 1062968268711198732) (lf 1728715) (lf 1728715)) (node (lf 3359023) (lf 8560172056890246201400) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (node (lf 819750800901554310) (lf 8264961083723387158552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120437257) (lf 698136016963354636) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 11812503588) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 17043571204107) (lf 819741998096760862) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308936883) (lf 112160655638556) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 792711608869699592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958549) (lf 15839461464) (lf 958549) (lf 958549))) (node (node (lf 86321931657363) (lf 1597524) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772813337) (lf 963869282075574312) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191327264458147414166) (lf 1153030365385375752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 9076626837863919976486) (lf 3482023) (lf 3482023))) (node (node (lf 119307280490633) (lf 100065222246416) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564831) (lf 918833285667848244) (lf 1564831) (lf 1564831)) (node (lf 15101304989) (lf 108861181181966) (lf 15101304989) (lf 15101304989)) (node (lf 3440961) (lf 1153049060304551992) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3539277) (lf 1099008064604766276) (lf 1335431)) (node (lf 121506572181645) (lf 6420169582758764707864) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 7896125297933001785398) (lf 581699) (lf 581699)) (node (lf 141302345490641) (lf 101165002326036) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 79791760605869320014209030) (lf 107212048072720) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745452171) (lf 6641539521041959993372) (lf 11745452171) (lf 11745452171)) (node (lf 114912455598217) (lf 12349300792) (lf 114912455598217) (lf 114912455598217)) (node (lf 860263) (lf 135251071254566) (lf 860263) (lf 860263))) (node (node (lf 1187857) (lf 123158389325864) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 7084333437505344225310) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008921229187940496) (lf 134149546344456) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986913369) (lf 7969741127546529169444) (lf 7986913369) (lf 7986913369))) (node (node (lf 47832447049751) (lf 684626313834856464) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719513) (lf 1008918473160097832) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288969) (lf 114358605185036) (lf 6510288969) (lf 6510288969)) (node (lf 3408153) (lf 972885283463430212) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 9002983999846767853648) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 783709901133512728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 918844288368394372) (lf 112163608428616) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876163) (lf 1153049057888632852) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 10201096216) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 963856087935942684) (lf 105015240155303) (lf 105015240155303)) (node (lf 15772246155) (lf 882795697320525860) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 118759604551736) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316510998665) (lf 900827140072210486) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772698647) (lf 7527136360068471586846) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 9002758780282980319240) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3113076) (lf 7305793448880598712356) (lf 3113076) (lf 3113076))) (node (node (lf 118208171532423) (lf 7084261372214724771856) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 105564793733166) (lf 1548443) (lf 1548443)) (node (lf 761883) (lf 828759097855115276) (lf 761883) (lf 761883)) (node (lf 3162407) (lf 1108004267401068632) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1153055659521900632) (lf 1543577607)) (node (lf 125355399856260) (lf 6715425574329711493144) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 698134917183275016) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 6789140491931134230550) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093899) (lf 13087506460) (lf 112710479093899) (lf 112710479093899)) (node (lf 105564995960976) (lf 7379517370382741323804) (lf 105564995960976) (lf 105564995960976)) (node (lf 112713566560397) (lf 972885282054144068) (lf 112713566560397) (lf 112713566560397)) (node (lf 24696963176) (lf 127556637229126) (lf 24696963176) (lf 24696963176))) (node (node (lf 1220629) (lf 109956800512067) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 963857187447930910) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 1153022668803866632) (lf 135804250415315) (lf 135804250415315)) (node (lf 17248821441) (lf 828759099599945766) (lf 17248821441) (lf 17248821441))) (node (node (lf 48932092846101) (lf 95667175669776) (lf 48932092846101) (lf 48932092846101)) (node (lf 4228309039) (lf 8264961099116549947444) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 9003056020057410568204) (lf 1810525) (lf 1810525)) (node (lf 3424565) (lf 7969930289725995352120) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 734170311808974864) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 7896071238244798824472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 738675560569667598) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 114360215797796) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961376916589078724614) (lf 918823944785068062) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1482805) (lf 117658213859356) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 9002677715489687502856) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 15839592552) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339658901) (lf 15033172035) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543159) (lf 918834384642424872) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 1153035862943596552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 8560262118987189125158) (lf 3178761) (lf 3178761))) (node (node (lf 972861642219094152) (lf 105562780467216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223028280) (lf 117659824472116) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510338079) (lf 134149948997646) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 9076897063737167347768) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3391829) (lf 1153035867104346182) (lf 1597579)) (node (lf 990895282651873420) (lf 85772107743256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630403) (lf 123157516910646) (lf 1630403) (lf 1630403)) (node (lf 141302345441489) (lf 134150351650836) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 110511187370119) (lf 702645109250031640) (lf 110511187370119) (lf 110511187370119)) (node (lf 2885984269) (lf 7526983236581629083676) (lf 2885984269) (lf 2885984269)) (node (lf 128107668971721) (lf 13288824902) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047028777) (lf 13288996934) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361882121) (lf 819754099167117364) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 8264925058224903012382) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008921229187940496) (lf 792723703497785352) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986683961) (lf 1153012775078117412) (lf 7986683961) (lf 7986683961))) (node (node (lf 87421443301523) (lf 702640709391581200) (lf 87421443301523) (lf 87421443301523)) (node (lf 864792845495992472) (lf 117653516222504) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509769) (lf 135249326424076) (lf 123709622509769) (lf 123709622509769)) (node (lf 3440925) (lf 936857585956028486) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 9003056057440805912656) (lf 10000343173)) (node (lf 417827) (lf 900803493189976088) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 123158724870216) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 90170020102166) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 107212584943640) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 7084333436405832597532) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132727140421) (lf 1071946881670430756) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906717924) (lf 135252279214136) (lf 15906717924) (lf 15906717924))) (node (node (lf 936828446616682632) (lf 1008913531129298998) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93694038668630720082395158) (lf 8265006123018195828766) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 891809492369981448) (lf 1761367) (lf 1761367)) (node (lf 17249001711) (lf 8781532974780047196196) (lf 17249001711) (lf 17249001711))) (node (node (lf 7896026205551489900690) (lf 711647911599128592) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466539) (lf 7896107279136445759534) (lf 1466539) (lf 1466539)) (node (lf 12765570287955020955674) (lf 1071953477733564428) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3309863) (lf 1099005864239333480) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3506553) (lf 9076897090125446414440) (lf 2617368583)) (node (lf 30239724216359) (lf 98966247473176) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852103) (lf 747682759421771784) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241477) (lf 8560036930209727168534) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093893) (lf 963856087936163868) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995960976) (lf 7527136358968959959068) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912724033677) (lf 1044953871208480856) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577896691) (lf 17181491270) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190542357) (lf 13691805772) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 864786790262095912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 8560172030501967134728) (lf 119311441649815) (lf 119311441649815)) (node (lf 3219847) (lf 1044931881714122790) (lf 3219847) (lf 3219847))) (node (node (lf 10330573028832560971784) (lf 7379508356586416799760) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575599) (lf 864790090139303988) (lf 12953575599) (lf 12953575599)) (node (lf 6510321693) (lf 81373390077966) (lf 6510321693) (lf 6510321693)) (node (lf 3522871) (lf 9076734934150581715000) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 89619861667856) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 7896107267041817853976) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614661) (lf 10403086356) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 130852890460196) (lf 6912794663) (lf 6912794663))) (node (node (lf 96216999387275) (lf 13087522846) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638464533) (lf 8265105201110486532124) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395921) (lf 7969669054559328321544) (lf 53331750395921) (lf 53331750395921)) (node (lf 134706416615604) (lf 16376496244) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810733705035423890) (lf 123158389325908) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 35737953542185) (lf 12885426216) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106603545) (lf 1062977064535916552) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326217) (lf 9076843010646034153510) (lf 3326217) (lf 3326217))) (node (node (lf 972878684850651272) (lf 109960827043856) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 141300197744817) (lf 8265105214304626065460) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321375) (lf 792723703900438542) (lf 15101321375) (lf 15101321375)) (node (lf 3260741) (lf 1062958376864497732) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p33079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd7475a871d1dd102060418081010a045c02c805500a6450c22686932266452c8a2915522a2454c6fa51458d26452c89982b9228a454e6f987271bd5452e1219152a267107c8995143883e3a1c3499142a28b090c34982b91bea12248a2914aa2ab4434349841f022606e42295153869e09d28a2d14504e94546121868704e5453e05f82c10215453632e86a485e70bcc1e2514b883e12243428450a0830bac1b05039809a06027efd0391fae3f6438d8fdea07340e4819871f208140e6393871d2071452600d81bca28f052c0e05145835e28fa226c053089a4514747444d883e11328a2c053226e3a4420f914708a61a3c8a2514780a644dc748856b228b1c6c74b5143a26e44ac2298ea5090e15ac751871b1d594506241913489cb1994272843ca27f137428c478b90ca1e2a89ec66d009e10e2400c83b100144ee43287b0a2731b7c389444d8abe121c2265137891244d6342912aa267157c24384508f6b05341e247698ed21ed2898c025018b082c06242b7856e0ac41e24831909a20c2897c0c1021944b620f844ca257107c22751298d161a4c1655125883e44923b9c7ad0c1a1dcc424511b803607123d3d11b0f4d449e13b868d0d221d52892c693089d448e3488274a243090c13b511f829606ea88ec50d0c45446e43a883ca233190c37d511782a20f1288ac68f2227107c2295111a1f61832887c41f0d26114a87bc20521ed4436121869304ed442e1e4840ea21317b428684eca1eb081487a510782d61ffc3c6c84d0f19441636f86f8a20717b427647d98ee61f62880c8650ff543fe3498274904f21d441350fd8f3a20fa3e4c86b0f9143ee840883ea1f3209c43a886690571db441550f78be243d61e4821e905f1fec432882ea1e71abc35f50f18fae217443650ef8d061a8a876d0ed0e421c8c75b50ed9d721c9477646ad9d723bb438f8efa8d571aac31886aca1d73af477887271df143a6839887090a3021c683476f8ede2142873c39920ed43961b490cd877e0b4a861c0df043d422e122824707890d0e25a85d4824b422c288850d0c3e185c2f684f70eae0d0c0928c23219a430a871c7170e2a3bb2870c27d1d05437e03480ad0016043286ec0710219436e1e890a4a1b30e0c1fd90d78fda43563b5886921a717ac868c6f10e71433e3f6879d90d61e72866c77113d643262f583d121270ddc85a47a3a13e0fd23b8c2010bd61cec43887710f46424a861cc23024a430c56b837707a20fd43f8876f10a21fbc3b6885b09ee2abc34e90c90dde2baa864c72b0db6431e38186c70ea9430e86190c7040a13dc1e5821f043a031c271838f07f61fb43f8876b0ede1f24434885105461cdc36e82910e420f141888fe2a187430c53383d106ee0fd43f6876b10d21cec2f18a7ca187430c864821ca197054c11950c382ee431a3eac86b0fa942de21084230ba9426e2be85210a7129fe2908550824b308c27b8125216e29fc84d90c315d23bbc271821f21930f2c863cbe5070642f2861c5eb0e763bbc43484e30ed636643f680cb07f20f544dc509ba16e13dc09290c30e4a1c9c1c1909b15d217ac862c7392157213c36e509b841a426c1ea90ab07f1430e27b90ab07f5430614882a2a1571fc43b788510fda1dac43487370e421b72849c0cb042529fe10285d1194a43048498c9721560e5453f857d1875424e38f87270e4a32bc6539093195542de85b85d1194a162461e90c18e1e15b43aa8571083e1a2c03c844ea16f0e3c85b90bca17f0f5485150bd87f61fb43b5886921772f9485cc6f10e6d42de1c790b705d60f2c10f83c5018e0a441fd87ed0ed61f2415150b7a1622ba285ac3f72167427c39d50b187f61fb4857c76b10d242b62f5873aa1570fec3f6876b10d22f9437887390bd62ba2854c3d50de242961fb909f0e71049609289ff040e08d40769095214a286c2f59070a14b081c11a80ed046606e41c783fb0fda1fc43b5876f0f3a1e1c09390a503aa162457690a7840217ac10850a5840e08d48528232824b081c11a80ed0466425409289fea14b3a8c75b82bf214904960c38a7b071e0fec3f687ef0fe21dac3b6876f10d21e643c388510e6e049436e80c70e42086c0ab81daa14b0d4c3aa50a387061bc41fa90a18e6e427e84087eca13b0e3c1c18a5aa1372a745158b2321330f2c0bb821ca11b087c10d83cb03011dd612f8e868db30b941a0434393fe2eec61183d307f21fc43b7878706861b641038235212a03b453d8127010e2e2236cc6d917750d0e5dd8c2307a60fe43f8876f10a21fac3ba87db181a0ddc1a186d9822242345a143439776081c11983430eaa1b1c36c50978bd61ce21a1c187181a1c0c1a1825f1711425610381a70465424e38690918cba1a8a847c66908751ede43187b6a117144428689ff21160fbc1f6811116860fc45dd908d81e20b7c6f4508b8eae308a088c1110026044a3fac7730fe942260d581fc8fa7214c3e947cf90ea1f3a843c14b004942161038234a1071b6439d884f909e42064358868a0ff01a4086507d84060f541fc822920f71fac83cc8750f4d41de1e38408a0eb08041fc80cb0fe6084c839c7710f4541c610080cb042604943c2c79d10d61e12837c6430c76081c11981a9034e1c4a10ec205043941b610085df042141ae10185f707aa089a308c4b309d5183e30885b30c1d) (ReplayFast.packedGroup 6 0x7b492d45698ad2487a8e5c0792395499620f80790ad61142931c685089f107c037844ea4c3088c0de478190c61e0292fc01b022949760f7925b807e02ba8fbc65f23ed21362fe86268fc31154355479390ea1f841d7477b8f2621343bd51798cbe45e216bc23b066a0e4c13482a705ad496620382dea41f1a0c907523fa47e494292bc4a50d55495604f86aaa4a7196c04b52518cee110a927c6430da10676078819ca49b0cdc8fe524b83de00fc0555249883e1a14248844ea48f090c87f524583c202ba921c03f015110ee20e843aa483110c91fc0f90f06202291ec6a5247718cc3685239877e0b22907d20f0e2548de15382daa46b1a0c8a65233876a0b22918c687245f12748de478f90c61e3a916c33704cd488620e8049244148ae15983c486330c6418883c4a45305240cd51cb8d0a107c24691caa44f0ae48a852258c7e19040125223854e043a8f3d1e710194886274843889cf139c26b85d4a43f158c2ea521d8ac2070290dc6010ea5486615980bf053947d602d91f4a42f1a1424191bca42b1fec048521389321aaa908c0b9025a043a907c6350d49026632d86a4812f1abc3604001812e000404c520d86a209d2905c415005e10b2904c6af0da1451e0f19146a3ef10748fb52078d061a928edd1db0d79481632d91fe90cb0a641e247fb90ca1fea901c02f0ae9480611d867d067a099a8fbc04d23ed47fe34386a4a3fb08ec33f8266a2971a1c8a551fb848609d28fcc3ef0c0a1d428fbc499087547d620b867b0a8a11128f9c2bb22a147c60f980b0a3df0fbc8f6c6050999423e0048019211d47ae8808806a3d31c4c3448412a3cf20ec3df51e58b9613aa8f1c4e901c947862ad85590ba9477e10a91aaa3bb1afc8edc6430df115d620a86550a5610b22b9c5730b9215d2892c07b22494766296842ca3af19a48c051d5883a423a8e9c417088a06648e3880aa3a302543bec83b0ef9473e0f4806b015d0d9e347806f08a10d961b283b906cd473601e812b234d456611c91588f771eec3c1c8570f05472e2af8450a393003400481ba8897107c22551c7909a1e4a199c075089d0cbe19983b3065d47162fd8622a1ff01ec87f51c38352180c2b851c18aba112a8dfc495237b197c3514e17807a02a400980e48387070c70b81d51d6d070e0e981d91c3106fe0e18015037d46ee8dd91bd1cf60a1475c51bd85120a2c73851bb9a2634241438d02a373090402382529b7f0f542fb90829b730e441c68a588e0336ec6dc86d31b7d1bf638086350df91b1600d80d721191b0e36286330d8546de31284a10c4d46d628685ed09e946ce2f380cf0e7646c615191af90de1f2e42987caa35b0a4c157425b8cda096a8d5c0b901c108d61db83b10bfe08d21a6d1171b990d261a68349078909de1f383eb04ed3f762f78dcd8bfa188a6e4c3e506bd37160a581bc9b8737346e18dc91b89375e2848501188d374633290f29b9b375c6e887231b99375e39387251bad37263908dc89faf3f5c81f90330e4a3f627ebcfdd206e1c8c7eb4fdd8e4e1c847ee51a9829606028d3c0b901c9432e10390cb0ba946963488276a3471d5c3145117883a17b421e462b87c6103a119d117046518a631585c10c511f9e1d787f70fcd468620e86690879087e102821ea33f17fc311519d8172038a7d6cfad1f51462602d9188a3370f7c20450558cfe110a7fbc68d0da1110e20b84429fcf3fdc39187211fcd3fde7fb872720a9466620b80670889465e17583c49fc31c6438b8fe0a32b01340be519384861a3432651918f6e1dda8c7c1530ab214a28c6c68d00da09ca8c5c6f10dde27923d8c7b110cb21943bc4819a2ce20628c4c4170886024c402c80510c61dda6fbc6ef1bed461e28489cea30b14d48c1c86d104321744104faf8e2a3ab27d6cfad0e2a3eba8c0c41d0936010c21d517f9d5a45f638a8eaaa2f7198c35f517989321a8a8bbc6810d491b8e37186f8a2eb0df41c78c0090d3001c3d788630eb51dae434876b107e182a8b9c3d307ed216e436872d0edb1db442d517190d21dac42c869d0e6545be2ee8734a2db1ccc8b5c85922d31dac434873488571054215516790c620128b2ce6f1d4a09f4743516380d602aa4e4c987071e27228b0c6810d45457e6578ca50e36329a8aec4150ca211b4215515b8cc61be2370c6e10ba9456617f8653006e093a8abc14b02f945561f784cc81d718141f7875281cf039c00580eaa12b0f9c84a5083a106182a8a9c6010e1e1d428a2c20307b2062c113514387a60fe2899c60d21070fe42dac845108e1fca266c2070465104e2fe8412898f131c2da84cc9d1717642c586089c83179c84144138eae0f8c3a941858aa220ac3d4417f82fe00340c2441184820104335831f04b102ce20983b1082102c60598009016137be03580b08ebf013421b475d800e1d7c3ae4de18d6a12e23ccc0bd09a60392226c0790899114e42e8798889b107c2b5868f08a5044e1f68754810b197c21a40838cc21a9a040c05700b2016c02a8053010237bc7238e9f1d160ae412191511dae020c3488edd0e3a3acc1a7826e8107454476b8243229609dc759835d0e3a3b72040c11700ae016402a8053083e02046448de11c82390c15c86930226114c886860307ce08ca040c11f00b2015402980811d4237c474682b90d264544886914b1dc6)) (q (ReplayFast.packedGroup 6 0x39ba898c1f3226148be1e4821ca3a70f8411751319c7e39c473683371ce239ec73682810cea017c13387bf101a415473a4e5d866e4b0a72dc2ed02a92f5673b8bd525b9395e32f91609c0b01b40564bd5a5962f540f792b11ced2f5661b8e0503e6475c19792b30cbe48c472b8e131ce239b4740833706062f541b28683245d395e72b8e5b0e321aa43418e5ca1870bc40aa4e05a59639dc35590c292a3474c7904193832637924a7c6ab1c0918b62f8821a8327364c73b8c3725a63cec0f792dd258e4b2c7398e3f016e00d4260841500ba30f44a7895113fe2554050809b22622d0c0c98e750eb61d9c3fc880f0c594b769658e7508ae39ca96dc7830ec14b668f58444a5af181411852d18b96188a945c035257a19cc94550eb80da449a79dd2cb1cee4b4c79d92d09fc3206c3fe4f3ba1d601bc7f08f3b1e7211b47a252d3a57e4b4c0f781f323ae0cbc5f292d71ce144c611885c922614b5e70983031d014b4e96592d2a5ab17fc11852d3a57e4b4661b8c3d259f39d473c85471c7d4b367968f4505023c5a965c06f225944c6117823107720eec2e5815522614b261f3822ea57f1aac959ce77257e01bc95952bf9cee44b495952bb896a0312872c3e521c94a26260842a8c5b10ac3168442986f4aec03592bf001a07040de83e7251200f40218c36a5774a2495f803d259239da944c06b25763f8495f8043001a39dc87581e9037a07041f3928921094aee965806b257e00340e081bd07ce39dc021803d257630de73b90850b82172c2768c371ce613046c952cb9cee4afc021803d25764b2605089ff258f379408d8d92a57701ac89692bb1e8611b479b4f3b88ee11ac79d52bf80d64afc05781e71ce14b163398442a57f473c95f52c3a0aa4b068f391fca57f39dc95f806b225a39e46f292b11cea018461e85451d061a0c0569123022e39b482a88091cde1e0c09b8d93016e03e415382a91cfe48ec8b052bf80d644b48e790c31cf239d473d8c3d171215141408e83224639b295ec4c122b94aee23084571e754ae62608428a56f477c82a52b58cca10e2959ce7b08c239d2958ce7908be39d2954c0d300494a860a58dc503824a5e1f392918bfe421293ac5ef0796087a926c5ef04351eee07c87bb04c9430e8618f4108c23d128efc80f0f8209928e9cf2505023c3a893c2bb21db1a3413950eba1d63d0422b8f38a1d711ac22f8f36800f1e3400350c388ee117c7a1508d8d2611427f0c68508a121d685b927490d701948e94863840a423242ec6af22f5215e121912690a743b4875484b883a4aa2423c03d254121160349296907704b48ef483980ce493241bc7151fc108461008210844b080c1124229840608a241ac5f12185093e11c824e84270804109420f8402083a214c415085110be20a842e8457080c11542278406089a134c23b04d1098611d8260888b105c222426584760992131c23b04c5110620b8440888f105c22347f788e24a423efc7f70fbd1eb63fb87ac8f4b1fdc3d247898fee1e223f2c8470fc9205642388448fd3211c40a47678fd21d9a3bfc7e90efd1d9641d8764901b20ec406479590761e52409c85310251f1642987c48f0f214c3c347d790ba1f5a3f1c86b0fc51d8e4358762906721d441947db90ea1f6a40dc85710351d6e431875a8c5f212c31745bf906e16fa419c8330b7d1f9641c85be8fc720d42df43af8fca0eba3b1c7e3075d001e3b180068ec31d84003475b8eb6001a3b2c765000d1d9e3b38006a3bb198c8ee52af8c861afa956c68b089549460309250a55717bc8cf51fd80ce47f28fac46723e90cce20f833284ef090c13b425b8482096a8c6c2432319463e211918ea0ab019c82a4de1884237828acc28722b11d7e20e875e89cb10742724085883a02128a7c073229d05561048154853b091414e4273848609ca138c24304e112e621084b88433081410c421b840a086a110c20504410966120825884ab090412a42578482095a137c24304dd10de20e8436887b107421e4451883e114217ac24705e914a6211852884a709041294231840e08c211bc207046d08be103822e8873107421c4435883a10d2891c077224549963479264a29701dc8a546b3848a1aca913c073244d454e1f49152a21b01ec886513d883a44f2954c4df08714a9e1df83bb06c14a96012863f04e537be0988deea547067c01252a1826e02a294fc0fd00494a7618a83c4a537055c0fc5299890a44aa94bc13101514a560379112a3b311c48ec5293826247c2948c03923b14a3e037928d8d1644aa1b3c48f083e15741b3528ba3d6110a910c66524414a262ff85aea50f0bdc0c0528580da48323e0c7e90f814a0e20383a4a4330a0490c52818b8615b21a2c345078949fe021849b239d49f6054800b021d448e121835d224549ee3ae8806a4f30d441d1527784860d44348827084eb090c13a8273068a0ada362c5f10d894836121920ca3831a3c8e0481f90d6207a8ecc4150ca247621f9d0cf07e549a620b9268a4eb1b842ea81530a5149ce03d910ea45b053c2ea442d882a10b2133c23b04cd486611d867524591ace3599218a4e30d3c1d1526f8232024a8d2c07704860d748d2526d8cc6441287fc24321fd49ae01581d5012949a62a38444a1ff0d3c87f526780ea444a906c6912419496e3fd8094833705240e5819aa43f) (q (ReplayFast.packedGroup 6 0x488e025832724454be618f8258a5ef013c21d52f585724842425c65f092a212a979c04f1e7d4bc602691d49097012442552ef8cc24bb618e8258a5cf0c0497352eb80f244d2974c65908554b0e34292c2a32319e4014811923214b9e32b824ea513196494452e58cc21a92971c6770052047c8c452e185d60d8a96fc13505b54b7633c8264a5b70d9419b8b74a5a719e402c811d23230aa4049919104c94b3609d82e0a593127c35552c389120cca95fc685091a1aa213ad28b23be09d295ec69304e54ae601481192543015495052b38cc247fa950d251253f2014048528b862e094a8b1c1e922c54a1e02080aca4f700e417f824ea4d3018c19b8266a493187c28e52238cd6096290cc5c10ae1477e3188256a37b068c0aa513180d6079c05751218b92188a3b4c8030ed2093a7a4c52d08593d0e8ef84449e7f198412b4f398d0e46f279bc68709461a9a796c043092e02b278ac06b03ce02a2789c41724f6322a73fc04104a539d602180ac8ecf1d9c40784469ce744ec1b8824e9c7f01b40544e2780de12440564e1380de4922702c4bb0a313796021849d015936ce20382e09b6301a40544dad82ee0f2c2f8821c9b570afc9084da780764a1c12747dd8cea0a0c13247638ef21ddc89d87b7049e099413382fd05260f5c3b187dd068113d602c828324d513be27785c509e930de3db8da723fa006c61b4da980724aca6d3c67f00ce1edc91182649b470b1c34691209b27052c94f8dc49b1f0b1c87645278a4e1b9c0aa4c8b80ca49a2001c0031bc930f61cb8408930f182c3f1883e81f31e0c07c454385d60ca22a0c69104e5064e14c864c8007000c0c98e770a86261c9428e830a8212943438e790e2e30f22a0c06108aa4a14741867b0886201c880806d1cf6150473c849b03e639cc7018d93108e39ba4c3ce770006064c7388987094a1a1c73c8725187b453474049879ce239ec38e8e7e90d70c6c20183a48f871adc3adc0bb0539150e2a18e748a83150473d4543800601b48874541a57e1c6c9428e82897f0f8420741478d024822001c0031cdd03ee32d91768007000c6f240ef8be248ba001ce6d0326000c2528e790326115473b80fb20aa201c8808003093a03bc09b81470b1a39cc6c980352571051e08b905510121e0c95e84bb028e13046d782d78cb61a940cec63b0d81051e02f8da7016e03e479e82a90cb645dc79f40ef828e064c22a8e7701f641544038003093a124425284bf033a0b5c7398e3f259e03bc70985411d061a0c352865b1cf9150638b8e811d0a0c8494140ef8cfe105c02f823b0292072c07742d79cee12fc0c9849d0d2a115403f82d71ce5067682a880f0f82202c8e3867f00be39c471f92cf033912fe0359131108e4b1a0a3c1930006129473c8193014e071c22a80fb20aa201c33f841700be08ec001849d0922129434a807f028e079c0f68e7305ae384c71f92cf029203be01c875d01de21aa16bc36b259239dc95e89cf097e12f414787c3141a151c2a18541191620ca0a3c0031ce21c9438f8e81246a3a0a07dc1930006124473a400383264b4c00180fb028e39b473c8e7b0326115482a880f0f8219fc030875b022e38fc90c82d68eb7064c24d84551cee415440391011ce6380c3ad81371b251d6e0c9845520aa018440787c10cfe1d6c16bce711d0a101c16b475b85024b0c1be8986828f39b4030845520aa203c3e08e7903e63d2473d40fb832603ec2478e7481f74b4c73c4003a5a6064c22a8e7700d6381442392c71b52018461e80031e324a2c6d14003832610fc21284a700c239dc20b806b108e4b1c22a823b0cfe41544038809101e44043c187c11b5a051c328875b01ee03ec00182a9085a36c46d785ab2542363c299885d1b6530f661e8f1709363c4a61ec061087e105c035884708aa08ec33f9055100e202440787830f8236b461e849b1b4e051c96d4c3d987a389c9664da99b523c542478f169b533cb4702806b0476017c6d5848f1e861d6c6d44dab80be08ec7a2875b1b553cb6796848f1e6d3cb67a084851e7138160f481e71e8a381479652db816e03da969ce771cf61c6c73fce831d0a1cfc3698e7ea593160c50652bf9cf61c9c73852bda0aa206428552b38a5a10a216bc3a305ae0e92712c3e90789051e880805f0476088c0de81bf1b8a051c19a826901e61d747128da70072363a712ce0300623892713c06b03ce211c6d580b701ee088c0de8dc5028e4acc7134e2996a6062c60e4dad80d6211c6d680b701ee088c0de8dc5028e38a4959c0310ecd07461da821e833b074419b8999033a09a2958c3470381498603192188eb7105405b8e03006a1d6c3fc5131815200340de81c107ce421450689950bfe161450747818d16444a3adc7810eb603dc0a392609e9339c490c8e3e9e6f126c79b4f4787de3cee30290849cbb17b42754e058e3a3d247a5873f0da63d1a61ecf411e2e36ac02f80b7023641549618809066a1e0c0df822301ed30de19a81c083274afc0c98c37187a38fa701c035257930f661e8a7a9c0319542164c3d987a063c0c68c0d25922d0a6fec3b106d1378e96d80f897ab010c32f8438929f01b40574193832644c44a781371bfd253e79d9131259630dc5ea8193007a38146f18dfd1c0607cc700894f05023972898cf3b25962f540c98c370d5600f48988e05026e) (ReplayFast.packedGroup 6 0x9f466f4cb999b609f465c4cb7996e09f466c4c81990e09f46404c838ba217340c3856f198e33146618c832913151c29681cb1519521e3fd926aa5f319ac97c54858ff20a9c3db8264a90704f428c54818f624562a3fc0d113c151f622e8442a8f700f40565479857e0442000c28b039a0002670c2b919c151de13d80928f770aa433c87baa8eb16942d0844aa57b002408a4ce18416081c039811499af41ec1fb4cbf88ea11f466b4c7b80f64af2639c2a10f961fc2637ccbf0512338262cc9a901a2281262bcc5918ae046408d8c6498af315c08e8c7298b33164637811f18f551ce0af8bc8a5c7118c9714007800e05aa98fc1cf0a8e4c7aa38c6370c720092a2cc6650086125ca2c542189461aaa920c67300c202dc920499f82c250823aec2090416107402180248853267c06889cc82b744043ae815b085151be2e683bd241a1d52a36c6830ea9446688c86bea8d742bc41f54698cee4622a33c6af28cb199c35f54618cca5182a31c49309ba10d2a30c4dd012d517e02d8444a3271abc8c9545d883a107c256545b841208140be545989ba10e2a2ac05b050a5152a2bc27f28ab076404a52258412082c91254538c3e1452a28c42b0ff6024aa14c5f72851513e29f83352453015c0e49228a54b090c952544d87aa0fdaa25c31f04a951260688212a88f177485a54458bbe4d82a21c1b3036e0092a20c3e70c0606e4266543f8c7a18c437f543d896212a43429112a877177ca12543987ce069c11754378c0606a411854358c0606a4266543387ce06d411754318bbe509487e860aa85f177ca1290fd0c191e263c48848a85b037c110542b8b9e172c2b854298452509e3d3860aa84b032c1095423a00e35cc22e901ca843178c37b873d23065072a0fc6b109715076290857f0a71506e3718328a1e305dc197430d9a4e3d341418f1a85a343c418642cd85a20eec16653eb87964faaa0cc5db282f4db439d539fa73e1cea9fac70f27e9505695382caa82706b40fe53b7a6864edaa08d08126ad503e2f79098a79b1bc439b886d10de1f5c3e593cca81b031c0ab924ca817037410d54098bf6168431154079f224cf4790540587c61d5c9fe54038d2209c2a00c5dd21a14ffe14991b286171bdc18553918bde0f2410e83e30eae17f49c8840ca7fb0f1c1cc840ca7f701cc13753f98526034415153f7a4ca42341b053b3a76621b29fac1af06c54fce2fe8624a7e30e1c9e653ef84960e1c18653ed87be0b5420453eb82ee08629f4c66704ad4dee0ab937aa77f0f7c9df53e7a6961bdc3d28873270d4c5e1499316a7cb053c9f1c6e50a514f8634e8fbaa7bf0d3c03b911ea7bb1b9c0a653db878e10329ecc85b212d21363ab884ca797031c9e547c78f261f1c15053d780ee09ba9eac66704a94f4e12f82aaa7a34e1c9e7d0e9041d4f3612582a1075a0c229e5c15704314f260ab857903fd4f1e172837106114f16149886710de1f3c3e5876f055a0a8413e86d6a78717642c68608a783037487b53bf85aa439a9dec58d0a714eee14982a2a773179c39d53b78afa1bbc39653b58bfa1d529d9c8210a714ec63828340a75f09ac6e453ad8142051261ec3dd18794eae4399356a71f1bc49c7485f902a217a9d4c06b01594e9e28885ed0c454e96175832ca7471a747c544bd897a14d29d0c66508754e7e3f288708fb31f64412539d85ca4e6e37b937ea733178c9cbd16b0e594e5639d9393a67e130a9c8c1f10c494e3e172937ea71b1a34138538b8bde08729c4c1111c154e1e2f38738a70b09ec7af53838f4a20929c0c7f510c14dfe18587d710da1ce29bec69d0db94dee376832ca6f317ec2d08624a6ef4b4427853758d3a1caa998c63526614dce28c86289c83140472053718dde1bc45f3536f80d204529b6c871102a18229b5c5e321a14da619086fca6cf17fc84a5365a35e0a829a3c3eb268d4d8e347844aa6c30574108535fa1e20c2a9aed08121a14d6e1f18757081d4d662f186ef0e714d5e3779096a49f47a4344924ea6ab0f8c2065353904214d29a8c2d507be103a9a7c5ef245d4d361728792a6971784068934982ca083a9a3c10525214d163438270a6871db443653418d1e113a99fc7e910e14cf63358254a67721b43b68732a6731bbc82853378972175299ac86f102613223cbc79d0f2d4cce33186fb2663190c35e507787ba0e4c83b532f8096094a996c5130d554cae3308254a65317bc87a532784aa094c318800904e54c962f7821ea64701e4896532187ba0e5c206531f80b2119c33f8095100a111298ec1e11b89497e0208256842f01140c18205042e1752843c071210d368e33f8264829b053417a47d380e6368a1d7c07124be0712157c653005a1de43bb913b0f6e093c3ee8293055d020604a808100010abe33a80590fba099c17283d7055e1f4c1d753118a024c4298dc5fd0ea14c6603a928ca4b71a040414575a4b615d28ecc02b24d61fec8ec4e018a6638026c7c0731b1d4c5e3c987c705454c5631e924e9e9300ac2398f48a627011c12b52eb89124baa988c42b23d6415297bc66d25ed4c3e3d8824ea5df012c9774da78cb2369a986c60321094c2e3309176a61319b40278256a60f012421b5305890210ea981c66d009e10f2980c6b705394bfe0178094a5fb053c29452fb88020f1296fc2b925bd49be014805524dd)))) (q (q (ReplayFast.packedGroup 6 0x13348428071021d51be05484aaa8c7012421e545780360702a2ac06925ad512e68394491d0d4a562589295094d5126036826ea7eb1d641708eaea7bf02fc14e53cda3f232e407553bd861e0f129bdc60507de1d5298ec6cf0c994c46384864ca60b17e411442df85be3aba97ad3b9236621cc1d492e98fea0fe296fc3e707894b660cb85f9044d4ade28090ab27714ac62f59424855b1b1c156528b886219ba944c38b07f549ee06782a28f9b1fa43e6422182ee0f2c11052638796087291fc50726210c1622d830482d700dc0b54c918cfe32423ddc05f0f75489602c9456a42b119ca2a52038bb24ef28ecc47123b147d6030923ea323017c8c846c580161b1253fc5f514fd321e32b8c86a3c7016ca3e51db87d24fd28e8c38727990206014808089eb11f427a51c180664a228afc1512561444602491e2a21f01cc97a508d80764ba26d1c0671b453f9e23992029c0300e47004fe583c64f7a703c06b2639369e026930499cb011c9454ce1883e470241dc0451075337e1f0929099bb3f9c38a871d0e363f9241ac205106932ce3348cb297ab12745ea4cdb80f6423212dc04f04b533661f0943499ab17a4a244cd38bd61e74840821126f6425a668c5e302be0842066c5e90199333e3ac80ea999b17d42ef860a99970e3c1fd4185830a089a003c0b70062001a662c5f9031a089a53fc57b14fd33060d383e706bd32fe2f58212997b17c410f40cd819a084a182c02f0ca219cc18280950ef21ddc8809167085a15f4a2f43058ce600bc32885950b124b64216427784ee13320b5c52f060a05aa3eec0590fb932d689d8da69967013421e4ca7893a498a64bc03b0cb210b2649c06b029607840e04c919916479c9344c8f9bfe381c13d8cee991b198c8ed4c87860a093a642c66528c53206004912a98fb01c408a4c799936329422c8c9e8ed3196401d876898ef19948c04c6f80ce31ba3b4ce01060a1da263ac03b25d212ec8ed4c7198da074c8e887b298df19fc95b4c6d8cb249ea634cc691316057c4d04c6982ca05844c14c678ca210aa632c70f0aed317e888873a82b7056c64a4c59999a0a2c665475d808e4fa20adcca90eba056a62bc04b27d11d7632d92070b9a0ef4a48415b995232043ae815b18ae199ca258c5918be31a4633872118d9317e6538283192531666548c5702b64fa4004946e98af1d7462d875d1992315c62f800900e631dc62c81170232523c63a4c599902056c3ae8cc918b2323462b8cdf18be01ec66d846700e631dc65e802d039e4a846478c6e98bf32040ad875d199231646468c57197a00b466f81cf00ae17342e8920d19ca15c462f8c650eee024422a8467211a336a632d16723ea443c66d4c5f8eba332462b8205022e331463b8119023a31d466e84e301cd316610485cd0ba2081c03b9123069e43fc2b681c498af0a24648415b8eba056c4acc95922be52324accc63244a31a20adc75d18ae32049f4804b008e009c027815b25be316c4ac805518b2337c66a8c7519b2321c23981d9023202443bf88031b5212ec3614c5980aa32fc1458c8518e2333c66981d50fee046490a415b98ae0024893802719c2056a62bccc118d2317c1408c6282b731940ad8cd1051633720adc15b12b331f41458c7882b7315c2e985c709da081402a8c5919aa31d466c8c87016e130420a846f03a62564577809102b61de262ccc570ba6171c2768205051631c409f8c5898bb32cc62e8c5f04f2318a640cc970eba17341de8c81291232d2a48c0fb0ea932062e985c727d2011c0278c80a91f081410580e0a913196c07d8c6ba40e1d52632cc6518d21b4c635546fa24e51baa2dc04d28b53326664948918d132d6a478c5a992f524ca488cb50cce4b2465382830516324c64b920d289632bc38a8caa996b32d4a485493a92200249f48cb498ef31f41448c76991f1a3415d9208991b323c1448c8ca9231d7462d548b8d1a4822a38cc970516329a660d471291532d6964948e996732d4142827f196532d6660827b1969523e6488289194d523666a82891969457e145915e99935234664827b1979523614182891965522e66a82831981522662f827d18b951c6145827f19914896143828b18b9457e63482851979331e0d781f8998b082c10382b9021521160f080a88ebb21143ae920519251d763ae8c9704f2331265dccbb050e0a046594cbb996a09f466048458eba325c653828719891d763ae81f3108a32ec906920522bd32ee422875d19761aac0529225013121163ae809f00da211465dccbb198b320c64848458cb603ec87783bd0b9a1d523aecc830eba08241038c8900d606f40dd8353069e32444228cba990701049f448458d5617342e88491094a15b23aec75d0ba6010c2e3803d007e32544228c8189da1b0a422c13d0162128424585cd0ba2061c2b78c9f190632923aec1870ba6171c64093e9192a211466280af108e331c3ae84ed0d82330e104820b28e11d762e685d1093a126c3ae84850ade090c6614cc78412082c3228647004933166638c95108a01b49f483c3077a331407d82d305b5331e03693e9013a1aac662ccbb1921330e0018cbb992609f46534cb98d121b4265bc49d0d553206640813d1929320e63f948919353206a2c80b101521284251848b00da516c64193e90ba217340c3856f190232dc65c94891976) (ReplayFast.packedGroup 6 0x55bc08b812107264fd2090c11705be09c408b82db024243dcabd412187c6045cab782db04e236541cc885715b608947a380ed02421dd43d04225a91a0892681cd131a0a09f46814121959255a40904225822e2f340888c1f1bce0f5c12f822484e3045c13882dd022e523c30283ef29bd46ae004810e84e355bc08b839907c65234a91827119da37dea958a8a84e355bc1cc83e304e246ac08b948d078e37daa91c0b92b2204426fbc8471c2e01a462885f1043a0c846fb51ab822e5234ac691ab1e8e33b45e68a8b183e021c1eb8224a35746ac908427187c655bc1cc83c7022e3254845958f2af620d42f880d7043a05cc18883c5053a191431d802504e2548cac8c60528f9563eab78399022e563468387712b1d55a6ab48a54a60302fc980558f9446021c55c558daaa200f400980e0ab17165462a5589a8aa02aaa16c5f1079650b2ac3c79d28491ea63d4958588a6076aa59c3cb040a17c46d688350d8a52caac1c7030e5152cea59926292d3081485b85f112d15606abe9313065155fe4339358a91f045ca47557d865219ac196557b8d863a9aabcc3e706c153ae1e5817b065e011c10c473da35e1cf296fc2eb25bd49ee93d94eaaaef0cac1e2824905220a82a5dc32b0cce52eaabac0c721ed55ce01f817ca9c7538c151556faade53d2ab8c071037555be08b83e3078e0b6c204556da13e0fe28d5c009235555ae84f9096aad3021c5b355678e264deaab2c3e12109558e0af93aaa4f74e1c8d7927aa9cb180c0dc82368aa31c14290857d032e15426ffd4e5256134ce1f090e69a5f0a1c7af412181960482677ccef1c120a146ff4d1d9a5e34741438d32844b2ae45888293044a4ac2aa2d3fb0a820d8a3d0c0cb15711e6e3d087cb05490896112879aaa5b55146848e8905063ae2a36c38f11894e1630290b69e4b1a04a3641858e0a14842fc81848f2f1e5c0ef4f0faaa200f4a964d1f9a3e3c949c28d449a3f347c14182891e1d558613e8e88aa930924aa4555f83564ebaa65d4cb170a0e4453c555b9a963d9c13d8f2a9a3f347c13e8d2caaa7057ca0e552987c21032a85c37b072229ba630cd1b2a52395262ccc5918c1512e22d8d66a7f70bac1af485784ba0e641c9944904de4fec03b88572abe512c6f4950b01e2021c51a545580d65152a7dc5eb29f5548eaa995232ab601a46f4950b01e21dd459a555380d601c4aa95523976a2954a918b1eaabf2d9c5da8a55163e021c0c58cf8aab7556c5218b792a462c42aa9d5532ab6542c6f4555d8c0a5562aadc77510a229baaacc4cd00e24212aabc0a92aa200fc10c55559d0e37a41548ea8aaa72d9c4288a54aaa300f4054554f8df20caaaa6c06b037531ae8bb8c6aaa4f549c69c5471a8e2316aaa5c6a522ee1a0c3a7554982ae0ca29d5d0a70f4a4eaa3c2c5290ba9048665f87850241551eaa3828504fe39b2aa3cd0504f2340aaa2d545050209fc68955459d220a2c682552f84be54baaa1c3130789550617683c4a4fb01a493e553f9ee234e41428f1eaa7b0a1c736553b80d60702a9cd38d28061d3aa9bc00d038154d60368540aa670b3c164868d2a6301b48fd552f86f63a22a96c01301c554ae0438b9caa53472478a510da806443413780770ae5549e695827d1b0954961e8837507ed548e0c58e42a96b429c84b815729690cfe15583ad067d54863ac8eaeaa3f0aec1b0551d8e1e1d52a8dc6cf022554662808c4caa2f1a6c39954c787d20e5417581a719820d8c34894c6aa2b0fb436782cb2a271a449bd55118d3a3a92a87c3ef10af181442b550d81e241f2a85cb6701e22c42a84c3ef0c0a5382a83c1eb0999541628395038d361b7256dc77115b513ee14b83c4898f06b4224857282db13ec0b4c427098d00160b6800502d154062e185cf09e553fe1c683faa9fb091ca5b54fb8e7653e68748cbe844b080c83c87cf044a1e4a951c1a525455286a5083f8a9ef01a405654f5822e4fd2a79c293054153c686790a69e770fbc0768f3aa75307fc9d481f8a9df0b8c3c954ed87b608a2a75cdad185153a62f594e50421530608494c0a9cf1d648fc53998dde16549cc542d82f650b2982c0f107b64c12a63ccc1034e531c13954e5a1d2425aa71c7cb0f4153869f594dfa10a02e4a3e54dd80ee09caa6dc6052129536684280bf28f9535e37c832ca9ab05cc0bd80249f5f3ebc75554d3871a0ddc5bc50cfa19e0fe2a68c3d5071e335c66254cf87f2533683d8228a9970e341c78a4285bf1d6416f54c9896a51f2a63c07325ad215e42b80731e7548ee318923aa98b0ddc59a54c3877e0ed41e18192a983041c01254bf8c7218dc1df83b5052e0cb4195804b297b05c401246eb85de1baaa5dc32b065a52e60258256a96f0bb4012433987da3cea112c2ab06720892a5ac6ed06614c463869310a96705cc0124faf9f5e3a92a58d2950012010c88984aea95f0b2ca4e82cea9530f2c10282eb295152b625984b50539158e08985d50d1e1b942b18712a9570a5c16954a987da1c343848192a94f01242584193a116064c1e254a587aa0f4459a54a3808e3cfaa46c0ed1e765232a4bc3d3292d52863f6949fa1024d62906c0732419527603991faa937087c10e8045234d526686783faa92f0f445da5495823e3652a49c2ef0789524631a86310e25523e0888de9291b2f340788b54a8fb)) (q (ReplayFast.packedGroup 6 0x58fea188a9a8dc719a437151bd8a4a46f23bdc77b033158beab7962ea27b44f421a875f0cd20cbab1ec65d0cc20caab1dc65f087529de53b8a750b0a30c253bc58f0af629dab1cc5830b1a2d5ab1bc5db0bb2258ab17c2572c5d3d76a4986f89e473c8c7ae827b1a8558d60be948cac670bb41778784ac6317c4275562fa91a1b8c197562d81b60092b15c2eb2c130fa41af51bd85da46f2a5ec3d507f14fee9fd8e70a8c74dec1f792650999509e02294bca037406c81984691ae14ef63328434a63b1994a314f77807e0cc2581d609071a0ddc5814d9782f20142676c3b10651339e6768ce71eee365a546c59915193dde08c8d0e8f7702dc13e87ba99cf046c08e8ce69b1301bc94347a78f4e089a676cdf11b12047c6764f6b9bd24c747504f458bee509c1134f2f819e032c54f4f1987aa533278bd3110ea92a362c1858d15193c4602094f69c4b0c5c9de4d3185d63892692d4912209348651d8377147934766928d311a4209f41448d1c9a63349414582811a39348669082831e2134966928d3104f20a1468e4d319ed609ec6a94d259e5e3c6413f8d249a473d14691827d051234c2691cd2305063c5a7a2cf451af209ec7bb56298ac21332b13c6690df158961df83b50661525675094951a0d588eb118f571ebe0a2c6965623ac4635141408d3aac470a0c13f8f8aac43160c2c68c30ac3f114431e8528ac3b06a42d1856ea96f422ca5b83c4ac37427c1fd56198b1a165c50056178c7a18c437c554f8482091caa756158b32163451850f18dc643c2b09d56d0e7132f606e8cbcaa9f192c31c954eac231e8c9ac560fa1024ee2b06c60d0f4e08a2b05c3cb040a190c9ef9492ac132c141bd8b2eac0f16345a55605865a1b7ca6bd57d29ad580e40a860eac030ddc4c6454d8bea15324f4c37d13d1515e0099456abff192431f8712abfb00540048182845717e40cb822aaa0713e4a8155fba19e3352afcc6490c6e1bfaafbd30927aa46e427755eb81a20a929bfc6f126fd57660908bf923a22e721abc357056d4f769ee83c48c570f2431555718de25762638c02f18e1042e085957086b30d64af555f59b2a341c08c8de8a357002c8d555f383ce1332af8c00b00120432af7c0410151042e00d8015021557b617a83c4abd70544af4c6e705e94d262f29348abcf09bca24807703e957961008203154d57562f881752ba9578e1b6936b213e45caaf0d0f72bbf031ca9555dd90ce42b2aedc6ab1df9570e0ae95c2abb31bbc5fe55ad853e0c0417c95acabaf41e46624cc199820ae4a1c55d581be086aae9cd431a8a119469f55d18dfa3c2aae7c521084e14d2a64c5cb299157361e484beab970e0c1fd472d8e0a15f439655b780360054087534d87ae4d32374c6e90a4a0bd2604cc092b6e2f82604c38306e23022ae4c01b001a038aae3c01b01c557163ce9598ab87058457e55c1ab3243a49b555bf87020fcc9b055bd85e20d8aa5fc5eb297d56ee75795b981d60afc7a3551d87d25472adbc37717ad53961f394e4ab0b56143cf55b5857e0b72ad9c3c526030b1498051199d7a446475d55b181d647e4ad7d06f197156b63f388730e6d56ae7538eab2233198c88c55a58cce5692023c0472b53198412c52a785624a9aad3c2891f1556960208258ab471974352863d0df552fea5f90d2ab431e7484090a70606425a185c1650615567e343949cab3317940b28210a73717ac0b2939aab2f0f441fb558f819a563687493b8a5b30f6496c55818de237faab0c6ef1bfd54de0a882f48f37032c3cd92b0a97f21c48399360a953003400a80a8a6ff17ac9bf548f891615ba9fdd5611d714c7608e8d06a4571b3498e51b392d254dc0724df7801205f2537c32d00960caa4b4c013001203923a0c01f00220382090c1210e823d1c4b48ccf057e54824b4c741024229bc08b83c70732523c4b48c19080e37dc6834c199e8e0fac60c840e92d30fac4b44c19857e03aa537ca6f29e92b6e1e58c1894df04843a083eb040e0f1c2048adb05d648ac7a34969aaae0424035822e91c3523402083288e831d04a7a486588aa42323a0c12114de0f9417583c7072641dc20688e1297e081443282b7078a56649fd836105221c3c3a085ab236625a4a548ebb1d263bbcabe8e071a2a076413f8a42a97f29bc1c988e12b1e56341c8959e91c30f1c537839302420f9483b82eb18322384ac7869d0ee2238c0ad8865078a0adcacc92a727f63bdc98881ab0cba52fa60cc1772b024faa537d4f515b60dac1cc8c1916f229bc6308c2098332b6c1cc836b183228d45888b5918c31a74acb935898332b6c63084071d4e477460c8eaa98c32b6c1cc81171516062c6fb8c60a91f1dc457c4adb95b6523c75d91dd1d7a30663778c5095b7568456d8b791b5a1a7495b8c18ab4356846d686c3173a0dec75d55a1ab1e0dec34e8eb91a0a3aeaacfc77115fa3aec37791dd1d79567632e86f90c7a1a92acdc6c31e0523863b888e09a730a0469c5599a2f652eaacbc5952b2b1bbc99d5593852e035c95d558f8ee22ae2ac6c771144555be330865d065d55a627186c290c3190c31d87128fbf1f7c430552b854646be8d78736aa4718043aa548faa162de41be8a42a91b0ca4abe82569a0b196c35288578c761afa3d0c1b5036200923bac045008e0cba138c2cf0592089634691fa8243) (q (ReplayFast.packedGroup 6 0x441e00c8011015d10be055841d083e3b0c44b958d27263b242348d0b1d8a4eac44d813d1d3902ae44b958d2726115400c96bb08ba116422d8ee31dda344cb4d8eb90156031c09c8cbf24961e743d28e1b107e21cc30790970606226a055c8972d76116cac6939308aa1164776845d1a265a6c75c80190022366c01a96c12d9a492c8b180ab1c3639340e38149085e20fc30796bc885f5b1cad09107085d5b3644b958d27265aec22d845d1a263b8c09e8ea4885f4204b6390970caa10bab60c6450c6e12ec35e8ef6ad370064008969aad77225c9c98455083e00640088ed708ea11c46868ed52d765a6c75956bb8c6e192437c8897083e4e4c76b87231db5563644b958d2c3b107c20e961d1d861184764561d88ae11b476b558da726225aa53c41f083a3b4422b8edea897057c70c539388aa18fc31b86a2994311d4a25495fa1d2429a45cd58d19a922ce2f593932159225e45c89791166225c462d6c119425b5c775489792aa225c20f841d0a26129c459863f01323b9244bc95f12aa231444b896292bf192431b86f912be5aec3778ef0912f563c44b546b85aa41da45cc8b312aa17aca35860f0c1a17cc2fb85f5083e108c47f89730b3222e24afc8b3083a3b144598ecd12f22554b0e96cd0a1e529c4af561d91663b344bc89550bd6107c2118cbf0f3a20fc30685f30bee17d447f89732cde22e6b0e88b8ad9b032c44854a78bd659fc9dc85bb27253b3676694a7083a185c30e8c9b216d5b268398157214d5af644d93abab8225fa766c41d1d89231628696bc916725549d596cd118a22ccb6448c5918a3b344bf56d78c36185485b56cd8976191431b841d0d7a3b2a766c6370c921be420e86ef1d992316b6985790bd62314b07883f2d9a168c4b7956311712316857883f10b223144b756d5878e103a9d5d3ab12dd5b2627b96bd12c54eaeb6489552d8e20fc42c88c58c6e192437c88b32da6558c46285a3117123169d581570dde5704b69857909ee17ac20f8011083a5b34462893309561a54399836b1e7e0cbab66d6cd0c1522ceb6984f70b4a5af4ab188b2918b5704ab1889b014e2312b68c41d083e5b42b5ec5ed2d79226e44d812112655b4e20f84f7083a5b4625396cf8c7e18dc35256cd8bea25cab65c4fd12bd5b2626094faa1d343a485656c78f3a42048538533212d5b16376815729d15b0e2fe90b6ad83187c65886130c3242dab5fd46b0c155af6210841d09da031ca7d56bb8a5614b4a7454a7883a3b427dbc03d294d39867db854b1cc10d161a58344833b18c40ce56b982c2057455a4aab96da2aac0af8a38ad6f01b490f56b580aa047423d8092ad67015c01681cd050a0252b58c0b7023247d2b57c1e72a755ab62ff8624ad57177439d56a980864752b52d6a51dda3b842308ed49c8f5aa472385491db95aa62a385451ca521a60a48868ad4f1c7481356a5ad4a3b8c2328ed2ad4b11dc22f8ed6ad473a941438e9a9caf127472b56a18d3a1a6c5c7569f807610b2092c1250c495a763d190acad3707cc057484580d62112b4cc2a70fb95a5e245813d1b115a5603092c4ad270cd429f8c92ad23016c01581d301292dae5c586f716d54bb602592ecad1f04f4058520b8f8209a28bac057039a4bfa220c805088129c632884752415299e8ba8a6706ee29c2960d2c123315a3609691a6ad1701e42af848122595a26014811f01254bfe23a92fead0f157c991528780da4a1ab42cde10ba95a0e3d280cc84ef0d3c13b568182fa4ff40c1567f89fa317ab3ec3c9043159ee6818289050639b2ac2c15f2b0a3342acbc3d50bee44caa9fc5f718bd3c5e1f28f16a48b0ddcacb503b8bfe0f842664c9184f23242808c06b007e49123d8c7b125cd0ef61e083bd06bd402680490112052118c81d501188ce11e480f50099afa35dc22f8d6e9a5754fc13f82791a55400e804901f200611ac8145009a012404422b903aa01310fc22f9008a8ef00b4a3b56798a7e46629edc3df27b5466633f9198a013402422c901e9ce339c4744827b1a1159de867906caceb34f422c8d3ea8f7595ca3d5673ace6349c6aa82791a6959ceb39828504fe3c6ab39cf3104f63db2793c2851e4d27f6281850913f959c603682729bef00546fb566f8b32183ab36c18b07b23d12b35c5eb0c1243ec84b56698d3a0dec39953c38dde179c2fa93c322d220fab33c3eb0c0a3d1c266819f298142ce85983f8accb0fdc2da860eacc717d42c1860aa7674dac37b93b2acc3094c12a80090c6247ea2a8c5f90aa10c1602d8304a42b00b490a46c5840a1b12115c3d90455321e01b8c868ec700dc3b142af85060aba61bc071186d31d63318c749e2701947894d9380e2364a62fc5dd18bd4fde03c93f6acbf157c2284d5d9aba11b46bc565d80260024074565b8b1a2a8a8dec1712379596637788dc998b0f5466254ed81e253b2228c07908a1595e009800901c11e9e3d3860ca63b13a498e46bba24615b214dc29b0d75353e6a6845b1a9d59567e7845d1fa916062c08b8b0af62e322c0c58b0b022e7ab21d6411aba590c6bc565387720ec419556518c1e593e2da83faac9b006c00680e4ac9712ac20e84310c99466e1e3919aac9302fc1e256479a0e3a941418e86a00b11d480252df840e4b7ab22c04908755906b20900b08ba4082b21c45b1ad1590623484751ff5) (ReplayFast.packedGroup 6 0x239c466829304060f6cb5582050e83219ca7783c48dff00640118011003e1a8c16a92a5084204ec09e863704ae18ac1f187532a96170437f90f511991bfe01186491a3a33241cb839905ea442a353c3e30e9d1a8e35380a70e824d4435e85dd0c6e004412b842109ee1924b67945d0af2182437c883f0d464204b7846a792aa18dc31f86a70dfe4f04466869f1d491d069a886bd0bea23fc66c89728dff108428ad3510a291a8e1e388972d79108637f961d083a107c21080a72d9e12aa210c6a30c8a18dc210841d122a1d0237fc6a326a21af46a78c790dfe22426a7d61d28de1a8c6a7961d08aa12ec3158637083e004420e8ec51da63b9c823908d0ff2459c9288df1025a3a82b0ec9550c7e18dc353961c9a9f10746a784eead9717743b5c76b0e7558c61e48c3ca08f095c73b46a3ad9e191431b86c10d461924823903d2c621be482256318e463f6c2038faaa08f191431b86c1208d1a8e9a886a2a7db004400f812f01c94d463158412a2170ff420082d52dd942de230847b1ab13eb62f1852102c24eca462cf5704fa3e2a44bc3b921cd1d1608288c48c5702ac21786bd0c56224431584f70e8a235c37fc421083a1bfa3a2c42f0d7a5b2c31546a3ad961af2315c62b1a9e3c0a315cd4f0c561a8c3a288970c361d626a7c6450c6e1afa315c62b18f1225e65490b68c57191431b8421083a18ac44b89158d7e58c244bc89707920f8c351841f0022108c00f89150b62169c3008d4f01ca08640f281f10aee1cfc2064d4f8792191431f86d10c021a8c20f842326a24fb439f8d4e922b24547d686450c7e0b543684fad8c5618fc31b83e30d4a192437c910b0e7e3eb248ac62b0d46004400f80e5079218fc31b841f083a1a94a3784ab03de0862315c897040a18aca3690b7122a1452b78c92d22dd2446a0c89108c57191431f86d1112e0f2410283e30d46008c32486010e8a18ac16a82b50a360f142d58dad26420bd2315c7450c55233605588cca8df18fc31b841f0032004420e86a528dd5b4e2c6860e8e83191431b841d0e821afc27746ff8be21bfa99cc58d2671230e1e484088d471a8c21786bd118618043a28ef512df160c4b948c3a8da31e2351c6a90d465b4c4aa46a38d46329477a874512de42da351c42f0c7e1a8c28a86372d8e10bc28d86bd083e008c00c84232de204cc4618f470c0215b42b7870f03751a8e31f86371dc25b443518ee31dd61c6c39f8ee89e873a3433f80671e855bc628d80a70a295bbe0828f46a0f7331483d944cac3b587420f841d1d8a3b4c22d8ee2addb191400f829d078957b614e95ec9123142444855978bbe565ab75c5dd2b2d4e4e20e93931da123762ef85d911b927f627e89fcadd311a46ad479799a2057c3cb56e79026210a2dac5b507ed3196300841f084606bc63256dfa12a5b7a9c2c207270922fe2cc858d117d232605588c8a6bb4d7441f56558bbe41c2ad9c41f084615e4ac68a8c91ff17dc47f546d840a17c485b509b87d2181426691f906a602ca4bfc3930819258e1f183c490bf217c39948c38b32160c461494b8c8a18fc30283ef1e8e425426681050da2258a49fc5e50de6426a499d599270614e244dc89b2caa354a471c2f52b651bfe06e84ec8d7b02ac47186450c6e1bfc49993c10d7a18dc32486f91dfe1bbc4bf44f38c8a18dc210841d0be2037435f84f29267252c05588e30c925b9c49983cb2dd221cc3fa924507f624fc1b5946d05d605dca6b56e9a6b225fab73c94b07060fec3f6908121715b9628d8ee4adc718fc31b801900224fb413986a504ae34729c0d3810e655656aca9358ad870f1cb6156e18da24dea90ec02300320d4c90e56df8c7e192438996dd87de50d2a05c6050ba9353e0f58576922f17c4a05489b9a9e11a423a8fca8dff226c17b86370022192448b825912fe1bfc379824b1d015b6e37790a4ad8f107c20e96c68cfb19f413456d987de51f2b6bc7a326d55b3605381fead8f1a94256492d8dde24b2b61c2eb07260cb2b60c2eb07260f741af5393883e3b7c9c9845b1df924b6378892cad7b0cc40f8832a9ce3551c73856bb821e3d1ab4dc5cd0c495a061f19680912f081444b56598eae4fcab20ce471c9539867308fa0ab4317ec2b7558d8c0215ba986c3e126191aa635495a108ca563420e93931d915686ac6841f083a3b0aac6c6a908b211c420f93931dad559e1f594348d53107c76a84550c7e18dc354841d1dda116c76354a79f2e11747d053abac82119c23e84731ff9458e30085d49d9b11642328d5e995711c46b549799d8e3b5422e8d108f4f17dc1ec87a692c718fc32481a92acd24564b7842f0156191431b897912fe23742f886bd12c613f4772849f1dee1a7448a49798c9218dc37c864518f217c435e86ef1dfd25be322863718f217c435e842f12f225bc2c68eee98f302ac46b48c587d64212217c0ab085e17bc46b442f815610bcb6148978bde5b0a217c2050c6e1924b2c86f9195502ae20f841d112e02ac2178ecd18f2327c22b88c49d9b3b34210842322c64eac30a861b0ba94eae20f93932d49458e21084230c2e441e30e85d49d9b10bc20f8edf294e11644628ef4885f3b3420f841d1da23b0c64d845f2dae3b1a055c89708aa107c20e958d272602ac7618ec908d211946858ec7085e183c41f9081212e441c0f987231d61))))) (q (q (q (ReplayFast.packedGroup 6 0x39b637789289bcf045c00780170482090caa380ad018e00747368117001e005c12082432a8e02b400e8279050e3a442518e8d023604346f34e6d9cda0a0473d84a31cee043496348cb8196232ab16cee71e8d5876342926693ff140c4ff4fe3ac3a3f8c38b8ff2ac3b1c6438f9050abff14244ca55f989fa2a02ad9c2cf1b260b226accecd1ab1038e009800901c51b660cb83710e0a0f6436c41858afa061266bccd7044d4ebe17593aea967004c00494b2ab0f0bac1ca832caa7f178c3f155239d7e3adc38d8eb8a9fb17fc8c954ef87d64a42a6ac3eb020a08baa61c6052db153062ed94b787aa42caa59c5ff1e92040411854878bc212f441954778b0a182aa37c0fd0021510e1e485ef264a510c10e546d8bea47d2a2ec70b0e0e1932a28c5851999510e81d938519bd50e62ca838f2b09509e2fe875707c61d42a12d6e709854fce2ff9291002213323d4c3d50f52089a1f9c3f319a14fb62f793f2926717940b28932a7a30d3ca2453b3814a027c0125393805e11bc02c9450a70b02e40228010a6a34214988c3b1043d4aa69848c8309dd4a96a4c9424a5471964296969ea53307244a2522b80ea44b290ecee91bf2047468c51f58bb2182a003d0a7000e32fa865c3ef2195427e9ac909f2a4947c629085f50a9d464e2f685110c4d04be09791a69a6334c438950878d6202f425c40118022421a78bc0111e2d46260089666a2ab0044a7e510b802252da867c011284d411e00894d48f4300443d04f4980224a8a793c01124553c1e00894b29dcf0044a6041938022064a739c011298537c600893109b2700448c94d4f8022510a697c0111b251936008864c804b0044012408f80ae07340474c798cea0164142802d18f2099c697837d012934be3298e730ef131e602c8653050a00b43dc87bf22761df4127838901291dee02b81c902921dec4a24c7180b20abc4784c6580de4a6261ac11d23112aae0258f3e94f3521c7a44a7794ee343422c8d0a94ef11cc2338ec2947b4e84278843692e714844b7c5e327652556021843692a315041b1826e928b00b402b8094926f052c0f0803f196924b69a0856e9207196c35f48f58d0e54c23fdd1c10ff65a22478c05928ed237602c87dd28ee0a9c08b82dc919304dc8f848bf8d26597a448c3d50bbe433c109475387c6548a3a7c0d127a11af61df83b506511aa605b91f48c6f004406a962c8c57004406c92a88aff15fc51e8383147115fe1c4838f16d113ceb5c8aaa883f29dc20f442f83fe0d1c0fb4423a06a373c260900c883f30cc61a857f14f1007e1bf83fa80231d3c00f80111191007e21786bd117e007c44886370c1d007e27984228023004420f85c1213210bcafc801f0eb224b4785441f883e10bc00f862b0eb21d4a279c42f0d7a17dc45f87f3102a13cc305441f917e10bc35e860111ba107c2fb860b0c6f21243fa8423a97a18da20fc011083e168c63288bf085e1af43a7863711ea23c428183772ca1107e300801118ca22fc21786bd0e9e18dc20f84230d5215bc0c388dd120623d447896d107a20ddc27b9664920722fc21786bd120618da46ec42f0d7a58dca3688dc92070f547a248bf885e1af43a788bf0b1a240a45fc42f0d7a25bc21786bd0bee15e40088637083e108c63286010ade061c83590790fd620f445f96d109ee177430648bf8af21aa431b9245126d222e2a58ed489e710bc35e963709e623723a7c74f002118de00f894480330414a1c40118c6e22fc00f80190022222c452c5091295006630380110032224430788490fea332cb7588a492230e3cb27966e91ff20fc46bc5090c1d1a8e1c083f68c93180c3a2463f8bfa1d32008c0110c6f10bc35e40118c0e004400f8759272500464aa842f003e1d64008862b0c7e18dc3528f071dfa1b4c775813d1d5d006631586a2802310bc00c864911ae18fc31b80110d4a095c8dd48e7850a31c23a9c7530e9a0fa4aff441d87d21d4a00cc41f083a18fc31b86a50956144c32480190022235c6588d1b1dfa0a241418e851d5e09d474c48d788aa045c315841f083a3c1c7688edf1a3619dc01791888d4703ac324c01f0eb119162a58e9e824f021c093402387ba008a28ac3932081108674b8f05055237e2188d6ab015721c440a966e803f02ac00f88d680470e4c970401f8d464d4400f946d0c8a18dc35f86bd0c0216ac4b78eee803f007c9a8851b0841007e18893510d7a0814351842109ee191431f863700460064008801f278204d409e82d50276145412b86a5053a4a94b3e945d030215e42d5930d11fe244468e83fd06310c469a886bd0622108431b86490df2191435f86a309ee3bfc4a8907712590c4647393c107920814210862b0c8a008c324801f07c2230cb77860526f63d1c14e915527da0f141a9967d06220bd2473c6a308424d44315897307c2230c9c2860526f617c4266851f243a239a4b9d3510d7a108427b85dd122a1834b6985f7120525460118019037656cc4a5c60f122b20fc84096aa92173e347938d4691cf18fc31b8019002202a4b6348cdaa4e09ec1448f80918b561c41f489792a2231413c8d2e8d471a8c21093510e9e1af427b88970a3651b42f98c5e912f54fc464474f8c564dec30296de8dff43442c1936c8d471a8c37f840707fe101400f864505aa0a74210813d26a21af44a596e31216) (ReplayFast.packedGroup 6 0x3ba48f68df88f7710443dd8e8298cb449474b47bb80623bec7568043090a01bc0568c65022e04c409b91250d1637e46cf8e970f763c12653c0431d5a00c477d845508ca11dc76e8ee900de04f405644118062104477d422d821e08b4b2444119de6518c2088c358e423c22425c2c7291500c60188eac8ecf4bdc7414031a42600c203ec463186900c689f8df90cbe3884779807d1a32329c021849d22c23b74782841700c219dc354884b1e6e04f46cf8e97015a00c405b823b00d6394c72381490ecd1aa66fc8ca71dba197c24e91611e0a3ba422f8e751b3e046c3548f39084139d69108f0080fb3bcc89f8e210056075403e8df90cbe39d4425849522c2485c6cf8f051dba119c95c4e759bf201fc774921d08f239d408cc05501221ddc8b3905525423a5c8f98f0480fb388477981d5005644fc6fc805500fe01f4729807900ee3b7474b84670232487494f90548233197c425849522c2367c95c8f0480fb388477981d5005644fc03f818703ee01fc77981191d06266474b807d04f61a142418a3f237e11e477449999bf2015403f868700f646fc76e8e47243a119c2208090823301fc7798df92946367c08c914100fa15cc7238687133246fc09f514189064bda89fd13f001201cc74b91411e7e3a0a89fd13f25e63a0a89fce21227e3a5c935d2271d5944feaa78ead006e20ec7748f01092a04d489f483b9d5a379468c827b1076118c08b94691e0a0afcb2851419d5a379468c827b005a197c004807100ea394c76e931f1de6126421d4e75a2823b7241dcead18e23bec6f28d1904f6016473a964509063b7441d853f2332203c3e0877f1b465a2415392111b3d20ee7568c711df6379468c827b005a59142418edd09323bcc98f8e531cea49ac710814b00b232bcb2787772d1202546cf81c7276220ec6e281c107ce422ab27cead18e23bec6f28d192c8a120c76e8e752c9d59ee7829651828e3c02935cead18e23bec6f28d1904f63bcc02c926b0eee593e8b39054ac8b31c477d8ead1bca346413d8e750cbe272c08f96451b3d44466438f089ceb197c23184791dba4afc7794de580d204c46f24c719d5a31c46cf80b9025a44447804c7181da32b473a8d1908f6047c3698c709ceb3ab403481310da63c1415f8e7509363bcc75687271d7e496692c8f0cac67475cadfc7231e11553e90b8edc990b3214780554789be4c1a49bc67f00ce24dc3dc880704ce5a4c8cc54cd8e4e3bcaa37c1311b671c9c7868db31d7d518e3938ebea8a31fec4738d9f288b4e1471053b183aa073c71093851ca537862f281650a71134e004912c817b02f42698de090b71774378885b21a14c46118822f0b824c422bac02f08e615d29c9c00d0012070299bd61b0e754a3e9b58aa2a1fb511487e9450a3e30fb43a850cb8af647c23a7c605219506161ec81848bd317a43a7493f82ca24fa766c4671d9945d61459174994311b46504845807e211228ac3dd0a2947b623096949ce70eec739508789b2421a8d9c48b251d0abe02c82aea1d3515c8d950e1878258ca83dc60528c53986300945d0ea1258e3ac9152925f47b4a378f468b6b16d4305490985e206846e4424786e24ec2122c245048e258a476c659272523a632386412ca12396658908a91a7438474b48af87aa17dcacb83f9023653323b9c5f729da14243b948ad8a524cda450c1eb074522761cc954e90ef228443b88d3115e227485888e5071e0ddc45648e58486091cb6383b111c92276450889d11a523963878360915f5b4c469487790ee228645088d291531c4c8fc48a1a16217ac1bb838d114224241e990b2914317ac45085eb21661dc41ea887b26ce2212450d347296e239243bc8d30bd6228445790b30ee20f4c43b9347115122be46988a1071e0fc445783fb0fda1e7465f82e10c8218e4121800f002e090435280a91a3e232c43f48af87de190432593472cf647b4389835305b23a6a450c021002e06f41f888ed11420dacaa388ae914317ac45088730e723984b2783d520f656fc49748a18fea1e94a2690a71142057447448eda1d2429c0ab96d90dda425c43987f507f6008400b81bd0bd6090c1b5962b11da42cab6cc241065e5b4e1b590b0ada317ac859489d9cda2274a74569b8b8e5a6ab67c13d0c515b1e123824106565b1419456b98bda467ab4fc5e30dde15f49cb567b8c8e19049a396e0a15317741c190a8accf43ecb3155858b3e18a2ab5d56b07ed06160cb8184926b16348fa4929a1025002476c3d507a223b248fc5f70b3223662ee860a8f5316243d448cf8b2a561245dc58f23e92276467889d1175233e46788d912510a7e14f8792915f22bc48f8935070222b2a76c5f729d9398637888e89b6b391c7304da59b6a33a413d8da49cdb1bc473656659e523d8c13d8d489eaf3c8469d827b1ead512e37888829157163ca25489d9156059444e48d982ba2362abcc243002e008412381bd2af2070253bc86f10e61f2c3fa82a307520fd24bcca7712f123de9dc88f6a6ef17b49bb4d03acf6340c748827b1cf5597e27c8427200d5946b7786d101d5233e0af8161119d1ea62fc818d0f5124862868620915f24841b7836d115d2486455837512412466286862885530aa448c564f8de222aab1bc6f105c23aaa78ccf1907f5582600780210be2218aaa3c243048e5822963c3b106bd)) (q (ReplayFast.packedGroup 6 0x211442381171b3e02dc07b82231c0e447c29f833504de3a5c13e92c0855f0abc1378e96855f00c40008d190192126c7798e471ca608ec40787c102323a0c22a8edd005609f493092c10e423afc19a8f0903da0c841d0426f8002346406484971dd209bc756427582323a0c0008d190192125c7748ead18e23a5c137d0eb09e908ee0008d190192125c774849b1de611540188edd0ce600ac64591ed1ca637e442281311d59046601582af0192000468c849b047500c60008d19090a0322000c02b00023bec0188aab1d0501f63928f088063000477d954f005a00ac0008efb23ee3bcc03f8467006209ec1428ead1d2e3afc9138687229637e48df8e53243a073c4cc8118806300ac0008efb23ee3bcc233805b087e00b40188e531c8e073c2208094806301f474b802b00023bec8fb8ef308ce00b403f914b00ee3afc0ec80311e124bc424a926b1bf2487408c8eac80fb00ac0008efb0cbe013403e8ee9092a10ea03ec02d0056000477d91f71de64c7c33f8e5300fa37e4038883a816b197c21e40318cae00b490a8301050a4c3a000c02b019200046598f090062124c11d403180023ba405a93031d0500060188e9704ea3b74064845500fe00ac21884db1dd202d4741826f25da01cc03b8ebf1bf2487472991ed100a000205ac0311d2e09d476e8673051200b403e8df900e609ba018c0b50062136e26e8f008063032405a84310ca600ac01892ed1d0500c677480b500621ddc3db87dd054e194c03f8c711d5a3c34780840709d204fc16e40b5850603240158cb31e121c84779848109264c0c76e8ee9016a3a0a018c0590506032422a807f005600c4741802d11e202540e3876309263bcc0e78e530cda052c02684df09b6218c8ab47639dd231c490e40318ca600c40154653819211540158ebf18f23a0c39182afa4463c2213ac07b055d09be756802b009a32bc137828b05123afc13a8e8284df09bc8938f0484df0abc76e867300fe032422a86950056013465786531de612bc3938ebf04ea3a0c3b18d9f04de394c0e78c8b100a2512137c243005601340a58fe5069e09bc1538ee72d6237e23b1c6531de600ac26f866d996630d2329c65301910abe064847f1dd20abc27ac6d31e090abe06484811de630d4349802b009a32bc3348cb31e02364c27284d50dc21804889423b8e423bca064c02b009a4e8478040b58cea00b427a40318cda4bb2015c0311df602d475f823b00560a1c3b3402b816a3afc0188efb2b7e08ec0648edd016a3afc01580311df638848eb8d1925ee11a4b4894811d0508ee0648edd016a3afc01580311df6388422a849b1a320a2c02d96910eee459c96240c980561204064876682cf5a1c72940c9805602d475f80311df60324b198d18819302d475f80311df6059c74b80c918f1059e0158481224902d675680311df602d433984111db902d605a93091d0502d601581671d2e3ab411d8d1900623bec15791271e0a02d4329c4930ce102d60b38e97005608ec68c80311df60a2405a8e751b3d0abe0188efb0512388401b802b00e601ec03b8df91dba394c234807d25323ba43bc84932276423c888423b8086126c0cdc1f3129d02d605a86531e1102d675681671d2e00ac0188efb1c42321c3d7878f033602d422a84691dba43fc9238cdb289e394a0cdce21190e1ecc3be823902ce3a5c756819b1a324a640408f0d1ca6071c203927082cf00c477d8e2104764c24741827d02ce066c68c8059055e002c00480491b3e194c7848c870f5e1ecc3db877d04ca23c493782a7022e043c6fc4653a3ba3c02157c23b26123a0c0188efb04fa059c0cd8d1900b2388401b802b195a194c6cf87631e1219a421d848109263b7477492e300fa0abcb44476380b200c477d827d1c4200ac64387b30efa23c4b4481171dd2124c9248f0c8ca708ec9848e8300623bec13e81670336346402c8ead1c42194c7848c870f5e1ecc3db877d04ca23c4153811724b1194e0188efb04fa388401b802b0cd210f421d84df09023ba476e84f598e201f46fc419b9c4200dc0158ead0086126c8eb929303e649fc05788c9121e3c246fc8e5300a6367c64380b710d1059e0158ead00623bec06480b59a32010c05a40c980623bec23d8ee9190a00aa05ac45503e602bcb47806f1dd2118476e402b80623bec779819b1d7e059c0188efb1d5a032476e819b1d7e104477980b51a3238840158cad0ca60a243dd8e9700b213d43b187790eee061c89d87b703ee093c13382f7066a0e7c2038f0c8f7700c477d80b51a320a2475680c91dba066c75f8e211de6075423e90ff00f607dc8938a3f1e0a11fc338c6d31dd1104633a86711d2e3c1403d9126833700c4a668efa81933bcc0188efb28c600c477d8e211de602d468c8ead0192059e741804f25f230d2064c36b00b619cc21f81d508fa00ac6568653051202543bc87771e1a44ec8b38407049e517c64582f71c8e1d8c74b834f073902d67798ead00623bec710804308223a0c65387bb1dba19cc3938ebf1e1a3c5420388071016203c3c591c70f823ce405a8e5303ce49c41d18e97066a09f48fe40b5806e08e40a480650396151c0cd8f13066a02d41d1839d014e0bdc0b380c9041a03846cf4f399de600c477d87212d523c2279bc04308753c560188efb0ce6010c7568c8b1ca644c478a84970262) (q (ReplayFast.packedGroup 6 0x3b3c0028efb0ca2024477983050e421c9c76e8f091d7e3c34208840701924bfc53c81c7039e3884729832121fe0e7c74b833504cd032602c80571d2e43fc72940918ef20004767802b1a3200bc7868091038e025402c805700b63a5c72988bf1db9025e0028efb054e0aec3ee8e9681231de40008ecf0056346401780051df61a5c0488edd012e3c143698ee90c3e16bc2af8e5300ae0464049409780023b3c0158d19005e001477d93191bf20154b5a809304763ba2048c80700023b3c01591e31a31023e30f8f0c80fb440463a402b971200ac74b80051df6023c74182871d5a3afc8758f0500fa3bcc0f9968f0ce101f60158e97000a3bec0478e83050e3afcb5b8e211d5a43ac782807d1dba19cc0008ecf0fee1fe48b38c8b24a2394c6fc81e71bdd023e0158e971d5a4a1c0028efb21d604f43388f0480fb3194015c02b1d06320c780402b9e02001477d827d1d5a00ac76e806f011e01f477987271d7e3c342038b7b21420fea03ec0051df609f4756802b1dba01bc03e808f1e121ee412e925d1c42024475f92931bf2017c42e82ae8123001477d80011d9e45643d9880118e9023e0008ecf000a3bec39087691de64974710407d80023b3c01d80051df609f4328807c81070004767803b000a3bec13e8651100e01f6880913b18ce325c12784bb05ee1bcc78093331e1100ae0338ead000a3bec0158ee9027a4b1413e880f0f8248dc6d1402b9d5a0004767803b000a3bec13e8651247e272c09b81311b3e37e470191eb23d900160008ecf00563a5c0028d190fc201f47418ead0106388404781ed0122487c058968f00de04dc7748edd1b3e41548f591c0812300ac74b807d1d063ab40028d190106388404781ed0fc2000476784a309223ba476e9055100e440484691c10976367c09b8e16811f020c710807d1d061f840028d1900563a5c0008ecf1d7e09e40488ef3011e124476e8c91126e394a047c07d1d0600ac74b8ebf04f2020c71087e1000a3464808808e812301f4741802b1d2e3afc13c80051a32020c710803f0fc212948e7808fa5b6394a041c02b1d2e01f474187e1000a34640008ecf01063bcc95187f922ce1aac24883008107001492b8d1880fb001468c807d24ae3bca03ec0831c424bbc03e4083800a346404194211dd1020e0028d191c263b743f0802b1d2e00047679055100e44040648da880fb3afc911807c800b0004767800508e611bc0478ef2800b03dc780809701063afc0158e9700b20004767802f01f609ec74192ef0eba4cac7108d9f05ee0c7c29681d51e1238043ff88030f1a1dfc00280cb012103ee04b80831d7e00ac74b805900023b3c07d8e8325de388453c86551e120c7c99540fb80563a5c7828679012e020c75f805900023b3c0178caf0cb23ab453c8e2101f63ba40858d9f232237e496186b3026a3b7498f8e5303c601c416d82e1054e0af42008265078a1efc8af880d2cf1042e02292cd0276138c16d812f07be52ac07240fb812e00ac74b805900023b3c32c8a791c423ab433c802f0ff64b4c6cf8df9025a09d4a4282da812f00ac74b805900023b3c0178ef3012e3a0c13d8ead25923ba43fd8d9f01ee3c149698df9025a03ec95f8edd246e31ba07dc65b1e0103de07d8f00812f3bcc33092bf1dba020c75f92ef1c4219840158e9700023b3c82a880722021a947808e010c7a456c784408fa5923ba2041c02b1d2e01640008ecf005e09fc04180970f7e1df44069225012a3bcc0e68e5323960c02041c08f1d060004767845508ba3b743428082812f00ac74b827f00b20004767802f012e1fe440191670efe489404a80931de6071c0e68117045a394c8e58edd233214fc61b4097811e3a0c0008ecf012e3b7407b8e53239601e477991371fce3ba4784932b064e38846d494a30982367a07bc02b1d2e09fc02c833724d2098433c82a72cf5025e0478e8300563a5c13f805900023b3c0178caf1072368c8fe8e53054e0cd404b880f0efe489407b809501263bcc71081c7022e012c0a5818106260c8c085822d811e3a0c0158e9704fe016403f921d055e127c92d410b80e208b4085409780563a5c13f91fd066a368c15388391ca6466429f8f01028e10849bd83ae811f00ac74b827f00b20004767802f011e239c710826f0ef21ddc880913b22ce4b9c13a8ee9012e4b0c180d0551db9025e784865d00023b3c84684bb0f6e00ac15780971e010abe74b8f0508424b7213ac0011d9e423425d802b1d2e3ab402c802f0ff6367c780804524a65a3478292d31bf109be0158e9700b20004767808f11ce388413f836b005e01fc91296b3012a024c7798e53038e045c0a591cb1dba09bc774921d28a2003cabc8cb50a7e201c8cc426f80023b3c32c849f04de093c97382f71e1250fc848426f8f662004702908c811f00ac74b827f00023b3c017845508ba11cc2378edd1de63ba434291cb1ca6424478492e70f661df4786808f0477187c08cc1170a3903de22e969081931304780875d1b3d00c6b5982850f6100ae9028f008003000468c80c91df600ac9188e96805700ac0648efb23ee3bcc0008d19093a00c476e825d00ce19fc8088e531c8e3ab46f28e570d521084b4781ed088e3afc4078337241503260188edd0002346401580c908aa0464741823b10121e0c75682751bf20184157806b03c2) (ReplayFast.packedGroup 6 0x446231cc27b050a3dba31bd393226118ae14b80c48097012cad445af8772433227ac4f50b5e286c0b28a7c8b5f05740b08aea89eb2b2c52d815f17cd138e095955089bf198c3588244801f003c73044db801e24ba243c00f2709111e00794b28883003c9d94421801e5172208c00f27e50ffe007962c87eb003ca2143af801e18aa1adc00f0c6d0046007801086ab003c78b4327801e4622190c00f2c950c0600790ce857b003c82342af801e1e82154c00f1e9109d60078f2684df003c7834267801e3b9a132c00f1be109860078d4e84bb003c6974245801e1932012c00f0049090e031920084833ca47b1827d1f7d08ee743827b1a0d08b610c821b076207662e084cc82cf1d647e3412f8bde5022007c00f0c8e18e435f8ea6823304c47a340fb81f63dec13d8d7e81f70a2413e8d34811f09ec7474017879632f2007c6470c72023c00789130d7e03ea007c08f0c8e190400b800f05aa1b4431c81310d7e090c8328e0d05523e0a047c647001e18e420283ff0d7e023a010c69d1ef635fc13d8f4c801f003c48686470c721afc3208639048609047498e7d04fa1a9477b400f82ce22d40078167045a21dc08c83d507f21fb484093b9002e256c06e9608801f003cb778016801f191c32086d101d6059c3ac8017001e008443b8f470bde04ba0b3c1d902ce0764116c97500fa0f5447d41d98c8e18e43258877281e1bec35f8e6d1dfd059e00b875911d104be09688628233005c43b838f0232031c06e8a7711ed04662f7800f0042218a00ec01d281a29da085cd2b1ee23cd413d8d5681f7090c1208f831eaa09ec6c340f784f23e02064cfef1ee209f479a40b79ef23d2c13d8d7c812f4d949dc4095919a549c78f82831ea5024e2848c5e812317749b6936a81030e34b6d401d8706428c39b83a726bd005e1708017003a0204b5d808101221014adc40818122003c00e83c901c2101420080811d8236846f388ca812318e432386bf07c6023a040c0810122221c1fe8401080e2392048c08106d602441e883d307aa2214440887b1e8e47bc30282bf06a6044a048c3f50fda420439d85e31125020e3ac8f0281030b8432086390486192c1208081080a020c43f82450d4a1beca258cbb19c5023e654908a8107101443f8243001e005c1208245113a02a462e408181020f1c9aa408190fe220c32086390d4a1a741c38fee80fb1774859405d8b8e0f1202bd2470d7501562cf91c4805f0d6c1aa83c480571c5c000400580ba02dc6f1400180023b3c0028efb0056115422d846d08ea3b747748d19005e3ab4892969711a500be0028efb00023b3c01584751a3211b4774845b1dba00bc74196971d5900be0178ebf005611540008ecf000a3bec2368ee908b63b7404884751a3201bc2388ef31d5a449409e8e97249638848ac87af0f6e49a40b3402f800a3bec0008ecf005611d468c846d1dd211c4779845503e65a3c756402b80023b3c0028efb00fa3464017802b0ef2440463384bb0d863c02015c005000201f40158055096212ac7748ecf1a3200bc07b8efb2d6a37e403a808100b23a5c349805681030014015800100fa015425584b11a32020475f8ecf1df645d4729855f005e03dc77496b51bf20254b4481c703a6367cabc9444810301f468c80050056000402a84ab1d5a03247748efb0da63c14786840701021ddc3db809705b10206002802b000201f402a84ab1dd23ab47678d19005e03dc0499689243a367c03a8daa80ab01f468c80551dba016c07b80011d9e00bc0408095038e001477d8673011e1fe48b3945f0a7e00ac25680830a1a16aa047c0051df601f468c80011d9e00bc63384bb010701f468c80551dba016c07b80011d9e00bc0408093022e001401584ad011e146a040c0051df6015476e800100fa3b3c68c877722ce020a02ac02b090e3bcc0008ecf00fa346401780f7000a3bec02a87b90f7e44043be8a710e4e165475f80c90129015601584871de6001477d80f700fa34643908f091d5a01546fc813500ea03ec0858d9f0102071c0ec81cf03aa3afc7298e21064243fc0a58e970fba0a9c087800b0301042e756807d1a32001477d910f24225a6474b40fb80023b3c03e8d19005e001477d8779220203ea02ac02b090e3bcc0028efb00023b3c03e8d19005e1c84784805501f7319c25d80fa80ab01f468c80f7000a3bec0008ecf00aa476471087211e123ab4401877f24de4bfc6cf81d9039e011475f8e531e1a4be487f84071d06237474b40838ce6478a02bc0572226157c729407d9d5a3c0401580051df601f477484a1027a36cc779407d99063a0c03e8f0521d63a5c04180051df6000476780f70056217478487210ed23bcc710848f1dba47b449b8df9026247bca3c407d800a3bec0008ecf19063a0c01586d31dd212842458ef31dba1c84a378f091bf2494403e880681ef001434e8efa8123001477d867518c900ae0028efb00023b3c0158d19005e02448808c67097629c489d86510d3a03dc77486d31e0a3c04357885d0d823c2433386f3049e3a0a07bc02b1a3202440028efb00023b3c017910118ce12ec07b8ef30e423c2407dcc8d1e0103de0158d190122001477d80011d9e00bc8808c670976514c7864091805634640028efb00023b3c403809105061a6474b912523c63b72048cead0f721de40158d190002)))) (q (q (ReplayFast.packedGroup 6 0x249234cc0c701b2034c412841508321a6447c47fb87561fec2d44805890210da3fdc5f90406033420a841b0832201484c93eb0bae031c41988110ff6132c4b348058bf2080c41685bf819a25f42df8930845f087c1d88847045e4d440d288050551211e08080fd004920ee20d890112de23aa1d5c3ab0b5120b6101883a87571fa42fa88470be2215448095d50756251c41690f490ab36b43d789268757177420d841911b2261c42483ab25d1211e3f482030bea20ee20c841b0bba261a41cc3eb04ce08ba3d7c5e30f5d16fe20a841b0832178c37b85be905b035c412c2a923dd205e08094328ff7106c20c8203130d16a63fd85f50a7e106c20c85dd0b52261a405c5dd2cce4342404c41b083216d41d58986898b182cb7384c48ff71fec066897c900b172c0e845a9819a105420b8ca3193a16a464c480387c2076491745a9890216a23fdc5e30a7e033420d84190b561fa465185f5130d1fa606689768fc714448cf45e98dde17a2357c41508361aba066c78d019a16444b647ad9e8e4c6483d44c38d522402066c0cd098615e43d644c3819a130c4a685fd024b17b409286228fc301248ea47dd889644b4318800908711ec62b7868f06651ebe20a841b26d61bdc8c247ad8d52255a3d0c6a91129130e261841508321eba37dc3ef082114ee3f488548987033427c8952819b14ec28980cd09861bec48086a90afa165448287a10f591bee29d85fd07de3d1c8f7955901fa1ec437d85790f1b1aa44b646fb8a761d1428980cd25561bec05382a9287a0134b66836b0f1a246c8b987ed21024d5c4b647b1adba1bee4b686a90b2a22da29dc53b0a1a13dc20a84190df622343d7c5e727291bee29d850d0df625723bec48704391bee2f3877c8caf1bcc499453b8a76195c2bc859f0b4a1ebc35480cd0986106c20b890111b622f44bd85fd07de0e3c8f79559030e0fec3f587ed104e42042a793b90b661bec868826f12551ebe2d28579019a17ac35487ae8efb105420c85012729195e3be87b10cae4aac1f79435113e236c2ca86a88caf033426187ad071e0fec3f690812772195a3d8c0cd0a761df426187b10f411eee16383688f6317ac1f794352ac21ebe45e838f25491e8648093592b82558c43988eb11461fd492288ef0f1f0bac1ca91da8efb130c3c787a1019a1ebc4bd93590d52558c439877d0fea4d9c922893c8f5f033429d96b925ea1bee37d89608f5b231c09788a28f43130c3c692ab0f1f241437d89008f1b237c46d86fb8afa1aa235dc3772c21195e26188c70f1a23e229dc4c310fa225435485950afa21e4b6e8898819b14ec35d80cd0df6195c44a87b10afa165444c8cd910f11bee4b685130a761bec2bc91a28df71bbc32b85e5082a106c29a882110da4d5a35dc4c311f9195e261853b019a105420c865710fa231c2f790f52782031c47c85e70d334ee443788130995195e29d841508360fd43d785e30f5a154a29dc0cd0986105420d888911e6144c4a3853b11a24aac2bc86988aa71bbc34b453b819a222426188f3128e179420a841b0df622c42d280a70dde4d5c43688210a76055c29a81f70afa195a066c78f019a1aec2a988d10bfa1d9c3d089408d771e3c066855311a2105420d85790b4a251c45885e50d75154e261878f019a23cc2f792ab00aa15e42d28f4723de25244a388b11f5a248c1e59263090e4c92066c4c3082a106c20b8757284e1c0c066884d0c52175c2f788db0af2167c46388df2076061c2a988270dde207429a40cda84e1c0c3ab84c3109a18a42f685790b3e03340c391ef120223e43dd96831049033620d84170fba1eec4b0897b0aa620a43ce80cc8fbb106c20b881d104a209c3d28553019a25923ddc5eb082a106c37785348d771bbc35d8cd08f6317ac20a841b26ae1bbc8c247af87ea236a3d6c57d0b2a237c66c889e8f43105420c850111651e3e28684f70986105420c894312ba23f41fa88b311a9195e0d489488be71fd4a5e44c38f1e14344ae878f0a2613dc2f98657082a10642f3888f0986205c3d280cd27da23523c7c5f30cae18a23c6c50d0bde01523bfc38f28991beeab189468be717cc37d83d50efd1e0e1c796108eff0e3cb08896c8ed317b449045f38be6195c3b485fd0ecd1df6460857d11791de62f68dcc8ed31da432b85130df618a23b4c8b712ba223c4a193912b1e23522f9c3d50cae1da42f9876712ba1ddeab693b88ed3195c10185fd0ece1da420d841912c2179c9cf4769883610642f188332afd1d9e2f6911c8ec71c3c2b946fb8eae250a35dd3530f3d1aa620a841b0d331bbc2f18697a30a4d6232bc2030af2167c2d28657118222f42fc85e30d31195e2cf86a9103e1aec2bc85f90d2e20b43d68cc50cae175c3b189470bce1bec4b047638406106c20c953e8df7143442646578bf2080c32b46bb8af2105420d897b0d5f1bbc2f185348d53167c2bc88290d5216cc34b85e312f51aa62cf86a90bf225c2354c8290af2080c34b897b0d33105420d84190dde16fe9a985be8d2f106c20b818d0a9d19e61e391968ceb1cfc169423784ce08da338c59914e519b67f78d8504fe3e0232cd28f152d195e20c841b0fc5163e2c7936b12de21c42dc8815117519561bb837d06e229620e8c3af03a20312329c16f075d193602295c702f9192e2ff8647855e1332320c2f70de2) (ReplayFast.packedGroup 6 0x97c34e88a28303005400481808dcb2a34ac58a908d830e3c358d49919a113ae2c886f30e6513465468718865b0b4c14c86c085db1b940a98528817b21243fa95ca803b226400e887f118e1d9446480bd11761bf43ab8f0a81c318d495740bd87be02f41e3839927fa0bb406380e10dda53e484b40e18bda08343ba80e10036082c14b84b5292614a426886b109d64c2419646b18bda185c2ea44d18eba0cb6856832f2d9221c2176c32d0dda477484b887120e6429c0ab82ed0c3e13bc984866928350bb60ff88e105d60bb4358432d89a242b44389073214e055c9d2832f065a4c2417686b10c3e13ba358c1f903fe01ac0e244d18bda52ec856887120e613448538157065e4c24a3286b109d913462f6861709a122fe02181fe913302f400e876510fe22642f685ff07be1d5cadc96ad2a0e02ca44cc87f118e08343b280bd003a28343ab94052b7222ec37e80e71132370243fc01d0eca22fc05e8a0d0eae5014088887f11762302465c5a50ecd2326463801d0eca02f45068413280a1b1c7208bf12b82312245fc01d0eca22fc05e48c795ee1d9400e93910179230637e8e0e917f0f842ff84132b5e509a45ec69b256d00763b280bd141a22fc616877115ee503c45e83d516560e0c00e48bf985a1dc49b38af7183a503c1e888bda1462fda268c4d121c122de1bb91728ecb22dc1f8876491771bc43778bfa916f314c45d88b70ec922ee16f87592b7522de03e83d516a522d628496ea915f10cc2774889abaa0c9a434c69d218920b626d90f68ecb22246168a0d105a21a43b288ae907317dc5a94765817a283441c8509112518be3b2862e907317c487b95d5245e035c0b782a9107122ce2ee860d113b43ec9dc4889911230b444e8a0d115e04845e78bff0de21dc414995e115fd22c634e83870e6522be506881116a5228e74493451d7121fe43f8b52913f0a2c69c489d87c21814a6f90f710d1225673888952a59226606780cb15e5222650688891127146c44948958cc231aa449c6c31dc92246af4888f8c7a190cb70488d82ee07e2444c5092a31221e0588d1c817b02f4544488587aa1dda05ec0bd19961fb4840873b0bc6313a441c15500491e361c7961a819b1e3421d4005819a0012003c0cd000d1d8606687608c5f03343174765819a1d923bec3d507a62c7205ec8690efa02f46164881839e395243fc0f1179521f6983875f249921ee30f8ec690f30f2c3d748778bd64d823bec77d2bb228323beca89141a1424488877c87030e2c1c08b6e8efb30b43be8c52904b1bf4778477d904a283443483c91e8e47bc2848a8d0b563b8428d90f70be21df2434ca0d0ee22bda42ac5990712216a41dd4931a6120ce4578890904b2834412882d82422ffc8e88ba2904b28344088824903b2a3440e4825941a0c44519481d8b563a8a188c509062120462fb8092901317749ae891e900b0bac66047fb8b2a1bbc99d93568fd30e0cb6b40bda69e4ca42f782050bfa104ca13884d017a1f369f285d4803b42e4378801c8f5f17bc992821d008a192e1f3864b01724a423d0d3432cd11e3600685288e3316ac77a4709871e16d2375d35921f624d2357d0d5107d1aa62f793290eae2134ab48f028d3317aca5b4415822237ea19fc7db0f9e0f4412f833e875710cca1e40cd8fd21e3420a87e90f1a03341f783aa88371a3c34c40cd819a23f220cc70f004503363f485f7019a177c100841b08321f9443890ad01990eaea1a83aa8d33444c22685bf80ea4b5a2d4c8472109153e1f487090ea9153629186ea836f081c2ea40cd819a06dc4bb426f87c2180c137930c89b7035c06f8024875716641d544c387de136a0dbc96d0b1a06da20ac5830829105e2fa8092845f245c06e85f12baa05bc11744158b1a25ea1b6c36d21b50eae2c688bc845b43dc243922e836f235411681b684df121c26641b7819a06dc4c0854d12f506de2a783ab0a9e09bc26187a12dba47bc0dc81b703663d1c1d788470bba1054b3e821907960e7c35488bd12560e243204415882a105c0ab804d02f61bf42d486ef201e157c80045a9917a24e44958389271d09be2a7826f12021536357882110da5aaa29bd60310e109be2ee826f21a221c440a88d684df5b741f786010bba105420c85372ab2142445e892b04de2584a12966e8a6f1abc40f88fe898b14940d981731cb50eae2fb882c845b23542d483ab045a13142a7888f0bea14dc2a689410b6f13fca0c454d8bea106c20b88d9101220f441f88272102153438c916e8a9f0334354897c898b03344bb854f111e14dc4ae85f5098a59f22a7c177019a153c0ba8537082a106c20b84190bea261c6518c99100a32722a7c7af12f9131627f84150832031c2624537819a17742f38966899706840d583ae845b16a41d587fb045a175c2d985b70bba42642df422d845a05bc0ba8157082a106c2658537103a209c34c8177019a153c3d7c7af1261153e0bb816f02ea055c20b90cb030e20ec29ac8472621132e48088471e8d08b6066841b082e132c4be890112c217d434c822d030e153c87c93b8899703344088967120e132c066841508364fac49886f70a6a460c9c344cb819a105420c80c701b2034c15494d5123a132c3e693ba902317d420d84170d324fac40888290a9e061c11687af11d5204620a841b103e420429a86f72772)) (q (ReplayFast.packedGroup 6 0x262e1ea898a9507227453483d113170fe44c1c7ed21024d64541489d910a22749dc887120e6179c97a898519aa4cdc4c183830f5e0f2c4c5489da77221cc3fa92f5113931be63d829c90b71c1442d47c3853a1f0c6374b31831e0634598417ba3de205c7a381b1075e05ec4234c978d863bba48ac5dd1229321e175839319a5245648a8c8699230a5c0124c8b99aa2b82643c5f528ed1c261e98708990b18141f794d88fcb0e4c2a144bd897a1f9263dd30118dd31e63199104936b063c0c689b489a3181c2684c758a6a181c638c6c3151a16ac7774c6f90c24dea634d0810f3a52d2540c84725ad233615791ee8b1f0a5c634430784960a841d683068a6b163c29a8a808c93140c3074535919a14d448989108a6b14d43248c6e940b17dc38448cd940a163c09389f50b3223344a54a058a6a1924093858f118a2cda421c509285d049e2c78a810a6a31bc324860307be163c153853f0c0e5594489851b140a13342cc80ed0c1e3b8442185b10ac2157c3c3845502263b4c09382c71e8531be2c78b49118b245448f48b3918a183a44ed2451319163e2c7889d1225163e2c7889d913a180c3a285348bb757ec1d485da913b22cc44e84fd2d5621bc3b7937d144922ce44e95f9116531a61f2919698cb03444ce4c5d81fe040c0124c53807a02ba1c2c57f070a36e25aec4fd26f9227644e859909fa183a449c4fd2831176e66a80d129c514d629a89130b1f181c44945358bb62f0c2ee85db150214d42ed8b5d1692310c2c7956317da12dc5774b5d95020f6c2cc891f2cda3d1441f8c15030e4204387802328022fb22edc4fd16b916ee2ed85ba96bb23545ae4c2d8b3230b2459c5f711651ae635c84b891f323e475a4c498d1a537261bcd071c2a072472146b98d720f122cbc5990b2e163453e4c35ac523bd2616c58d14a13076207813526192f9e46689f6867f0dcc19f463783ce18da476c27b11d929e653c910c93ff14244ff49138a12244a191c3232a8522361cc888c97a315eca36467987ba19e2018c02d0061138e03484e2974b0f5466b44f3838e13ca565c0c5004914d629a8acb17862a041c783d3288d1c262ee85990e112dce2ef85b48a6b13f429a4acb8a6a13f461246718fea1dfa29ac535159614d448886708db7052400246718a6a19c42ed85f70c1a21243fa94ff148119c629a8671122228ba29acc250c0219c45b9951d0bb61a8c30688430ede1b1c29a86da96e730943388a73180a1a8c2ed860d107a41e48a28b388d4717dc59c45bb91664ee42dd93348ce31a8c56586708d4719c45b98ba5149e4bd49dc89d710e612dc3fa9441128a1a8a5d2c67117130f4c03e46a38d4654945d24b7392222dbe50f8537150d19c6612867116bb227430748db91b627da29ac69d16fd131613084cc896f180c26284b701b2034c4238261046112de30184c502f614d41308847096d05ee1e5817b04312c761bb8a469597244454048dba7fe309225bd0850776236c9a8429b896e0a6a374c6e922c52aae66e904a92bb25742038ea0952317dc375497f87ba25fa53ccc7b24ee0d3c2b94a7185123caa4f4c9e91ced2966021843c94af10cc2554a3f8ace458a519c3e3001d27a67ad827d1f510bce1ee82f29333079c0f180511025263e3778b28930f43eca004763835e1d8a4c0c5c123c925f62e185c10add25ee300951c92ef12bc254865f22ed25d632f920692e314145c4496d851635020ddd12526820d92071d1c901c6571c0dd49679ece3f0413e8f2a92cb07fc65984ac913f4fec44f82812a79227e73d82791d2103de02191a08193032407b8281050e3c7a336c66d113e355c1418f7092c339dc4b0828704f23dd24b0cfd904fa3da207bc0f71ea525767718eb505023a320e1c1c319e234240eb8d1092b70a1473b47b584121ed24abc0f1145d1ba637483c492a711f42388d5a926f24dc77e42378c0606a411b494f894e010c2574927924e47e24a6c5b9126925269ac8b50928f53fc5ae494587a20f4c5d94537a6ae163429b49438e1e0d924a0c60f127b163457a49398bbe1764571493788b63b7a499c5710ada06b494649319e8e1ec60d486030f62470a497d0090086400a495c3a51d81249e2b091ee924b51041cf86551d81246e0bf891b1c45248e2fb860a9243010c02681f6923b01340c1491b98d226ac4cb815d13c9244e27e8a04921f17dc4de490d895e02d4254490786ee436a482c63108792406b00898e91ff0e3c4f448fd8bee583247dc0f1179123de35a88f1818212e232ac8f70caa23c2469c4ff11a523de32a88f691f31c7477148f7871e0e0c52b48f39b1e237a478ca6507122f42477c6f10dde2f7a475c37d16e523a62e1921891cf16c477a48e58b1a26fa46fc2eb06d1227e44f866c91bb126424f84ee8a731bbc29c4789a8463284b748ff8846f0fac11b458f82c2163a094c60f0f1204a246dc5c50189204e0d6881291af06b42b7806f03ed23562cc858d150d234e2c68c4291a3180c1f59085099a06cc13348cd89fe3092464c58d1675131e2d184c6918f1bdc5a548c1a71a500c3a948bb8d8e1c0c3a944c98b1a1322409c1a30049132627e85db0dde45bc436886f10e2208440988150c1216ec2dc84c92796480a44cc1a302de07e23bac5a30ee921fe1c391708eeb009422094128ecb16e44b7471986f6) (q (ReplayFast.packedGroup 6 0xab614989ab055a268a2decf2524790cee1e3860507de081c7a3812723de556464295b70cf2070216fc60705bd0ab61eb837d0dd64e649ac85bd0e06219c43987e726f61f3c19d82ac9a533cfc7384373812627da080c3e121ce0e648e980fd020204c41b94127824e09be2f8922f04de087a492d35714d922761f886071982227449283f10c0e1d640758c7317ea1bf42d59338924b0fc4303875912492fde5f78bed86ee34da492c3f11249251eb6e8bed17ee13f42fa94190af62fd244ecd291712251c44e8d391585227644e8c74928f22742ef8c75298e5b746b888490fea49144a34d71acc62f2a44dc6ab1135227644e83f11abb181c660489d802e22745614ac58dd62b1244ec89d151a35c441f879d1aba41b244ec8f307e2181c3ac91f90e062f24ab1858d0dde22749ec4d71999a2f2a6aed473149d355e0bd82bd0c0a0fbcaac91ef272645547a383cb2c16100ca6b4d558b06163457d46498b161922457c50f0202211c1ad88ae91e70fbca72897b0e1e06e44794d39a1324fac06c80d3046134a66948b89175534a66948b8913ad34a65c483ef0c0a34a4a708a4f071e0fec3f6908126b22f22694cac31a721774a1d90750f3a251441f878f1a5134e656185dd254a0e3c5274d378e0a5a7a694d663003931be2c1801c96cf46ac8d349c9871a27223efc6c529851cb62ef90828807081c8af8c6f07890d1e1f08207068e0d4c20183c526024dea17cc3db05f11b6636c87df0e59220e05081ed11051cf66ab8f210d2a39fc993962285f71cf415042d1a6d61bdc0b282d0812f2fe45ce82fb012e4f045b38af9052642b4125936496cf0bec16a91d116cd31ce904863121e50bee17d8be123a22e123e3c1a12b790bee5fc86a70f8d0be614982fb05f256b498b47c7a1460ea41ea8b111a7231cc00f464787ce191a17dc7c705f60a0e8d782a084e709cc6948f4f05063c7269ac9531ab9349e1d98dfc81f7003400481c4812f03ec04b811923de5bbc3618f47173a349c99592272ce5349e13f830d29ba18c412a4bd5826a3d1a353c6050e8a0b62139c27304fa0a2469b42739efa09ec6c0409781060b5436180fb173a025c73f8137026204f4139825317aa1a9c3618daf1cee3cf426091d117e509ce73f90eb289225ec353800284a7094c139828704f23dea139cf4d05023c6a129cfe91e6209f47b640978106025c99580fb0d860b54b39868729ba1aac8ff845500631974018409781f6020c36182d5012e0c3412a82530c620024139827f9ae209fc140828b1a6909fe7bd827f1afd025e3618b71172e2c445b393b904060a4c1ed86f110ce025c3c982f90dfa3fca186c30d1a4e0a141438d7e9a4f35541448fe8861b3cc47a6828b1a4d03ee36186a701f64cac73e40fb81060b5420386a7173a100436180fb1cfe04c409e800322a60c32353cb9d04962fe2186c3a1014e5a8477b40fb99520f8c07d830d0042095412986310c66002c368829d06921a9a186d277068a1a9c35b8ff681f732a4a9c80fb061a095412986350c66002c00695ec92a7378c4a98a349bc711ac23b84791abd37067778d1503aa387263ec071229231f26b8cfe91aaa0a0c7b641cf9c3238440e78cf09acf35cc80d84651acd35766ae8d7080633aec68a8e4f1dfe00c473e4db980164af26d9c0a3013a00926d5c14b232936a64a8835e9b4704b47a34d9f8002386438d8e1a9a9f071c6a7430180ee07f2118c2a90b861704266823107720404423830102a9264ea7f838d132518be47081f481eb0ecc96340f381ea03cc3174d5b8e220da242cc39305d658f435291ff0d061452398c8590e61356616c81409aaf3e2c9958f209147101c45148cf83160df44674d4f8b121b926a0c015001258d269cc24b162134c6053850f027d1f6649f87d90615153e98a854e8f530e3c3d44d2f878a0b0c1b44d2ba4720da268cc3b9077e0bbcad94cd384962de21b9ccad03e90cfe1b9833f19a5335e1ca8ada99ab05d410d453b899607d20b4d5030a7605a2669c7eb22e533063ac8cae9977179c85a4cb58136009256dc2eb15b5020e3618082995f18141f795b098930fa482092e118921d520b4c4f902d132b60b8817900491536210854c994f0344573423f8a4215f432b423d847a08fc3c94ca3878e32761d080b292af255c5274c999426065c50c4c7b927e4e0c9a545398a4214e258ec37721491cd647b937a82db179c377816d267e1cd225ec2030bf215f429084bc950b1f3c7a380ed2359131630184c495070f2c9318173075e087a003d357000d29761328754946f00048718ef10e363be251ad007206611cc6b94a1dac864eac6ac49938d3a4e024c5c4b10d0a12a22bfc57f070e36e24c1ca6b06ee29ca44ecb1d14911ebe3d7889d150a566c36188b914464ee443787cb0ede0f24753898b133614044c1498b880e3aec16a8a55148653cc8e8869d2a1609e45318ef705d63a4cb1e91fe93074df4521489d8f5e1b0c3ab8f028f5f29cc3d78a85277221cc3fa914314aa57644cd94bd2dde28d23d7ca730f5e22744c58a2d268e260a44eca730f5e221444e93b910e61fd48a194ff146d22769a393b910e61fd4a7f8a248f5f22743d78983949a260c8a147af913a2a0c1f489930bfa1b0c3b88a1d131628b43d794ef099a3a9c1e595b514ba044c1c183531d75) (ReplayFast.packedGroup 6 0x124e69b89a8883f147424f849308aa128477e8ed11a36319c8f5945e844f180c1f591f90b3230d2049c9571329008e003825f083e227427e804f012626141ed839305d60f1c29f8a8d0bba3d140c396c1004658146fb85408127024c29f8607278231c2049c39305d60f1c2fa853f151a236441e883f20f2207c04983db260a089c2ee8997030e14e401181572c0913f64bf889d083e0f1c12f8007009e263427e83db0bba14fc54689251e8a065c53684c914d113f651684fd278628c24c6c89d083e097c003804f278226141ed89258a7e2a3446c85dd1e8a20fc64c8197210224924c2c5f50dd628c24bfc89d04be001c027809312fe41e441e88d98bea14fc54688d892ff4b64a76898c812717d40498984922b0f1c4bf489d922a097a20fc25f000e013c44e83db0bea14fc03e86070bba5aac4388815083e182a44ec915171228a212fc04f04be2d4c2fb967f009e001c44e825f16a62dbc1cc83c7174e17745288bad018e4fac5794ba7974e17741cc83c7175a2bda5b7c04f113a097c5b78b52974f4f0400e4b6f98ea2dbc5d388a6975b0a4c1ed8203215a219c43788710f261f2c83982e329e655241084ba78c0e1b925b7c01d27822bda5b1c6d7218e1ca258dc7cb27f12c5e45c84188e33050c0a0809b06b5106637589aa84bf227420c825f000e1e3c1cc8a9118361c645cc4b15a82220fa589c93d16dd1dce48996e48833227412f8773000e14d49e088d50bba0f6c7a2818708322c4cb3688a7143d2c4e4538ad895b71774526c5f70ed51dce00385dd0ee623144ca425f913a001c027825f14992b1685596aa957f028465a48c1918254ba451c48703f9097e1f1878f27fa439c5998b0b0d3a0dec12f88a2937f26fc55dc90f0dd52a56452899c949b22740278a4d145e29bc29a93c1154129beab18b5094a30a4c8d896aa949b5854524c8a5137929163758a06944f1bac4fc4a17a48a1e3c5994a0585264f4a4ecc6eb1855274e0a2814100d202ba4a4c7ed210225224d8c14126de05124c4c6a30dd525462ef85d91545251e8568a12914f177c2fb96be913b181c3ac82d91d5d217e257897509511f7e28489bc800f001c5d546e385d60f2c0bb93eb099618ba0cac5dd2d56140c9b64007800e1b8c0278b190fbe17dc1cc85dd032a2b1437596ab18be21c42819073102a2ef4108860b014e4f220cac1950dd62d8a3efc04f163217dc375809313b11b8e0278b190bba52dc37145bd995a07fa0cac399078e0f8c204909902ee59f456d85c12bce04dc44a4191a5923a92003c007148a013c4628b12800f013c2de885f0fbe22746168a170bbe013c51385f70b7a0f1c305883f000e321c52340078bbe013c51385f70c1620fc840879d114e0f647a2942903220654003489d878e4f0452884c91499217e3ef8c75118a217a448c3930c021c3c624485fa7822a54ab18b1a8fbf1f7c2fb885f0126262242fc8c50fbf289c18889b08efb2544b6045bd809e181c3ac85bd0efa289c5488a508efb1f7c58d838f213e1bacb088b1522a617d43be45bd97721bbc2de47df87aa2812371cb170bee1f7a2decc2d14922ee45af86a323ea0e4434e885e867717646df41018bba36fa027c33b0b7a013c5d58d5d07c2439c08081a5033e0e6466c83c7298e081c3038f470f42368c08c8bd50836100c07e8847078a32b40ff86e3261229ba2dec89d009e0cec5d585bd2a1227542848abf0bbe224219dcc75009e227419d8947148a2e9c9e08abb2ac62eb24a3cc75149e22ac00b8ac319a22f22455c7a510e65aaa19dc04f0676274c1888a44867722ac02789471312142419d8a170a6e29424a3c599114a275a455c04f113a292418889d48fbf1bac5dc404f809e22ac4a388ab0fbe013c30283ef2ab25b7420d91ef033e3d1c07e82a9014235c46abc60507de3d1c2878c85915e10cca4484aa915731d46ab87df2782013c5678c8514be181c0bf85ab11562fd2642c04f0fbe355c7a380ed14be51046424d7197ca5aac281869b215532169e08c849aaf013c44e8bdc8fbf013c4f1804f0fbe3d1c07685092caa2b3a448cf3b20e11f7e30283ef0fbe013c44e8207212a47bc0cf8bdd07921e841e2889105e91f7e0278a5f0fbe013c567956317e91f7e3ef8c7498f31bbc56842ad912e39fcb11429d87c2230a085c10b265619b2027c20707de181414e82ad286a3d1c8f7955901fa0aa465680a11aba0f1c1cc90e703fe368c5ea87a1078a106c02786e3865e1b8c6cb404f8c0e09440278c6b14df12ac2d3441b88361e049bd47a19e8e18141f793df260241bc9bd42ad853a0ab42dec3ef09870b6c87342ad853a227430283ef29c22b84615956113ed0a7644e829d0559100e30283ef241e16f49bd42df8c0e207214ecf4701fa47bc302820708060a7416f8a7288070b7c25b88f3143e29ac54388d5148242b437787a085bf3d1c07e91ef0c0a081c6b882df053b0f1c20182eb072619e41578a6f189231e414e44039e8e03f41f786052ab247bc9c9840309864554a4642df9ae20b7c7a380fd07de1814aac8d569ae323cc25b8f4701da32166428293215a219c43887cf20e633445cc8c1b04be0f5c1554c858b322dbe57a8ad915661bbc3d096aa85bf2b84ab18c2a855b0b7c19d8b6f132a081c64286791a6e0ab25b7c3112bfe2dba69bd5631415)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c175955f07ca07ec1e390e7035232b411b4251856e1734089423785d60f1cabe83e52c0a535c82092a70c860bcc15d85cd06a907ee30393f48353082c2c741a7a91a095c8784107a7d636b4b268969038902de8dd952d00ee07148fd800d23bd0106b778f470c0e0c7ca73800f016e069ca2a860507d657cc0838cad04a206a44798237066e1c2c01e804300824d043d8953103f61bb491a85dd220a198ca80851705c2225c3ac892f09a1094618f80b728aa003c0838cad0c0e539c30283eb2be60944a48925f065e1af436f841e84a3536c00741a783d247ba084c581139650c455740b79e8e04240078107195a0b7c303831f29ce483412881a707d6088c1038759199e0b841628e250a82483c355853f0352115405b955b0b1a2e622a0c31f0c0e333c00782e10eb2539c12881a711b2559c5cc86070eb20074a48857b21e6414a16fc00f04a20b7c7a344fd81ce0312268cb75120e2dea16fc107021216f20d3c2eb034e0e54aaf92d703fe041c6564251801e536c303831f29ce003c7a38109020e32b430283eb2a0e094419786bd0dbe0b7c20fc71305c2545216fcf47083e181ca73860507d6541c2bc85a30e16157484891051a3a19a428e82de84a3181c18f94e70c0a0fac128949118d6181c18f8251003a17d40078f47083e18141f595070af21d6433685dd0c162e64a4f883e84a3003c303831f29ce08dc383825104ea333a16fc5410c1e1e2441f908105bd127e192929c816f35f47348e331e9602dc3bd4409852e32b211bd1bd046d02de7dc82b9016d07ee0bc81fb066e3c4419743378b4602940fd432192da3ea218fc3eb001e0e648738805001e4efc66c83eb003a0f1c1cc90e7040e18141938f4723de0afc15982b9030e089c9bd87031076524443086830d7e0c7c88294ea863f181c3b9800d0016003c9fe83990c0e0c8418f8ab312ba2254220851c864313dc4ff80a514ad0c7e2ef800f02f217d4306883d107e209c840873914fe1bb41978b9900822252135c3e504d6237a177c26d11bd09c64c48b3a804f5aac43985f31809003e63a800f0b2e009c007860711cd003e46a82ef004e003c22a811705ee008c1538ef504e204dc09884a5091e36846fd8efd24823b7a138c027001e0bdc01182ef09a20b548a984d11a360e8c1388ec1039a260a177c0271d5d09c677a8e550ac2156c8f840ff852e03fc25a80d5018908ee3528c6b0c761afc4c0402791aa009a0c8d2472a6204a63488572804f003c17b8023004e181c3ac82d51039009e00782f70046181c3ac82d5093e003c17b80230c0e1d6416a823b025210c401386950cc2197432d84ef018e06442528ea283230bdc011800f05aa466c1b5805f20ee0f1c00b85dd07da0bbc3a994af0e0658940ab87310f3a083c5894027825210c4013800f002e0bdc01186070eb20b548cd907700be08ec319863506d617741f682710ea652bc20480ed05820c7c03f812b255245945cc8ab3032250a41ec879714750c7e190855d096109c60948027001e005c17b80230c0e1d6416a919b20ee08ec1b583c70c020fb439f82ef01460274661827101fe4c048854271813a028c03f86070eb20b542ee81411d4609c4063848f0a4a15dc0c3831f0bee3d1430583d9107e21043ce84530426077450c431f863e32fc589431f8f3e1e94229887303ba251a0c8c19115650bbe0a1814501fe040c98080db1986442a11dc6070a1e127a094c2f70046181c3ac805f001e0b5483b919b078e005c2ee860107da009c63581290ea61b3413a82ef0a9a0c7c27e850f066e08ec55981910bee182c634883e89fb181c24fc5b11d4510260a1953105990cde16382c32a66050a11dd16524be591a0c8ca6f144904a61f6873f0e0e255a02fc6cf0e161d4a007c4bb004e0bdc01182a707da04a40c884d1124a486c300845528f20ad415d86cd0ea237ec74c800f00be193c2188ed10476235477a423b8a7e32c42ae85611dbe39548cc867f100e203c88087c1211a10ac1348e8500720cdc71283231c590646757812991aa064417083c7080e13f42f89263043e031c0948a1d003904a627e80270c02252c516820505ee008c1f6812900fe021c44a95ff05620c8c8dd86ab0476127c75b82851cf108ee4ad8eb48323235430384fd079617c4a169263043e031c3ac83cb05ee008c1f68409063a081418c80271cde252c0c88db1229e08ea0c8c94b07960bdc01183ed08120c747378027032228b656d89be83233a8c094807f051206447b541298a1204a250ec5f52d9526367c38d3f05163e8a4a5d1871295237646e86aa930b590c50e93ab1d9a32aa4bfd12924cd25c6231902092af39cca5749258c0e14744ff8eea91b33f045388d4a91a301047bb489d80ee47ea138cc9104e10b7e9ac8b8a804f0b7c013853f09a10b7e303875923de009c29f82f700460fac10382df1e8e041c08482b3078e442c33c9392903f1c0c9ec42df804e14fc16f46038c0a55922a0c971139d009e17b80232dde007401383c7024e235427ec94b09fa57fa20fc2c72a265272113c079083501f614b92ba804f009c17b96ef0045009e11382f700460074303853511a2009c1f59441097657fc3ac8eeb083e163453a807d07a229b220fc603099a30d477a80010abe3b7c33d841e844f0bdc011801d0c0e1d6411344fd8a12) (ReplayFast.packedGroup 6 0x41ac1148213018e356408b82a712d60012108c21107ef003c2c68bf48423177c1ea85f716e63d14305836b030e20fc3ce929b04210cde19d8af50b1a06941fb833686ab0f4c58c433b834a0cec0d28355082f0694550433b801e2c9a05ec579017a24e40d28b390bee182c41f879d0676105cacc8c2a882f003c5ee433b95c202f62bc833b017a0fde1ea85f707ee0e0c5b943f79b7e176457a43bf87d20da205ec0bd06750d5618f8b50817b06942bc8355017a3334307831f16ae140c2d18b4486ab069455180bd17a2192455285a315390cee2bc833b07aa17dc0d2872d066d0cee0d2800f16520cec5e886491656168c591433b90921fd41fd838d16010cde0078ad106762a5a189c183041248b2185cc8b18490bce1628ad8846f14244f141a5861608dcb6e81a5003a17d430382f30bba244c37f430b8616003c5fa41a5846e47bc0cf8f47108e05d41f786052ab20ebcb3e81a51ab90c2e303823705e6536cb6e830b0f420d5400e91ef07de1814103800f29be0c4c1e4967d078a05341ac888e86270cdc18943558c0e0c2c11b91ef033e3d1c423817507de1814aac83af2cfa330219bc57b0bea176419b88db128a420a19bc57b0bea16dc5e14313809e27dc4eb95e313dd0c2e2ec8607046e0bcc8f781871e8e5b74b77801d0bea15ec18586c30a36244c304883d104e29fc381937b057e0a740f590348617181ca73870314fe20ac4208bd085e747bc0cf83ef0c0a5564b6e8207045e17c444494c909b6175487a93e329cd06963a294d5020a17042e581a5033e0ebc0e88cd50049097e1c192a4846f08dc12f82f30616007466c8c2a8617003c11b825f05e6105c4f289f919b2202c00e42f384be08dc0078a0b05e6177c952838317e90b7e1c183fb12521fb212fc25f06260c2c16f831fab321e7441f858d066d0c2e18982371e8e0c7c1854337929a195a18fc0ed0a125952185c31f2b321e7c3ce87d70fda0e0c1fb83a706150c7e00789e28627097c66c8ae105e708dc4d482f30a120e0c1fd87f3102a2502179c00f159d097e11b825f003a2c545e8425f8bb208dc6aa825f00390b7e0078cd917b908ee1c39374846f5b7411b8c4f2dde08ea11bd6ef009e57047a380ed2dde013ca6d8237158508ee02794db0b0608ec60d42c58b0608ea138c509282d097e12f85f5282d097e28489a884a305940fd423b86e2216a11bd36b10ce1f3c56c83d7140a2aca0fdc57b12e506a69bd931511c5069e17283710fb105c6b77804e825303ecb2e911b01d104260bc80a503fd020e32d823a806303fc38c810306b64eb4012400f85ee003c12f858305ee1774007825f0bea1daa013c38d2161003e007802702ee181c01893bf122e020a03ec3950dc50106a7f8b08804f003c020807d004e26fc9df827116a2003c9ac86eb10e617d441c87f5142d041e2f98848804f2b6c01380410b1a2d42013c93d0bba003c0138c6f277e1a64b104027801e1e3c01893bf004e0f642fb90b313b101f608b8031806204a42c68a0a806304a42bc807d00620104007860702e20f2c0bb8109035207ec1cc83df213236b4b3e888d11c210342e185c1239a00f40838057077e069c169956f0e7e244c28d8fde83f717dc4ec41a9801e05dc4648dad2cfa581c063825082e3204409480412cb622aca1d412980fa00c402088a502e204a400781771b5a59f44b486c3007a02b477784a112263b920b8c8a50bba05c42fb860b107e17dc857841882e301045244129944e17dc4db410982ee0f2c175839511c104063778ae280fb010403e8109020223941ea85f70062003cb0c83f90fd641e411480ed18de46f4220959329822912084c109020201f400796eb1b5a234a084c10107e2010403e800f1b5a0b1203ec031001e0404094810918de46f41ea85f70bba1064b0c8b17088229141fc87eb0fda41e43ce8229042603b4063807c8253040408488331279042608080410bba0fc4084838d02e1040608083f10082287400e800f046e1e3c5814031801e00c41ca839906d60104094857903f605dc84c8dad03ee175c0c382c505be06a45f387a685bf17dc5d242c5ac0e232497a88e483f707ec2fb8129001e00c41cc836b13b217dc2bc944d174a1fb40c3879d03ee055c836893c83f704a4007803107320dac02085dd02e3596c46492a511c904a6094800f00620e641b581708253003c018839906d601040fd93eb1b5a031c09489b7166e094627f85ba83f7003c018839900820dac0fd86a3046f010409441fb92a2182c42487f507f658fc4db41a98b1a301a0b8c5dd0bee27642fb83d50b6904a64a483fa8213163458640b7a48e04a48fd405f85d6557c0d48cac8063003c01881ff02ee05e40b881fd008207ec1e3810905be0fb405b860100be06b48fd8894816f071405b80771a51042642c800f0f1e00742fa82eb2abe06a465685432612561c01882372c2e444c25689850212181c4ff851d06423ad2018c2c50082003c30380311b5a05dc9f589692c9a07d40e285610b460004355851f13fa23e2018c1fb078e0f7c00790e7058a010416f80310c02017c2d1889523f61aac15881ad237607d4a3883228063003c30385a708aa0bcc0bc81e504a23cfc73891ff240a00c2128d1bb2a5a52e418982bb29220942179c1f5016e03ecb1742dfa30e2acc29b8b98858b)) (q (ReplayFast.packedGroup 6 0x13ac0ca81270ee22b3a0b8c00f0156278a0acc0ab02b2003c4088b2682b3003c11b8212824f3d1c2f8822d23dd02ae09380ab02e1049e0b88159003e202c00e81272b02287a0b8c159099205c20acc41f02e214240ac85f7094105662ee815882e3007c4ca40938126071c0ca802306224f040b8804f159e16644538b2682e313440b88093032a0c449e0850323de3d1c57b81b30b320e2442a94010de21c0c436937b0eda31cc39988af0d362ba2281c4d10126065418893c109ff202455044d1a97e024a0b8c311012606549e090fd0b0a05c4559431181260c4402780ab0622024c02784c9832a202c00e81d1297e26a2188c4c90126071c0118311118a26ca264c093083f107c055c5090155107ea008871102a247c4de40ab815650020b8d4010de221fa049c093009e007c007860702e2049c2d586fd151a1bc477841718992007c049804f083e287c10081712d560a4c433934d15125104535441f803e287c3b889948127007c25084c907b61774275841f09a214d450f93c12bfe024c47e44eb803e13860078a5e89a3007cae08a868993007c52744a1803e28ba20fc01f10162a2220ac0930829106607889e2882f01ac0de43f9a3724cbc10d43f781f62482162c1a1218505c60b8801f07ee0b1453543f78a7e47bc1138f4701fa17742fa837f003e06c415786ff0a0629ec6d98d56874f1d3c294437f803e31d21b9c73f0ae10cee39f893280bf0e5402f433787ca5052184c3c710b10c1e2f1853885e7178c9ce42df87c23072077c01301dd0a0e1eb8a0484e31794aa941278792049a137c57912a507461e4826e80330064a6341a5800e2eba011c2f7004506560e38c7481df006c0e840918882422401240839fc63c0200fc00f003e020c0d2881106762ca2041c0831416007e54881a5003e020c0ca800f0dde1764b55886d0fae21bc3e580ef164e0a0c37e850904e2168c2c68091206e41440ab86c309c248ba138c01d2c7217d41384283a7e226ba0caca910106069400781950506570455042838ee22a5a0cac99d136623940b287df012103be077858d114902463b2809081df020c0d280ef152226e2077c00f0106163400f8283034a03bc2fb819481df0f244d981950b7213244b789bb02ae03ba141c58d034a003c16f8a9105050b7e16f85d901060694408850511662a5216fc083034a2aea141c2df164509463da818284234cbc73f81fe83f703ec0fa4107914607fa041c107010647445cc40838b1a020a083c3f70107003c00f81070dfa069404193c107921b0c10886f1280221b4437876d0ede474412885f703f6224c82885a3170d094658684c9161108462ee800f034a1cec437876f15b62c045ae8b2483f71a6c281872911761b52041c5dd034a003c0fd940110e22054491800f034a07ec19d81a5001e041c00f81fb06125004438907310da20843eb86f10bba0f8c12882df014e168c9f38de1269205942dc80c704224fbcb358425161213dc258808309dd0946a00886d0eda2084378869b09d60e1c54981950b7237820fdc5dd149a2c9a083c1fb0bee224c08341fb83f6041c0d288930bea0cda0fdc107034a003c0fd85f7112507ee59585f51125041e00f82512782003c141810717e247445ca4107803e4f0400782f3020e47445c94107803e4f0408383072c620e5c0fd81572cfa04dc29d4307a3a22dda179c5f7278217745f796ab032a219c4368be3104e208405385390aa2055c5e9967d072e14ea141c01f04a24f040d28b4884a3003c2ee81a5060e09442fb82830d5e182a141caf515ee069400f800f060e094437e82f3072e1bcc1b986f30406003c1bf8aa9280207ec1ed829310e61f9c17e828286ff0e1c125869d1e664cac7f5437385aa003c55983870496501a128c2510677474458642518612094419bd1d1161d0c268e88a92860f177459385f72d7e2b3a16fca9d2b822d1200fc01f001e181c37e88ef0eb23c2a083c6f306e21b6205ec6f32b9d007e05e94c1017a06940078b27277221cc3fa801f161502f600781a5017a041c2fb90a90dd62fba083cb251696041c43687d716121bdc125837f06120e9cb6b422986fe0c1a083d3b922de231c59240bd834a02f408386a306e5041e11488b5020d097e258898b0d49041e11485f7017a003c08390a9126a2792114c1a5001e0b7c5934213921e317a05ec0bd034a1a8c4ec42118dee4dac8c1853c817b02f465e83b5122e05bcaea80dd042217dc1ea85dd042608a427b91328423069405e85dd197a0ed448b816f02ae575406e8211001e2d4459386f706aa584a108c1a518ba34c411484f71686003cb558871102a08442c58e8b0b7225bc5934229a57632d409f421184222c3205ec0bd0452003c5ee95c1185508a605e8ae084231a7c56240bd817a08441ea85f7042703b4a674211842206940078b2721ae003c0d295cb164d084620b85f7017a03b483e40bd817a084411481a50d46084a114cae1042302f4114825f001e084212fc1a5001e177c4de825f164d08a620b88b51351084e42189f6842320cc1ea83f90fda282cae289e282b3261c30640bd817a30ac2c680bd185602f449c800f034a2ce42fb860b107e1e740ac959917b9058e3558eec82b32b8405ec0bd06760cdc108831f0bbe0f542fb94bd0fd61fb4acb967720f21e7427b816302b2) (q (ReplayFast.packedGroup 6 0x29425188cb0916125c73f86c30dfa19bc3b1839d11321dd409081258e7e0a6c21040e58126007405580e501da16842fd85ef28120654092811107da078c477821505b90d16378898e85bb1bf4429836b07f61fb484086f1083e0f5478c85b32165078e0558093003a16842fd85ef01ca065408883ed024a1bf4a0481e3042b4b0c79291bf12f1078e049801d0b420b720cac093003a02ac20c80ab01ca57c4049801d0bf6232c8d3924d0bde04441f686fd040a065426381ad035e078c89791630ace1d54a3c87d31d562254179419581560394af88093003a17ec46591a7249a16842f786fd040a06540d681e3225e28fc090419581560394049801d0bf6232c2f7949b0766168408881fd032a0e720d2cea30e423a920cac3ed12f61c3c3dd40e58126007405580e50bf6232c3558093003a02ac2d080e52baa06940ca81ad03fa08541ce42dd9a2e3be423e8ef0842b024c00e80ab0b420394aea81a5032a06b40fe85fb11961bf42f783e90e1e15cc17084c3224a34aa072c0ab012600742f794090a32024c00e80e5098e06bc1ce8093003a039426381af015616842fd85ef281218940ff8175102608541708344842b1bf410282150f3202ec1b686e907da0b7475193d709a20bcc39287170e7a18e469d44d19f221c7c7e444c7815617bc049801d281212242d081fd0ae61c3c1ce44c387f229e47558d1f05e510662f784188243130c26340e58dfa024c00e80ab0b4203940d7839d10a503960558093003a16842f781a5281207dc0fe817501ca4c941da812107390d16afa84d082431c3c090942b15950396049801d015616840fe81f702ea085407280bb068a0e72268c6fd0d86462c7e24345840a024c00e80ab0b4217ec2f7862503ee0db437e81fd068a0fe41708d1f05e63be47e4871b1f69131e5558cdd1fd61c7c82f44c38dda20dc66e904d0e4a3fb220cc519281106562f884db004a065410f4373835e250a1b6c7430e1e4f72137cd3504de0db451a846f20150db623d9004863f34ec7c4811f1b6d0c16300837285e71bbc3788b6c834b05bc0d181f682db3efc0b68fb482e32ef45d482f3176105b67ce8d49060a3e92090c70f098e1462055c0ab29ea001c4f386f1012600744b189f313f605c450485e706d902aea7a800713ce276c4fd8a1107a61fa2049c0070126503c66b90990bae048400389f314222744382857d0dde0dec9cb409381561aa40b6809303490c1e2d28918812702ac0498889060e17f4465831f08322c9a20fd35916511066a5e87f10ede54145f2431f860e278a0d2c30717b905b60d283070156024c361831f083221f437e841f164e4d9c1938175249a031c0b68bf717a505b65fa816d17c9107e1ea841f1d963bfc29890b2883f0f543bb8bee883327844ef93b9109e540a18fc9dd17b622f45ec41a5815616941838bdd060e278c37e86c31dde3bfc2be8725034a2fba183c3070d5202aa183c6fd2c6d08ae0038bf8834b033c53b93b882e3001caec888913820f5418f40ab800e576450740938156024c0b8940f175505c604986a9012614fc20f8093281e02ac0d2822b02e22c9a0c2c57d030a4d62115c093281e02ac5ee41a58126503c05589b305ba1bf48c581110832382a0c2d183060d024e00380ab0126069427089da812702ac04983ef030a130c268418581263d1c0c28dad16ce4faa0c2c007012602aca6d8bd718121c14b4f8bfc8127001c0558093030a2ff45ac8a11184236b40788c4b045614043d5876f26fa2e82270c007024106160038093015608140c283c917fa05dc33c958727d60a4437695de830b001c04980ab030a0484264c007142106160038be1000e279c0b88b2c812702ac0c280ab06fe024c26444d1800e279cab8829327fe54acaba8bf28993001c4fd8be105261bbc93d437f87a652820c2c37f000e04844e0818513e50dfe0038bd7030a2cb2093c3b1293502ae29f80ab083e049c109c0071799049e09383d306fd049e05582f7040a536c8f783ef033e084ca7a8127079212843d086c3078a57a43828f008943001c60f4213800e536c4fd89f30e0a049c1b88213276e284220fd1ef033e0fbc7a385ef0bfe0814a3e80c10baa4f8c447852886ab1db42c395168157107c0558b5106aa1fa220fd0bf01550dfe00395d9063f0e0cb6b8a108623001c66940ab81561aa418891d116bd0c4605586a9167202ac354831101e20bdc47786fd05ba4e22188c0ab06221aa44ea431181561aa405589f90bc64344188886f02ae1f2c92680c7277502ae11b80aa862314842be896e846f001caec422d8afa0c1a109c00721a24dac2f38c4a8157001c3788a1126d615f4055886c82e317e4a8640ab8eda22c44e8409385b658c2027c007185d008e1d884cc801f16ac70c4007801e001a00fcb371536563c4db4007800e02ac0b8801f0156008c27082371221008e055809317b9001e055801f0046013c59380ab000e084c00f8023045a17dc384422d803e297a109c0ab0126007c0118bdc832b0ed495d415987da1c3c697897a815702ac049860710aa1c0ca7380ab28020e2443987f51012024c1fd8b388157500443987f52b96007c5398093801e02ac0ac809302e35bbc00f84e1118a2c9a0acc0ab06fe024c9e096ef003e0564a5f84fe82b3287c18f8a868157056400780ab02e2) (ReplayFast.packedGroup 6 0x10041088895013e1ccc796866e829b05341ac948f03ed0866108810b0e660322017c237005d083e2f1858282ef13843b88173a3a216120adc7710aed0416104890906ae1f1a017c21302b60b542ae8105005e05dc202820f23a20e442db81730a71083e2ae837b0d5d05de16a815b0aba041416a93db070e16da0adc2d50aba056c8e885b682b70b54017810502b60cbc376855d078e150c357873710da21bc3b6876f0d3a1cac36b87030e0a1b1c12e415b85aa086429c802f020a0f1c0ab817702f2017c2c084c90d5e08042f2815b06560b8c856886710e241cc10783270b761bbc1ec829f1e65056e16a82190a7200bc082855d02b60f7c24f829705620a64656917b2ce64954129425d8ea6283210cc2d501c215720b9c05f0a85041616a8407046e15741ef869d1dfa552c32d8f02805f0b5401782370aba0dac08283990a72038663084c8805f08dc07082d50b6e157499e8e7f265e4cac9ea827f2cc20ac40178ff51c720c0c833402f995210140b9802f03ea14e2070c24905aa0f7c07084e1195208642c084c90bc61cec43787cb054a0a840638291064659f210cc2d509c215740709309049242b443787cb0ede0a94af580c70cb213bc27b937c8327081c159954104cd0386270866705aa519c07093e9001215740ad95f104b903861ef83c718ae1d7410c8c830cce092416a820701c2087ca3394651ce6064c33c82e3053a15742c086af215a219c43787db0f960a841d491ef26f6061c381837b06810a763cd91ef0c0a4dec389906f0ac2070c2d8425d87be038410f8e7305a619e48fd4233a52a087e318885683a331fc62d81c9191104162db91d10ab9004600881d107ea1b0c08284b7012e06d637486fd1f89041608283f50022074426494410d5e3364384855d06f231820b9c2bd080e3a9a082c01107ea074436181170a36375c772401187c2004400e8093020a05cc8f794572b2105ce0b98105002200740498f4723de01c41598233038105ce08283e107920a740b981b483b315f430541b5843e07642e0955882e7097402281b502e60ffa0dac1b504bb0414008801d012648bc40185f121d106d6008801d012601148d491ee820b47bc7a38011003a024c0d881b5105a1c241fa81052cfa473412e42bd9d7634540e98e1c84bb16ac0e183930ea104160da8011003a024c0d8882d0e120fd41e487510e9e0af2008c3e1079200443b2825d043e1704ab284cd026a0a741a395cc80233d1c008810501b2034c42387c3046500461f083c90432087c2e09565099a03f40088175272509761f083f50792205c3b28219043e170484a9565099a03f412e82bd007e025c0a2476581b2034c46641d98432087c8a381d88ea316ac6a786e9104908ce1f083c9040a08cc1f083c90b821ed4917474f817e4b7a3a2c60f278e141239ed3b90bb91ce60f388828e67128ca41449d893a3cda398c4710fee20bc2ce472d9dda151c76b42ef87ca1c44177472987ea130a38cc5fd2325001e00395c2812f001c04b470b800e5312384c0070f5d1bfe0038ca68dd7001cb5046e9800e55c2371c0072bc91b6600394ca8dab001ca5246cf800e534a35fc007292d1abe00389f28d47001c58f469f800e2952285c0070a1519760038c468cb3001c504459d800e167232bc00718a919260038bb48c73001c5eb460f800e304a306c0071895182e0038a8e8c13001c6194607800e31022fbc00715fd17d60038c4c8be7001c5a345df800e2a9a2eec007169d17660038b348b9b001c59645bd800e2cfa2ddc007138116e60038c288b6f001c4f345b5800e298a2d9c00717f916c60038a228b4f001c52145a3800e2e8a2ccc00716e1165e0038b108b1f001c5bc458d800e2e122c5c00715cd16160038ad48b07001c57e4581800e26b22bdc007174115de0038ab88ae3001c5cb455d800e27422adc007171d15360038af88a83001c628453d800e2e7229dc007141d14e6003899a8a6f001c5e34535800e2b22298c0071515147e0038b548a2f001c61f4509800e280a282c00717d5140e0038bc089ff248421b44eb80f201ac25544db9a36072471144d19a36220477a44c78b5a18a2261c5ef213202aa210c6fd201d107e385951a8833167c2fd876686db03f411383ef03620abc6d98c84859f39cc1674355a68e4f3217cc0cb019e2ac210ac3ed2635078e2f79262835317b43f1416984060be205ec007017a05a45ff8aff0706434c43987f5289a45cc5ad96ef179d05a605e81690352436434c8b2a83532b4c85f8aa4817b02f40f181a921b2001c85f8aa68353001c596869915a902f605e8169a6ce4d1c8f787a1033e0f347a383ef040e0f14af481a8817b05a486c8169070617f405e88cb217e2a7432c8345042902f60b48355153e2a8c2f0857d06da169454e80bd2a061dbc4114355a17e05a62fe8acf02d217b428888cb0c4615e434c8b2916460d149ac869b17da21b44378355164105a634c8b25165203442be836d0b4a05a4591436d8d861bf41a2905086ab1db43b783e916c50b7603a87808537391c4458000842b0d5443641e3adde33020cac3d52941049e2898dcc81cb024c00e9437024e50d2055c093003a5b74049801d015616842f7940901ca078c0ca839d0d561bf442941e392f646cc3b1419581ca02ac049801d0b4217ec2f786252812)))) (q (q (ReplayFast.packedGroup 6 0x13c28f88850cb9101637f85b887ff47bc0388f4686230c4431c40c381860f121b0c09b0e710b561ff840506c210346b441738eae00c616a80b307be103c1d98173006255ea1a3cb0102ca2a4a018c511232600c431485c903d607c40aa424ba25244aa0e7c18d031e2cca0dac1cf1662305a0b9c3df05aa097408cc2d502321d5c75741078b4a12e4053810702850466a3582d502320e5c125817282330b540da946b0dfa04620dad46b04560b541ef836b118606d41c3857721a621b4410870f0b4624fc2bd42d185a20e241c385a685a316641c885b4853b15e48b6424b841a0a7434e8ea51a0a3a9a0dad46b068e06d41cb836b284e13142d385b50c16092c16844c5a8d60d1c1b581b5284e1ba484b887120e613143fd88770b65131610694e90d3a13ca0dad42728d605ce0b982d527821b0c0da417382e615da1a3c2d501660d1c3ab91d10a7913068e88596868f0b54059875728d608aa186c577117215c214ec5a70aee52fc2cc429187ca34aa109d2810c49083e378850482f7057c2d941678a5a1cc208cc6e91f21006608c804f00320f4cb68854d02ce005c0bd85e30bce18320bdc1671a72083c0bd82910941083e14e85b082f700641e98119199e1b1c0bd873b150a219a0bdc16702f6083a00cc1672dde006429a8d39002e1a7c29b85e7052205ec3244019ada25bbc0b381190d7e006436c90b082cf0464b778ccf18e6025c0b341198022153410981190941084eb7782131e8e03b4aee87cf050614f208cc1192dde084a08cd0ad10de1f2c10394f304923d1c1a38097023214f41c9867906121acc1864347a9b614c47a391ef20ee426c115834707123a6a25cc0a70a26051225bcadf15c62b7434e965e88bf3fc47ed86d31fd1108635a84f0881b10142308d78880b0ffc1b0847708be35aa1b0c47b08f225c2132c26506c10ffe6b3901b08fa119c80e43f588c6142a1e4c48f25950ebe2e19120873f0e3c475437986620bac1d1436d80aa10ea1afc3e914b90d5e288877886470c8c3c48ca1216d0d06b0787ec83ab3f447ed84c11b8d073e598818b1699072e1ea94f08393073c0e581c903aa392a0e5cd11039633e2040c5e301010cfea508c4286471e24191846f08ae35aa191cd5f08c63ff2181cce1255a18fa180c6eb2bb50abe35582ae85bf02f447742bd8b8a4b42158c8e928110abe3ac86eb1df90a86a07829d802e1c2214cc75722a5086e1e5932503c63d1c24391ee835306a4b3a8d428353529c23984671f2505c6ae981711f4211f47d1417188ce11a47d8416d8a2e06cc611816d0a2e17fc1f7955923de05c453d819f04320ebc9264171835205b428b817107a606cc10d8a67143629f4377956a8437145c0d4817123de061c7a380ed2dba0f4c14c85e304361bbc58e8c108533303c19f8b8a84370f4c5f686ef0bc642941c68b74835305b428b9367288206a4384416d8a2e3d1c07e85ff07de55643d691ef268e081c0e3829d288206c42a782af054217bc43c83af053221f42d685290dfa086c95585d5007e2f5447b84b926f618cc8d2835321de588c5b5816c8543145c0b883d315d20e3cb4e429d981a145c0b885ff07de556445b87ed21020a8414e85ef150642ea150c3750a2e05c41e9969c853b22dc3f6908126b22baa148c3d106ea42d210cc4470bfe17bc3298175108e4d420d9c1b3043109c634d869d17190976b6a8c9c8433337c81d93470eae509c10c8caf0ac251048d1813519460b7a0d9c01119be40ec9a382070a261d5c2099427279a53f4ac28caf036631cc98088610e1204c433c835302fe0af210cc757268e06cc6578bd5098d06ce9a3909b04cd05c69a38bc904ba05c40d994fd0d864d1c10c8709002240ec14e827105222f1214ecac70523509c2ca856120a509c60af85e884bb4d1c0d994fd02e20864384853f133e09745d542678826493ca13425d8826509c48a924e83671d5c0b8c25d04ce0a4410c827102e24d1c5df81a9178a109c529859323de061c2ff83ef2ab216b4a1c8ac70dde17bc541887d084105c6148826704e208649a3944102e2291c525859106ee4d64377869b267505c6a20829104ce09c48f7818704324d1ca1c817115822af42c9869b06ea56520b8c5ff268e0fbca208f4701fa13148f781b30f5a55642f784b7075e19541cf821b02ae013401f889b02e109c610c93470a2609c402a85ed0bde1c24ab18ac284e308649a38a53071e31845b2426784324d1c527899f04ce4d643778bab10da21e44108271158506a62d681a885330f9c94885ff099a510428881a906da16b2148d347176d09fe1e886ba84cf2edc5f68bb28433086412ed347179108669a396dd26ce32bc3ab8bb717662fb45e5414d82be1c22083c12b020d042ea98830123f5032620982b505761d5c2fe83df2636053410c85ed060e189435580c9072e09740f9949104aa3322064c5fd0eae17b431283070d560f7c98d840d076603241af81e90215086608b814d08260ad415f82bb0eae1aa41ef931b01ce08642d285190d5621342e3825d081a0ecc064835f03d2339a064d49104aa032210cc14d08260ad415d87570bfa0f7c98d91a30c4a171c10c825d88020e5c1e286e723d1053620986cd056a0aec2fe83df0eae4c6c08b91530b4228cc38386fd234618942e185c70bda1b0c28c814d078a) (ReplayFast.packedGroup 6 0x161c32b40b7846e14ec2cc8399012e39fc04d80a70a7a079c0f980b70d561bf437482408b3308dc29d80a7055d164e37e850b8dd23aaa22ac4550a1511ce22a859c885b1154216442b88aa10aa222c4550889110e22a8442804f11cc013447588ea009a238c471004d022e04580268b23164401345078a0e009a237c46f004d11b6236802688f311e401345878b0e009a234c469004d119e233802688cb1194013446388c6009a230c461004d117622e802688b7116c013445988b2009a22bc457004d11f623e802688f711ec013447788ee009a28fc6a1004d0bf617e8f8a859344a416444c78022147a1fac393098d0ac62d082b084cb0fa41324221802253d20b4c22102d1047608e83f4870b071c1c2421982de086205ec3f10179163e0f28daa8b0b045c3944571822e02aa176c56705d906ce0d98018883f180420f44bd8bc212f21d5c009075506a62f7924d007e218a0b8c027035202140b8446b88d6009a2b0c6d50f46156e9dc93590c19150e2c980268a73344c771811d1be913062ef87710a7642b426085cd078e21bc3e5811907260bac35194f3049208ecb62832a85370a6cb2045178a1e143429d45098d721752078cb0b01e22d82109c5fb0425141636182f91b39022604480268a071b0c2db8d9c89f313e47dd436da22e0db227ccfab0da63f0a03dc69300f617ec88940cf8b72033a27ac38f13e912c6013869b1df906f6035953b252e06f2257c1ff03861c22255c0270ada43bc4c2449d804e1aac4c2442783ee16aa1b4c5d10b9e15a42b2836887b3029c35583d3ad4a009a1d6c00d002a02ba1cfc69b004d05b60b68ea4870f03040a0437b8d261a1c10743238036005408a426f84de12c40134311804e1aac137430189f2009a17ec2fd1f110bfe34e83911fdd0bf63698f8e85ab009c49b8ed0859349cc93382c885a3127421e80dd02890aae1558391071a0dec53242ab873e3482152c8ff120100160a48033000902360468026853f12bc16a8026841f12ac1918026840326140134177884e009a0b4d0f50155056e27081690b9a056c2c280cb02ed056e2d9815b04f2178c100963106f60c42100c02f05260f6c07882ab0fa21ba48b44169870e056e0b484e102b505a608b81690b1e0dc4264859882d31384a6d82d082b716640ad83710621056e2cb859905a2056c0b4802f2c6105de0bb85eb0b320bfc9e790d282ef08340bb40f98b36009e01380f9184505b675086d31d5103e610780f915d208040b684f4848f1574384420f8a2e1d5c1078517122a091c0188266848f145c10785fb2326566a107c16d14f603e4574820119a24ac450042018f4a21cc07c90ad15d105b6100940502da1bf49b88f0a84030c040b6c2010eae03e45748cd9054a14e40b68607215a14ec433886f01961f6c3e593bb054600bc1d483ad1a6647bc2828187048d0806152853901f22ba43ab85f307b242b43b894fb10ce21b428490790fae150c303820107324efc28188c10ab5080629c80f915d20804282820f0e8a0b9414f42a58eae03e45748201215a1dc4a6d886710de14244af85f30f9604640ab850307b60a4ca79879304920bf411d850481f303e43548516852b48dc01742298722318207ccc23004f009c1e980f8804f2eec01383d501f3528461d402781f20a5428b82a515d2176cb688b4107a2144401385e9045228aa152c517054a21cc3fa83fb07060e3c1508b22854b4ee485c8b41002e2c8a14ac51701f20fc44dc85710ac103e628b934701f22ba428b821b07e202ac84e90bc81f3145c9a387710a2e5b4485883d1071e14e49b38990805b0a94151802d052a03e43b045e9a81216842e185ed12622d022e4c5e920c2172483445e98bd21c5439090588bd3418c38b904e8b931c6c82b45bb9c7638f438a8e36819f26840678acc8b73032ca3f45b79e5e31944dd45b5819e032c57845b1a25a004c00a88ac8b570724384417b8b961892003c0070b6216d40b2860a800f001c0bd85848b07064c15992df272516063ab89148af7151c76d454f86fa4e62013c53902da009c1ea86992166178c57540278a9e15ec66b8a9d004e2c1a2bdcb23168a178c1c193368ae3045c26187711539153e2a78561945615843f690810e76178c5a24561a5122c1a114c229153a1e34856422999961fb43e487d521024ee45a08917002e055c5918229160d153e34c854f0ac21dfc1ea87eb0fda41e48408cc527722bb461c801721462fa22b0c3d514360a848518a5a8a9f0074a688a7a8a73153c29c8c008a9f153c605860f0d5222e456b454f8c1e153c2aec5ed0a2221322a7c5391802183c2a786a915ad153e3b889ea8a732dd4a7f87ed21024d6460745358bf60ebc02b44f5841a13d4853451b8a3618041a7807714f2107c8fd451ba4e6452c29a84af0a3614e22a1d2d90be514e61a78077044a448c9eb80010a6e181c382860e8a6f0fb49da4535869e079cb5793d1037e5bbca54451ba2960d3c22a863705a91326270853a898f0bac1ee877c85f7060c0fb423b878e1f92070c581047614e42ae839101c108ee30290950d5e336450683e1047616dc1e38d33005e0f5c153820704021e841498741215908ee38290d30de221b43b6823b0ab9093612686f505f513160e38deb1be637b46fa81ed02ce377a083c513020d103e2d081f6881b)) (q (ReplayFast.packedGroup 6 0x6cc3548a1f215a1d5c3548a1f019621bc3c38cdf01da1c2403e85070246022c52041b3848e1d5c20a40e18a2231f40a1407d836603842f685ff00f90386008823701c112862a38ee0882b1c242f685fd0c4e143420a87090bda17f4312821519c212f43138cb1098200740df84a11ca913062ab9163099e12b225ec5fd0e1217b431291530b5912b605883d6894329ac0cb8a2e88e7123c2468d1c88a30ec4919440d9d46151474f440589c215c21faceb31d6a118c68443db88e2342a1ebc6ab05c50dfe355859a8657585c09043298002548c38f871d1dd9024e049801c861b187c6c242e99dc611d476242e385c6342c689845b1a190b9e2cd804d117d0b8e1718ec908ba3b5a171c46908ea3b0a157c7ff106211ca151c111021e01c481d429d90321152149c00908750a0e965922b0285092601787570492566a12cc39f0dad09366c0903f08c640b2124c55d005d08f60af81848447597409f41e7a95a1d6c2784199a61239743ae910282ab17bc0499379003903ce2a1808d0f2d025e28381e680fb1434313404f816e3a6a019c081144100be04b8033009e0e5403e802f07e206643618759061a0e347fa404f805e15040cc855b10e61fd400c870907e21b64a2682290b2d00be0cc86c31952006404b803305d615042f1873b10da21bc43888210f96013c03e8395005e53cc9dd8249080a0f1c1ee80f3047655dc0ab86ed0f1e055411685f482ab178c9fc85770bee12f4434402f83320064017840c809f06642a086c3009e00bc11e404f833215042f1873b10de1f2c00c809700660bac15394f3277609240278405078e0e4c079823b061a35041ed93c507ea1b1c4bd8dc4809f025c1e581990a82178c39d886f0f9653cc12482a70e1221b4410803305d6013c1c9823b0656055c376941d02aa08a42d140338066088c12680190b790936111824d00321c2a126c5410bc6006436a90b484831a2c228422383321b0c0198541044608f62c687590dde1a74833959d20b9088e0cc82230d9e1582019c199005e006401980f3898e1cf42ee85df163621ba019c5410a7a00bc14985e30e7621bc3e582a329e600cc10183db10ce1e4c3e7823d049a4f1436486cb09420a0c17382e901e5066612082590332006414e83d707b6176426085bc853b06642a085e304821cec149887120e6219c12c80190dc6025c3c982e3009e0a74157857719a2169a157c0970482066412c85410bc61cec433804f00321b8c149879305c60a741148530853b0f1c2f1873b10de1f2c9dd80c729e609243b782a707320ca41958179078e045c1f191dd19520f1414e84ef09ee145c37586dc853b47543348d310df20a3632193de84b306641bf8540833309042a085e3005e096400c81990b7a0e3499b42598a82178ca5b825883eb07d40fb836b05390966017804e8483005c04b41ed8602079e1cf86dc833316342cb86990aed05ae256859a82ab0b64448809682032b8c0bb857915c6178c2908ae302021a5a05bc0b700c60524104809f014a0e641cb81e703e607b40aa83e30826509c3ab8139044a47a4a48920f0a4e1b9c98a825908820a5c1e2840112cd055605b80630292029c1cc839703ce07cc2099427234604e434491b3003a44e417982ae8293018c05b81e703e600c409cc413234659648d985c32b4100c603180b703e600c42f69658806302dc031813902920e5c8f484130eae00c498a4149816e509c031413980c602dc3ab81f326e602da078c6c30dfa0bcc8284063816e079c0f981ed0272018c96a8155048253da031c1390a9a03c40f381f303da0dac0e3839f1c363bb47268149073e01fc2968b3b161a53fc3f887ef1d4a1f143b682d9051e0a34153806302d6161c0cc416b80c605243c887950f161efc0b5872b067a19f2296c52f0a5a3be4b548ec88a0723a49bc413983ce47bc05380f1027202dc0f985fd0ece140a104c20b04121102281c0e70a05153607880b703ce07cc35580a70922128c1d795a1003a0a6c9079235072a4d9c1a282af9de215ec72840f181e2153405b81f3055e25542f686230bfa02da157c59d0a9a03c415789548b3b03c4a2c859c81e303c42a686aa81e303c42a681f32596166a078c54d016e079c0f9836101e22554a2c82af0b3b0b8475340f183e6079c05b854d06c21aac2cd844f01e20abc09e84c5833a3a9a078c54d03e61aac2cd844f224a01bc946853f04460dac86f8d89098a107c078459b8b363b5c77684591d9103c616c955522ca03c44e1459b8b3611942388ec28b373b5422d8ec68a9b029c09c80b703e617f43b3859b0a9a1a644fb459b816e07cc2fe8767027216742cd81f3016e04e434c859d8bfa1d9c57083d50eee2bba2cdd58f1849162eb088a068a9b269c1dcc88513490d862fd83af125a0ac20bdc5c502f50abe05b81f306ad04e605b84c303da17bc10e83b3249a07cc09c80d3075e0d82120c1ed03e6079c05b81550bfe13341f591ab25a908ae3618dbc82ab17fc26683b925aa02840998847075e055205bc0b7072a08ac05b8395072e090405380ab055e162c2a6801d047e18222ccc72d1c9915361ca8397014e02ac2c581f303da1d8c38786091c2605946cf42af816e0e541cb8241014e02ac86c854c848302dc1cb82ae816f07cc11b853b014e16641cc8097016e1bf43748fb50b22) (q (ReplayFast.packedGroup 6 0x3964680827b1cbd004e01785ef040a092443e826f040204ec09a9125264a0b641d983b1076a0b4c94692ad002617ec1b4968482ef00bc0988137027a028404d932501e20af401283b5018904be0b78031005e1c2412485a50b4205dc09e813b0c3e0b64108812f264a493436183b303e2065c10b412f8e1205bc0974211805e1694355824682ef1c240b78031042200bc0bb812f805e1694355812e84231c24018816f042200bc2d282230d56083c123c87d025f00bc2d085a5025d088e01782230bde16942d08cdb048e07c410e93631a4d091e01785a50b42336c9b18364844700bc2d285a10446084601785a10b4a06ae4aa86ab042105be018802f0e120bac1ca816f027a029c04d81ab0b4207a40f78955048e065c0fac6ab019506ae04d813d026e04c401783af057a06ac55f8cad058906ae1ca82eb018a18ac1dd83b511c20784aa2416f8e1200c41ca81f503fa12bc0d781ab04be0a5c9398179053e0b5c0b780b528790a5e14b802e84bf0e5401781fd035e097c14bc513227a4c8c24e425f872a00bc0fe81ab095e32b40bc81a1049218a416c83e518ba0a5c33a904083eb1c240188395005e16942d0913d05d6092435582d905c6065e1f28cdb27ee37220bbc1e509964932080d03d08de35fa041c46d08ea35d2018c25f0e12020c01881f103e600bc2d081eb0b4a15e41248305078605dc572810115bd05de1e182490bd607d41fc819702ee2e021fccc03184e154437791691051065e12485eb0a3e05dc60381970d861aac73541778a4205dc2a941f58bd609245c18c310dde147c0fa43c386d60f54b4e83d5067632ec578433b87aa5842182c1f103e600bc2d081eb0b4a15e41b584c716a20c1419d8aa517da2a6219dc5e50dde0e7c0fa4305898e092459e8a9b160a2cbc2f5851f0e0a1bbc8b5872e84bf020c12f802e8063020c017803104bf0a8412f42b5a55a4d8c3aa425f84920e72018c083005e1c2412480310bf6097c28980a72812171c15a82d9073a0fb4089885f0577112422681f708120c6215ac02f0a26502436195850bae171c1d780a706d609243638747060a146c16c82b5057e0e74712813f018e0aec39d886f0ede1b5c34a802116fd0aee53b873a84bf00c4041870904be1b0c01785fb04920ebc03182d90d560c441ec841f0ebe235c895425f849200bc09a813b027a00c404186ab073a0b642fd87092b3618741f6825f05760cec02b425f87da1aac384825f0b9e1744291862b06760ad439f83191c4a07dc4cc9627146d0cee2e885cf0eaa158c2b384ff0b35097e19d85af05a60ed41e182970a11015e2fd924700ae5682018c0830e12097c018813d0d860fe43ee84398d560f621fcc0310d8604f435581fa87b30e7c6bf904908ce40aa111d12d2456088a018c249098e00c41ec84370621097e041802f0e12144c053825f0c620fe416f84a887f3097c318802f0a26029c32f82df053d097e12484c7005e144c05383d904be445c6e6802e87b3002c00480fb03ee32b41ce43d78c620b7e88992670445085e6c3903108ba40620fdc1fb1af635842388d7e83f707ec806847d202507ee23a8027209105be3af816e8187030c2ea416f82de35b46bd84591ac105be0b7900d08ce3ffa0b7c02708ba408a078c16f2499020e384808301e2029c09e86ab03f62554108c3c9019507ee053809b027a44b41ec412f873e04ba0d9caad17062df45c08c7b16d104be12486c305be1bf482d40f181e21c2404181b3005e169435584c7025e083c30f839f0d8641720d9c02f0e1203c42d280830366184c30c844b0c7a18ec0ce8ca90b6106ce017870901e2169404184d30e1200bc04180f10b4a06cc66d86ab005e44b4915844b002604fc31880e904ae0a8468e943f05e63c2a0d9c709010603c401785a50c2a186c896922b0896004c09f863d0c7603a410285b0825f10dc3af81fa81e31c2401781fd0106131c257814b038a01dc03c807101f603c4094812f027e5244289843907ad03c601785ef05420fe40d686ab10fa347436186fd05e603c40d99016835b00bc093c5ef024d04be01781fd098e12bc0a581c500f201c4094813f0a261aac1eb852f095d020e01787090492168416c8531025e144c09e81fd0b4212bc0d6875f0d5608442fd841f0d861bf4895866f0956159c041412f84920b6401785a10bf604bc1d782bd07da14d40fe84af0a5a068c10b86ab18d6197c09f84a9057e15ac0894535805e168415e8131026e029c050862b10260d82298c2490e120b6401785a1237a14c40988137027a2afc15e862a8a6346f412482d9005e16842fd81fd095e06b40bc8cad18ba0a5c2988513027618ac2e7817b00ae0cec1f682d28a63092416c802f0b4212bc0fe81ad195a0a5c10591bd02f23174314853507da0b4c24f873f01071b0c041452f99660482296c1fd095e09bc0a5891c8a4f092416c4517988a06146214259a15a21bc3b7825889c30c0461244c784921a9a174c2e91a1d13060af8161152d12f61d286ab1aa512d668884651a190f6e68983db1a210bbe177811488374c1c4aa81448197032c20d8ec908ae3b5a20dc46d08c23b0a20ac6d9082a1d644954415899200bca904247872a0bac31783b11b51089e25a89b0836711c422c902a8247089c2df841a81973b4c762845b1dc501f62988247132a) (ReplayFast.packedGroup 6 0x34c05a85f1002203c4a20841907360aac07940d3800a144406e8cbd045e245c0a283b10d8a00fc2084023825a04dc2ff85ef01ca0864926821d01b2034c1548022826f04b400884050a76001469c8ea7000a4ccc285412d825a04dc00c84c8826f086c096412f80220b82096c70900221b0c1d283851d75049e110853a82270e9408140f189de13b425989032992083c170897e816b02d403588452aa2493205ac5ff25aa133403483b12aad0176227863124bd014e0028144806715a49b140318196187c2cd402f8b4a5874254402d89520a7c32f82d080273a9c002c031000a09240168c31002608a45c1402d898e00b45a884c7006200140098229161d00b601780f1022649d409680c7079602d42f792630026081402e80050062092408b803305b2055c2bc944d0fda1fbc3e4845303b6077c0c4818b030e0a9c029802d275e09ac8608348805b071c1d1893b005a37aa089c113000a00c400983810279044e002803107aa428c5fd40f1822603c400280310026131c0938b51161e0e2c358412781e20f54b68811381e200c40028afb00262adc1c5813c81e300c4002824915ca00c400282491862558c009405d802600c4002805d01f209c40b1405d800a00c400981c7005e017409b80f10226049c0978afb24ea4a0c3208bfa825f00c40028249098e05bc5a841278492131c0098031000a06b4097405d80ba001401884c7049204fc5a8812715f605be34c8c30824f049c017413f805e017409f81278bde049a09fc0050062004c2638249025f04bc1148012825f2adc587812f17050176017851300ba09bc984829f000a49cc681405d805e144c0178fdd00ba0014018801304922e0c55b86b1173d0016002802f0bde17b42eb8249027e1cec4389073061504fe01785ef0bae004c263813f16a21cec438907319a22a8209fc5d7296d001601785fb000a188c0178513002603e41cf81271dd904f62f19336826b1654615413186f20e92097c15f0395044e009839100b90416685846d1a25040e082810308de11b46a941059f9a354423a8fd881e734240798eb48207353423d8fce800b092400282d881e711bc758408d88de3b2201ace6708de3992002c10300260e44017859f0d56004c081808d0a3e04140028249006a03cc08984e11ae5044e00981c7005e04dc1d681a881e71aac009808d0a3e04142bc82491a263b8c4aa8301096e1e5c6134035805e167c0098103011a147c0898005049230ac0798ae0800b00bc2cf86ab0206147c009808d054e15e40e381170716041401a811307f6344c3f78131026e0eb4954957308a637d46cd8e7b1c36077411c80048227004c0e38249002e245c25e818124b900d60098103071600bc2cf86ab0a3e02341538579022e0fec68987f10fde04c409b89550f8a114c6fa8d9b1d920a3c0ef81dd006a08e436d4105805e04f41864103820609245bf4103898e2c2c0ca8b9881e35b3c01740b58bde2a0a02ec013071e0dac01881c704920b64155838517060f94175870f2a3e25ea019c38f002500c60188013098e0924019805d153608f45a8405d806600c400984c700ba2d441148a9280bb00cc00984c70d822d42019c01329a200c4124801300662b8c1148aac80670924009823d185500c601880130066534412491d1133e2e02018c031002600cca68824900ba245c0ab818517bd017601880130066534412485f9040600bc2c48bdb0d864ee4433886d10de20843b781ed0a2623bc37e8bdf208a1484a4340338062131c0098033160208a45a840338026131c4cf8b508063131c017803116a2078c0ab8184806300bc0f1815700261ea40c282491855004e01780330026131c018805d16a216942bc824915420e7c2f28b3916161bbc1c6916c802700bc01880330492004c28880b480bb00bc01880330492004c288805d016b575448b80dd01e207bc09f8c5d05b10176017803100ba185401985a50af2092416c80b515c230ac856839f0dde096443686c70eda560c08940b587aa1a64040cab301022bd2019c033049229ca019c0b50d320f540178103054200cc50a4103816a0f548518a390102298205ac4c7145d01760178719002500c60178357002709240178709006205bc097801300ba02d4289813d026a0b640818105032e44940bb419784024ad41ec4177a6c64ab499190e4820b0f94004912d0402248402684af069e0f6433294610659040e0d781f7020600240268201224a44ac946871121c9040e0d781f707ca1d7c1009125030657f41788d5b225502f66528c9b004e0f6a05ac05d002602d409b826f009203a400d80bd035e0bea05ec0b50026017409b826f009203a405d829f2cba04b429383e50f0249cc16940b584920b6401782bd0026092405e813f016e0f3405a40bd80ba004c09882b9057e09bc14f80bd124210f44bd83d6817b0174137825b053e004c12481af017a0b7c0d9819d004102d61f2813f0c56041455f405d802605dc02e965d026e04b4124802f0c520b641f286ab016a50f40d7897b0e7e0ac205ac6ab0906197c024897723fe52ac074405d849205dc16c86ab014e04fc15f810312f650f405a824902ee0b6400986ab014e04fc08182b307ca50f4026842f04920f3402e812682ef4cb40174013805e17bc0098127805e4cb46e6401382ee00bc09380128277))))) (q (q (q (ReplayFast.packedGroup 6 0xc40b4415582aa05a21c6c50302d106660cc8168827304e40b440e181c205a21c5d65902d10a8e151816886af0d5c0b4407b80f605a21c4c4c302d10e1620c8168837b06f40b4436186c205a21c1d10302d10e0672e816882f705ec0b4437dad3605a21bcc76902d1084e109816886eb15740b4417382e605a2083c10702d10c0e1818168819303240b4436d86da05a21b9d58502d10dc61d78168869b0d340b442bd857a05a21b7c4b902d10da69bc816884cf099c0b4421b843605a21aac58502d10c1e18381688693468c0b4433b86aa05a2196d3a702d1085610a81688627232c0b4430d90f605a2185c76702d1015602a8168860b111c0b44301a84e05a217dc91902d10b96a7e816885c74d3c0b442dfa07605a2169d47502d10b46a078168858b50240b442b1a80a05a2154c84d02d10a969948168854337340b4429da6b605a214cd24d02d10a5e8f48168852b445c0b44235846a05a2147d1b502d10a268cf816884f346dc0b44271882605a212fd10902d109662fd8168849718540b442498c2605a2123c5a102d108f62cf8168847316940b442378bfe05a2117c75702d1088e2888168844314340b4421d8c5205a210cc62702d1085e31281688423188c0b4420d8c4205a2102c61f02d1080e30e81688403186c0b441f78c3205a20f8c61702d107be2f7816883db17b40b441e382d2078c9d380a712aa0dfa0f1c169274e029c00284c5089d077e0fc80b703ed06160c28f9708ea350a0c2c47d08e234f20aec0051d5e004c0b480050e1214440ae816d0e7e000442e917d02ba06120eec00507920b740a141db8afe0e9417e41d98bfa05a20e5c53702d106a60b4868d0bda364c210824482bb05a438483570d5605a40ae87090a2212ec0028ea903963a820aec1690e12144434091790d561294002814302d21c240d4851109760b1c0ae8005022e39bc7508e9d1a0e23b474341a982d206a40ec86810e1214448bc814683b31aac0b487090a2212ec0028ea11d520d5c0e5c005022e12942468d071d3e016c0ddc67701dd06e60b48511028e17f424c93a6836734fc69681ad80ce19fc134414782d217b434081470c221b420d4c16906ae1c220d3c16909de5a2c9bb4197a71605a20caceb71c8a151c759418b8a0e0c0405a4189a63605a20c3c6a902d106160028ea482d314f40b482370a760014a884177878e0cc20b7d1e7088905a66828237002614ea0b1ce6f1eae09e41428d2c82bb001428794a30289056e0028142827f225cad29622826f00147574133800a0a0a097cf5904f634f208dc0050086046a08cc47d1f45034e35481170992034c2c940f1800a0b6a077c29d0885035e06080b92211026e3328a58801f1494ad04007801e454c003812f0eb214740028c3d0766476a007d153000e06bc2fd85a10c3a026c00780b70376331cad0803f0f1e173c18981692a8e0dfa007c09b22a6001c30e85a1035e07f41ca83970d5602ac00785a103ee17ecad082010b9e2484189400f8b4206bc0fb81fd072a0e5c04d80ab2bfa003a04dc5a10bf64e9c0d780d703ee1d7c04d40d7a2a6001c30e85a10bf606bc05b878f026602840dd8cc72b42173c292831301de2afa04dc6ab0b4217ec9d386c303f5003e946897a800f454c0d780f10b4204bc06b875907ba001c002809b0232003c61e400781e2168409780d70eb2034c003412f872e1d62096c39f0a71035e07885a10d56035c1b991250f1e1bac374824c81a7001414a400787ba02dc46180070a76437ca3d84c901a639fc0ad8e6e81e303c43b14127a3160d1437788fa81e306bc892870f06ca0e5c158875881af1e3c37e40d1816a083429d80e70d8603443ab8ddc816b03c44dd812713c204b44fa80b5134e14eca02870901ae27b44678a06825b27341c680f113760f542c54127940e049c4fa838301e20cec4dd4127940e14ec09386a9134d049e29d812713da4d644368821127e0a6450641278a760b941b886a92736269a078c13713da5104506812f13c2049c384853b025a27d400889a707121bc42c480f0826f04bc4f081270e120dbc172812d13ea00444d3815d26fd04be09387090a7604b44fa80d713da0df4a1387032732281a096c53b025a27b49b38709026e278410d812f134d04de29d812d13da4d9c38491ef037200744cf8a06825b0fbc09b8709286a04b400e413787a204dc1ba83f3140d04de4d383d107e20cd429d84c3054a162a097c3f109ea42c2096cbed140d049e29d83ef286a024c4d3936713da007409389f5280a27840d38a06824f14ec1f794350126269c9b390c913d9046e024814481e3207ca1340d99cde362c6d282892b3e36ea00cc01908d611c47d440199f2a11dc7cc400f876636a2003d4db082a536c00c84c9002205fc003944101e2003a016c005028a03640a181f70ca601d401640f380ea083a078cd4f03b21b9206fc75726a9035e2c0853a8187030c28440b58d5214ea011c023003202d2069cdb71f12046c70440b5824e008e011801101a602d46d680aa816b008c2f880b5043a20d499280d70df502d601180d300220f2c05a80df0c9604bc1cd80e585563a6a05ac02301a604bc36280230bfe034c1d884cd079618b40a59039016a1434aac83b5046a043c2ff9559049612b205ac3cb004618b41d885ff099a052c81c8235076a) (ReplayFast.packedGroup 6 0x4c1c002814300e2330c212c1d909cd0f66b4380ca806b0f6401a847508f6398a1f6c39f1b090236174847b01190aee21282bb07da118c6c24425a086407c2348d7687db118415d43c3844600141f683c287e7088c0028143028201bc62943ed87e6115c2368fa2849f2dfc58594d1173504ce111800513a5028611c86ab04720fb4050824f0472091c111813301950fb61118239048e00141f682390446046c9d080208843001402f441b84720cf6111811b049f4e8400941fb800a08e4111841b02861aac107931904e1060611c86aa820300141178eae810715fc74d403384720572014c1571b81008601080291a2a118c772402180423b62014c02100521aac76c84691ded00a60108439040a361a010c021084a1aac0fd8029040a361c23a842080531aac010808302010086217839f085a4494223844900524bdc0104029a24a3dec654803305a65a1c6708e6b1e020cf412187b90f7a44ec8e382930a7e09642aa922909ce4bdc71a8dd51e9a369c014864f0c62093c89582f7030100ce8928f7b03da32a400c904908f240f426780331e02112c991801d0a9239aa225cca90a7e09642ea85651cd60cf412187bd238e48a438b8e3525e2416a224c447226a0024b1d4447873e1aac809442f885e3b2a221c2230a3110be21b8009225618c421a442d873e358490b8d7e806707b42678032852744b4149844a85a7091c169912d052718c4149442b89362552099c22302650f0e111800507863ea215dd02f08f635ba00cc01906ae088c15d442383da0a8220fc3a511be0e8a1bfc1ed260d0066355801904460dfc13740198446001400c8fa686ff0cac20f40198446001400c846d1f2d046608c837e8843081482e4223800a088cabd441f81f2057208cc41f08ce046220fcd3f08ca3512208cca508ca327a1edc20508210b9e1ed82e708ea11f476344199dfa106468d44119dbe104422d84691ac9106623a8ed0882b0e7c67144139a263bb42338ed68823361422e9014822715fc089440f9dee3b942308ed8881307a42ea91e102a610160de8847082d0fe67038c93007e06c61f381b10b510fce7ca8f9908c23e4a1f6c283041d0f6667e8cfb08da34021e1cf9f08b63e521c3c005210e0e1ca0f43a78da63e6a1bfcfb11a8611a47d042e785ce0f6a0c2c5cf26620e9a013c1851f323ec40138d44861b0f6c173847d08ea0c32173ceed004e3b22162c4b508fa11a476a42bb810a10d44aa84370c62320414f41e38d060c020eac259062604920c8ccd904b2091c0f1811101bf0964123830b016e02940f1838b0272037c0c385c510260ed427e4167848e128c1a441258d56091c0928039087e166a092c149048e010c8ea8cb710a503de0f682470715017e11780b2807707b428c403981ee049401c816703aa0e7c15d82470d2a129c32882590422171c1e1821d016e3f7c7eb856b0dfa44140fc82f7195a19ac1928e7700be00ec4b0824f0f662004215819101761d0c24f42bb848e096415e83c30702078c34e8281972214044e741d582ce049401c80f7078602dc7e8824707861c9c806419188461c9c0ea405f848e02dc0fc819100be54d20b3c24704b2049401c8371016e059c14084910ada48d476a8eb30e4a3b6a157c0b710a50a061e18ef682cf091c0928039057a03dc1e1838104b2078c1bf8e1303163b8a092c0f7048e01bc04f837e8073091c05b8039007e07e405281250ad6384c1cf86ac824b029435580b7014a091c173403984b2091c0f180ad0916128c15d8ed7038e14fc12380b701ee07840b380390e4e3fea01cc1c70a7e091c05b80f703c2059c409825903c602b43938e2f058a3dcc140803918da3d04123871d0e46409c81490250cd6049201cc0390ca21ecc400842d0a661c7481282af204d0b1612381e1038e14fc05b80f702ce1c9c89196a682cf3f2c7e98fd502ce38aa15dc259048e078c056848b016e0b1415d8eb2864b0c9437e42bb848e122c15d42c5848e09640f180ad0916128c76b4125a4da049215dc5730e4e1c8c81282afa4da408a07bc0f704b2091c0f1820d016e3aca07bccb704b2091c0f1820d1dae1c9c65b8259048e078c1068043204203dc71781e12b1a0dc424b91d5055d03de12c824703c6083465b9021008602dc0ab93a9061603dc157c72320490836021806f090a02b20bcc2590b8a50ac39f820c811f374c6e587271bb1016617c8dbc805705e434292e50f1e1aac0bc84490d0a47ec12382c50b8e1aac0bc849109061a1402c86a5229a193c15782d91ce20fb415d802b1d02345c13d8e94805700ac688808f1cf10abe123853f038e3c8cb328e6f025e00ec29582af0859016612386ab02f2124424186850766071c8a68e9d1a0e3a1c7518eab00b215d21b6cf6104f6351a1a1cfe110c905e6123825906e215b44ba824702f20d0cab780b7062312a4188434384b2091c1b8856d043a46f41e181250d5611042544179848e09640bc83710ade07841a184a90d550d0e32f836c841707b4105834287af309428089f6879b16d437980ce87870b140f686c287770dbc05c814286e70dcc1b4848912f90ece00282e0856b076415a43b183b21d52195c1d903c505a6347832a803300647d840d781ae05a2007c00f02d1037e06f8168875f441c0b4439b881e05a202bc05702d100be01781688063)) (q (ReplayFast.packedGroup 6 0xf8c14e8267076a0b22026c0c5000a0134203809104390316026804b008a07f49918005053e024628c807983da0e2a026c22f009601e414f822102d601341cc93fd26062594b29404d86fa001402694db05be180c1f0819f017e0244adc91aa8123012c03c829f044205ac0228005012610f40c1863503fe54dc97d404d82f6012c03c829f044205ac02280050126034c1cb932112ca07fc0fe80e704b60ed402681a10122031408882b91a3a09fc6e140d3809601e40b58045060252441c583f7052901e602280050126034c18380df00f20e841808399008a57f488a4079873201140258079089a444ca1f85c8817f001405f82b30545037e022804b03fa01e40b4911281a7011493980050126101c0ff81fd029601e422680d303da088414483ab038a14540c140d3808a101c0fe8079222618ec31e844d03fe052c939804b01a609bc0f8820301be0714103860311e21e1206fc04b0a2a50fc09040d3880e07f4002814d089a012c23f8fde80970c04069834904461aac110804a81b303ec828404b872e07f41ae81ff008a024c184959d05ae012c07380f681a7483c022c0d30d56091c0228223069101160698247008a0e6409395a9030e0364203840107fa0df41b9821302160d6427d82da81b3034c0b3804507320e5c0ba8127070a0b5cad1825901b20bcc06f827107c60a7463584512475037e8ce80de81b3034c0b3804507320e5c0ba81272b52568c1c28cd902125994076919d23160f3406c8ce882eb1a1c8a591fb2bfa0e6a093c0d3008a0e64005932b045e042e1c2824702aa08741b980e7092a2662084d5a30212114414e4109991e049cb32404581a6078c0c3804501a6091c0b381fd03fe068c1588182808b034c3528661048e059c0fe81af02160e1416b959d03fe04240ba804501ef59cc17980df84fe376a069c0d3016e017c06980f704e2037c15f819081ef0494069c38d0732034cad580d3048e0692069c38d0732034c12d8397048e101c1b485c300ae03dc68182f281ef0e341cc84072ba1034e06983c1076e0e6c1c6824702d60e5c07b839926d209bc111924706d602d42f3827302ae4cbcb3289c5271e271a139c3c1076e0e6c1c680f726d2101c361906681a70f041db839b071a091c0b5839701ee0e649b4826f0446491c06980e7265e09cc28243c1871a0e641e082f287af1bc463c43c1876e0e6c1c68397048e05ac9238399265e340a1dbc247076d0e3612381fd071a0ede0b5856b06010e3612381fd03fe052c026822f030e5a02109c21d04264bac1c643a1884e0dfe05b81f8845709fc115434186820fea1aacea30e4e3a92162c2c508250cfe0ec8216820f00140838018839f073c7144339932a1e0c505433183b20c2a182c4a5061507be6c7814283d7088c0f780dd00aa07aa174d4b109ca4a5215dc31902fd08c6002836f04720cac1dd830504620a9608d943c821b348c086847d02750a0600c81ff00864ea20e8c1d1000109fe17c8428849b039c022800501d30eec07441eb920a499a0a6c18b09ee0534126814d04fe07ac0a68501137a0a040c383d685034ee4338887283d70a941eb81eb0e120534b0787ed25120a02152c1eb0e120534008827f8a02124a0f5c14d031613dc0f5424d8e1207ae11c834903d505360c5824d07ae13dc0c3822f15de053410e424d849a2d241ea833e849b02d41268aef054a1c24a6d8c1504fe310a152d5631885053611e82391886053428b424d86aa1c246218241871e04f20f5c501277221cc3fa81eb048227ba0f5c3d729b607aa120d24507ad07ae05a8885137904162508ed2811b0ba4046810483cb0054004843b086e18d4267878483a31914721415f82be2a5a0d8c103039a041468741a787ce06c4266412d8a52139a086ccff19f611c468040fb8afa03444d5407784960804019823d047237dc0e8878480e701cc086400d801a07641f480770abe4994120875480ef0f6493f8049873e3b8c76b84631a2500361ec927f001a157c15d800d0ab2157c1238259009210b41ec927f034e10dc8ea820b04c2079403b80fb21ba04b207dc42d07b249fc97b82a501f6163c19741e584020aa445041a78402003412383d924fe472410391e1004213549de40fb8dfa462c126407785560fd2006c049085a0f6493f92f700ee00342e981a7211e4bc48ea86690b5a03ec0f586fd0d7a0794a4a82e107c20f1c7ae41e583ca089468e89ce83cb44149bd41a78b5a01241ec927f25ee07ac0f2832f066210dc9d0843b034e18c41db837e86630f6497b81e503d60cbc03b800d24fe002407d833109aa0b4c1bf8d1d27ae089419c82b909f10dfe179824c866310d4a4881b78e6a3d1a03bc3d903da080421b843501f618d431888a8801b01241ec8077001a4e4c51e4077a3aa03ec103823710e900360f583d925ee07941978077009249fc00686350cca463c278843703b206dc07d400d85e610ec006800901f6081c11b85d52c3e09361cf824c80ef49fc97b89591a3a01dc8fd863d0c62463c21d85d5046e03ea024c42d07b20dfc02493070fc2135c21d8635231e0cc41d08424876f227468e43a1887649fc97b820707820edc66181bf2d7a01dc0f58d1d08290cc621d92f7048e47841e083b728b6330c19880770742221c20ac2f3082910b61ec927f00a6012421d8635231e) (q (ReplayFast.packedGroup 6 0x97a04ac3a71f3101ee342848301320a3a031c3a302a6053c693813080bb018c02e8039000e0ecc04a807b047a49cc68f407b800e017401c806300f502ee1d98d1e812b123c03dc3b3061601ec8b2406380ba001c110804500c601bc242848f2aa20cb41c282331301018e003805d0072018c117823d24e60252031c05d0072001c17d830b00f634742038d1e80bb001c34286a5091a120c110865b13020c2a01cc039000e12041984039800e00e4318806304420174a32409f86be0e8a031d313051d00e600381ed0442018c01c805d048a199c1478981042208f49339113091e3394afb831d02b6065cb2b405d83da0172031c22103da1a142418661048a017625986110eba0e0a01cc007044200e415e8198807300e4003848f047a49cc1d996228073001c013c2210125001e00381ed01820e2a003c00700ba1aac04f9125004e00141118025003210b405782590aaa082cb118113074651040644027800e1aac04f91251b12009c01c808b19c25a1c1b282ab020608143364039813e1aac0038d8905cd009e0038d890d56027c01c9363255a02bc0e580268073001c6c486ab013e00e404582e68073001c6c486ab013e00e4b4382e68073001c1d28317061e0e8c6c486ab013e00e405e8159004d00e61d2830f0746449467083be800f1aac04f9125087e018c05d808b19c25a1c06280d30072221c1d1800705b2347a069c5552d0e022c12c9125000a225c1d183a52882082c064c3f300eb0ccc03a82ee818b02ec060cce1060102ee04f86ab00c610fc00c80bb007300e405840bb813e1aac031826f04b207b41868216800f001c1f2841e804f0b640134063a24a4b2c9b19323015e0064031801c815f022c2d64063821a348c031854908e211f46b140ad824a02c204fd217013d029e2038218814b101c10b409fa5ee4494681806f013d028605780250159027e1068485008600940574091812239bc14282871a89024673795a71a750236b32808d10a2462a046d6471a0a004a038c17f009f0bcc2798e1e805b00b40458355009d00be9bd8f4701d60bb40608203281500b635584a31d42009401d814c80571034000400f83c2003a012c08b04460a840f6808b003200141b7832b0446050c012829f04de3edc0f580e8804b022c01281df04460cac00c802d000a0dbc1ab824c804b022c1118107008a00940d7802b073900960458107004a0e541688019000a0dbc11182a103da08c4094402581160cac1118005028601c40838019077601141ce81a1004a046c017408b8302022c11c808d040a024420c823905a502460468205011608e402cc0591a35023611c808b048e0124149808c811707a404540639a4604ec2a48d831efe09ec7a840599dfa11a476f400f80b2003c01dc1d90625003e0078063011601640528091014202dc42983291a4a00ec0318059011602dc05280910142214c0fc8209065232cc00781d90dbe4bf400e870d014e080c24585d5032a166426f87271ddd003e0228063011601640528091014202dc0fc88531966027c1948389041200ec01c843f064a003c2208183062a01141c48743078a0b8405d822a813f016404580b703f2214c9118329013e227c34891fb0e1e022c02c80b7065207e44299223113e1a44031801d014e122c0ca8599050e4b3a053c05901164a52050c4a31c4e0dc4724958d020a0072048c0630299023e1dc899c80b3016421f80392595016601d808b00c601640f882030a32075400e80910b320a6c0188411011e0dfa048d42100b1023e26787cc80b3022c1b086ab00b1022e01d82470472081496581f5048e08e401d820518ee4b2c65b840e80c70cac05386ab0836091c111800500760a0c018403b811e018c045803b091608e4062801c8077022c031808f012207b401d80a103e60924064918129223cb403683bd03c9032604786ab25960b52062cef51dbe151c72a40a1812207b419f403b842a00ea048c08b00c61462045c08f043a08e402f842b01221aac045409187920872045c21d0472032a01dc03b00c70284195403b81160114031808f003a0554048821d03f200fc01d918d23660a6c3448cb9262a1d2c35b871301ea58ac128403b811e022c048821d0b82007401d848b053608740228063284210746928852812307b411c81f70355022e04781d9042e09e410c942101161d3420e836729224604048408ba366022a048c23905a9023e123803906d210fc4be408b85aa48ec8c0405f83da012e0ec8218808b0114025805f045e0b6c059404580be0e5c02282668097012c11c842102920dd40fd405f8096017c10283df27fa1bf40478091011607cc0598f0b23160324179408b8096081411c804506061bf4102808b1df23b6c2348d1a8117462c179808b1a35017e02f809383da0aa2048c1810095023e1ba805f82e6012c11c818b0d863b9402582390a31012e025834880b34b2c1e9404d83da0842025c059009a0114025832b012602dc117827107160ac4875942103da0cac07386c31cfe094c17c808e80b30114025832b141a024c1c582b103da1bf48c586c301b1013602580b700bd012e022804b009a024406282b1030e09c4180838b06923744a4881ed0446096c0738295003a002411280d31a3e0162069c0fb1f6503161cb804d00bd02461178045009605ac02680b3072e) (ReplayFast.packedGroup 6 0x14c0a1800509d2347c6c784f8802b002c00180070091002e01e8003001e484c3558221047a011c00483b3074a0e8c64a803902ba005c02680150036196c903805b11be0f9c005822103da05140a1821901aa136408a832300ed016e8c7805b046e038202dc1ed0baa421c029404d801e1aac023800900720e8c1d982212426000c1a8837b069602644c081ef0ea900e602686ab008e0ecc0078009074600f400183e90072196c02d836d1cdd016e1a88000809b1aac11e8047003a003c00483a30442484c1d980070e0607641f48755028e00548a581d0808f009c355403d8cc21a94a51821f11b9006e11081ed0c2226040038003041e0ecc64a8015028e003c00483a50746079c1f4875506320d4c61b401584420ecc001800f00120e8c003820f002a13bca5182a7066a12ec737812f10ca1fe43db81b304f63a1a00ac00f00120e8c1f280030442001c107865b0071002e125955a80130ecc01e800b0442000c00380090036005413680470099006e1108003000e12ec026801b1b1e25dc95984991cde33bc1428f891f0e3e141a1811c809b083c9848090808f4acc04c890a802b0f94b118163066e0b2c33086831ce5002601e800b0442000c007800709760134004962302c61984352863b002a0bac132401582c6588c2bf8047063e3e1c02d80628013002c007805d23fe454400a800900be020a031cf871f1206ec7c7405f85d655bcb1e83cb02f90176026803d0006001c11084bb041e01744c6805b05fa1c041458321023e06ec7de405d89d213e2026c003000e08844bb801b2476076411e90ed22ee06a400a820f18b204b201ec0030766341a00dd6232616058a005c3b3001e0392001c1ed001e029c001801b016252a4005927d00aa06f496b401b800608dc005800f014e001c0f68289007a08f4051804d0036191ca2491ef00ba0aa41d1405d814e07b4144823d014601340a8823707f2126c2528005112e0174271823511c20ab202ed3e9051d01362028a80807b0eb4355800d1502010c0654003801e029c211800f014e07b4025800f00ba002c001873f045e0b640264003801600f4001404d814e05b2001c04d0006007400794a9082e001c0e8403d845e0b62001c00f009a00f424d805d0016029c25d8117000a018ca9a805f0e7e01b427184f90eba000c03989e880c7018c02fc00f014e017a031c37500c501ce04a88650ffa206c22a4063801e029c005804d007a126c036800500ba3a9c007803d013a0d6c1258005192a002c0f6915b0eba136410f96710baa018c44b406d800a089c1c1403d815e00f202ec6ab094a02a2026c00f014e07b412c821124ae013411e800b001e029c00380b1000a032c63b9181247613e2026c259001e029c026403d803202c2005c00f0016029c049400b876600f402e800b0086001c007807b00e6028405b806d2612225a05bc043075a006405081330336317484780dd08a255cc97b81308153003c053842280e7003c053800b0936108a02ec375007b002c021800f016238fc6d8843104ea0b32005c00f014e07b415480bb016e001c00780a700f607b4005898109de00f427195511c7e0b34275805d05221cfc13c405d87460aac7c6400b817602dc003800f00f60a9c0058073015201a402e95ef07d6225c1d18335018a0ed418d82cb097639bc05e88650ff21edc060827d1ec6259c39f87151ec903060608fa2818b001c007807b001602ec05480692bde225c921915b026102a6007800700f6002c03980bb08a203141d182eb019202a48ad88d08193003c05380b7000e01ec00580c507460b3403981ed09d609ac39f874904f1031600582cd000e003c03d88970cce09d2039c3a5027d002e05b8007001e029c03d84a7047a02ec00e800b00e6003c05b8007014e01ec25380bb00da0e9411e95ef2d46000a039c06d248657bc039832f0d7a198cad98d1919d901ce94283a3069e0742005c00f014e02ec03695510706172c71f800b248657bc003807b00e6363c16080c501920e8c136827681930cbca8a84de818b003c0ed40bb86ea003c05d800700f60aac1d193a2817702dc05180bb27d23a9a05dc00f000e01ec05d9164818306b47af40bd81823e6205dc0b7000e003c053807b094e00cc0f680bd250a076410c873f017502f605b8007001e029c03d84a7017a08f4271800301fe36cc17883e5192a028c0f684bb03960b0c1e281d904ea062406284d90812045c72180011d423a7c032867b01dd0316945886b2d4502f6003800f014e01ec05e81cb058e050205ec15d250a02ec39f82fe81770e4417e40b7801e02c400383c300f7029c65b807a814f088c11080b080f701ec13a80a7059a23d434383e5059d029e27183830b960c14355407b8cb6260427784e300f601b416686ab00d6196c1c08981094a0de404e81790e7e36d400e407b807a02a405084a5065900e60ec8c6a801f003c01c802c80bb035c83f4039808a0eca007c00700ba003c01c808b0622197c219834c80bb1aac0074039801e0884355400f8116001c0078221094e253c110843101160d32007c0070072003c05b808b0502166a01cc04501160a7c11083b301160462003c007044200e424084228073001c02e825f0b9601ec01c822103da031405e848f08e602ec0538d1e818b0e1493940c184fa3d6205ec221057a)))) (q (q (ReplayFast.packedGroup 6 0x71c03e95b901660d4c0124087808a021c5a88241008a2ce4043c02300ca021c1c7813d15e9021e0328ae0804307b4010408181f21aac01e404b8886012a005c6ab056a002a01ec39f1dfa0e7c7768205007901160328081010e01140c38a1e810f01940438af504522aca043c1870103020401a809714e604d4615935910de1dbc04a801d010e024204ad35910da2084377822d012a055c0638298812f020401a83d529422a1ca5e87f10ede0f54a50877729a2007404883851885025639b952b10ce0ea4aeb408180ca2b841ea8080810f08f41c28c9680971aac01ec39f010e3b8a010c2210095006600c8020801f07640074003800600f2049c1d90149024604b8020803f000c00f408f85f20082044c1d90185021e2838020810b022401040838006033a03fcf2f004101f6001927c80f7000c78740798006038a03bc0032b9101d600191aa803b000c00e407380061932037c0032b6901b600194a880d3000caf740679bfe0082032c7710041018600180e680bf021c010405d8006043a02dc32705b101660ec808b129e0bb41d7405583b23d1c1f781b720de23c2021c1d901160c4c3d68060804301540c3822f008a008448a80588043008402a4039800608bc1f183c72daa010c16d402180060c04381818700420114384803901a2153c4d54055800627dc001802100aa1c241c7834101690156001805b00aa0f3c1e8943500b90156001805b00aa5b7402eca0d0006016ca6d89f10dde15f44c989c680ab0ddcb4e800300b6536c1f8838913460f4402a405b80060fc41c4805b00060fc4010808f0169016e00180210bb602d202ac003004202d42f390928043076402d805d00aa1aac02f816b053e1374010405f80be017401093a1043e320202fc05d00aa017a02ec003015a0172031c0030161018635582c480bf1aac173405d8d56000c5068055073e161c776405b8616015600180550116016c1f8805d132e272409e405d80060e3c1fd87ed210242c409e90b91356086c4f2405b8006022c02a89bd07aa0ce202cc0031235015602a81d903da08bc02c822104310166117805280ab000c4fb404782d6081410740138a7e004a017c02f23dd010e1178c18806f022c144403580060b4402280aa80670fac2c14025808a097200dc3eb03250066a5f801915e2140417b83d7270e21bc3b7937d1569006637b816105ee1bf4022817f045e38ea009c0031caa06d40c789b5031a563c54c400d892a0212003c00702bd001600194a9082d000e02c8043001a088c0028d07013a000c248878102d9000e006800500263a7c0128e4300ca0064752865b240e000401a880f013247fc3e080028033001400d800d0086341c051822300261a5400c84a68007000c1218e86803700140128e4300b2006c0068033006e0cd40e74037800a3a7c01b800d0086341c2528ea50ce604dc0128e4300ca088c750805b054e004c08b82691d0e01546f4804702da12ec39f8c8d22fd0156002800d0086341c252822300b60b1c0b64037800a00340218d07094a3a940098c771d3a088c75087b90f7e44044068e0323da0152012c0051d3e00340218d07014604dc1118ea100b60a9c02c8013192a006c0128e07037e385419a93e91cde00dc02e824b040231dc25284091d3a3a941c390870ce612ec0a0915d02da1fe442587b71d0e4594131405d8036016401281bf066a001474f805b054e0034751805d1d360d3c1a98e870056019c33f816f04d10176002801b00b200940218d071c0e38540eb815c80b7040400d805900b600941278a4080b7004c02d805d1906003402e84a5002600148b280032ce1017602180051a0d016e02c8013001a088c0ec83570422000c16b82e8800718f4001819c80b3004c02c800c8087004c6828005044601fc0a2801300864c741374043800a088c03f81430036051405c8013263a010c08a800d047a083c0ee9115039501661c286c280ab36540958de88037015402d801b001a0e14091805905ca5bbca8784bb000a045c7438e9f00ce06ec754931524761cfc0dc86f91f5d016e0068223000a028c06d814480ab088c0028055045e0c041a489270676426c430405580aa016c100813680b747bc02d80252dde00341118f4701fa017405182ab074609840918403094e10f404d923b08bd01767a38223000a051424386c3004a3704384405b801a088c40b801b2882028c15240558026088c0068055070e081c0c2940a80b3088c0028ea0806b152c33d8444803319941a6400d8d560cf41118005001a050c107931904e200d2006c019044600348f7802500b20fcc0378367263202840e58db880b3088c19e80ca806b088c19e8019001a00d4012815d036202bc1078005028a050c05c81130746510403a40538d5612c2026c4db1ca90126022807c808f0184077404380d203ca01ec0432b1100e606889a2802b096411e8378801f1b8433480cd0ba9002e057859a80131b7c14b400782c2059450940038006002c003803904420a7c188865f002a003c0ec89770d4a002431d809e807300541d980030016001c00bc6ab0231005603c800b8006001c0058015041e08841ed4015802a088400182050016001c02c40158126002c00183b32c8e00541d9800f00120e8c11e8017003a001c1a7927903a1006e11b81a6802f002c0019309000a) (ReplayFast.packedGroup 5 0x214688400d810e001c1718019001a0f1c0308010801b021c1f08603040e001400381c90012008405f83c502a20034998803905e9003600280070386002401080130b86072404383e12aba071c00a82070c0602fc1e2915f00ae0b8c00c806100223894078801b00a20034681808f00523632010c29d010d00561a480868027001c00280870126070a004c013001200840134009802a021c00480130dfa51041ee955d05be001c1718005038e0d3c1a980250dfa021c00382e3000a096c12a93d5265618c401985bb27c213ca019d113008d0096046807080430e4401040158012004c37e8007000a005401380251a2e074c70f4025810e001c1718024804f1bf4043800705c63af4012c06507ad008637e8087000e0b8c0274015810e0f74aae944105be180c10381c70802457c1e282b301e1004e043800928820b7c3018207000e071c1e3839305d641dc33c8033051a535a004c087001241dc022800916a2004c00a8045010e001c17180051526017c6794009808a2d44043800705c600140048013002a2a5c549869d0de6017c67b95a319e9005602280130b2a001c0028e1919e2021402f823d160208fc5874013808a021c00382e309810026009808707ba001c00283c72d860e4c17596172c0a0d8c28a800929ba017c63182b680270e44004c045010e001c5a882e32ac62a4a003c087045e001c0e3817f030e021a003c087030e001c00a801d010e0e4c00481c71bee451c16f8013004e021a00ac0070012008400381c700e6021c1e395291bee3714022800500fe1b0c6c88ceb039a371a004c0af0011001e0038085000a1aac1f64009810a03e40028d7c800f021c1e381c71bee001c0049529122a447a004c1c71bee021c1e38393223e081c30183e1097e02fc15d4007847a1344002c08706020114043802500122d4400a82e3007e071c002800724ae018c1a2822f008a38ec830869d068d018e00a803f0012021c1e396c3052e524437388d104ae05da003c009003a021c171802500c6001cb61822f05f6004a003c045010e0b8c0128b510b2a00240e38006807f0114043801505c600945a885950012018c0e3823d007e001e1a280071c6100fe031823d004a021c0048015038e01b4b61954d027100560e3806d002a021a004c087038e01b40048015807e061c0be4009808a00940e3800900c608f45a8859500fa021c171926d045e005403d807f1b9d0026043807d00120f7437e83c700d25b041c9822f04e243ac2054069810e01f437e8009004a071c0358e0700d208ea03ec301010d018e0e380628023021c00886c301063672012c087060208bc1f082df0c06)) (q (ReplayFast.packedGroup 4 0x2c004802d00261eb40b84013800a0044009802d0e7e002c001800d00120ffc7a3812300ea0174017890c8027003c0048005001a002c001802d292247bc193812300aa005c90380588023003c00491f910c256ec9e6400f800a536c004400b8116001600180050e11000e001800d0012004411083ef2dba002c0f684cf001e1aac04582af0085000e004801104421eb402986ab0062081400182c48023002400281ed006e2a1c01186ef00ce287a006c2070013001c002804500120044514808b00760e7c355800d1dd900460028007008a00245148035003d00260028045001200d45174009808a2a840228b5126ae21cc3fa804511720104004803b008a1aac01e800d8b222d42004c045000a28ba003c049000b001c002800d010208f4043801307c2002400a820106025244aa54007810e004c16f8009038e0f84aae800d010208f40e0815102a6081c00382e303ee088400c807701120f1c0084005810e004c0068081047a180c002801b041e0b74138401b810e004c16f8009038e0034040823d2726005414a949106010056154808680270034009823d0101004e0048007000a021c0e381bf045e0132006c0450012021c00382e3000a071c0e4800d002601e45a8859500fe3662009c1ed0662004c07c8ea2801b0014006833101f2) (q (ReplayFast.packedGroup 1 0x741f78f4707fe000438183b10f0201bc01540018002000c025800f2922481c0048007001a001400191ef00260044091805500b2016a009c0050006) (ReplayFast.packedGroup 0 0x400496dd00090006004800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33079 : (runProg 6 (evenMask 217) (s33079,get4 s33079 0) p33079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h39 h56 h60 h62 h64 h80 h84 h86 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u22 Z1509 22) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u22 Z2749 22) 56) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s33079 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,Z7738,(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4861 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1643,Z5653,Z1643,Z1643⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7084,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z146,Z3994,Z146,Z146⟩,⟨Z998,(R (R Z5021 u39 39) u103 103),Z998,Z998⟩,⟨Z1846,Z6178,Z1846,Z1846⟩,⟨(R u113 Z2602 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z331,(R Z4227 u106 106),Z331,Z331⟩,⟨Z1322,(R Z5195 u84 84),Z1322,Z1322⟩,⟨(R u56 Z2046 56),Z6773,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z7481 u16 16) u54 54) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z509 u106 106),Z4675,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1425,(R (R Z5366 u84 84) u106 106),Z1425,Z1425⟩,⟨Z2247,Z6871,Z2247,Z2247⟩,⟨Z3382,(R Z7622 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,Z7776,(R u65 Z31 65)⟩,⟨Z722,(R Z4914 u106 106),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5688 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2482,(R (R Z7200 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z178,Z4054,Z178,Z178⟩,⟨(R (R (R (R u22 Z1117 22) u24 24) u30 30) u54 54),(R (R Z5065 u39 39) u103 103),(R (R (R (R u22 Z1117 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1117 22) u24 24) u30 30) u54 54)⟩,⟨Z1862,(R (R Z6318 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u60 Z2648 60),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4426,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1349,Z5235,Z1349,Z1349⟩,⟨(R u45 Z2084 45),Z6795,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3066 60),(R Z7501 u24 24),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z541,Z4755,Z541,Z541⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5398 u84 84) u106 106),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2275,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2275,Z2275⟩,⟨Z3455,(R Z7653 u24 24),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,Z7806,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4944 u39 39) u84 84) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1787 u39 39),Z5774,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2514 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4099,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1186,Z5105,Z1186,Z1186⟩,⟨Z1937,Z6406,Z1937,Z1937⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4519,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1383,Z5268,Z1383,Z1383⟩,⟨Z2191,(R Z6821 u24 24),Z2191,Z2191⟩,⟨(R u127 Z3243 127),Z7532,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z562,Z4779,Z562,Z562⟩,⟨(R u93 Z1494 93),Z5546,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),(R Z6979 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3506,(R (R Z7677 u24 24) u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R Z7841 u64 64),(R u1 Z101 1)⟩,⟨Z957,(R Z4984 u106 106),Z957,Z957⟩,⟨Z1824,(R Z5982 u24 24),Z1824,Z1824⟩,⟨(R u113 Z2552 113),(R Z7336 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4170,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R Z5140 u39 39) u103 103),(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R (R Z1253 u84 84) u86 86) u120 120)⟩,⟨Z1964,Z6658,Z1964,Z1964⟩,⟨(R u113 Z2927 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z475,(R Z4595 u106 106),Z475,Z475⟩,⟨Z1408,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1408,Z1408⟩,⟨Z2225,(R Z6843 u54 54),Z2225,Z2225⟩,⟨Z3321,(R (R Z7573 u24 24) u54 54),Z3321,Z3321⟩⟩,⟨⟨Z593,Z4829,Z593,Z593⟩,⟨(R u93 Z1582 93),Z5603,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2334 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3589,Z7712,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R Z7747 u64 64),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4871,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1653 u80 80),Z5658,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2456 u64 64),(R Z7107 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z159,Z4007,Z159,Z159⟩,⟨Z1005,(R (R Z5030 u39 39) u103 103),Z1005,Z1005⟩,⟨Z1850,(R (R Z6234 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z343,(R Z4258 u84 84),Z343,Z343⟩,⟨(R Z1329 u30 30),(R Z5199 u84 84),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u56 Z2050 56),(R (R Z6782 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u127 Z3038 127),(R (R Z7486 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z513,Z4737,Z513,Z513⟩,⟨(R u60 Z1429 60),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2252 60),(R (R Z6886 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3399,(R Z7635 u24 24),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R Z7781 u64 64),(R u1 Z36 1)⟩,⟨(R Z748 u16 16),Z4926,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1734,Z5720,Z1734,Z1734⟩,⟨(R Z2486 u80 80),Z7209,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z188 u84 84),Z4066,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1167,(R Z5074 u84 84),Z1167,Z1167⟩,⟨Z1866,(R (R (R Z6330 u16 16) u54 54) u80 80),Z1866,Z1866⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (R Z7430 u16 16) u24 24) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4442 u106 106),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1354,(R Z5240 u106 106),Z1354,Z1354⟩,⟨(R Z2133 u106 106),Z6803,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7509 u24 24),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z545,(R (R Z4760 u39 39) u103 103),Z545,Z545⟩,⟨(R u29 Z1474 29),Z5511,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2290 u106 106),Z6950,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3463,(R Z7661 u24 24),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R Z7818 u54 54),(R u65 Z68 65)⟩,⟨Z883,Z4968,Z883,Z883⟩,⟨Z1800,(R Z5796 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2518 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u22 Z255 22),Z4124,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1195,Z5110,Z1195,Z1195⟩,⟨(R Z1948 u54 54),Z6426,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u56 Z2791 56),(R (R Z7447 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4531,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,(R (R Z5277 u39 39) u103 103),Z1390,Z1390⟩,⟨Z2199,(R Z6826 u24 24),Z2199,Z2199⟩,⟨(R u127 Z3254 127),Z7550,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z567,(R Z4788 u84 84),Z567,Z567⟩,⟨(R u93 Z1529 93),(R (R (R Z5559 u39 39) u103 103) u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2318 109),Z6989,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3528,(R Z7685 u24 24),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R Z7852 u64 64),(R u65 Z115 65)⟩,⟨Z962,Z4993,Z962,Z962⟩,⟨Z1828,Z6006,Z1828,Z1828⟩,⟨(R u113 Z2556 113),(R Z7382 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4202,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u29 Z1267 29),(R (R Z5149 u39 39) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1969,(R Z6719 u24 24),Z1969,Z1969⟩,⟨(R u113 Z2939 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z482,Z4604,Z482,Z482⟩,⟨Z1412,(R Z5341 u84 84),Z1412,Z1412⟩,⟨Z2232,Z6849,Z2232,Z2232⟩,⟨Z3328,Z7580,Z3328,Z3328⟩⟩,⟨⟨Z600,Z4838,Z600,Z600⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5611,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2338 45),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3613,(R Z7718 u54 54),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R Z7753 u64 64),(R u65 Z23 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4884 u106 106),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1657 u80 80),Z5666,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7173 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z163,(R (R Z4020 u39 39) u103 103),Z163,Z163⟩,⟨Z1042,Z5042,Z1042,Z1042⟩,⟨Z1854,(R (R Z6294 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u113 Z2616 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4280 u84 84),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1336,(R Z5203 u84 84),Z1336,Z1336⟩,⟨Z2071,(R (R Z6786 u16 16) u80 80),Z2071,Z2071⟩,⟨Z3045,Z7490,Z3045,Z3045⟩⟩,⟨⟨Z524,Z4741,Z524,Z524⟩,⟨(R u60 Z1433 60),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2256 60),(R Z6927 u54 54),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3424,(R Z7640 u24 24),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R (R Z7790 u54 54) u64 64),(R u1 Z40 1)⟩,⟨(R Z772 u80 80),(R Z4930 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1750,(R Z5732 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2506 113),Z7275,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4079,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1175,(R Z5079 u84 84),Z1175,Z1175⟩,⟨Z1870,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2713 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z385,Z4451,Z385,Z385⟩,⟨Z1358,Z5249,Z1358,Z1358⟩,⟨Z2153,Z6811,Z2153,Z2153⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7517 u54 54),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z550,Z4770,Z550,Z550⟩,⟨(R u93 Z1484 93),Z5522,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6955,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3489,(R Z7667 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z87,Z3829,(R Z7824 u54 54),Z87⟩,⟨Z929,(R Z4972 u106 106),Z929,Z929⟩,⟨Z1815,(R (R (R Z5818 u39 39) u103 103) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2525 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u22 Z267 22),Z4147,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1199,(R Z5120 u106 106),Z1199,Z1199⟩,⟨Z1953,Z6502,Z1953,Z1953⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4558 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R (R (R Z5285 u39 39) u103 103) u106 106),Z1395,Z1395⟩,⟨Z2212,Z6831,Z2212,Z2212⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7555,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z575,(R Z4794 u84 84),Z575,Z575⟩,⟨(R u29 Z1554 29),Z5587,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2324 109),Z7019,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3538,(R Z7692 u54 54),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z984 u84 84),Z5002,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1832,Z6058,Z1832,Z1832⟩,⟨(R u49 Z2576 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z308,Z4208,Z308,Z308⟩,⟨(R u93 Z1292 93),(R Z5158 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R (R Z6749 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7471 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z488,(R (R Z4627 u39 39) u103 103),Z488,Z488⟩,⟨(R u60 Z1417 60),(R Z5347 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2238,Z6856,Z2238,Z2238⟩,⟨Z3337,(R Z7587 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z607,(R Z4842 u106 106),Z607,Z607⟩,⟨Z1606,Z5619,Z1606,Z1606⟩,⟨(R u109 Z2364 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3617,(R Z7723 u54 54),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R (R Z7762 u54 54) u64 64),(R u65 Z27 65)⟩,⟨(R Z718 u80 80),Z4909,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5675,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2472,(R (R Z7195 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z167,Z4027,Z167,Z167⟩,⟨(R u93 Z1083 93),Z5061,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1858,(R (R Z6309 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u60 Z2637 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z354,(R (R Z4390 u39 39) u103 103),Z354,Z354⟩,⟨Z1345,(R (R Z5227 u39 39) u103 103),Z1345,Z1345⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6791 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u60 Z3056 60),Z7495,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z534,Z4745,Z534,Z534⟩,⟨Z1451,(R (R (R (R Z5390 u39 39) u84 84) u103 103) u106 106),Z1451,Z1451⟩,⟨(R u60 Z2261 60),(R (R Z6939 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3434,(R Z7646 u24 24),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,Z7801,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4939 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,Z5755,Z1761,Z1761⟩,⟨(R u113 Z2510 113),(R (R Z7286 u54 54) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4092 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1180,(R Z5083 u84 84),Z1180,Z1180⟩,⟨(R Z1920 u103 103),Z6366,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2726 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z392,(R Z4487 u106 106),Z392,Z392⟩,⟨Z1374,(R (R Z5260 u39 39) u103 103),Z1374,Z1374⟩,⟨Z2159,(R Z6817 u64 64),Z2159,Z2159⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),Z7524,(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z557,Z4774,Z557,Z557⟩,⟨(R u93 Z1489 93),(R Z5535 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),(R Z6974 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3500,(R (R Z7672 u24 24) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R Z7832 u64 64),(R u1 Z91 1)⟩,⟨(R Z933 u84 84),Z4980,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1820,Z5958,Z1820,Z1820⟩,⟨(R u49 Z2532 49),Z7314,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z284,(R Z4162 u106 106),Z284,Z284⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R Z5130 u39 39) u103 103),(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R (R Z1249 u84 84) u86 86) u120 120)⟩,⟨Z1960,Z6546,Z1960,Z1960⟩,⟨(R (R u56 (R (R Z2864 u24 24) u54 54) 56) u64 64),(R (R (R Z7456 u16 16) u54 54) u80 80),(R (R u56 (R (R Z2864 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z465,(R (R Z4589 u39 39) u103 103),Z465,Z465⟩,⟨Z1402,(R Z5293 u106 106),Z1402,Z1402⟩,⟨Z2219,Z6839,Z2219,Z2219⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7568 u24 24),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z585,(R Z4819 u106 106),Z585,Z585⟩,⟨(R u29 Z1565 29),Z5598,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2330 45),(R Z7026 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3570,Z7706,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3975,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z991,Z5007,Z991,Z991⟩,⟨Z1836,Z6126,Z1836,Z1836⟩,⟨(R u49 Z2588 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4219,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1309,(R (R Z5167 u39 39) u103 103),Z1309,Z1309⟩,⟨(R u56 Z2042 56),(R (R Z6764 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7476 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z499,(R (R Z4632 u39 39) u103 103),Z499,Z499⟩,⟨Z1421,(R Z5358 u84 84),Z1421,Z1421⟩,⟨Z2242,Z6863,Z2242,Z2242⟩,⟨Z3352,(R Z7617 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z614 u80 80),(R Z4852 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R Z5627 u39 39) u103 103),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2395 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3632,Z7733,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R Z7740 u64 64),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4863,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1645,Z5654,Z1645,Z1645⟩,⟨(R u109 Z2421 109),Z7086,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z147,Z3998,Z147,Z147⟩,⟨Z999,(R Z5022 u106 106),Z999,Z999⟩,⟨Z1847,Z6182,Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z332,(R Z4228 u106 106),Z332,Z332⟩,⟨Z1323,(R Z5196 u84 84),Z1323,Z1323⟩,⟨(R u56 Z2047 56),(R (R Z6779 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2999,(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z510 u106 106),Z4733,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1426 60),(R Z5367 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2248 60),Z6872,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3385,(R (R Z7626 u54 54) u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R Z7777 u54 54),(R u65 Z32 65)⟩,⟨Z724,Z4916,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5709 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2483 u80 80),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z180,Z4055,Z180,Z180⟩,⟨(R (R (R (R u22 Z1119 22) u24 24) u30 30) u54 54),(R Z5066 u106 106),(R (R (R (R u22 Z1119 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1119 22) u24 24) u30 30) u54 54)⟩,⟨Z1863,(R (R Z6321 u16 16) u80 80),Z1863,Z1863⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7427 u16 16) u24 24) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z376 u24 24),Z4427,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1350,Z5237,Z1350,Z1350⟩,⟨(R u109 Z2121 109),Z6799,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3067 60),(R Z7505 u24 24),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z542,Z4756,Z542,Z542⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5403 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2277,Z6946,Z2277,Z2277⟩,⟨Z3456,(R Z7654 u24 24),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R Z7807 u64 64),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4947 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),(R (R (R Z5789 u39 39) u103 103) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2515 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4100,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1187,(R (R Z5107 u39 39) u103 103),Z1187,Z1187⟩,⟨(R Z1945 u54 54),Z6410,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R Z7444 u16 16) u80 80),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4523 u39 39) u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1385,(R (R Z5269 u39 39) u103 103),Z1385,Z1385⟩,⟨Z2194,(R Z6822 u24 24),Z2194,Z2194⟩,⟨(R u127 Z3244 127),Z7533,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z563,(R Z4785 u84 84),Z563,Z563⟩,⟨(R u93 Z1496 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z6985,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3508,(R (R Z7678 u24 24) u54 54),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R Z7842 u64 64),(R u1 Z102 1)⟩,⟨Z958,Z4986,Z958,Z958⟩,⟨Z1825,Z5986,Z1825,Z1825⟩,⟨(R u113 Z2553 113),Z7354,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z295,Z4172,Z295,Z295⟩,⟨Z1254,(R Z5141 u106 106),Z1254,Z1254⟩,⟨Z1966,Z6662,Z1966,Z1966⟩,⟨(R u113 Z2928 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z476,(R Z4596 u106 106),Z476,Z476⟩,⟨Z1409,(R (R Z5333 u84 84) u106 106),Z1409,Z1409⟩,⟨Z2229,Z6846,Z2229,Z2229⟩,⟨Z3323,(R Z7575 u24 24),Z3323,Z3323⟩⟩,⟨⟨Z594,(R (R Z4830 u39 39) u103 103),Z594,Z594⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5608,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7054,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3591,(R Z7713 u54 54),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z7748,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4876 u39 39) u103 103) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1654,Z5663,Z1654,Z1654⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7115 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z160,Z4008,Z160,Z160⟩,⟨Z1009,(R (R Z5031 u39 39) u103 103),Z1009,Z1009⟩,⟨Z1851,Z6237,Z1851,Z1851⟩,⟨(R u113 Z2613 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z347,(R Z4260 u84 84),Z347,Z347⟩,⟨(R Z1330 u30 30),(R (R (R Z5200 u39 39) u84 84) u103 103),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2052 u39 39),(R (R Z6783 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u127 Z3042 127),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z518,Z4738,Z518,Z518⟩,⟨Z1430,(R (R Z5375 u84 84) u106 106),Z1430,Z1430⟩,⟨Z2253,(R Z6889 u24 24),Z2253,Z2253⟩,⟨Z3413,(R Z7637 u24 24),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R Z7782 u54 54),(R u1 Z37 1)⟩,⟨Z750,Z4927,Z750,Z750⟩,⟨Z1735,(R (R (R Z5725 u39 39) u103 103) u106 106),Z1735,Z1735⟩,⟨(R Z2487 u80 80),Z7239,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z189,Z4070,Z189,Z189⟩,⟨(R Z1169 u24 24),(R Z5075 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1867,(R (R Z6338 u16 16) u80 80),Z1867,Z1867⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z7431 u16 16) u24 24) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z380,(R Z4443 u106 106),Z380,Z380⟩,⟨Z1355,Z5241,Z1355,Z1355⟩,⟨Z2150,(R Z6805 u64 64),Z2150,Z2150⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7511 u24 24) u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z546,(R Z4761 u106 106),Z546,Z546⟩,⟨(R u29 Z1475 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6952,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3464,(R (R Z7662 u24 24) u54 54),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,Z7820,(R u65 Z69 65)⟩,⟨(R u22 Z894 22),Z4969,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R Z1812 u103 103),(R Z5797 u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2519 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4126 u84 84),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1196,Z5117,Z1196,Z1196⟩,⟨(R Z1949 u54 54),(R Z6450 u24 24),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u56 Z2794 56),(R (R (R Z7448 u16 16) u54 54) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4536,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,(R Z5278 u106 106),Z1391,Z1391⟩,⟨Z2209,(R (R Z6828 u24 24) u64 64),Z2209,Z2209⟩,⟨(R u127 Z3255 127),(R Z7551 u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z569,(R Z4789 u84 84),Z569,Z569⟩,⟨(R u93 Z1532 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2319 109),(R Z6991 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3531,Z7688,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z979,(R (R Z4994 u39 39) u103 103),Z979,Z979⟩,⟨Z1829,Z6014,Z1829,Z1829⟩,⟨(R u113 Z2557 113),(R Z7383 u54 54),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z299 u86 86),Z4203,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u93 Z1281 93),(R Z5150 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,(R Z6726 u54 54),Z1971,Z1971⟩,⟨(R Z2942 u125 125),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z483,(R (R (R Z4621 u39 39) u103 103) u106 106),Z483,Z483⟩,⟨Z1413,(R Z5342 u84 84),Z1413,Z1413⟩,⟨Z2235,Z6850,Z2235,Z2235⟩,⟨Z3331,Z7582,Z3331,Z3331⟩⟩,⟨⟨Z601,Z4839,Z601,Z601⟩,⟨(R u93 Z1593 93),Z5612,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7071 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3614,Z7720,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R Z7754 u54 54),(R u65 Z24 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4904,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1658 u80 80),Z5667,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2466,(R (R Z7188 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z164,(R Z4022 u106 106),Z164,Z164⟩,⟨(R u29 (R u22 Z1044 22) 29),(R Z5057 u84 84),(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨Z1855,(R (R Z6298 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u113 Z2617 113),(R (R (R Z7418 u16 16) u54 54) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R Z4282 u39 39) u84 84) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1341,Z5222,Z1341,Z1341⟩,⟨Z2074,(R (R Z6787 u16 16) u80 80),Z2074,Z2074⟩,⟨(R Z3049 u124 124),Z7491,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z525,Z4742,Z525,Z525⟩,⟨Z1440,(R (R Z5383 u84 84) u106 106),Z1440,Z1440⟩,⟨Z2257,(R (R Z6932 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3427,(R Z7643 u24 24),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,Z7797,(R u1 Z41 1)⟩,⟨(R Z773 u80 80),Z4931,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1751,(R Z5733 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2507 113),(R Z7277 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4088,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1177,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1177,Z1177⟩,⟨(R u109 Z1905 109),Z6350,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z386,Z4452,Z386,Z386⟩,⟨Z1359,(R (R Z5250 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2156,Z6812,Z2156,Z2156⟩,⟨(R (R u60 Z3078 60) u64 64),Z7519,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z551,Z4771,Z551,Z551⟩,⟨(R u93 Z1485 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z6956,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3495,(R (R Z7668 u24 24) u54 54),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R (R Z7826 u54 54) u64 64),Z88⟩,⟨(R (R Z930 u84 84) u86 86),Z4973,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R Z1817 u103 103),(R (R Z5823 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2526 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z275,(R (R Z4158 u39 39) u103 103),Z275,Z275⟩,⟨Z1200,Z5121,Z1200,Z1200⟩,⟨Z1954,Z6506,Z1954,Z1954⟩,⟨(R u56 Z2846 56),(R (R Z7453 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4559 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,(R (R Z5286 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2213,Z6833,Z2213,Z2213⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7556 u64 64),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z579,Z4813,Z579,Z579⟩,⟨(R u29 Z1555 29),Z5589,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2326 109),(R Z7021 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3540,Z7698,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z985 u84 84),(R (R Z5004 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1833,Z6070,Z1833,Z1833⟩,⟨(R u49 Z2578 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z314,Z4211,Z314,Z314⟩,⟨(R u93 Z1293 93),Z5159,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,(R Z6752 u24 24),Z1975,Z1975⟩,⟨(R u60 Z2962 60),(R (R Z7472 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z491,(R (R Z4628 u39 39) u103 103),Z491,Z491⟩,⟨Z1418,(R Z5352 u84 84),Z1418,Z1418⟩,⟨Z2239,Z6857,Z2239,Z2239⟩,⟨Z3339,Z7598,Z3339,Z3339⟩⟩,⟨⟨Z611,Z4844,Z611,Z611⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),Z5620,(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨Z2382,(R (R Z7075 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3618,(R Z7724 u54 54),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,Z7769,(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z4911,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5680 u39 39) u103 103) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2473,(R (R Z7196 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z172,Z4032,Z172,Z172⟩,⟨(R u93 Z1088 93),Z5062,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1859,(R (R Z6310 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z357,(R (R Z4391 u39 39) u103 103),Z357,Z357⟩,⟨Z1346,(R Z5228 u106 106),Z1346,Z1346⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u60 Z3060 60),(R Z7496 u54 54),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z536,Z4746,Z536,Z536⟩,⟨(R Z1460 u84 84),(R (R (R Z5391 u39 39) u84 84) u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u60 Z2262 60),(R (R Z6940 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3451,(R Z7648 u24 24),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7802 u64 64),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4940 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1762 u106 106),(R (R (R Z5761 u39 39) u103 103) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2511 113),(R Z7291 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4094 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,Z5102,Z1181,Z1181⟩,⟨Z1924,Z6374,Z1924,Z1924⟩,⟨(R Z2731 u125 125),(R (R (R Z7439 u16 16) u54 54) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z395,Z4489,Z395,Z395⟩,⟨Z1375,(R Z5261 u106 106),Z1375,Z1375⟩,⟨Z2161,(R Z6818 u24 24),Z2161,Z2161⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64),Z7525,(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z559,Z4775,Z559,Z559⟩,⟨(R u93 Z1490 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),(R Z6976 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3501,(R (R Z7673 u24 24) u54 54),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R Z7834 u54 54),(R u1 Z92 1)⟩,⟨(R Z934 u86 86),Z4981,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1821,(R (R Z5970 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2549 113),Z7317,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z286,(R Z4163 u106 106),Z286,Z286⟩,⟨(R (R (R Z1250 u84 84) u86 86) u120 120),Z5133,(R (R (R Z1250 u84 84) u86 86) u120 120),(R (R (R Z1250 u84 84) u86 86) u120 120)⟩,⟨Z1961,Z6578,Z1961,Z1961⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7458 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z466,(R (R Z4590 u39 39) u103 103),Z466,Z466⟩,⟨Z1403,Z5298,Z1403,Z1403⟩,⟨Z2222,Z6840,Z2222,Z2222⟩,⟨Z3317,(R Z7570 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R Z588 u16 16),Z4821,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1567 29),Z5599,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2331 45),(R Z7028 u54 54),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3572,(R Z7707 u54 54),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3982,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,(R (R Z5013 u39 39) u103 103),Z992,Z992⟩,⟨Z1837,Z6138,Z1837,Z1837⟩,⟨(R u49 Z2589 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4222 u39 39) u103 103),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1311,(R Z5172 u106 106),Z1311,Z1311⟩,⟨Z2043,Z6769,Z2043,Z2043⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7477 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z502,(R Z4651 u106 106),Z502,Z502⟩,⟨(R u60 Z1422 60),(R Z5363 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2243,(R Z6864 u54 54),Z2243,Z2243⟩,⟨Z3355,(R Z7618 u54 54),Z3355,Z3355⟩⟩,⟨⟨Z615,Z4854,Z615,Z615⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R Z5632 u106 106),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2409 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3633,Z7734,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7741,(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4868 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1647,(R (R Z5655 u39 39) u103 103),Z1647,Z1647⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7089,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z148,Z4002,Z148,Z148⟩,⟨Z1003,Z5024,Z1003,Z1003⟩,⟨Z1848,Z6190,Z1848,Z1848⟩,⟨(R u113 Z2604 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z334,Z4231,Z334,Z334⟩,⟨Z1327,(R Z5197 u84 84),Z1327,Z1327⟩,⟨Z2048,(R (R Z6780 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u60 Z3009 60),(R (R Z7484 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z511 u106 106),Z4734,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1427,(R Z5368 u84 84),Z1427,Z1427⟩,⟨Z2249,(R Z6873 u64 64),Z2249,Z2249⟩,⟨Z3393,(R Z7633 u24 24),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,Z7779,(R u65 Z34 65)⟩,⟨(R Z745 u16 16),(R Z4921 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1712,(R (R Z5717 u39 39) u103 103),Z1712,Z1712⟩,⟨(R Z2484 u80 80),Z7205,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z182,Z4056,Z182,Z182⟩,⟨(R (R (R (R u22 Z1121 22) u24 24) u30 30) u54 54),Z5067,(R (R (R (R u22 Z1121 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1121 22) u24 24) u30 30) u54 54)⟩,⟨Z1864,(R (R Z6322 u16 16) u80 80),Z1864,Z1864⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z7428 u16 16) u24 24) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4435,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1352,Z5238,Z1352,Z1352⟩,⟨(R u109 Z2122 109),Z6800,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3068 60),(R Z7506 u24 24),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z543,Z4757,Z543,Z543⟩,⟨(R (R Z1465 u84 84) u124 124),Z5509,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2286,(R Z6947 u24 24),Z2286,Z2286⟩,⟨Z3458,(R Z7657 u24 24),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R Z7809 u54 54),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4966,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,(R (R Z5790 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2516 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z244,Z4104,Z244,Z244⟩,⟨Z1190,(R Z5108 u106 106),Z1190,Z1190⟩,⟨Z1946,Z6414,Z1946,Z1946⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R Z7445 u16 16) u80 80),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4524 u39 39) u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1388,(R Z5270 u106 106),Z1388,Z1388⟩,⟨Z2197,(R Z6823 u24 24),Z2197,Z2197⟩,⟨(R u127 Z3245 127),Z7546,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z564,(R Z4786 u84 84),Z564,Z564⟩,⟨(R (R u93 Z1499 93) u125 125),Z5553,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2315 109),Z6986,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3512,(R (R Z7679 u24 24) u54 54),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R (R Z7845 u54 54) u64 64),(R u1 Z103 1)⟩,⟨Z959,Z4991,Z959,Z959⟩,⟨Z1826,Z5998,Z1826,Z1826⟩,⟨(R u113 Z2554 113),Z7356,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4190 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u29 Z1255 29),Z5142,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z6666,Z1967,Z1967⟩,⟨(R u113 Z2933 113),(R (R (R Z7463 u16 16) u54 54) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,Z4599,Z478,Z478⟩,⟨Z1410,(R Z5334 u84 84),Z1410,Z1410⟩,⟨Z2230,(R Z6847 u64 64),Z2230,Z2230⟩,⟨Z3325,(R Z7576 u24 24),Z3325,Z3325⟩⟩,⟨⟨Z595,(R Z4831 u106 106),Z595,Z595⟩,⟨(R u93 Z1590 93),(R (R Z5609 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2336 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3594,Z7715,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7749 u54 54),(R u65 Z21 65)⟩,⟨Z671,(R (R Z4877 u39 39) u103 103),Z671,Z671⟩,⟨(R Z1655 u80 80),(R (R Z5664 u39 39) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7166 u54 54) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z161,Z4015,Z161,Z161⟩,⟨(R Z1014 u24 24),(R Z5036 u106 106),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1852,Z6238,Z1852,Z1852⟩,⟨(R u113 Z2614 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4270 u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1333 u30 30),(R (R Z5201 u84 84) u106 106),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2067,(R (R Z6784 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u127 Z3043 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z519,Z4739,Z519,Z519⟩,⟨(R u60 Z1431 60),(R Z5376 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2254 60),(R (R Z6902 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3417,(R (R Z7638 u24 24) u54 54),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,Z7784,(R u1 Z38 1)⟩,⟨Z767,Z4928,Z767,Z767⟩,⟨Z1736,(R (R Z5726 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2490 49),(R Z7247 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4074,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1170 u24 24),(R Z5077 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1868,(R (R Z6341 u16 16) u80 80),Z1868,Z1868⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z7432 u16 16) u24 24) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z382,(R Z4444 u106 106),Z382,Z382⟩,⟨Z1356,Z5242,Z1356,Z1356⟩,⟨Z2151,(R Z6806 u24 24),Z2151,Z2151⟩,⟨(R (R u60 Z3075 60) u64 64),Z7515,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z547,Z4763,Z547,Z547⟩,⟨(R u29 Z1477 29),(R Z5514 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6953,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3467,(R Z7664 u24 24),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7821,(R u65 Z70 65)⟩,⟨(R u22 Z896 22),Z4970,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R Z1813 u103 103),Z5802,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2521 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z262,(R Z4128 u84 84),Z262,Z262⟩,⟨Z1197,Z5118,Z1197,Z1197⟩,⟨(R Z1950 u54 54),(R Z6470 u24 24),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u127 Z2828 127),(R (R Z7450 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4555,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,Z5279,Z1393,Z1393⟩,⟨Z2210,Z6829,Z2210,Z2210⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7552 u54 54),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z573,(R Z4790 u84 84),Z573,Z573⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R Z5561 u39 39) u103 103),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u109 Z2321 109),Z7016,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3533,Z7689,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z980,(R Z4995 u106 106),Z980,Z980⟩,⟨Z1830,Z6018,Z1830,Z1830⟩,⟨(R u113 Z2558 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z4206,Z300,Z300⟩,⟨(R u93 Z1286 93),Z5151,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,(R (R Z6733 u16 16) u80 80),Z1972,Z1972⟩,⟨Z2946,(R (R Z7468 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z485,(R (R (R Z4623 u39 39) u103 103) u106 106),Z485,Z485⟩,⟨Z1414,(R (R Z5345 u84 84) u106 106),Z1414,Z1414⟩,⟨Z2236,(R Z6851 u54 54),Z2236,Z2236⟩,⟨Z3333,(R Z7583 u54 54),Z3333,Z3333⟩⟩,⟨⟨Z605,Z4840,Z605,Z605⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5617 u39 39) u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2357 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3615,Z7721,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R Z7758 u64 64),(R u65 Z25 65)⟩,⟨Z714,(R Z4905 u84 84),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5672 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2467,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z165,(R Z4023 u106 106),Z165,Z165⟩,⟨(R u29 (R u22 Z1050 22) 29),Z5059,(R u29 (R u22 Z1050 22) 29),(R u29 (R u22 Z1050 22) 29)⟩,⟨Z1856,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1856,Z1856⟩,⟨Z2628,(R (R Z7420 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4288 u84 84) u106 106),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1343,Z5223,Z1343,Z1343⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z6788 u16 16) u54 54) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u60 Z3054 60),Z7492,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z529,(R (R Z4743 u39 39) u103 103),Z529,Z529⟩,⟨Z1442,(R Z5384 u84 84),Z1442,Z1442⟩,⟨(R u60 Z2258 60),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3428,(R Z7644 u24 24),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R Z7798 u54 54),(R u1 Z42 1)⟩,⟨(R Z774 u80 80),Z4932,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1759 u106 106),Z5738,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2508 113),(R Z7278 u54 54),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,(R (R Z4090 u39 39) u103 103),Z194,Z194⟩,⟨Z1178,(R (R Z5081 u84 84) u106 106),Z1178,Z1178⟩,⟨(R u109 Z1906 109),Z6358,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z389,Z4470,Z389,Z389⟩,⟨Z1360,Z5253,Z1360,Z1360⟩,⟨Z2157,(R Z6813 u54 54),Z2157,Z2157⟩,⟨(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R Z7521 u64 64),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z555,Z4772,Z555,Z555⟩,⟨(R u93 Z1486 93),Z5527,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),(R Z6959 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3496,(R Z7670 u24 24),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,Z7830,(R u1 Z89 1)⟩,⟨(R (R Z931 u84 84) u86 86),Z4974,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1818,(R Z5838 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2530 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z277,(R (R Z4159 u39 39) u103 103),Z277,Z277⟩,⟨Z1235,Z5122,Z1235,Z1235⟩,⟨Z1956,Z6510,Z1956,Z1956⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R Z7454 u16 16) u80 80),(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨Z455,(R (R Z4560 u39 39) u103 103),Z455,Z455⟩,⟨Z1400,(R (R Z5287 u39 39) u103 103),Z1400,Z1400⟩,⟨Z2217,(R Z6834 u54 54),Z2217,Z2217⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7560 u54 54) u64 64),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z580,Z4815,Z580,Z580⟩,⟨(R u29 Z1556 29),(R (R Z5590 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7022 u54 54),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3564,Z7699,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z986 u84 84),(R Z5005 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1834,Z6078,Z1834,Z1834⟩,⟨(R u49 Z2579 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z317,Z4216,Z317,Z317⟩,⟨Z1304,(R (R (R Z5165 u39 39) u103 103) u106 106),Z1304,Z1304⟩,⟨Z1976,Z6758,Z1976,Z1976⟩,⟨(R u62 Z2963 62),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z496,(R (R Z4630 u39 39) u103 103),Z496,Z496⟩,⟨Z1419,(R Z5353 u84 84),Z1419,Z1419⟩,⟨Z2240,(R Z6858 u54 54),Z2240,Z2240⟩,⟨Z3341,Z7606,Z3341,Z3341⟩⟩,⟨⟨(R Z612 u80 80),Z4850,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z5625 u39 39) u103 103) u106 106),(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2383 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3619,(R (R Z7726 u54 54) u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,Z7770,(R u65 Z29 65)⟩,⟨(R Z720 u80 80),Z4912,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5681 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2475,(R (R (R Z7197 u16 16) u54 54) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z174,Z4050,Z174,Z174⟩,⟨(R Z1091 u86 86),Z5063,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1860,(R (R Z6313 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z360,Z4403,Z360,Z360⟩,⟨Z1347,Z5229,Z1347,Z1347⟩,⟨(R (R Z2081 u103 103) u120 120),Z6793,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u60 Z3061 60),Z7498,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z537,Z4751,Z537,Z537⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z5392 u39 39) u84 84) u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2264,(R (R (R Z6941 u16 16) u54 54) u80 80),Z2264,Z2264⟩,⟨Z3452,(R Z7649 u24 24),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R Z7803 u54 54),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4941 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1763 u106 106),(R (R Z5762 u39 39) u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2512 113),(R Z7292 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4095 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1182,Z5103,Z1182,Z1182⟩,⟨Z1925,Z6378,Z1925,Z1925⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7441 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z398,Z4491,Z398,Z398⟩,⟨Z1380,Z5262,Z1380,Z1380⟩,⟨Z2162,(R Z6819 u24 24),Z2162,Z2162⟩,⟨(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62),(R Z7526 u54 54),(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62)⟩⟩,⟨⟨Z560,(R (R Z4776 u39 39) u103 103),Z560,Z560⟩,⟨(R u93 Z1491 93),(R Z5544 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2305 45),(R (R Z6977 u24 24) u54 54),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3503,(R Z7674 u24 24),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R (R Z7836 u54 54) u64 64),(R u1 Z99 1)⟩,⟨Z936,Z4982,Z936,Z936⟩,⟨Z1822,Z5974,Z1822,Z1822⟩,⟨(R u113 Z2550 113),Z7318,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z288,(R Z4164 u106 106),Z288,Z288⟩,⟨(R (R Z1251 u86 86) u120 120),Z5138,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z1962,Z6606,Z1962,Z1962⟩,⟨(R (R u56 (R (R Z2866 u24 24) u54 54) 56) u64 64),(R (R Z7459 u16 16) u80 80),(R (R u56 (R (R Z2866 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z471,(R (R Z4591 u39 39) u103 103),Z471,Z471⟩,⟨Z1406,(R Z5328 u84 84),Z1406,Z1406⟩,⟨Z2223,Z6841,Z2223,Z2223⟩,⟨Z3319,(R Z7571 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R Z590 u16 16),Z4827,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7030 u54 54) u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3574,Z7709,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z139,Z3983,Z139,Z139⟩,⟨Z993,(R Z5014 u106 106),Z993,Z993⟩,⟨Z1838,Z6146,Z1838,Z1838⟩,⟨(R u49 Z2590 49),(R (R (R Z7406 u16 16) u54 54) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z328,(R (R Z4223 u39 39) u103 103),Z328,Z328⟩,⟨Z1315,(R Z5173 u106 106),Z1315,Z1315⟩,⟨(R u56 Z2044 56),Z6771,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4655 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u60 Z1423 60),(R Z5364 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2245 60),(R Z6868 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3357,Z7620,Z3357,Z3357⟩⟩,⟨⟨(R Z616 u80 80),Z4859,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1637,(R Z5633 u106 106),Z1637,Z1637⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7082,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3635,Z7735,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z7742,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4869 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1650,(R Z5656 u106 106),Z1650,Z1650⟩,⟨Z2435,(R Z7095 u24 24),Z2435,Z2435⟩⟩,⟨⟨Z158,Z4006,Z158,Z158⟩,⟨Z1004,(R (R (R Z5029 u39 39) u103 103) u106 106),Z1004,Z1004⟩,⟨Z1849,Z6210,Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z340,Z4235,Z340,Z340⟩,⟨(R Z1328 u30 30),(R Z5198 u84 84),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u56 Z2049 56),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u127 Z3037 127),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z512,(R Z4735 u84 84),Z512,Z512⟩,⟨(R u60 Z1428 60),(R Z5373 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2250 60),(R (R Z6877 u54 54) u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3395,(R Z7634 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z7780,Z35⟩,⟨(R Z747 u16 16),Z4923,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1723,(R Z5718 u106 106),Z1723,Z1723⟩,⟨(R Z2485 u80 80),Z7208,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z185,Z4065,Z185,Z185⟩,⟨Z1148,Z5068,Z1148,Z1148⟩,⟨Z1865,(R (R Z6326 u16 16) u80 80),Z1865,Z1865⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R (R Z7429 u16 16) u24 24) u54 54) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4439 u39 39) u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1353,(R (R Z5239 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u109 Z2128 109),(R Z6801 u54 54),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3072 60),(R (R Z7507 u24 24) u54 54),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z544,Z4759,Z544,Z544⟩,⟨(R u29 Z1473 29),Z5510,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6949,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3460,(R Z7660 u24 24),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R (R Z7811 u54 54) u64 64),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4967,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1791 u39 39),(R (R Z5791 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2517 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z4123,Z247,Z247⟩,⟨Z1193,Z5109,Z1193,Z1193⟩,⟨(R Z1947 u54 54),Z6422,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2787,(R (R Z7446 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z406,(R Z4527 u106 106),Z406,Z406⟩,⟨Z1389,Z5272,Z1389,Z1389⟩,⟨Z2198,(R (R Z6824 u24 24) u54 54),Z2198,Z2198⟩,⟨(R u127 Z3246 127),Z7548,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z565,(R Z4787 u84 84),Z565,Z565⟩,⟨(R u93 Z1527 93),Z5554,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2317 109),(R Z6987 u54 54),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3527,(R (R (R Z7681 u24 24) u54 54) u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R (R Z7847 u54 54) u64 64),(R u1 Z104 1)⟩,⟨Z960,Z4992,Z960,Z960⟩,⟨Z1827,Z6002,Z1827,Z1827⟩,⟨(R u113 Z2555 113),Z7371,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4192 u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u29 Z1266 29),Z5143,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1968,(R (R Z6716 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u113 Z2934 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z480,Z4603,Z480,Z480⟩,⟨Z1411,(R Z5335 u84 84),Z1411,Z1411⟩,⟨Z2231,Z6848,Z2231,Z2231⟩,⟨Z3327,(R (R Z7577 u24 24) u64 64),Z3327,Z3327⟩⟩,⟨⟨Z599,Z4833,Z599,Z599⟩,⟨(R u93 Z1591 93),(R Z5610 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7069 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3596,Z7716,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7751,(R u65 Z22 65)⟩,⟨(R Z693 u16 16),(R (R Z4878 u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1656 u80 80),(R Z5665 u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7171 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z162,(R (R Z4019 u39 39) u103 103),Z162,Z162⟩,⟨(R Z1015 u24 24),(R Z5037 u106 106),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1853,Z6270,Z1853,Z1853⟩,⟨(R u113 Z2615 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4275 u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1335,(R Z5202 u84 84),Z1335,Z1335⟩,⟨Z2069,(R (R Z6785 u16 16) u80 80),Z2069,Z2069⟩,⟨(R u127 Z3044 127),(R Z7489 u24 24),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z522,Z4740,Z522,Z522⟩,⟨(R u60 Z1432 60),(R Z5377 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2255,Z6903,Z2255,Z2255⟩,⟨Z3422,(R Z7639 u24 24),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R Z7786 u64 64),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),(R (R Z4929 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1737,(R (R Z5727 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u49 Z2505 49),Z7258,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4078,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1172 u24 24),(R Z5078 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1869,(R (R Z6342 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u113 Z2708 113),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z383,Z4446,Z383,Z383⟩,⟨Z1357,Z5247,Z1357,Z1357⟩,⟨Z2152,Z6807,Z2152,Z2152⟩,⟨(R u60 Z3076 60),Z7516,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z548,(R Z4768 u84 84),Z548,Z548⟩,⟨(R (R (R u29 Z1483 29) u30 30) u61 61),Z5516,(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R (R u29 Z1483 29) u30 30) u61 61)⟩,⟨(R Z2293 u124 124),(R Z6954 u54 54),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3488,(R Z7665 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R Z7822 u64 64),(R u65 Z71 65)⟩,⟨Z907,(R (R Z4971 u39 39) u103 103),Z907,Z907⟩,⟨(R Z1814 u103 103),(R (R (R Z5817 u39 39) u103 103) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2522,(R (R (R Z7302 u16 16) u54 54) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u22 Z263 22),Z4138,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1198,(R (R Z5119 u39 39) u103 103),Z1198,Z1198⟩,⟨Z1951,Z6494,Z1951,Z1951⟩,⟨(R u127 Z2831 127),(R (R Z7451 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4557 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z5280,Z1394,Z1394⟩,⟨Z2211,Z6830,Z2211,Z2211⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7554,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z574,(R (R (R Z4791 u39 39) u84 84) u103 103),Z574,Z574⟩,⟨Z1553,Z5572,Z1553,Z1553⟩,⟨(R u109 Z2322 109),(R Z7017 u54 54),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3536,Z7691,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z983 u84 84),Z4997,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1831,Z6030,Z1831,Z1831⟩,⟨Z2574,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z302,Z4207,Z302,Z302⟩,⟨(R u93 Z1287 93),(R (R Z5157 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,(R Z6736 u24 24),Z1973,Z1973⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R (R Z7469 u16 16) u54 54) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z486,(R (R (R Z4624 u39 39) u103 103) u106 106),Z486,Z486⟩,⟨Z1416,(R Z5346 u84 84),Z1416,Z1416⟩,⟨Z2237,(R Z6855 u64 64),Z2237,Z2237⟩,⟨Z3335,Z7586,Z3335,Z3335⟩⟩,⟨⟨Z606,(R (R Z4841 u39 39) u103 103),Z606,Z606⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5618 u106 106),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2359 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3616,(R Z7722 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3679,(R Z7760 u54 54),(R u65 Z26 65)⟩,⟨Z715,Z4907,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5674,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2469,(R (R Z7191 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z166,(R Z4024 u106 106),Z166,Z166⟩,⟨(R u93 Z1082 93),Z5060,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1857,(R (R Z6306 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7421 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z353,(R Z4296 u84 84),Z353,Z353⟩,⟨Z1344,Z5224,Z1344,Z1344⟩,⟨(R Z2078 u103 103),(R (R Z6790 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u60 Z3055 60),Z7494,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z531,(R Z4744 u106 106),Z531,Z531⟩,⟨Z1445,(R Z5385 u84 84),Z1445,Z1445⟩,⟨(R u60 Z2259 60),(R (R Z6938 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3433,(R Z7645 u24 24),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,Z7800,(R u1 Z43 1)⟩,⟨Z776,(R Z4938 u84 84),Z776,Z776⟩,⟨(R Z1760 u106 106),(R (R Z5753 u39 39) u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2509 113),(R Z7282 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4091 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1179,(R Z5082 u84 84),Z1179,Z1179⟩,⟨(R u109 Z1917 109),Z6362,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z391,Z4476,Z391,Z391⟩,⟨Z1368,Z5259,Z1368,Z1368⟩,⟨Z2158,Z6815,Z2158,Z2158⟩,⟨(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64),Z7522,(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z556,Z4773,Z556,Z556⟩,⟨(R u93 Z1487 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2301 45),(R Z6971 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3498,(R Z7671 u24 24),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R Z7831 u64 64),(R u1 Z90 1)⟩,⟨(R (R Z932 u84 84) u86 86),Z4979,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1819,Z5954,Z1819,Z1819⟩,⟨(R u49 Z2531 49),Z7309,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z282,(R (R Z4160 u39 39) u103 103),Z282,Z282⟩,⟨(R (R Z1248 u84 84) u86 86),Z5128,(R (R Z1248 u84 84) u86 86),(R (R Z1248 u84 84) u86 86)⟩,⟨Z1957,Z6542,Z1957,Z1957⟩,⟨(R (R u56 (R (R Z2862 u24 24) u54 54) 56) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u56 (R (R Z2862 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z459,(R Z4563 u106 106),Z459,Z459⟩,⟨Z1401,(R Z5292 u106 106),Z1401,Z1401⟩,⟨Z2218,(R Z6838 u64 64),Z2218,Z2218⟩,⟨(R u127 Z3300 127),(R Z7567 u24 24),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z581,(R (R Z4818 u39 39) u103 103),Z581,Z581⟩,⟨(R u29 Z1564 29),Z5593,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2329,Z7024,Z2329,Z2329⟩,⟨Z3566,Z7705,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3974,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z988,Z5006,Z988,Z988⟩,⟨Z1835,Z6114,Z1835,Z1835⟩,⟨(R u49 Z2587 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z322 u39 39),Z4218,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1307,(R (R Z5166 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2030,Z6761,Z2030,Z2030⟩,⟨(R u62 Z2965 62),(R (R (R Z7474 u16 16) u54 54) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z497,(R (R Z4631 u39 39) u103 103),Z497,Z497⟩,⟨(R u60 Z1420 60),(R Z5354 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2241,(R Z6862 u64 64),Z2241,Z2241⟩,⟨Z3351,Z7612,Z3351,Z3351⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4851 u39 39) u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R Z5626 u39 39) u103 103),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2386 45),(R (R Z7079 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3620,Z7730,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R Z7775 u64 64),(R u65 Z30 65)⟩,⟨(R Z721 u80 80),(R (R Z4913 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5682 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2478,(R (R Z7199 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z176,Z4051,Z176,Z176⟩,⟨(R u22 Z1101 22),Z5064,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1861,(R (R Z6314 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u56 Z2647 56),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z366,Z4422,Z366,Z366⟩,⟨Z1348,Z5230,Z1348,Z1348⟩,⟨(R Z2082 u120 120),(R Z6794 u24 24),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u60 Z3062 60),(R Z7500 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z539,(R Z4752 u84 84),Z539,Z539⟩,⟨(R Z1462 u124 124),(R (R Z5397 u84 84) u106 106),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2273,(R (R Z6944 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3454,(R Z7652 u24 24),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,Z7805,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4942 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R (R Z5763 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2513 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4096 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1184,Z5104,Z1184,Z1184⟩,⟨Z1935,Z6386,Z1935,Z1935⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z7442 u16 16) u80 80),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z401 u80 80),Z4496,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1381,Z5263,Z1381,Z1381⟩,⟨Z2189,(R Z6820 u24 24),Z2189,Z2189⟩,⟨(R u127 Z3242 127),Z7527,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z561,(R Z4777 u106 106),Z561,Z561⟩,⟨(R u93 Z1493 93),Z5545,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6978 u24 24),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3505,(R Z7675 u24 24),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,Z7840,(R u1 Z100 1)⟩,⟨Z941,(R (R Z4983 u39 39) u103 103),Z941,Z941⟩,⟨Z1823,Z5978,Z1823,Z1823⟩,⟨(R u113 Z2551 113),Z7326,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z291,Z4167,Z291,Z291⟩,⟨(R (R Z1252 u84 84) u120 120),Z5139,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1963,Z6630,Z1963,Z1963⟩,⟨(R u113 Z2921 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z472,(R (R Z4592 u39 39) u103 103),Z472,Z472⟩,⟨Z1407,(R Z5329 u84 84),Z1407,Z1407⟩,⟨Z2224,Z6842,Z2224,Z2224⟩,⟨Z3320,(R Z7572 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R Z591 u16 16),Z4828,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5601 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2333 45),(R (R Z7038 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3579,Z7710,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,(R Z3986 u84 84),Z141,Z141⟩,⟨Z997,Z5015,Z997,Z997⟩,⟨Z1845,(R (R Z6174 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u49 Z2591 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z329,(R (R Z4224 u39 39) u103 103),Z329,Z329⟩,⟨Z1321,Z5178,Z1321,Z1321⟩,⟨Z2045,Z6772,Z2045,Z2045⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7480 u16 16) u54 54) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4656 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1424,(R (R (R Z5365 u39 39) u84 84) u103 103),Z1424,Z1424⟩,⟨Z2246,(R Z6869 u54 54),Z2246,Z2246⟩,⟨Z3359,Z7621,Z3359,Z3359⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4860 u39 39) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1641,Z5638,Z1641,Z1641⟩,⟨(R u109 Z2412 109),(R Z7083 u24 24),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3637,(R Z7736 u54 54),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33079 ok33079)
