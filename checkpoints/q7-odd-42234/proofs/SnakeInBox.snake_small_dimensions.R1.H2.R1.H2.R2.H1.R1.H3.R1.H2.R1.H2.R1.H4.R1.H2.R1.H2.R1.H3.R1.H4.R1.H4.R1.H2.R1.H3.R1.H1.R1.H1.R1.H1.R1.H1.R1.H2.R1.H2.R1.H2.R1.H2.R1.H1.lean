import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3522851) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 102264782405656) (lf 15503515811) (lf 15503515811)) (lf 56630687948871) (lf 136905372803303)) (node (node (lf 1302673) (lf 3195211) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 15705260138) (lf 11879686315) (lf 11879686315)) (lf 7315497029) (lf 62129856929895)) (node (node (lf 1253401) (lf 3441009) (lf 1253401) (lf 1253401)) (lf 12349390998) (lf 1531270608053633044) (lf 9445818464106941382832)) (node (node (lf 2080595991) (lf 16912449541) (lf 2080595991) (lf 2080595991)) (lf 11732696719070832476190) (lf 139103053766813) (lf 141304359002361))) (node (node (node (lf 73733) (lf 3195179) (lf 73733) (lf 73733)) (node (lf 97318121824421) (lf 14631108648) (lf 97318121824421) (lf 97318121824421)) (lf 1646665) (lf 61030211084363)) (node (node (lf 1319057) (lf 3424599) (lf 1319057) (lf 1319057)) (node (lf 4228243499) (lf 131957099724906) (lf 4228243499) (lf 4228243499)) (lf 6376005711) (lf 110620845065368920025317422)) (node (node (lf 119309428007063) (lf 3506553) (lf 119309428007063) (lf 119309428007063)) (lf 16711622809) (lf 1540278906820018198) (lf 140754200363224)) (node (node (lf 14966841503) (lf 14228185172) (lf 14966841503) (lf 14966841503)) (lf 4094107681) (lf 140202699612375) (lf 3326211))) (node (node (node (lf 1630343) (lf 3506491) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034107016) (lf 136351925076026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128107132035269) (lf 1941613)) (node (node (lf 46730922074131) (lf 3490145) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 16040714439) (lf 140203773452463)) (node (node (lf 120407060603027) (lf 3506559) (lf 120407060603027) (lf 120407060603027)) (lf 103916399583387) (lf 136903762043033) (lf 1711436586065559612)) (node (node (lf 3422871587) (lf 16912539772) (lf 3422871587) (lf 3422871587)) (lf 13624713411) (lf 1585318752055590944) (lf 3293453))) (node (node (node (lf 630829) (lf 3490115) (lf 630829) (lf 630829)) (node (lf 129205167022243) (lf 126458065109076) (lf 129205167022243) (lf 129205167022243)) (lf 129207314784459) (lf 68726792429613)) (node (node (lf 47830433718291) (lf 3391851) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 941365585509941392) (lf 1657386792661942320)) (node (node (lf 6241624093) (lf 14227767301) (lf 6241624093) (lf 6241624093)) (lf 12685107373) (lf 999920078253801626) (lf 69826438225983)) (node (node (lf 11611185315) (lf 1786001) (lf 11611185315) (lf 11611185315)) (lf 117111747289283) (lf 196819964190790) (lf 3227927)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326245) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663461) (lf 14630977560) (lf 26940786663461) (lf 26940786663461)) (lf 118210990497987) (lf 136904835915945)) (node (node (lf 1433735) (lf 3178833) (lf 1433735) (lf 1433735)) (node (lf 11879686309) (lf 17047437438) (lf 11879686309) (lf 11879686309)) (lf 14832738507) (lf 69826572574823)) (node (node (lf 18143619768329) (lf 3539313) (lf 18143619768329) (lf 18143619768329)) (lf 3825541145) (lf 119311307415701) (lf 679987)) (node (node (lf 6375596055) (lf 1187847) (lf 6375596055) (lf 6375596055)) (lf 140200551866543) (lf 1135028616763637916) (lf 141304291885304))) (node (node (node (lf 1122437) (lf 3457325) (lf 1122437) (lf 1122437)) (node (lf 128105521160359) (lf 131952670539816) (lf 128105521160359) (lf 128105521160359)) (lf 1477224663142154308) (lf 13355938164705535279146)) (node (node (lf 1543675923) (lf 3178845) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 136355548954736) (lf 7449600047) (lf 7449600047)) (lf 7449731147) (lf 140203907735787)) (node (node (lf 7969714099905612644488) (lf 3375485) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638710399019) (lf 119311441649815) (lf 1153058409375531192)) (node (node (lf 270367) (lf 1785991) (lf 270367) (lf 270367)) (lf 1441185969646010400) (lf 140202699579599) (lf 3482023))) (node (node (node (lf 79791760533807327459983364) (lf 3309885) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 117661166649416) (lf 58827831894059) (lf 58827831894059)) (lf 7969930299079227113608) (lf 62129722712109)) (node (node (lf 10182981046450943836164) (lf 3391845) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 62125695672361) (lf 5436465225) (lf 9372026984762365821102)) (node (node (lf 120409073901723) (lf 1106053) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844155546) (lf 136903761928345) (lf 141304224653533)) (node (node (lf 11476967587) (lf 10201735192) (lf 11476967587) (lf 11476967587)) (lf 1663171) (lf 1892547) (lf 3244303))) (node (node (node (lf 1679505) (lf 3342661) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 138552693194836) (lf 1417261) (lf 1417261)) (lf 129207314768067) (lf 132507057873101)) (node (node (lf 10256777031044682629126) (lf 3539307) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12617973924) (lf 5839167571) (lf 141303419363561)) (node (node (lf 14832345243) (lf 1785861) (lf 14832345243) (lf 14832345243)) (lf 139100906021021) (lf 6241820749) (lf 14093884496544365527102)) (node (node (lf 56627600613411) (lf 15436226662) (lf 56627600613411) (lf 56627600613411)) (lf 954873085387358340) (lf 1612349146650951718) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 131951596797976) (lf 26940786663433) (lf 26940786663433)) (lf 127008023060679) (lf 132506789159081)) (node (node (lf 1695919) (lf 3375445) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 16643981412) (lf 15906349229) (lf 15906349229)) (lf 15906513101) (lf 69826572574767)) (node (node (lf 10330428900450345598996) (lf 3473779) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1515689) (lf 118761551593620) (lf 25233924152)) (node (node (lf 10805829783) (lf 10201653272) (lf 10805829783) (lf 10805829783)) (lf 1144019321196232862) (lf 8523604055) (lf 3162371))) (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 109963645616186) (lf 128104447385737) (lf 128104447385737)) (lf 114912455614661) (lf 15906726091)) (node (node (lf 3422740499) (lf 3211615) (lf 3422740499) (lf 3422740499)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (lf 14027448523) (lf 132507192058063)) (node (node (lf 7969822190145161560200) (lf 3473789) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 67624193450027) (lf 118761685827734) (lf 8523833451)) (node (node (lf 270361) (lf 15436144742) (lf 270361) (lf 270361)) (lf 1597507) (lf 1144036915530088606) (lf 3178761))) (node (node (node (lf 7379382255801213173892) (lf 3375425) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218878664867) (lf 128656283091016) (lf 96218878664867) (lf 96218878664867)) (lf 8560262142083443753096) (lf 68726792478797)) (node (node (lf 117108525670547) (lf 3539301) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 1286173) (lf 10200743941) (lf 1286173) (lf 1286173)) (lf 4094124077) (lf 1117012018962432152) (lf 140754468831452)) (node (node (lf 1400995) (lf 12483436602) (lf 1400995) (lf 1400995)) (lf 55531042021443) (lf 128658297077922) (lf 3424531))) (node (node (node (lf 918828892453732484) (lf 3342663) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234859) (lf 126458199326806) (lf 7315234859) (lf 7315234859)) (lf 5436448843) (lf 139104396091597)) (node (node (lf 10671562903) (lf 3342701) (lf 10671562903) (lf 10671562903)) (lf 103366442385556) (lf 5839151123) (lf 141303419347177)) (node (node (lf 12684861589) (lf 15435874309) (lf 12684861589) (lf 12684861589)) (lf 1564735) (lf 8389369885) (lf 141304358887615)) (node (node (lf 10847144907794593103878) (lf 16107315312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 47833655337027) (lf 15638257831) (lf 3162395)))) (node (node (node (node (lf 1597587) (lf 3457321) (lf 1597587) (lf 1597587)) (node (lf 10920688686960707141640) (lf 102265856147496) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7896134315035445444742) (lf 1080992019110232232)) (node (node (lf 270353) (lf 3490133) (lf 270353) (lf 270353)) (node (lf 3288719399) (lf 131956831289446) (lf 3288719399) (lf 3288719399)) (lf 8707854109071898132676) (lf 69826438324303)) (node (node (lf 84122774184073) (lf 3408249) (lf 84122774184073) (lf 84122774184073)) (lf 16711622825) (lf 52232641470535) (lf 141303956185305)) (node (node (lf 12819095707) (lf 12483354682) (lf 12819095707) (lf 12819095707)) (lf 4228325425) (lf 69825364418639) (lf 3227907))) (node (node (node (lf 581639) (lf 3277107) (lf 581639) (lf 581639)) (node (lf 8560118009301034123428) (lf 12483067962) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 114912455614601) (lf 16040943787)) (node (node (lf 10403094675) (lf 3375457) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 13893198023) (lf 140203773485287)) (node (node (lf 1270031589472165906) (lf 3383707) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 94905178115550791936065562) (lf 136903762043093) (lf 68727732019293)) (node (node (lf 2617548835) (lf 16107233392) (lf 2617548835) (lf 2617548835)) (lf 5033746499) (lf 6376103969) (lf 3178765))) (node (node (node (lf 630801) (lf 3506497) (lf 630801) (lf 630801)) (node (lf 129204227498147) (lf 139651399532616) (lf 129204227498147) (lf 129204227498147)) (lf 120410416455883) (lf 62129722662957)) (node (node (lf 14295441557) (lf 3457383) (lf 14295441557) (lf 14295441557)) (lf 1080961229026328720) (lf 114912858317001) (lf 1657386792662171728)) (node (node (lf 4093911069) (lf 12482723845) (lf 4093911069) (lf 4093911069)) (lf 68723570860061) (lf 121510733373595) (lf 2089087)) (node (node (lf 55528357437477) (lf 14228267092) (lf 55528357437477) (lf 55528357437477)) (lf 97926090784102505085681668) (lf 195719848296484) (lf 3227925))) (node (node (node (lf 385055) (lf 3457353) (lf 385055) (lf 385055)) (node (lf 4094009381) (lf 138552827412566) (lf 4094009381) (lf 4094009381)) (lf 5436448837) (lf 1080994218401956012)) (node (node (lf 118208171532435) (lf 3309935) (lf 118208171532435) (lf 118208171532435)) (lf 12819161239) (lf 46734814781461) (lf 9445818464107210014928)) (node (node (lf 1302559) (lf 16107044869) (lf 1302559) (lf 1302559)) (lf 8523341871) (lf 121510733455565) (lf 140754603065534)) (node (node (lf 11745435815) (lf 16912621692) (lf 11745435815) (lf 11745435815)) (lf 56630687899719) (lf 16040911015) (lf 3440925))))) (node (node (node (node (node (lf 286739) (lf 3178789) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 109961363914776) (lf 15503581351) (lf 15503581351)) (lf 98530627489893313900199942) (lf 132506789404873)) (node (node (lf 1433745) (lf 3244363) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 16107913328) (lf 11611234469) (lf 11611234469)) (lf 7315628109) (lf 69826572574827)) (node (node (lf 18143619768341) (lf 3457393) (lf 18143619768341) (lf 18143619768341)) (lf 104465954029718) (lf 1531274456545656852) (lf 9445818463007429755056)) (node (node (lf 4228112411) (lf 16912523388) (lf 4228112411) (lf 4228112411)) (lf 12819325103) (lf 139103053717709) (lf 141304359002353))) (node (node (node (lf 172037) (lf 3244331) (lf 172037) (lf 172037)) (node (lf 92919941079177) (lf 11275108392) (lf 92919941079177) (lf 92919941079177)) (lf 44535120453701) (lf 61030211084331)) (node (node (lf 1450129) (lf 3473751) (lf 1450129) (lf 1450129)) (node (lf 7449468971) (lf 136355146301546) (lf 7449468971) (lf 7449468971)) (lf 7449747535) (lf 110621361578709332567638062)) (node (node (lf 101715094446217) (lf 3539321) (lf 101715094446217) (lf 101715094446217)) (lf 136901614182553) (lf 1540282755446259734) (lf 140754200363192)) (node (node (lf 1318945) (lf 14362001415) (lf 1318945) (lf 1318945)) (lf 4094042145) (lf 122610245099679) (lf 3350935))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 138550948364346) (lf 1400875) (lf 1400875)) (lf 128107668906181) (lf 62129722712165)) (node (node (lf 46731190509587) (lf 3514795) (lf 46731190509587) (lf 46731190509587)) (lf 3288719401) (lf 16040845519) (lf 9372026984762366017742)) (node (node (lf 120409073885339) (lf 3539327) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 136903762026697) (lf 14020088513050138345532)) (node (node (lf 3422904355) (lf 17046683655) (lf 3422904355) (lf 3422904355)) (lf 1614019) (lf 193520355377184) (lf 3326221))) (node (node (node (lf 9887797121271134814212) (lf 3178821) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 128657088397396) (lf 837765199746654370) (lf 837765199746654370)) (lf 120410416439491) (lf 110016382146554406048989228)) (node (node (lf 47830836387863) (lf 3441003) (lf 47830836387863) (lf 47830836387863)) (lf 1378133375235407890) (lf 1080978823360118928) (lf 1657386792527724592)) (node (node (lf 85837127663781805736280084) (lf 14228168788) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107357) (lf 120960977551514) (lf 1720444884832075870)) (node (node (lf 11611218085) (lf 819217) (lf 11611218085) (lf 11611218085)) (lf 117111747322053) (lf 196819964190758) (lf 3277079)))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 10201366552) (lf 31338833174565) (lf 31338833174565)) (lf 127007083520195) (lf 128108608430249)) (node (node (lf 1695879) (lf 3211601) (lf 1695879) (lf 1695879)) (node (lf 12685025453) (lf 15435874404) (lf 12685025453) (lf 12685025453)) (lf 15906480331) (lf 62129856897103)) (node (node (lf 18143619751945) (lf 3359091) (lf 18143619751945) (lf 18143619751945)) (lf 8120639529) (lf 121510330671253) (lf 203417839091762)) (node (node (lf 6375858207) (lf 1105937) (lf 6375858207) (lf 6375858207)) (lf 140200551866527) (lf 1135028616360984732) (lf 141304291885296))) (node (node (node (lf 1220741) (lf 3440943) (lf 1220741) (lf 1220741)) (node (lf 97318121808009) (lf 136350717116456) (lf 97318121808009) (lf 97318121808009)) (lf 1477220814650114056) (lf 13355992207901063725098)) (node (node (lf 1812111379) (lf 3277149) (lf 1812111379) (lf 1812111379)) (node (lf 91277957943850287122169894) (lf 138554572243056) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6375989319) (lf 132507192090831)) (node (node (lf 7969822190145161576596) (lf 3391869) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33539064487979) (lf 122609976533143) (lf 8523849851)) (node (node (lf 2214830105) (lf 819207) (lf 2214830105) (lf 2214830105)) (lf 1441185969645944864) (lf 140202699579551) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 3277119) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831861283) (lf 14631370824) (lf 58827831861283) (lf 58827831861283)) (lf 8560226109437932765320) (lf 68726792478821)) (node (node (lf 10268876947) (lf 3424613) (lf 10268876947) (lf 10268876947)) (lf 7583703085) (lf 62127843434569) (lf 9372026984762097385646)) (node (node (lf 120409073868947) (lf 1187845) (lf 120409073868947) (lf 120409073868947)) (lf 103366643761306) (lf 1117012018962530504) (lf 141304224653501)) (node (node (lf 1351843) (lf 11274616849) (lf 1351843) (lf 1351843)) (lf 1613893) (lf 1892515) (lf 3260687))) (node (node (node (lf 1417373) (lf 3162439) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 139652204838996) (lf 3288703019) (lf 3288703019)) (lf 981897982156300482) (lf 132507057873069)) (node (node (lf 87421443301523) (lf 3178861) (lf 87421443301523) (lf 87421443301523)) (lf 12617973908) (lf 5704933443) (lf 132507192074449)) (node (node (lf 10805813397) (lf 1785989) (lf 10805813397) (lf 10805813397)) (lf 16980091053) (lf 8389369941) (lf 1720444884026638398)) (node (node (lf 56628003282983) (lf 15704342545) (lf 56628003282983) (lf 56628003282983)) (lf 954875284410613892) (lf 1612349146650951718) (lf 3473689)))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 31339370061861) (lf 136349643374616) (lf 31339370061861) (lf 31339370061861)) (lf 118211393151171) (lf 136904835670185)) (node (node (lf 927837191354318982) (lf 3391829) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 16912449636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832738501) (lf 69826438324327)) (node (node (lf 10330428896601853558792) (lf 3506547) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1515673) (lf 120960574849172) (lf 25233924152)) (node (node (lf 12819112095) (lf 11274616839) (lf 12819112095) (lf 12819112095)) (lf 4228358201) (lf 6376054815) (lf 3187075))) (node (node (node (lf 73735) (lf 3162419) (lf 73735) (lf 73735)) (node (lf 101716705222793) (lf 116560715481146) (lf 101716705222793) (lf 101716705222793)) (lf 119310502125765) (lf 15906726059)) (node (node (lf 5570224147) (lf 3277151) (lf 5570224147) (lf 5570224147)) (node (lf 11745452199) (lf 139654889193596) (lf 11745452199) (lf 11745452199)) (lf 14027448519) (lf 132507192058031)) (node (node (lf 1269787) (lf 3506557) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665770) (lf 999917878962077846) (lf 8523833403)) (node (node (lf 88521290514576) (lf 15704342535) (lf 88521290514576) (lf 88521290514576)) (lf 4765294659) (lf 1144036915530023070) (lf 3211529))) (node (node (node (lf 7379454313395251101828) (lf 3408193) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 131954818023496) (lf 102816082665643) (lf 102816082665643)) (lf 1663051) (lf 68726792478765)) (node (node (lf 14295408787) (lf 3359079) (lf 14295408787) (lf 14295408787)) (lf 132503030849705) (lf 7583965261) (lf 62129856946225)) (node (node (lf 1946378261) (lf 10201636888) (lf 1946378261) (lf 1946378261)) (lf 4094124061) (lf 1117012018828214424) (lf 140754468831420)) (node (node (lf 1351717) (lf 13422362641) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 59930162274341) (lf 3522835))) (node (node (node (lf 253969) (lf 3375433) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 128657222615126) (lf 3288703013) (lf 3288703013)) (lf 5167996997) (lf 139104396091565)) (node (node (lf 118208171548823) (lf 3162479) (lf 118208171548823) (lf 118208171548823)) (lf 12819308711) (lf 12470386349580669698066) (lf 132507057856721)) (node (node (lf 14832345237) (lf 15436128358) (lf 14832345237) (lf 14832345237)) (lf 4228341807) (lf 68725718556749) (lf 141304358756543)) (node (node (lf 96218610196643) (lf 16643981329) (lf 96218610196643) (lf 96218610196643)) (lf 56629748359235) (lf 131407277777095) (lf 3195163)))) (node (node (node (node (lf 1597603) (lf 3506473) (lf 1597603) (lf 1597603)) (node (lf 10920724715757726105608) (lf 109962437656616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8486430125394151096454) (lf 1117020816129196200)) (node (node (lf 401425) (lf 3539285) (lf 401425) (lf 401425)) (node (lf 4228259887) (lf 136354877866086) (lf 4228259887) (lf 4228259887)) (lf 1695823) (lf 69826438324271)) (node (node (lf 101715094462613) (lf 3424633) (lf 101715094462613) (lf 101715094462613)) (lf 16711622809) (lf 52232641372183) (lf 141303956185273)) (node (node (lf 14966579355) (lf 13422362631) (lf 14966579355) (lf 14966579355)) (lf 4228325409) (lf 69825364418591) (lf 3252619))) (node (node (node (lf 1122439) (lf 3309875) (lf 1122439) (lf 1122439)) (node (lf 8560081976655523119240) (lf 126456320278586) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128107668906183) (lf 131407411765419)) (node (node (lf 10403111059) (lf 3408225) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 14966972619) (lf 140203773485263)) (node (node (lf 102815008792731) (lf 3408255) (lf 102815008792731) (lf 102815008792731)) (lf 94905178124557991190806554) (lf 119311441764505) (lf 68726792364093)) (node (node (lf 2885984291) (lf 16643981319) (lf 2885984291) (lf 2885984291)) (lf 5570617411) (lf 6241787937) (lf 3195149))) (node (node (node (lf 368645) (lf 3522881) (lf 368645) (lf 368645)) (node (lf 129205167038635) (lf 117661971955796) (lf 129205167038635) (lf 129205167038635)) (lf 129206509478091) (lf 68727060930637)) (node (node (lf 14295474325) (lf 3506535) (lf 14295474325) (lf 14295474325)) (lf 1080961229026295952) (lf 132505178595533) (lf 1657386792662171696)) (node (node (lf 6241394717) (lf 12483338298) (lf 6241394717) (lf 6241394717)) (lf 8389107757) (lf 122610245001371) (lf 69827243663455)) (node (node (lf 10773096719422698307588) (lf 14362001425) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 97926681079912863791333380) (lf 1603340847750348836) (lf 3277077))) (node (node (node (lf 647199) (lf 3490121) (lf 647199) (lf 647199)) (node (lf 7315234853) (lf 139652339056726) (lf 7315234853) (lf 7315234853)) (lf 6241787981) (lf 1135037413930401964)) (node (node (lf 14429642899) (lf 3342703) (lf 14429642899) (lf 14429642899)) (lf 104465954029718) (lf 51132995510293) (lf 9445818464107210014896)) (node (node (lf 2214846487) (lf 16107217008) (lf 2214846487) (lf 2214846487)) (lf 8523341855) (lf 139103053766869) (lf 140754602934462)) (node (node (lf 127005338443943) (lf 17046683665) (lf 127005338443943) (lf 127005338443943)) (lf 47834057990211) (lf 15503777959) (lf 3490077))))) (node (node (node (node (node (lf 548883) (lf 3227941) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 116558433779736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 98531217785703672605851654) (lf 132506789404841)) (node (node (lf 1695889) (lf 3293515) (lf 1695889) (lf 1695889)) (node (lf 12684992683) (lf 16644784248) (lf 12684992683) (lf 12684992683)) (lf 14027432139) (lf 62129856929871)) (node (node (lf 13745439023113) (lf 3482023) (lf 13745439023113) (lf 13745439023113)) (lf 12752044182) (lf 121510599237829) (lf 1007699)) (node (node (lf 6375596059) (lf 17046683653) (lf 6375596059) (lf 6375596059)) (lf 12819325087) (lf 139103053717661) (lf 141304358969585))) (node (node (node (lf 303109) (lf 3309867) (lf 303109) (lf 303109)) (node (lf 128104447402149) (lf 126455112319016) (lf 128104447402149) (lf 128104447402149)) (lf 44535120453641) (lf 13355992209000642732106)) (node (node (lf 1712273) (lf 3490135) (lf 1712273) (lf 1712273)) (node (lf 4228243495) (lf 138554169589866) (lf 4228243495) (lf 4228243495)) (lf 5302214727) (lf 110621361574202983892762670)) (node (node (lf 119309428007061) (lf 3187075) (lf 119309428007061) (lf 119309428007061)) (lf 1531963) (lf 122610110881991) (lf 140754200232120)) (node (node (lf 2214846489) (lf 14362402902) (lf 2214846489) (lf 2214846489)) (lf 11806195463340117327904) (lf 140202699612367) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 3178813) (lf 40134926082057) (lf 40134926082057)) (node (lf 32438747504683) (lf 139650460008506) (lf 32438747504683) (lf 32438747504683)) (lf 128106595131529) (lf 68727060930667)) (node (node (lf 46731190542357) (lf 3539297) (lf 46731190542357) (lf 46731190542357)) (lf 7583703087) (lf 8781650092566125297862) (lf 9372026984762366017710)) (node (node (lf 102815008776339) (lf 1105925) (lf 102815008776339) (lf 102815008776339)) (lf 104466222637226) (lf 119311307448473) (lf 14020088513050138345532)) (node (node (lf 10699336765825203077155) (lf 17046757502) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 13624729795) (lf 193520221159456) (lf 3162383))) (node (node (node (lf 1286289) (lf 3195205) (lf 1286289) (lf 1286289)) (node (lf 1053937981860438178) (lf 131955623329876) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 129206509461699) (lf 110016824881924623630434348)) (node (node (lf 47830836371475) (lf 3457387) (lf 47830836371475) (lf 47830836371475)) (lf 12685090965) (lf 1080978823360086160) (lf 132507192107241)) (node (node (lf 10537361557) (lf 14362001413) (lf 10537361557) (lf 10537361557)) (lf 16980091067) (lf 122060489179290) (lf 1720444884832075838)) (node (node (lf 774711505958748292) (lf 1187940) (lf 774711505958748292) (lf 774711505958748292)) (lf 7822338331541218279556) (lf 1612349146650951718) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 126454038577176) (lf 22542605918217) (lf 22542605918217)) (lf 118211393167559) (lf 136905372803273)) (node (node (lf 1433759) (lf 3342673) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 15704342628) (lf 12684992677) (lf 12684992677)) (lf 14027432133) (lf 62129856897071)) (node (node (lf 84626873552489231146975240) (lf 3391859) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 8120639513) (lf 120960776315076) (lf 2039929)) (node (node (lf 86441664369572614550798358) (lf 1187975) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 17114325167) (lf 1826911) (lf 141304291852528))) (node (node (node (lf 1351813) (lf 3178801) (lf 1351813) (lf 1351813)) (node (lf 128104984289445) (lf 138549740404776) (lf 128104984289445) (lf 128104984289445)) (lf 1477224663142154248) (lf 13355992209000575352874)) (node (node (lf 3422724115) (lf 3342685) (lf 3422724115) (lf 3422724115)) (node (lf 11879702699) (lf 139654083887216) (lf 11879702699) (lf 11879702699)) (lf 7449731143) (lf 132507192090799)) (node (node (lf 7969822186296669536392) (lf 3416479) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638576115755) (lf 122060287959238) (lf 8389615723)) (node (node (lf 2214830105) (lf 1106020) (lf 2214830105) (lf 2214830105)) (lf 1441185969377509408) (lf 1144036915530088654) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 3309887) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994520702001000833058) (lf 13422592072) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560262138234951729288) (lf 59930565189709)) (node (node (lf 117108257235091) (lf 3457381) (lf 117108257235091) (lf 117108257235091)) (lf 7583703081) (lf 7583965263) (lf 9372022478413690945710)) (node (node (lf 837756402579759250) (lf 1089553) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466155389082) (lf 977398781112287384) (lf 141304224522429)) (node (node (lf 11476983971) (lf 11275477032) (lf 11476983971) (lf 11476983971)) (lf 55530236715075) (lf 1925315) (lf 3293455))) (node (node (node (lf 1679517) (lf 3211591) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 14631485526) (lf 3020251173) (lf 3020251173)) (lf 1053955576194228418) (lf 139104127639757)) (node (node (lf 10268893331) (lf 3195245) (lf 10268893331) (lf 10268893331)) (lf 12349374612) (lf 5704933395) (lf 141303419363537)) (node (node (lf 12684894365) (lf 819205) (lf 12684894365) (lf 12684894365)) (lf 16980091037) (lf 6241820701) (lf 14093884496544365527102)) (node (node (lf 56628003266595) (lf 15704662122) (lf 56628003266595) (lf 56628003266595)) (lf 954875284611965060) (lf 16040927463) (lf 3490073)))) (node (node (node (node (lf 1597575) (lf 3408169) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 138548666662936) (lf 26940786647049) (lf 26940786647049)) (lf 127008023044291) (lf 1117024664621465800)) (node (node (lf 1187857) (lf 3424597) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 17046683748) (lf 1433647) (lf 1433647)) (lf 15906480325) (lf 61030076833871)) (node (node (lf 10330428900450345598984) (lf 3252619) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 2039993) (lf 990910679573102740) (lf 25233924152)) (node (node (lf 14966595743) (lf 11275395112) (lf 14966595743) (lf 14966595743)) (lf 4228358193) (lf 8523604047) (lf 3195139))) (node (node (node (lf 188423) (lf 3195187) (lf 188423) (lf 188423)) (node (lf 128105521225897) (lf 117660227125306) (lf 128105521225897) (lf 128105521225897)) (lf 128106595147973) (lf 130307900137643)) (node (node (lf 82814444134824463330082835) (lf 3318163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226795) (lf 14966989007) (lf 140203907735759)) (node (node (lf 32437539397651) (lf 3539325) (lf 32437539397651) (lf 32437539397651)) (lf 94905178124558541550665754) (lf 122060220711062) (lf 8255266875)) (node (node (lf 88521290481808) (lf 15704580202) (lf 88521290481808) (lf 88521290481808)) (lf 5033730115) (lf 1144036915261587614) (lf 3227913))) (node (node (node (lf 237585) (lf 3440961) (lf 237585) (lf 237585)) (node (lf 129204361732267) (lf 136352864600136) (lf 129204361732267) (lf 129204361732267)) (lf 1486230763086635074) (lf 68727060930661)) (node (node (lf 10537345173) (lf 3408231) (lf 10537345173) (lf 10537345173)) (lf 132503030833321) (lf 7583965257) (lf 62129856716849)) (node (node (lf 4093878299) (lf 11274616837) (lf 4093878299) (lf 4093878299)) (lf 8389107771) (lf 122610379350219) (lf 140754468700348)) (node (node (lf 55528088969251) (lf 13422960712) (lf 55528088969251) (lf 55528088969251)) (lf 55531042054213) (lf 195720318328900) (lf 3178773))) (node (node (node (lf 385041) (lf 3408201) (lf 385041) (lf 385041)) (node (lf 4094042157) (lf 131955757547606) (lf 4094042157) (lf 4094042157)) (lf 6241755211) (lf 1135039063399416012)) (node (node (lf 14429659287) (lf 3211631) (lf 14429659287) (lf 14429659287)) (lf 12819308695) (lf 1744981) (lf 141303419314385)) (node (node (lf 14832607389) (lf 15704342533) (lf 14832607389) (lf 14832607389)) (lf 4228341791) (lf 68725718556701) (lf 140203773386943)) (node (node (lf 11342766243) (lf 16644186232) (lf 11342766243) (lf 11342766243)) (lf 47834058006599) (lf 131407277777063) (lf 3244315)))) (node (node (node (node (lf 873787397950718084) (lf 3522857) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920724719606218145800) (lf 116559507521576) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8486466154191170060422) (lf 1117024664621220008)) (node (node (lf 663569) (lf 3359063) (lf 663569) (lf 663569)) (node (lf 7449485359) (lf 138553901154406) (lf 7449485359) (lf 7449485359)) (lf 5436465227) (lf 69826438291535)) (node (node (lf 119307280507029) (lf 3449251) (lf 119307280507029) (lf 119307280507029)) (lf 12416524441) (lf 1540282755446358086) (lf 141303956054201)) (node (node (lf 12819095703) (lf 13422878792) (lf 12819095703) (lf 12819095703)) (lf 4228259873) (lf 12913288357382309134366) (lf 3260675))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 8560118005452542083208) (lf 128655343566906) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 119310502125705) (lf 15772246187)) (node (node (lf 84672462880915) (lf 3440993) (lf 84672462880915) (lf 84672462880915)) (lf 16040583343) (lf 16040714443) (lf 140203773485231)) (node (node (lf 120407194837147) (lf 3441023) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559979) (lf 136903762043081) (lf 1711436586065690716)) (node (node (lf 3422855203) (lf 16644104312) (lf 3422855203) (lf 3422855203)) (lf 11880072519325024026691) (lf 193520355475536) (lf 3244301))) (node (node (node (lf 368669) (lf 3547567) (lf 368669) (lf 368669)) (node (lf 102816082649251) (lf 14631469140) (lf 102816082649251) (lf 102816082649251)) (lf 120410282221763) (lf 68727060930605)) (node (node (lf 7822122132367603810436) (lf 3539303) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1080961228892078224) (lf 132505178595529) (lf 13577312605488510795824)) (node (node (lf 4093878293) (lf 13422362629) (lf 4093878293) (lf 4093878293)) (lf 8389107741) (lf 122060556427466) (lf 69827243663423)) (node (node (lf 95119098552483) (lf 14362484822) (lf 95119098552483) (lf 95119098552483)) (lf 97926681115943859833552900) (lf 1603340847750348836) (lf 3162391))) (node (node (node (lf 647215) (lf 3539273) (lf 647215) (lf 647215)) (node (lf 7315365933) (lf 1785956) (lf 7315365933) (lf 7315365933)) (lf 7315529805) (lf 1135039063399170220)) (node (node (lf 14429708439) (lf 3375473) (lf 14429708439) (lf 14429708439)) (lf 12752191654) (lf 1531274456545771588) (lf 8892402629997261095088)) (node (node (lf 4228128799) (lf 16643981317) (lf 4228128799) (lf 4228128799)) (lf 69823216705583) (lf 121510733455517) (lf 1153061708313116862)) (node (node (lf 15503532199) (lf 17046839422) (lf 15503532199) (lf 15503532199)) (lf 56630151012419) (lf 131407143297191) (lf 3490079))))) (node (node (node (node (node (lf 548899) (lf 3309861) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 117657945423896) (lf 1384489) (lf 1384489)) (lf 98531217821735768159698950) (lf 136904835915977)) (node (node (lf 1302663) (lf 3342667) (lf 1302663) (lf 1302663)) (node (lf 15906218155) (lf 16913219708) (lf 15906218155) (lf 15906218155)) (lf 13758980293) (lf 62129856929839)) (node (node (lf 31337759301653) (lf 3506545) (lf 31337759301653) (lf 31337759301653)) (lf 1515577) (lf 121510599237781) (lf 1007667)) (node (node (lf 4228112407) (lf 17046741118) (lf 4228112407) (lf 4228112407)) (lf 17114325179) (lf 995415378645057692) (lf 141304224751857))) (node (node (node (lf 565253) (lf 3391789) (lf 565253) (lf 565253)) (node (lf 128104984289447) (lf 128654135607336) (lf 128104984289447) (lf 128104984289447)) (lf 44535120437257) (lf 13355992209000642732074)) (node (node (lf 1204243) (lf 3539287) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 139653681234026) (lf 7449468967) (lf 7449468967)) (lf 6375989323) (lf 132507192090855)) (node (node (lf 6789122479188201341064) (lf 3219847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638710399027) (lf 122610110881943) (lf 136904768684216)) (node (node (lf 2214846489) (lf 1785863) (lf 2214846489) (lf 2214846489)) (lf 1441185969646010416) (lf 140202699612319) (lf 3449251))) (node (node (node (lf 79790579942186610048679940) (lf 3277117) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831877675) (lf 116561655005256) (lf 58827831877675) (lf 58827831877675)) (lf 8560262142083443769540) (lf 62129722712141)) (node (node (lf 10182728842672787832836) (lf 3375461) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3288703017) (lf 1712209) (lf 8855513644349823500462)) (node (node (lf 120407194820755) (lf 1089543) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637210) (lf 136903762026649) (lf 1711436585126035516)) (node (node (lf 11208532131) (lf 10200743953) (lf 11208532131) (lf 11208532131)) (lf 1630403) (lf 1925351) (lf 3211535))) (node (node (node (lf 1417361) (lf 3227973) (lf 1417361) (lf 1417361)) (node (lf 1053944578930204834) (lf 136353669906516) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 129207314800843) (lf 139104396091627)) (node (node (lf 10256524826167014998022) (lf 3506539) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12684927125) (lf 1080978823225868432) (lf 141303419363565)) (node (node (lf 12684861595) (lf 14362386518) (lf 12684861595) (lf 12684861595)) (lf 139100906021037) (lf 1810525) (lf 1720444884831944766)) (node (node (lf 1368103) (lf 15435874321) (lf 1368103) (lf 1368103)) (lf 918844288368394372) (lf 196819494158374) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 1597573) (lf 1597573)) (node (lf 31339370061863) (lf 128653061865496) (lf 31339370061863) (lf 31339370061863)) (lf 127007486189767) (lf 136905372803241)) (node (node (lf 1695903) (lf 3277139) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 16107044964) (lf 15906218149) (lf 15906218149)) (lf 14832771277) (lf 69826572574799)) (node (node (lf 10330320810210796666888) (lf 3424627) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 66524279021593) (lf 120960776315028) (lf 3080313)) (node (node (lf 10805829787) (lf 10200743943) (lf 10805829787) (lf 10805829787)) (lf 17114325151) (lf 6376054863) (lf 141304157634800))) (node (node (node (lf 1613957) (lf 3211569) (lf 1613957) (lf 1613957)) (node (lf 128105521160357) (lf 139649252048936) (lf 128105521160357) (lf 128105521160357)) (lf 1477224663142137864) (lf 16040960235)) (node (node (lf 1812127763) (lf 3162463) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 138555109113976) (lf 12819243183) (lf 12819243183)) (lf 7449862223) (lf 140203907735783)) (node (node (lf 7969822190145161576584) (lf 3441021) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638576050203) (lf 122060287959190) (lf 8389615675)) (node (node (lf 270365) (lf 15435874311) (lf 270365) (lf 270365)) (lf 1441184869865881632) (lf 1004422578034032798) (lf 3383707))) (node (node (node (lf 6198790635083801870468) (lf 3350935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994736874783114616866) (lf 126457259802696) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8560262142083443769480) (lf 59930565189677)) (node (node (lf 10537312403) (lf 3506533) (lf 10537312403) (lf 10537312403)) (lf 91882494582086001678942224) (lf 5436448841) (lf 1974385)) (node (node (lf 981871590655615122) (lf 1187973) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 1117012018962530456) (lf 139104127525053)) (node (node (lf 1368227) (lf 12482723857) (lf 1368227) (lf 1368227)) (lf 46734412128323) (lf 1925283) (lf 3326223))) (node (node (node (lf 1679533) (lf 3227975) (lf 1679533) (lf 1679533)) (node (lf 4094009387) (lf 14362116182) (lf 4094009387) (lf 4094009387)) (lf 1679437) (lf 139104127639725)) (node (node (lf 118207768879251) (lf 3309933) (lf 118207768879251) (lf 118207768879251)) (lf 12617810068) (lf 5839151171) (lf 141303419363505)) (node (node (lf 14832378013) (lf 1089636) (lf 14832378013) (lf 14832378013)) (lf 1135011022429847708) (lf 8389369933) (lf 141304358887647)) (node (node (lf 10846892702916925472774) (lf 16107044881) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1630279) (lf 15638257863) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3424553) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145828) (lf 139648178307096) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 127008023109831) (lf 1117024664621465768)) (node (node (lf 139273) (lf 3473749) (lf 139273) (lf 139273)) (node (lf 3288719403) (lf 128658296356966) (lf 3288719403) (lf 3288719403)) (lf 15906611405) (lf 61030076833839)) (node (node (lf 10330428900450345582600) (lf 3375481) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12416524441) (lf 1761367) (lf 25233924152)) (node (node (lf 10671579287) (lf 12482723847) (lf 10671579287) (lf 10671579287)) (lf 4228358177) (lf 8523603999) (lf 3219847))) (node (node (node (lf 319495) (lf 3227955) (lf 319495) (lf 319495)) (node (lf 6789194545579406164104) (lf 14631256122) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 119311039013063) (lf 16040943819)) (node (node (lf 10134659219) (lf 3342687) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 16040730831) (lf 140203907735727)) (node (node (lf 32437673615379) (lf 3359103) (lf 32437673615379) (lf 32437673615379)) (lf 94905178124558541550600218) (lf 119311441764553) (lf 2072701)) (node (node (lf 1335331) (lf 16107044871) (lf 1335331) (lf 1335331)) (lf 5570601027) (lf 6376104017) (lf 3326217))) (node (node (node (lf 368657) (lf 3473729) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 138551887888456) (lf 102815948431523) (lf 102815948431523)) (lf 1486246156383649867) (lf 62129722662989)) (node (node (lf 117108525703317) (lf 3424615) (lf 117108525703317) (lf 117108525703317)) (lf 797232803100295312) (lf 101553901283135817486237712) (lf 62129722499121)) (node (node (lf 2214830101) (lf 11275378728) (lf 2214830101) (lf 2214830101)) (lf 68723570860077) (lf 122610379350171) (lf 139104060407996)) (node (node (lf 55528357404707) (lf 14227767313) (lf 55528357404707) (lf 55528357404707)) (lf 55531042086981) (lf 195720318328868) (lf 3195157))) (node (node (node (lf 647185) (lf 3424585) (lf 647185) (lf 647185)) (node (lf 7315267629) (lf 136353804124246) (lf 7315267629) (lf 7315267629)) (lf 7315497035) (lf 1135039063399415980)) (node (node (lf 10671546515) (lf 3285391) (lf 10671546515) (lf 10671546515)) (lf 12416508055) (lf 51132995625029) (lf 141303419314353)) (node (node (lf 8117414157133615939732) (lf 15704563818) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8523341883) (lf 12839492372788570325020) (lf 140754603065566)) (node (node (lf 127004935774371) (lf 16912449553) (lf 127004935774371) (lf 127004935774371)) (lf 56630151028807) (lf 16040911047) (lf 3277083)))) (node (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218129416) (lf 117659019165736) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8486466157489704943750) (lf 1925227)) (node (node (lf 1187977) (lf 3408215) (lf 1187977) (lf 1187977)) (node (lf 3154468903) (lf 139653412798566) (lf 3154468903) (lf 3154468903)) (lf 5436465223) (lf 69826438291503)) (node (node (lf 119307280507017) (lf 3473785) (lf 119307280507017) (lf 119307280507017)) (lf 16711622825) (lf 1540282755446358038) (lf 136904835801273)) (node (node (lf 14966579351) (lf 14227767303) (lf 14966579351) (lf 14966579351)) (lf 4094107697) (lf 122610245099727) (lf 3285391))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123400) (lf 131953878499386) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 119311039013061) (lf 1071986469458493610)) (node (node (lf 1220629) (lf 3473761) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 14966972615) (lf 140203773452495)) (node (node (lf 102814874558611) (lf 3473791) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 119311441666201) (lf 1711436586065690684)) (node (node (lf 2886000675) (lf 16912449543) (lf 2886000675) (lf 2886000675)) (lf 13356277955) (lf 193520355475488) (lf 3260685))) (node (node (node (lf 630813) (lf 3391811) (lf 630813) (lf 630813)) (node (lf 129205167055019) (lf 14227898452) (lf 129205167055019) (lf 129205167055019)) (lf 129206375243971) (lf 68726792429645)) (node (node (lf 1237015) (lf 3359083) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 132505178579145) (lf 13577312605488510795824)) (node (node (lf 6241361941) (lf 13422862408) (lf 6241361941) (lf 6241361941)) (lf 11658900734477227884572) (lf 122060556427418) (lf 69827243532351)) (node (node (lf 11342749859) (lf 1785873) (lf 11342749859) (lf 11342749859)) (lf 117111478853827) (lf 1892455) (lf 3211543))) (node (node (node (lf 9961593105864873607174) (lf 3162443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 90673421238059478307651620) (lf 15436824678) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6241755205) (lf 1957999)) (node (node (lf 7895918115861830975622) (lf 3408241) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12752191638) (lf 1531274456545771540) (lf 9445818464107209818288)) (node (node (lf 6375612447) (lf 16644087928) (lf 6375612447) (lf 6375612447)) (lf 69823216705567) (lf 139103053766861) (lf 140203706269886)) (node (node (lf 11745419427) (lf 92369177608216) (lf 11745419427) (lf 11745419427)) (lf 56630687883331) (lf 1071984270166769830) (lf 3391779))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x276465a89f5197632e265ec5e315b72b6c4694cbb860e0c3455b89c8997327b40e983cb0bca27541ea89d9196a27d4051809f0e2a245c48d87af0f4e234c45e8311046e079c2f185e70cfe1a4c1fc842313fa277429d89c9196f1ddc2c681b10b8532d6051809f0c1e32ce18c82408bcb0294051809f0c221c0411d844b048219fc0f383ef060e179446987af122e1c5418c89f4996319fc657c1e70bc52cfe05280a30f062cfa656c643193532ae1fc89dd195316844f04ca78f72018a652c3070e2932562c68c94994708ec4e64ca1974e1d0264fcac312353276305830f1399326e1ea85d499330f5464bcc5f0ba932562ae89e096e32dc42ea4c938a3a1404648c3ef0796112a574c79315d1323e1fc851c9917322c4904c8d8e0627c2645c89909fd2e9e5d3892e99131cb432583d5190f1754642cac31195320e396864519031cf463fcc55125531f622589d498f70f542ea8b6f09f923e603f86a10f9a22d447c476986ee1da243fc92510fd31e61e0848707d531de0e382f705d931d63aa87530b0a2eda639c1fd047d31c624983e498df124c1f54c6d8d661c02635c03d008214d44d24c6980ce01a4052867b0e05319e022811698cb29ec29c8a6a98c715942ae8535017616040a64c618a5e10dc29a4af38b022bca62fcb110e1d316e62d896098bb07d41804c5b98ae2e5a62cc50118af224c62ac7a518a724643874c518b221ccc627c767189b24f4625cbad0e1d21e6482887896c72d8c3874c4983c60bb2623c91f0e1d31161008300988725d4325896c988317ec29a4c3f96d6246261ec3210e4930ee190872298732dac2814c378bce30d60f3830098671ebc618c89d0a3930be39e8c2d96be24a2615c5410e4d30a63548b248dbf190436f4c278b222f6c612cb450a39308e48e88a0984324e444e4c1f89aa22545e585bc983b079c59e4c1b859a087a60ccb3b118d212e3e588f71095305e1fc85e0982b188c19b4c138af61d5a5dfc1b1022d2e3e2508bbe915f249445747cf804e008c5c747a380fe1e8c3e74c1186e22f6a607c4d50b8530365f887629817234c49c88729813119c603c14b0ac930165f3896c979b2f342814c03877e106a600c37105fd2ffe1b88bfd81be2e525fdc3ef0a692fe62c685c297ef0c543934bf582960d3240ec7ad10392fce34e8762902f247440b4bf196be231a5f7c1a117db0ae41c84beb96e22ce25f4c5950ed52f9e01380250bb12ede3388bb697cb0dc45ca4be3958222525f0c6890bc12f7e1fc85e697bb1a242f14bdb8b221d9a5ecc6bf0eed2f5e0fe8b7297ab16fc5e9c76317a32d7c45c4b798ef22de43bd4bcf8572024a5e6c8950b8a2f2e3d388bc95eb2bd449b4bc98c021c825e3c3ef0bc12f1618a872497871fb43d589210e252f062ca85c3177f128c3b14bbd969e1d8a5ddc875177324b44644bb78ce601c25dac11712422ece46187ec97632cec45c4baf8d2617aa5d6c7a712351fc649287f09757246c48e8854975321545d3c7a712361c425d2c61316d12e8e3b384af0ec91fce49387f2974319542eb4b9f8e262d843b34b9d8a3a12b43b14b9b86ca0d1a5cbc02700462e5a5ccc713123e2c3c2f14b9789d214025cac31505fd2e4e1aa874090331ea440c4b918b3e119c2b24b8f8ad6140a5c6c6af0ef12e2e20a8534971324645c3c92d12552e1629c8726970714e43924b8183fa0c025bfc58d0ecd2df62d1853496f711a42b242fb86e20c4417d4b798b561adc0494b7791261e945bac9190e252dce188830091331eac44c4b718a022dbe4668905112d2db643a8b6b925a224a5b4c31f0e4d2d9e24b858896cb1a2438b8b638eca2d8648b8b5f927224da5aec5e116b72cec48b4b59804e00942ec8b110e292d5e48d891d12012d562d0853496a70fdc2f04b5190f2241448f4b4f969e24da407c915101d20f63d7883c96972d2c40c4b4f8f5e2d3648b87148f8f10445a0479780fe1e5c3e3487b8f5621ea5a5c7a9123e1c5a5a4c7930fe204e25a3c4010a3a12bc2f047978f2e1fcc09c4b459142247449e4b43922a21ba5a0c5370a612cfe3578700967b0c541804b3b9272234a59cc3d50bb12c662448b18966f14e42974b35852e0932599c87f124a218a593c4c1164d2cc636084c101252cbe3218626965b074c1774b2b8c961892594c92911bf24e446f4b27857a024a592c7850eed2c8e2e5801c9643122c1438070963f0e1c3bf4b1d86ca1d5a58dc3650ea92c662458750962f094c1a44b158d6a2c4e3c18776962323244968918961f241446c4ac7958e0022586c387068d2c2e05f84fe96130e2c2d5877e960f0d1c0d0855e960b052c2af4b03923e2c062ea8aff8f52233257ec70507aa13f257dc51f09fe2be657a889c95ef13f457ac7af11212bce2bf807095e30da45674aef82962b9a576c7c70f77018c3cb87ba95d71a042f14ae98f220022573c5cd0b9e0072572c00900c61e44571c9250f712b863c0877695af2b5c3e24adf8f021de256ec89d15b71ebc56cc9170e1d2b5e492888895ab0fbc28e4ad391a61782568c38706892b3e337866d00e12b362338acb8b4a1572564c4110a592b1e03f8795124e1f1a562c7c700fd2b0e39e8ac18f4e24ba55fc90b1272245a55ec3ef0bcd2aee07a8530957303642884ab781b20bb255ac02b017205940a6808100e1) (ReplayFast.packedGroup 6 0x275427483d50a02225c3d488cd0baa0ba43208643167a0bfc1b78ce313e2079c3a686ff0e4619fc2fa87ec9a5f273469380bf03a60c2468380df05d20d3c1d2c2ff06e206c41848117042a0e92696c53d0a8227544e48d2b83620114694c309022d349e0e982ec9a4b2adc18a89f49a47190c34186d90ec613542c889d50a7a2772690c2090db53476051809f046e09040f3860f0c1227c457589e895832b044654d1b862a0ba262ac4d50db12b8e26a86e2956f31542f247918d26178a2f2c9ed125617944e68ae313ea2adc3c8831313920d3c183871512361e9c42a89170f5e234c67b89f906ca27440d883a9075e0dc41bb82cd041227f44f887830ef219fc35787ed8bc627a23c8cab70f220c4c4e4479183a60bbc57189f5156e0c1c38a89210f561fb405f8791177d34663268cff87a61752419c3cd07e210aa3c8c5e5139a2adc3cd89ed15c627d43c883070e2a24843d587ed017e346407080d30a0e246c3d388bd10aa07540ec892b121a23244c4894b012a08540848cff075a20cc68e89f90e5a346c38587b91a3f13bc5744d1d86e213d44a580950e6e34742df85c302c211ec3cfc0630f7e1e7c45585769a3b01a4033858d0b2227f43bd87570f0619e2419c37113da26244a58095010a020403480650e0e0c9c4e882e3106620e43c9879f0f7221143ce8009076211b468d835f02c20d1c2df814f0b1a157268dc64b06ba175439e847f00c534661838d078362044255bc1d305d2074c2f289cd0f222adc4e48ae31a0e27d2684c4f105c21c2a3c8cae30f3617944e681d503b22434464889313da2764682879099fb158c4f0479193b213a428b81d30a9e1e4427f8cf1817e333618982ec8f2313a44c4894b012a15ac2b689f900c61ee43c98791062633f417483d106ca00244e882e119e11e6e4ee8d09062627746848ae30bca24ac0e989ed0f36276466689f91a171cb43258cf98ad61cf2666c1d3119217944e681d903aa2b8c4ee8d090f3627644e489f5112627b4042806900ca253c68582e501ba006405380b908da34144c4894b012a329448d87a7117a33e41e880090f221e4c3dc80630ada06b44f08ccd0ac933e62ea8cf91a2f19042b387569a1727b44648ae313ea17944e681d303b22774684879b13b234144e483071312252c04a8ca5123624843d387ab10aa1fb4177834f1a160d9406080c513a206c403183a9075e1ee41ba82150f2604543ee80e88f3727244ee89cd13ea13d429b89d5194a246c49087a70f56215445e87ed0f3534562b38d138796144a688c6410ead1e6e02283071312252c04a81b1022e045405f80a905de0d3c1d483af030e0b0c07487dd0fc21e4c3cd87d50f92032403f815f09921712686c53f0a76275464d89d89a1317944e681d503b2232444989ed1312252c04a8d09139214fc29d89d513b20f546828d0d017e140c280856d1a1f13ac2768ae49a1b028404f80f5024d34262f289cd15c634244fa4d0b869e33fa684c1d305d2341e1a78cfb19fd34163268d0387ae175267fc30f03621c5c48d89210f4e1eac42a87ed075e085408b4cf98baa140c27e864d1a052b8e2f289cd03aa0764464889303a627b45718cf919fe27742a08539139227642ea86410c96193432189f913e233942b3850309fa340e2758ce699ff33f467f89d89a0318043c3872299ff27b42ea86410c96190c4fc89f1196a339267ec4e90a0233ee05f82ec99f327b438e871f0baa323605280a30c82190c6464cf78e5a33d6325873e95c717944e681d503b2224c0e9898912960254032894f19b6277457189d50a8615244ec89c907ae0f442748ce709fe15b403187b90f261e4400480a701ba33ce18a82ec99e31cd43854ce79312252c04a80c1018a2b92571ccdb0ba6179449581d307aa276457189f1062a339a677c3c908d9339e2a3808301022634034806719ce19ec176878701a603fc18087230c0233b60e7820499d718046654ce98ae21cf2673c9ed05da0ba4283834f19ca27e4396873e99cb1e1c3a84ae387aa276466d85d31256074c4f6806900ce1b3c33c85470102263418a82ed05d2141c069834f01fe2e5466f8ae319c7020c0408365072233863c0875099bf1cc439a89fd070e274266ec75113f1336e29e853913aa0f544ec4cd98c8617522f2c5e513d2074c051809f03fa32fa66bc37106093356004880d0f2b249c3ca4cd3814a027c3058411089533460d883ae999f06bc576caed00fd33362c685be95c71cfc4fc480b80c62b8c4054ccb814a028c03480670d5e2cfc664c67b0df9330e13c8273075d17964f685e513e2190c3408cc2998f1ddc3a88cc58af616ba661c8c903a6028c04f85d5196627d438789170f5e234c660c5e303ce32fe1888236996732cc4ea83d513b214e44ee8cbb87f2135436c88fd15a724e45694cb38146027c3098cb28bcb074c65d85e4997b18b4313847708a932ee4f683111256028c04f82370482079c38c89f50e1e245c3d788d30bc61a4c4fe878313f21cb4325873f19570d3c17445e58bbe074c4f680a50146027c04280830bca190432586ff0e0627e433f86cd0c1e18444fa8751195608dc0f38cbc997332d44ec4cab93ea0c1c38a89170f5e234c2f08cab196b15ec4f04cab93aa0fe44ee83ef195614d4090c1210aa5179646481d30baa0f2c2f289d507aa)) (q (ReplayFast.packedGroup 6 0x15ac1e589f908960fbc3a8867919961c044f48d658cfe1782649c0a3013e0c646394c91996a150c4ec89ed13fa1cc42c88c93192227c46afc6830ec5324665a89fd0b22150c4ec84e9074a27b4052809f1a1a357c44888970f5e1ea444e88cd0a3a32442ed4d5f8a8627644fe8591192627b439880a5014635642b589f90f0e1c0433f8762992713a4052809f126e24f43d787a7112222846494cc787de112a65ac9d5196a1c144f683a5014a028c0348067198e27f42c88c0d13e235b42eb88c70f5e234c49b8d4f0ec619fc37e87010f0e19ea691c57b0ab930363218683181a175a663c9d513c227b41d28d5f13b234744f886431a6e331a68ec5471392275467183a513da01a4033894f0f0a347433d857b0a260f0c1f34d1d814a028c38186ff0c1e180433f89cd13d201141fc85e111a61ebc43988c70856175c1e5864b0a2615ec4fc4cc7996a1c144f683a51abe276403480670d9e190c26a86790bae23243d288ff198d32d64f683a51abe276403480671aca27c433c86430bae231c46487af0f4a24dc47f8d2313da190c2a389c90e8a1e0465a8750998f27b432185471392145c04280810e8a1b6468e867f198d348e4f889fd0e62348a6b2c3a513da35946b589fd0e6216446b685d7118e1ebc44e89370a3e037c17f8d6f86e21d9a6b6c9ed014a028c04280830c82343438c86010d9a1bfa6b5cd65074a27b43c287230c0227a46b487af118e175c320864b13f232d469f4d6987f21e1444e88d30a3a17846b3c58d0cfe1dda6b2c3a513da0294051871d0e3e323438085d70cfe231c3d788d3126e358c4fe8ccb1a99358e39885f49ac30c641804d0d8c9632343c389f899c70e9405f8ce3139203644ec8d0d0a8215244ee89d51abf13a41ea8bea9a1b27d41d28ce3139203644ec8d0d13ba14fc4ea8d5d98be2ce2686c9f519c6272406c85170a9610844f683a519c6272406c80bf1a1a27e44ec84e91312252c04a870f122e24643d787a5113a24dc44988c91ab214042eb8d050ace15b41e886410c9e190c03189f10f7234fc3c989fd10d61cc42c887630a3a1a6434984049a8f0d3c3ab4d0d8e5a192c68689d90a8e33ac4fa4d0d8ad61cf449787a7112a232c6ac8d0d13b9338e05f83a51a8e338c675874513e9356e18f87229ab313a427f474593da0e944fc872d00d2019c33d80a50146175c46388c911961ebc3d287a711a624dc3f388bb11fe24bc67a873d02c215ac2b789d90a8614e44ea89dd1aae1c646ac89f10dfa1e143a24d599312252c04a84d515c61b6414e82750d0a018c3dc87930f8a06c41cf807f022206242e14d5793da26244a5809518d227c426a8ae30db20a7413a867f0d0a1a0c03189fd0f721e4c3bb87c50b1a01fc6aac1a70b8531a603480670cf602940518c690dfe180433f8d4d982e27a2698c0a3013e0c1c6394ceb98be175a671cd4719c604041d28d4d19d634c44fa4d538e2e2c442eb4abf89d21c2c55f871499d701a40338065129e1e043a987550cf2141c06e8017003233ac2e84d4d9a9a27826a7c6011a5e27a26a6c3a50202338c6a38d4f017e0214040806900ca253c3aa85670a0e276406e8019017211b42b285b51a9a27d466d85db16de140a6a8c1b1181d353e4f089ed13fa1cc46718101010a020c034806700ca253c6a689f50f0e27c433c86830eae06c42b3850701ba005c00c80b904ca11b41a5856513a216342df8bd10ed1353662f8d471a970e942eb4d4799c604044f6808500d201944a786410c96190c4fc89f11a8e1e1c4fa830d03621c4c48d87a7117a1d5c2b385070b0e16fc06e858d003202e46a4c46d0ac9351e671864113da192c3a989f89a7b1e0c3a94ce3820202fc4f680a5014601944a7834f19c627d469e86410c96190c4fc89f106ca274467e89171232246c3d787a50f4e234c44988551a8a27f43c18d3f0dfe159c283867f0d5e276406e89e909fe02dc2f084e907de27745aa89e09a8b0c346a1c3771a8306c41d44d3f8f061d4269ecce313ea0e94698c5d711921e9448c8cfd861a1c52671c101017e0e94042806900ca253c67189dd0a72336c4ec80dd002e006405c846d1a62176c46687a9112e140c2b38cfc9a6327b405280a30c82192c32189f913e21e1c38186010ba1338e1a7810113da02940518065129e338c69886410c8627c43c3870319ca180428380dd1a77005c00c85d09a630d3c6718d3b1a61216e4a183a90f5b1eb442d4d3b93da1cd469cc36513a134c61a78ce302020e944f68d311a3a34de49b87af118e175a699c6cd0e0134c61a78ce30a2e0e944f6806900ce34c42eb88c70f5e22744698d3313aa15342838d3713d2180433c87509a6f0fe42f385e103ce19fc34989fd0eee163469ac52301be2cf2699c71f01062634032894f0a86184c30380dd002e02dc10283009a630b943914d2f87f2349634985e09a3b1e1c3c089f113fa1a0c2fa4ce3874a27b44fc864b19ee1fb649787a71196175a3a2c67f13fa17d62c887628bcb13a42b5874509fd0e964f681d30bca1e943f3885311aa2adc4fa8d251a3a27342fa82ed05d202fc1a783651a5a27e44ee872d0c961fb44e483091a0e037c1d247ed8a8e15244ec89d509d20f542b585010e8b2f8c3a245f583a634744e680a50146019c0328d27017e34b44ee8d2f1392151c2a4811d13b2) (ReplayFast.packedGroup 6 0x1d8a6dbcdd113e232a46db89f91b8e27f4395858d0ace0294051891712321ebc3d2893712561d8c39e867f0c8237563c486fe9ba7327c3884dd1995236dc4fc8dc713ea27f460685670e56373449587a51232373e6ca87109b9b1cf46e5c65513c9372662687629b8f32a44fe8db713f230342c685670a7236ec4e483150e4e1c943c58dc58e56183c30689cd13aa011418481b10b7e22e445e87af0f4e24dc3f4876717fe04526e1c5bf1b831d046dfcb87117536f63c587209b77028404f80f51b730c6c0974db7981a0214040857b0b6536d634085e09acb0fbc6b247ab8f5623026d9c0d305dd3656050809f060e0c344e480f50a7604ba64ec0d913910e5e1cb85be981b01a40328c9d181a16842c34c0d9b2e32744ec858d00d201944fe85870aaa155c60689f10f26365405180a50cce1bfc33f85671b661ebc49b876b06e20ddc4e88639069936ce45c89170e1e27d42df81b1139236c62a08c3c9b2b3654333856701062634033894f0e9a1ba43c3863f13ea0744573870f1b0a098c48b891913920d1c3d787a501de0dc449b8893017a1d9c05f870509fd365633380a5014636ac33f87030e9a1e1c4fa8c4d1a1b1d8c3b5873306e236523c9c9ed13fa1cc42b389891296025468687630ece19fc15486990d2627a46ba89f50e1e246448d87a50f4e224c46488bd0b7e05f403f87c50f261ee46d5860313ca275468283d51672326c281827b02ae018a6d5c0a501461c043a486fc9aeb029405187870c021c02686c93712761ebc3d288c7122e1c3c4fa878713ca187c05280a3010a020c686860d0c02275436683d51b5e1bfa686c61f0a2e3434390879b19b6176a606c9fd193a159c2c689d91aea275460689f50e1e245c3d788d3126e357c4f685c713fa1634052809f00d2253c4f486890bc617343b585e103ce0fac1b883ef0892149c1824c0d93fa1634052809f01062634034894f0a7a36ac4f48689181a27b42e683eb08920fbc29585e111ae1e9c49e876b06e20bfc18285cf06320812606c6890e621d8c49b893d0f5e1e9c47e88d71b62184c2f189e5139a190c6908c0c9b63029404f8bc7089d35d66d188b911761ebc3d28937112635d44f68d5f8e62357a6bacd750ec61a242e389e89aeb1c146ba84fc9b5f19042ea4dad9b462f2e5e5870e9b57029404f84110c0e14f42274da98a7a1c9a6d3c3211b4b35b44e44da389aa16f26d0c93d1b3f247446b4d9d8cce1b32645cc8b0e29366e07a812e9b3301944a780f501f603726cbc06900ca162a64ec085010232742da4d95868e274264ec06900ca32742c54d8987f2135428e889d0f5e22e42de47ab95c61eac4834c9d993a16342b38d889b1b227c496890c9b1327746c489f50f0236342e389e50f52364e18a87229b2303b405e4d8d93d227644ee89e515f227542a48d8d13921c7c309860d036227344f88309059a16fc45d88c10f4a1eac44988591ab20ebc6c7c34f1ac52be627483f907aa147457c84fc9b1b029404f8d8b078e0f0c2254d8b814a027c042898d00d2253c20f83eb089536264ec89dd0e1a153c38784e90142027c48b89190f5e1e9444e88930a3e356406f80bf0626049a591c98d129e17245914d7d8142027c183830d025e272264ec9d913ba35f44fa8c9d0b1a159c050809f1b0a27240978129060e02fc6c3c713187e35626c2c30d1b0706c438985bf17972f2c48d4d81869e1d026bfc2cd043935f6042808100d201942da858b1af71e045e24d79863627226bbc8bb1adb06c42df4c9d93b216342b38085010201a403285b50b1632744fa87811ad932764ee80df15f602fc64e4d6d9ada32745e289f4993b037c4ee84e90a3e22743d78891122e13f41e58d71003203b44e48c9d13aa35d61ea89e49ae70c3c38a4c9d814a027c042898d08a2112420f8c9d0e2935c6050809f0102263407f8313026135b606f89dd017e2bee2748afa9ad7308448b4d63817e0baa6abc44f13a9353e0e882629a3b029405186a90cce1bfa67cc9ed074a1ea467485d7118e1ebc4698cb5014a028c04f8069129e1e14665870113d219fc2f083ef07f227542a1844b19eb0f0c1f54ce98c8634344f84cdd863e273465cc2cd0db532d64fe89ed0e621ea41d280a50146164460689f11a1a175c46387af126e3234380867f1ac532364f68731014a028c03480670f0e1d8c33d867f0df91ea61d289ed0f5227f43988591181a27c43068d6d13aa175c60c8d4e8f530e944f68c8d13f21cb432585d711961e9c49787a913aa150c67c89d88f5327b41d28c8d13f2192c2eb88cd0f52225c65a89d909d20f542b584fc996b1c644f683a513f2192c2eb88c70f5e234c46587a7125e23243d288ff11761cb42a389c919d233d439e856f1aad31a63068c6913a932361d289ed191a175c32189f10c1a275459c8cb4991b231c3d78c8d0c1a18044ea89e91ad213a465ac9d91a3a2782648c4e909f9323638c806700d219e43a88cb90ace23343d488970e3e338c033894f09d213f41ea89d50c260bb40e581e48e8b0e944f6806900ce32d42a189d90e8a1c6430689f10cf2190c2eb88cd0f52225c6ac85670ad633723a2ccb50a9227244f68c91191a1e044fc864b0e8932366488cb50a86276427483a513da0294051809f00d2019c64685d7118e23343d787a911a6225c6ac85010ace))) (q (q (ReplayFast.packedGroup 6 0x27844ee87a70d4e27d4296808100ca253c4c6808500d22f143d2814d19df2b9c1e38d4890df1d6429c898d010a2c8c18a87250e4e1e2c306886e8f27247443b46a793ba1e4c3534ac98a6e2b22353c6a700ca01a46ca858a8d4f33bc353870d0f1131060418067129e263472146a799de27f44fc872b188227c405280a3010602142b387131232246c496891d125624f439e87410c821a9c1a786ff0d9a19fc3b283711726274431c83448d4f029405186410dfe1a9c6f189ec8f9305642df479393ba31044f887a70f2614d429787c916bb17bc2fb8daa8f93263404287c90a7e21be1e3841a8f9331044f889e907de27842bd870d1392154c67e843b123e36ac482867f0f911e4e4f0857b13ba33bc62089f1129e263407d8d9901ea27243c983ef164621bc3a68e2c90df27a44fe8e1b061a2d7438947c991b217823cdcb0f0bc11e4e4ee80fb1646277407d89e90f2633bc4fe894f131a1a4c71c479393c2277467789fd0af6276407a870f1236247449e891f120a236448c892d119227a438687a70a5a154c2108c4113e2262404a85e10bc639444f687930e62165c2ca8765054a279403f879b0f92176448a83b310de100a728c0fb1c7b253c4c68ae699df31044f889e10f4e020404280691c7a1e0c68e8e250ef61ddc4f4867f0e1e247c48288d90bc20fbc1c38cef18c538f64fc8c4113e2159c3878919125a24ac71e86a91bd727b43968dea9c9f006405d8d489c7b1e9c4fc870f123224b449585670eee38d65c98e349c571e3c71e4c41988238ac29b89d509aa14ec4e485670e1e246c48e88bd1c4d393639887649c9718f41a54e498c7a0d32723c6890d0627a4722c5c713d9390e0e88ae704c9310671587a70ace31043878919123e246c4968905123a232446c8855117a253c4c68e430a6a03ec5738ab713c9390e4f4898d010a0fbc29483c70bce178420d81e70a7e0c0418289c9060e0dc40d885c51c7f1b541d64c418f4e310471f4b5196a210a2620c0f51882390618983009c7f38ac38687a70aa6104429a80fb164538f635c87769c77195464d4e3995ce27b271bc3d50a0538d63d289d09c1f24b47074e33964638c65f089e89c5f02ec1a34e2b8ace1e9c387891b123a22f448f890511b214b429780f51c5538b617783c703960072715c9c907de253c4c680fb0362171426a89d5082227a457385e10d0227b2714c4d51c4f06c42e24e258f061abc3bb4e238a3a1784710cb0f1145387e052809f131a0214227845107be107a70ecb610ec5386e05280a30cfe1a4c37f866713d9367605280a3010602146d58d9d0e05386618383a9074e06c416689c90646273270bc9cd0c26113a70acda10ec5384e33f87649c230dc417e4e0f92561cf2706cd6b0e2d382e48289029c130fe4703c4d5085138163878c3f09f9380e1bb87649a9b1ddc33f8d4d0d5e1ae44f88e0193da0e946524dff8d120fe46128762956f27b43218ab70bad37f63e4807e9bf719fc3578d4c9bf32d743874df797a216fa698c30f1a6227326f9c8c311811e961c387a49bcf1e9c2b3898d129e37844f68ae7029627942b286550c7a1d1c1a7834a9bc31cb4322873c998b00640a58d488f5f11244ea47a58f4a1e9c3d78cc51b6f1aa43bf4cc5868a020c03381d104c9329632185d698d32ca431347af8f4a1e9c041808100ce01943bf8345068e1ebc0a780171be51ebe0a587ae981b2e243a34bb18caa17523d7c085010626344a78b2315ce1b1a3d2c74d13f20d3c3d385670efe19fc5d889f50f1e1abc35489ed0e5a1d04494892b0f5e1e944698919194a27a465782fc97630214041898d129e1e145ca831505fa17e4363863915ce02ec1a647a78ace02044c6858d181a36dc6f087a713e22ec44fa83151be233143b98b951bce03fc45d80d30f4a0bac4958c68998b2ec44fa83151bc230346628db7010a020c040806700ca2f1428385af05d60bb42ab836f070e1de40e5834d1be718e41324df18142027c19085471b8d379e050809f0b7a16fc26a81b113aa27242a183211b8d35c60e985d698d30d3c3d389f1198a27e42b38dcb0e8d2ec65d8892b0f4a24646db87a713e230342c685671b5a361438989d5139215141868d7d139203b406c8d709763159c66289f9172627443d389f1181a1634050809f00ce253c4f085571b5a36144ea89c90a8a372c3a3834f01b204c4177834b063a07240f24b938e5e2e4a3d3c58d198a37843d3878513ea159c6db8d85139230343b9831313f227746c289c90e1e245c48c87af0f4a227449580d905fe0bac06f834f0a3e1c143a047a7998a27e46f08db713ba30342c68567014a028c03380651be227d45d889e51be6379c494892f0f5e1e9c46988cb18d21aa43bc86ff070e19041b78df58bae074c68d4df3981a0d3c18a8bc50a0e0baa5d8c0a501461c8438085470a8619fc35789c913aa27a40d883f90b7e2ec42f04df193f237c46f6c6a913da1cb46f64df18e1e24643d2892b1bce0d544e88def870e1de26f6c70f12321e944958deb9bc61cf26f4cc211171379e05280a30e821d1c39686411bcb27b435486fe9bc7192c4f24cc59b6e30340428081198937866db8085010216d264fc7110caa327a6efc6d91bbb24dc6edc93911f9371e06c81309b6f371c4fa8db70e1d376661687409baf19fc39e8dd1985a) (ReplayFast.packedGroup 6 0x14741fc89d50a9227240d885bf1182230c42c8745069e1d4c320831505d235c44f2451b8f0213a4052809f10aa178427e84ff07de0fe41e589d50a92112c4e4871f1b1e1d12106c9e110ee1a9c2b3857b13b213a427e83cb13c221dc3d386a7022627a42bd89d90f5227c41f287811be217a44ea8549139206c43f488cb014a027c49b83ef07fe146c225861313ca27341eb83091a0e178c08a81e9041a339c577c6590bad24de3d3811313d21ea44f888770f0238b22f4c8a109d20fe429085e9112b037c60e4745836238641d487230612184c4e643e58ace1e9c353811310ee27842bd89d90f521d144f884e9129e01a44fe859115ee1d3438c8aef127a24dc63e891d12720f2c1e183e5112a228445c85030a92147c2df810313912bbe08989e90f5227c434489e10d4e16444a7898d0ec634343998aef13a12bde353811310ee27842bd89d90ace1e9c3d487450d4e044c4f4887713c215ec4ec89fd0f5216444f886890ace2bdc3b1876b0e660dc44e883650ea618cc1a24af789d2028404f893d126e247449c8895114222e427f851f0b7e369c05f810301be049c4e4474593e213a44f48083010a27b4363868115c227f439885910ec624f449b891d1272225445088b90a3e1d142df89d50a922724561c1031ab11ea643b86a70f0e27945618d1d19f21ea2561c9e110ee15ec4ec89e50f0e1a9c08989e90ace27f46ce85910c1a2be44ea47a993da278443b857b13b2279435384e9022627a42b387a90c1a27541ea8af71ad121de43b89f11b2e27e4353811313d21e9c2b38b5d0a8e150c4e489d507f22b0c38c89e519f2371461489fd0b2235b26e2c8bd1176247449688d71256178433f8dc495870fe44fc8ac313fa1cac2c881b10b7e22f4460891d118622844a0852317ff2ffc5ed4ac393f202940518785164a1aa438189ed0c821cb456188d71bf52d7643b89f11b2e044c35387a70ace27e428b89e513d2394c4ea83f916ba379c2f04e538c1a387a6f3c8d511ae24b448e892b127a17d44fe8b250d5227b46e6c72d0c961cf22fac72b0be9371605280a3164a1bfc4fe86411af31cac39e4b5d8cfe2c944fe85910e5627a428b80a501462d7470f86fd13aa19041fc873d125e24a4495891d127224b445088d7126e22ec29185e717b616fc06f81e706e206c46bc830296bb19fc59289fd0d2627b42c8860d164a27f44a7898d00d22b9c2e683e70a2203346e289c890ef365c4fc86a7022627a43d3894f131a21dc5ae867f0d021a246f889ed13fa1e943bf89d106e20d546f3892f1256247449688cb11ae214c70c8dcd15ce144405b83010f5e390e0f385e69c730b343714de793f21e9c08989e916ba37c434489fd0f4a27442b38b9296bb1a9c08989e91bce27541fc8b5c9bcf1a9c08989e913f2365c43b85171c3e184c4f289cd0caa2d743d783cb0baa232449688ff19712d7608989e90bc22354496892b16b91ebe052809f07de0fe43d74dcd87962ec44f24b5d8ace27e46e689f913c21cbc6f389d090ef27e46cb86a7022627a43d385670a8e150c4e489d509aa0fe471c870510ee37c42f088d3127222e471348778146027c38e87191b9a24bc48e887711ae10b42f3804503ce2d7271cc11313d2365c2a189d50d4e0fe426a85471392141c3d3806700ca159c71c8e430e3a178434489fd0f4a0dbc1754e4387f238b271cc8d311b224e448288b910e6228c216852102121712716cdf10bc1383e1b883029be319fc344877713f9369648e83cb1196175263ec0a5013e24f449b891d1272228445c851d1b460fbc63e4d638caa0f546abc73d19df2f8c27e4c93923a2252089c5c702251fb63958e0e8e8b27c44fe85911b45044e35389e10ace27b43a287ed0c12180430389e5139a27c44ea8643022615ec4ec8c8d89d231ea481cb6f0ba9044e32189f90e5a1a9c2b3873d125e24c4495891d120a24b446587e910ee240c45d85d50bae0f2c1ea89d91be214444e484d51b462b8c05f80450426044c28d842c8fdb1d144f686a700ca01a42b387a90e421fb43c2858b13fa16446468937127222e46f88da4991b1e144fe859119191fb64f687450f5227e44f886450e5a1a9c2b38727060e1fb43d289d106aa1d0c495892d10a6324c18d89cd13920b3466847ed93f227c4322872d13fa16446178d5e8f531a9c4f080a5013e159c2bd89d90e4213a43c0878713fa27c434187310b221d8c49e8937123a24e445088b90a3a368c1f78d568e8b1a9c4f287a90fda1d146c9874d0e3a358a3f6c7a913da01a404287a713c22c8c66289d10e6a159c4f289f913da33a41d287ec96bb08fc4e647ed8fda1cf23d4c9e50f521a9a437c91d11951a9e4ee87a70d4e27d44f08b5d0a6a33bc2a0886f0af60204032894f010a01a47218e4f1c7203741e48e2c9c871e9c4ee8b5d1ca214d271cc5350a820204032894f010a01a4727846d01ba38b663183151b330d941754b5d93ba1a9c4fa8cef0a7a2754437898d010a0fbc1e3841b16ba171c4f889ed13ca135466d864308522eec2ea4cef8d4e27d45e289dd0f4e278429780fb10de14b42bd8d990e9a33bc70dc2f505d5378e49e8dab923a1fa2677c08100ca253c4c6808500d23104677834502991e6e3cd893e9b2b0b341d6486f93ba1a9c4fa87a700ca01a42c58539166e14b407d886f13fa)) (q (ReplayFast.packedGroup 6 0x14601d8050966b09ac59a4b2780822c9a07fc03d01fd0b6605182d8836702840d94205807e08121f5c02f07d50f9e01783e687db00bc1f641e5805a0792464c487119131e60178c789d2f077c0f182649d2b0a0416c4e9388ce1572748cddd0ec93a3e37d84b70e053a3621186d89d17119c2624e8997a2170a472c90511c924ae49587129d0f01340984e85969e17d231ac6350ac5238649688e0925724ac48c4e8383360d1a740c6690cd601c273fcacf0ea539f612d83448f8b1f1403f4e7b850e09921eec42d085e0ecc1ee4e798b2e1d9a3e0c063116a1f0273bcc4b120139d6322873e9bbf13546ef85f49ce71cac39f484b909601fa3cac795001139c62b3855c9be337c42e14867922a219a737c88b10cb249c43247298c2615243944e6d809a049a735c1cd068939a66ee86da9ccf01342a4812e9ccb159c2df4e63869e24ae496892b0e7d398614183449cbf1ae43bf4e5d8d261d8a56bc4d715ae01fa72dc261068939663228a629caf16342964e558b421dfa729c2c103ce08da716c3ef098e1122715c6551bcd376e36c88d39bb6234a70cc6131b5137ee30987269be3131c2274de78db61cfc6e2cb8711fd19de03f87c50f6119d633a806f0ced369e3968b2e90d724944354d9d83fa0bf246bc91d11ae178a6cbc20106093656036806b0cf1363e2bd87551b1b157c2ae829102ce2c640384d7b87f21c3c6b585228f9324bc45e85710f921d026b4c59b0ecd35363cd87649a1b106425984c10df934262c2858300e133d62c785c3093e1472676c1a10721337e26a86810c8a1b6266ec71116b72d6c2f34c6b85da0ba40b880dc98630d5451e4b5d8922138249bcb5d135224da5bcc60f1ab524de61889370f0a2de41c68c6a921b24343854c6b926e30c466e4b5d986224dc3c285170b421dec3bb8c2918d61adc0498199033a157c2b285350afe2d7266ec38f01252f3e01f8bce99671adc63ec3890ef130c62d48b14983b0f545254b5d878a11b257bc9a901252b9e29c850e926f1e1428b80a3014a1a9c69f89370eee35d4380860f010626345e2871f0a4e33b418049378f0a1b946c9491b937a024a479c19d0a6923661c7877a919b059c2b147c5924a1f12464c3c108d9227654285431495224e2f08c190ba921de0158171176d1fa63858d8d0a391ea6015802f0a2508364f4820d13fa040c08987a70ace1ea44f889f913ea1c3c48c892d1256378471589ec8f731e3c3bb47a993d208344fe810313f2044c4fa87a70ace1abc3bb870f123224b44958e34841b040c4fc872b022627d44f286a7012a252c2b385910e1e246448d892d123a24ac45e893d0e821cf42de85bf0bea2f6c0ac827d0caa192c32f8b8f0552018c35087b9020f2494479410393ca08343d3811313ea27844f486a70af627642748517014a027c2b3870f1c0a1ea448c891b122e0f2c1ea89c90a9e24b448e893913aa1124228889310aa22741f785f30c16180c27f85210a3a27344f88103020e16444fe877f06e236523d4c9e90d4e27842bd89d909d2044c4fa80a50142027c2b3870f1c0a246448d891707960f541e8892d123a24e44ea88c9112622f444e84ff017e1fa42c889fd10ee112409483ef0f511fa608089891296147428f85bd0b7e02a424f8157080a1fa44364877822627d43d38e2513e2171c55b420d8d4e27842bd89d909d2145c08989f50f4e262404a8567041a153c08088770e1e246448f8917125a241449c889311b2227427f85e1168e179c290851d054e02a42c988c180fe039c3e588f70fc521de08989f515ba1a9c1ff840107de27842bd81130a2e159c3d389f5041a152c2a789e513b213a44c480a50146027c04a894b0e1e381448c891f12360f2c1eb892d120a247422588c91126243446c885509fe21dc4fe88c10f06347430889ed074a27342eb830b0c821bfc69e867f069e178c0f581e90ef60dc41c38cdf0752274468481a9158d23062b386a7022627842bd851713b213a43d389f5041a153c2a583ef13ca381404f80a50796112c3878919125a224c27f88c90bbe27c430b88c1156d232e1a782ea918302fc050809f129e263418e812701da2b9a450c3710efd21de05f89f50e1e246c48e88bd080204042ef80a1013e164428f85bd0b7e037c05481af024e21dc18b861690ef108404a894b0d9e135c44587e9924e1f5c063474589fa2dbc2ec420d93ca2764106874513f91ea606f85208e8b177c2748517014a027c0408065131a02143878e05123e245c1e583d5120a24e43d789d511b2227422485e70a42107c0f380df00320f142b2814d0bd30e1c182420d89d216443878e05122e0f2c49c87af1861044e3d489f1022627a410686a713c221dc2bd89d909d2253c0348d7b13fa16443448e2319ea1eba1f2c3d508522db427e420d90ee0f943c089e10f4e1dec1b8811313d21ea44f88df10ace1a9c2bd89d909d2083446a88d3125a24e4464889311fa21444f284fd07aa27542a489c90e8a0d3c3a9864119ba175c28dc1d305d108363d489f110ee0f943c087a70ef60dc408989e91be21a9c1068893112e24b4482885311fe23344f28d4d13aa15244e48745069e1d4c32085d70baa1b6c0e982cd19662732106c7a913e2278443b83e50f021e9c3bd8371022627a46f885670d4e15ec4ec84e90a36247446588a1041a) (ReplayFast.packedGroup 6 0x14fc20885309e7b080420b8f189e771a0c5514f39812e026c10f4f3794263cd629f8ef69e670a7415382169e631f145628ca71e1e0f5c28143cf89d60f3c27e4f2f971e16f26ddc9c91b762772796c1330abd3cae1ea85dc9e5314f475d4f27951e1a0c5464f258a7a1142791c4eb104d3c86274851e9e3f06a41d44f1b8ada3c6a78ec4e9104d3c6e0d785be9e330054008803e9e2f189c23b862c9e2b01142174f138cae134c36c4f118c9a189a764c69b1d911e5e0a982a30f2d36363aa8d8d0ea1363e25d88c8919b15ec3aa875105221ea46c788cd02e201c458c8563017226a2466c2910af61ea428785130a8612541f3807107822332787c56d0ad21eea786c4f90bb13c2e26a8ede9e1313ac2768ae89e0f15a47764f0586ee3c0e1858b9e9e03199403188f0880f01146fe842d085e2d0c1d984069dff14e43904efd93ce26bc5764efb808a06c408a4ef98a763bde07a852e9deb07ac0f48ac69de7069c778c7c510c53bbe3878a849ddb133c2de4eeb8d062a0a774c2cd074d3b9e07a82fe83e3087c10e81b903e13b9643588629dc70b3448a4ee189aa24fc7058edf859a1b8276ecaa109aa294276dc87f194d30ce61989169db337cc2de4bd38d122f4c6d14ed782ea161a76ac7ad12853b4e2648aec9da30b0c5764ecf87f2388a766c693106e24ec3b14ecb94b20b345714ec98bae2b1432687ba9d8f0dfc1be8aec9d8b1804391427f83b20d44163824704fd3b0e2a38c3c9d831e543ef80e69d7f1f643de4ebd89aa10b275dc6070e413ae604e80990b853ade15e86bb071e2bde4f08af69d6b152461e427f8c9e09fa759c73315113ac632087509d5f15a4756c3d709f93aae56287d7018d3aa61bb87669d4f1ccc51b4ea595123a8e2c88a6c9d43095431f4e9f896a12fc2274e9d938a0f1c2984e9589a613345764ce5887e110c37e4ce38e5e1cb451e49c5808200f429849c1896a13924dec4bf083d26e63968a80934b26944dacaa70c962a524d8caa7155a2a7c4d6c6810c4926a60cd814c934b175454a49a199c627924cec64b0ba926661aa8cf6932b1754442496392c62a843258a8e9323130c365898d811a16d22d8c02d00560bb22d6c5b1011e16b24c5c08b010e16d24c1c72f0e5629124bbc19f01fd25ae0e582e880a7027c02949638c8a1954546495f8a1e143406d88c9029a158a4abc51102e614324a7c0fb05fd25263978a369273005c49c494580da053249cc0d3125b0bb41758927851a0792492c543123b181c393491583620c241d7491383b2175a488c11319c900764bd801c921b259c486490b92c6242a482c983120923de4bf88f691db261c47648c392ee230a45ac95f116922964a988a4911f25cc447488592de2212440c957110121864ad886090bf25ac42f4093929e024a42ec94f10b9213e4a6884e807700a401d4031928e00c2421c01f1085243e1568e9480a700a4029404f8052013a028c02900a1012604b8048808f025c023404b812e012a024c0330091011e0198046809700cc02540939292024a00ac0150125004e009809280230044049401d93720072486c9a50039242e4d0801c920b270400e48f7937a0072476c9c50039230e4da801c916b267400e48a593220072447c9b1003922164d6801c9103265400e48619332007242fc9a9003921764c6801c909f262c00e408981120072043c08700390106020801c807f00fc00e403b80760072018c0310039210e4a2801c8117022c00e403d807a0072031c84f00c5002642780089013213c4044813909e204a3dbc84f0f6d01fe45a807e907f22d444247bf91ee1efa3d0c8f70f411e7647b879c8ff324543fc4799922a1e62402c91510091f8648a87e08fb324543ec47b5922a1ed23fdc9270ff520ee49388ec9073249c4404821924e20823ebc9270fad207e492881e8fbb24943ee4827923a209a05ac91d016920de496890c877b24b41de47d1925a1f420e2c92d038920d6496883e900324e440047cd90ba1f323e1c85d0f8520ae42e88428fdf21743f747fd91861ff20c6c8c30319058e46181629053230c452427f920a09fa385c9130e15209e487870a9003242c38547ff92221c2a279c88f09e50ef642f83bc8ffb21841de42e390720b8a3fdc83505c51fe641b82e28fa720ec17142ab90560aaa13fc82904fd1f46413827e838b1ffc0e247cd900207120c6c7fd0319058e3fd81628f971fe40b140b58fa202d23e1c7d3016901fe3e6807e8f7f1f2c03f40638f86018a3dec7bd00c51e863df806280131e84004479d8f3a00223ccc799001134360208d0c8ed31ccc3b44e9b8d02305a394c3230e51399e1918e669663010459842cf81360b3a064c0230191076e01281da81d300d407440e7806a039a0f7c03703dd07c601b81f0880700e420144078072101a202c03908090f6e01383da87b3009c1ec404980420122023c021008d135e04e84d68097008402540c78046031a74cc72b0ec92cae3968b2a9d2b028c74a4b5d814a2d726ddc5411b75300e0208c029a3b1e0c68e4c71805e31c2637c02f18dd139605284e4883f010420f44198082106220ec0410839106e020841a87d300bc1f440538076014a273c0a509cd138605284e089c7029427140dd8056037216bc0a305ad0b6e05182da85bb028c16e41b5814206d2027c03b009d)))) (q (q (q (ReplayFast.packedGroup 6 0xfd428e50a78d063932852c6090e4d428e2c78f669d633ac42ea50a18caa1d1a84fc6990f8911ee1e9847b085142763898d6b9ad6148284dc02f005641f2423c7a1108d12a62549099876a115284bcd81068d3d862c98f6095b3200456c5095860e08da849c58d0efd4246399837f1cf12fa63478be8a11f0eb40ac83a6a11b11e423d8c90a11742241d4815b02ae3562844c16102ba3562843c53f0a5d42164908df3123e382c370839d0b89420e34785950ec542063dd818915891ea6007800d0016159c2b587a9121541fe005800d001e217a83ec57b0a25380e3998e02a0f706b42e2507983620ea442a8bad19f941de35b86b5012541d6784880303b541ce2a0907186461c92837c2cd042d41b67058ae2832304c40968191036536262748d88a0d724cc6f98d6c9fd73fac6d150699b4622f445d8c23170e1474382873ca0cf179c0718ef4a0cb1adc831c38d0ef1418632a801ca0bf0f5c1e88ae4a0bb2004494505b8976158a82cc66106b61d1a82bc32120ab0364175505380da01ac33d5051869e0bba827c5211c42179a826c3f9008a179c825cc0b085941263068450a08f12cc20f504587fe1004563504386d60db4038504186ce0da46848071092a1d4281fc1430ac540f61df841ea07724bc43785d4a07305a41a55037868e0a141a6503596ae1c42819c29f037e093273dc34706960ad473d5031a01e1752817cbb911fd40b61ae81ab075d37763b48ddd197140ae18a8b3d05fa02dc1c280fea05311cc1ec50278a2e179c0f382fd0602407e1c780fe9a43079c70844d18e5619543448d210eca13442f088d51b3e2e1c480873f072a1b6a268c6890e5634843b2901f06e21d8c32a84d1120223fc4378d9f175a2e1c2eb85d517ce2f7439e873f03ce11fc0b0827920421c3c4f99025862a0bf2810c0392041134639586891a421d8c25584d100721d9480f818b0caa3efc36c87a310e240942ea8aff126216dc39e502589560ecc2c884029a431a243958655127a24ec49f886f1b3e2e1c70585d70baa2f9c5ee8d210e7a1cfc7df8279037211fc0b08e8d8f82201c0ed44d18d121cac32a84d10ec624f449f886f1c163a342ea44d187f20fbc344858d09a23efc4ed890110de2eb471d89d70e1e27cc811c5390a591346344872b0caa408c36d84d117ce231c57f8b5f12621d941ca873ea04700e4344872b0caa240447f88fd10de2e1c5af85d70baa2f9c39e873f0eca09e41e98161203e40863dd901a89a300e4344872b0caa1b6436d84d1084617544638aff16be24c43b2873d0e7e407c80d816104ea1eea80fc6890caa0a9414d8bdd11a61b6a80ec5c90b96230a80dc4ab2033062c562501783fa0c6411e501587c63f3a809c013002a00f27d4c3f107ea3ea2808c531097e300a807c3cb0a193d9604e80971ec9400680089309c1b13a4706851ea01b1fc40574c338e2213a4619500b91321c2a804c435077e0f9a803cd9f182d40163b18d5f0d122a5a801ccd917e2357a800ce0b0db13efe04e8fbe9fff1ccc1be8ffd8d221d927fdc8ff0db13fe601c80350a413fde031888c9feb18043934ff386123e3a109c3a904260eaa7f8c57106b21d027d6c4d51b463bb42e185711f593fbe45e87c91dda329a7f6c3570cba1cfa561cc2319262b0c7904d2197ba195469085d69fd736fc39e4fe98ace351a7f3c3091fcb06c41d64fe38cb21b6a7f0c1e90bc53f7e1e0848707cd3f761fc84289fb71ed43de4fd98af614327ebc37306ea2b1a7decfbd08513f562de817f0b893f4e1f88fc09fa306bc0af85be9f9f14dc2864fcd8a76143a7e5c57b0a1d3f2624186d89f8f121c2b14fc58c1a1c9a7e1c9350f5a3e223cdc69d07ee1e6c5f94fc189de1472164c2c90cba1b6a7dfc09b0dc13a5604e8e949f7b30844394fbb8cbe19843dd4fb9863630aa7dbc0df1e413ed6274851c923b152448e4db981ea15046dc4fb38a92181c18d87269f6313543704faf8e9215727d6c1a715d93eae4d485629f3b3e742ae4fa98f2a3e4a7d3c41511ed3e9605783349f4713546d1815b0b85191e26886470db13e86022842a9f3f066c05e4f9d8336158a7cdc5c308f616fa7ccc1ff05f93af601c80331d7a266a7cbcef914113e567878ac49d531ccc7544f9386fe0df45624f918cc2244a7c7c3771f11034606881769f1b0ccc19b82e102713e2e24284e09f130d546a04f878ad62e4a7c2c7131f0724645c38b929f032ce41ea865f03aa343c27e4f7f8ad629727bec16f02613dee61687669ef324bc5d681818e262a12057c181015e04e27bbc4c907ea10b27bac18b0b1e2b12455c7a111553dce00988809ee3004c47b4f6f906a0cd2776c56f1dd93db6291851d0166039a7b5c0a909e2147a7b4c69315353d9e26485c2977f008c0108bbe9ecb10bc4e94f638fee04e2279c003000e13ca7b0c17d0b7d2e762cc8b9c9ebf12b428e4c258b3230945f94f2f8b2a3cba1e7c7c5079e2b127aec2e115d13d6e06281169eb30fbc2144f578f8a2b147878f4d191613f41eb83d1194e030c3ca4f5583b21f145628f0f1eaa3d346454f55818a03041e7cca7079e1e527a9c4551ea320e45624f4f8b223c827a6c4eb09da1e527a5c7c5158a37f43cc8ca71e1e0f3a7a4c1cd04c53d1e2a08ef69e8b13a453d4f4381ea3cfa7a0cf3d040214d42cf8f189e7f) (ReplayFast.packedGroup 6 0xd64653506796763084569851d0a461a7427784f120cd44a618f8321009d449e2d181470abd449629c850ca247125c0ba8070a2430d9c3a9511f8eaa1d441b48bb6a23b2b3c1b6875499ff197c67f48e99dda16f42df84c902b22bb2415c64f048e18ac19b882b11d12e9e5d38741223716e485551198eca2e8c875829d1589445e01380250bb944564a889c70f81198e03188f10cc5444e3888b1119b1444606980db029d416e82d855ea21f2724009801500222292885c4d30ad21baa884c56d0b7d43760ce80fe98e3110c63850d78c62158c57b50cb861a06c438b89230f5a351c1d450c385962bb27e0c3b31f81426e32086d320831d5c1a783ae8017002c82050438016410a809c00b202539fe0058e7e9b1b002c6c64f3d80163cf278cc00b1e313d060058f408113002c044498b8016262a043c00b010d00f6005803c8117002c045403f801600fa4e2c00b1389010600580409d3b002c74e4d0980163422740c00b1d0131ae0058c6a98eb002c63a4bb780162eda579c00b15e52c860058b2080e3002c0384acf80162b3a578c00b15e141fe4ee90798b422bda83bc17502d20d2256dcadb1d3541b624a83e6a0a31514094501980164062816c28b05b1406629c89c49f770c3483c4e2d82ce0532679c28304c5261e0b4814e92f7128480c496f8016256c47b885d159e0db44b7871712461eb4333801d001600fc01e8b73060a0c04440837106260b344b9cfe7114925be183830d05d60354452496785d60bbc18f81e492b7002c01e803f1679254e8368856929b184c2a6494786220792425c59b06f61daa375c5910b7916c600f800f005a16c2007c5d71226003a2d8cef5158a085c13b87ba805b07ac79985e28057038c28f817f0221007e0ec800f83aa2b92006c0fd05fd002e2d8800b0626254a005c1b10b621bac861895b2196435c007800d00160c5447b831111021c5c49187ad07520ebc1bb82cd130e25ec375802b005a0bbc86b800f001a002c2d8831511ee1c5c49187ad003e25cc35790dd0f531e0c3bc46eb805600b4828801f12e6003c006800b120a16c486b831511ee25bc38b8919170e33dc2e388c28c43065c07f401f8b620c4400f4093883614d2017c1e70053037c182401f8126259c007800d001622044b7802f00521ea427a84e919e623dc387891f122e248443c8c211be61884452854f0362387445a801f0a3a38b42e1401f801e002c006896f1102024c4b387a919e623dc387891f10f218844528e1d116a13d42a785df005e00a42c68591130e007c1f78449089a185c37a86eb0eed1ea62d883150016003c006890b0126259c2d888f70e1e24644908923170e37cc3d6885f21362414189800f001a002c47b888121ae25344a3802b005a22940d887a90b8a0bbc6c28b9309420d3c2c88593122a0ea4161884b0701188618985b088ef0b1c0ec8216803f024c4b384e912de003c006800b11021c3c48f8b0f122e30845a389191772248486b894d128e007c2908cdd0bc2038c07081eb1dea2b141e887fd1072175423b862108ad38761fc83d51f41024e83b898720fe024c34f869d0b6225bc4a68947001e003400f800b062a0c4c86188f7114a241438781b10e5624644908b871be61ea46c285c50e7a41643a0859708fa0d745764093a0ee261c83f85b1001e003400580930b1a0c5486188f7120a25fe387872b1c39024e2d890d701260bd429a83ef0bc22c3c48f8717062a25fa049d077130e41fc4b7800f001a002c44085df0b62435c4a68947003e024c0488205060a037c07a88a503620c5486188f7120a1c3c395891f122e24844918b0f16be2ecc3d685e30bc23a643b1811503d6406c108910b205a3eea049c5df221241dc4c3907f12de003c006800b110216c486b894d128e007c0498295221e22940d88315218623dc482870f0e56247c48b892112462c3c5af8bb30f5a178c2f08e990ec6079c80d83052216037c330865f022a1eec108902ca21f003c886c0f51dee14d429f841aa0ff003c006800b0b62435c4ad8315062623dc452870f12461eb483f9077130d41fe8658d42a0ef435c865800f001a002c2d8907f062a23dc18988a50e1e248c3d685df0b42003c006800b110206c448a83a9059a0dc44bd910920ee1dfa885c96f0e1e24645c38bb921ae253400f892b1226175439e835d08fe1eea884c00d011a03f486d510781fa0c12882c59917e5440e15d8778a203134400e50ff98463d3a87ec6931c9943ee35b83830efd30d606f8c349d63159c75850f98c0e112a87bc2c51d29300606f8c00a1eb0dec57650f38f061dea878c56b1921405e3049016a1df13a429050ed8d7616943bf50eb82fa05fc3b350e9855e0b62873c77f0dd21dea872c2b90409398e2f183451cc62352679c02b005a33ca871cb8710a5438638b891f1c1632e286fc6831c0543761a783711a81436e1028304a1b31cb43a050d7860e16c286ac31105d9434e40681eea19f0a9486750d1a0661154316480b901607ba867c299074d433618882fca19700ac0169050a193171425084d6a18f1b5c1d750c586e20ea2861c02b005a43061b282eea17f1cb441b50bd87120d1285dc273074d42e6354878ea16f14ec28850b584be0d32859cfdb008d42c625585e0a15f097c1c4834ca15b09941a550ab8e262eac1d450a98b32)) (q (ReplayFast.packedGroup 6 0x1c0c64a878713f215ac39581b117a932de65a894d13e202940518083010a27b467490a913f21e1c49b8d32996b25344f887af0226021403485c70b9218044f683a5199632d42368ce913fa19fc39885d7118e2d7c64a8762996b0294051806700d235d4664494d8d9e1ebc0898069196e32d44f4894d13f2195426889fd19c2403c6c589d91bc7144c4d080d31c79362e3678cb7196a25344fc865513d213444fe8ce121522752670c7af014a027c034854322c23384696cd8b078e112a670c7af0a8627642b585491392044c0418081010a1c7c38c91651aee16343bb8af70d8e336e31b855c929b32d465b86cf0f5e044c050809f0102019c042806919b61d4433c86310c5e173c2e6896f19c227f457083150b5e1c8c2b180bb0172049c89c8e17129933860898cdb0eaa0d944e887510c8232dc4ee8cb513d2028c04f8e471c0624f449f8d9f1c162f845ee8cb907f2079c4e689d50c260c7c11f4cdb996e277465a89e90f5e044c052809f00d21c643c089fd1c8e16448ad893d1b3e2f8460b83ef13aa150c8b0844a996b32dc4ee86cf0f5e044c03380690b8e172c4f686791342259c1a78cb51c022bfc4988cf719b532de36787af0226019c034853d0a7227544ec8cb713d2171c2e589ed0cf22684700864312ce2bfc8a8834f1262391c67b89fd19b733844fc4cb78f5e14f44ea84d50a7227642a089c919b6231c4678b5f1be634b48b391510cfe1a2465b89fc9a5b044c320865513f21d443ab878106ca27f44e88e471c05336e3d7853913b214f44ea8cdb0226028c04f85d50bb238ec32081d313f21d443ab871d0e321e041b282ed048227f44e880bf139a391c7018de31a59385e2a1900f0a251ebe08987af13b2143c8b481130f5e276428683c30a1e385c719c5cf01a6217270bc9e5209227c44f4806902261ebc4ec850d07860f9c1e58bc513da34ec32186811c2e27f43c089f9133a2ee447f8cb9174a273270bd04913e21a044f2864300d2044c3d789d90a1a0f0c1f380a5013e457c6af893d127e367c7058e3319720fbc70b504982261ebc4ec850f209245a60698b22a09301a408987af13b214341e183e70c1a2f143c287870a1e0294051808300ce0214069885d0b9e19ec36686fc9baf438c1d447af978a044c052809f010a01a427a89e522c21ebc4f887870f0a41244fc89fd13aa15ac8af8dd713d22be464289dd0c9627b48acc5cf0b9a217420d91589c6306c46fb4dd793f21cac4f280a50146019c03485c70c0227b433d8ce91bae1bf23d7c9e5178a1ebc71889d507aa175457f893122ce27a42e389ed22a2391c4fe878113f215ac6f05167a15245444fc86890f0227f2718c7af00d213d48b089e5178a044c052809f00ce1144224871b0c2617bc1f783c7139a27a471889fd0f0227e42b5916510a6235447f85e11c721a0426989ed0b9e21740f2916715fe24c46558746a2cf029c4e689e5131202544a585d507a2003c496835d01963b8c4e4516597722e1c2eb874722c7074c6554e31a2be38c4587893f22b545861e183ea9c63029404f8451089217bc1f78e30a2b7391c6af876313da1ccc8ad89d0a2bf020c040808500d216342c889dd0a5a14bc64a83c715ee11b42af85cf017621723d7c9e509ea2f1408980830102021403486550c8627e44f687810b8e173c2e689fd13d221741f58e470f5e2f84587893f1c0627448ad858d22bb2c1457b515b8b9e173442e8083010202143b5837115ee052c72485628f5f0fbc3d789dd22b303ec29851578296158a8aaccdf22a715ac47f8b871bc1454626a83d50db240bc2ea4dbb9b421d92673c56b0c1a275430789cd118e233c5af8b3b113217d47f085e10a0636ec1f98ce6a15315ac6424de5814a028c320864b1bc932161ea8c7b0baa1c146424fa9878641b2722cc2116be42a43478ab58e0a1d8a1f8ce4513aa2ad44f48989012a252c03485c70b922c8c4f689e5041a0f9c05387310b22143438789d91232245c27483d517722d7c610851d106e17643b383f1037a3ea4171c79d05c5453e1a08756a293190437e500f87860f9a722cab5201e1c3c48b8b5f13d2180c4f885911c8a27a26b7cd6f060939166af8e44a01f2ad42c889e513d2262405280a3013e02544a58069089e11441f783bf07960fac69887131232245c5dc8b5f18421474291870509e213bc06f87630ece19fc1b882a9030e0c140fe89cd0baa176432081d50dfa1e544f8868f158934c6050809f060e34c46e389c8956b279455a856702063d844fc4ab58b222794387891718421d6428b8081010a16d48a4850f201e2ad28a6c55f15ed2ad638789211be6245c5af891917722eb44c48095010602044a580850baa1764320827b15ee2ad44fc872b0bea13443e4865f220a2f6c34f80630f762234562818721d635ec8a5c4d70b852ad603380690eae157c1b28ab4a293020c040808513b213a428e87af18f2451e2ae8af69ec316443958989012a252c3878919122e24845d68b8716be37cc3e48d790bea44145ed86610cbe1a7c7b08aeca28b03642875143889e40f42285141878e107a89fc3cb0f5d44f61b28344a277190c31251398602439417f513780320372898c2ed05d205c4898513585d244ce1b0836300e144c61488070a25f1e8c47d4ffd85363ff2896c60916d144ae39e87410cb6) (ReplayFast.packedGroup 6 0x19c4fc8103014a028c0418081010a1c3c48c891717722d7c2ea86410f4e27f42da859122b627c457b8cdb0df91e9e03389f90206279408989f50b8e27a435383cb0e1e24645dc85d50c821d5c1a785d903a6248c3d6891f161e01a480785451392110c051809f1a3a27c418681b121360ebc2f182cd03ce328a353c06713f2040c6e5420da0f227f2033c0670d4e177c10646a793d21a9c4f247a59f061c3a353c11313ea019c4f087a70d4e159c7b0870f13fa24645c38d8b17aa1cf43a3872f0e5a0d3c4e889ed0f4a17343bb885d0c7232a60a5834a97ab019c2b3865513e238d46f24067822627d462f8ca900ce276428689e507860f2c6708bd480cf15ac5ea80bf022627d40338d6f98ae13fa033c11313ea15ac27a89e5189624bc382873d0c96019c4f64bd5822627d46b789c9061a2f52696c64b0bad2f56654850f13b215ac08989f517aa2774274871312322dac5c384fd1a5a362c4f88ca913b237b41e580a5013e27941ea806713aa174430184509bdb0f2c052809f078e279422483d513a92f5608989f516ea2f54654852d078e14bc28789d90ad6020c0408085170e362c6f5c85d1bc702ec8a64d6f97aa0284654850f13b215ac08989f5013e04c4094830701be03b459189e90e2624645c38d6f13ba14b41e3885d1b17173c6f54d6f822627d4389891916d613a484e913f19213596236914699f31f640634ce98142027c18380ed024d339e29f80ef012532a64f2811313ea32a4387891716be24645dc85cd0b9e217405280a300d2339c03385130796403c2ea84430a6e190432a89dd13e21bf433f86a90bea27f2033c5cd0b9e21744f285c713d2339c5ea8737010602040338065010a01a44ec916119d2079467c4ce999ce2f5439b80830102019c032808519d2074c67cc2ef22ba0dba674c11313ea1c3c48f8b0f12322ee405280a3013e2e846758b3913e219044ea86110896359437e4ce797aa020c040808501724532665c0fb0a6932a64f28113199627d25eac11313ea32a44f28bd50b8e332e4f683a50c9633aa5eac11313ea2f544fe872b13ca163439b80a5014627a4268870f13e2246448b8bb9170e2d7c3b1876717e619fc34989ed1baa0dc43958989012a252c32086331af21cfc2ea85d7069e058413c847f068a3b1c4e84ca99952275408989f517aa27f41f889dd010a332c48c8bb919ce14344ec89e51936192c4f685c722b1339e034900e9997044c38789f49953279465489ed022627d45ea89fd0c96332c81889d90fdb1c3c2b587ed1231332e0898c5f13e932a608989f517aa27f41f889dd0e561634052809f010601a42e385cf0b9a27a44f2885d09a227c462091610892114429586111afa0814388891716be35ba620c0d30a1d2f565ea873700d2019c33d85cd0b9e217408989f513ca1904387891917722e1c2ea8ce7079633a261bc513019a15425eac11313ea332c67c89f117aa362c61b8ca90ee631044f485c70c0a27b44f289cd0e5a192c1858dd29883044c4fa84210b1a020c04080850bbe1c3c6c28919122e27245c38c211726274462087410e0a323c83f4c418226028404f834f068e0d1430d8c41063a02e471781269953044c4fa80a5014637b437f4c379b16332c654856b13b21434289811313ea2774387891f161e10842a88125019a047459189e907f230da6c5cccb1b1615ac4ec8dcb9bc614326c5c11313ea332c67c89f117aa275430189e90c2227344f2858d1b16276428685451b0a27226c5c11313ea163404a80830102252c042870f1232247c48b892117722dac5878c211be63e442de85bf15ee16844ee84e91ab242345a38d7582ae355e7fb84d69a67222c26b4cf9822627d467c850d13b215ac63f8d2d9bc227b46e58ce699f3279408989f50caa1c3c48c8bb9170e2adc2e785cd10ba339c674c56b0c5e2762673c5cd0b9e21740418081010a1cf43a3872f069e2bdc4e8814b1c96158a643c655190d332e1e183cb022627d403489e522c20f9c66589f117aa110c287870f12322ee4670c5d50c9638cc4f64ccb822627d41e58cb58caa325a5eac0a501461bf43b787028227044c4f2494d8c8a355a3d7c083010216348a3462f81a6144a089c7af022601a44a689f1196a27a431785390a86385c4ee89d513420fe42e785cd10ba02dc6658bd50e3e183c89c4ccb810a020c040862f00d2044c3d78e171342173c2e6885d0172435a5eac0a501461bf4381867f0d521e1c2f089fd13f22446587893f0be918be65a894d13e21ebc052809f00d227648b0862f13aa14f43068d2c8c5f25344f887af0c5e27b41d28cf9167227744638b5f11be2f5448889f91993192c8544bd593da32d44f4894d13e2044c03380690c8219ec49b89fd0e621a4c3b1862508a63252317c94d13e218bc3d78719014a028c6648bd50dfd33264a689f10c5e183c4e687af0e320f5465a89e90226262404a894b0cfe1aa4372863713fa1d444fc872b215232542b586610cbe1d8c57c8ce7127a277464985410a063e0406289c898f713a4767462f996a27a44a689f10f5e18bc4ee8cf909d20fe463d867f0d52388c65bc59113f931ee05280a30dfa19043338c7b0ad627e2317c94d13e21ebc05280a30a82272465b862f0dfa2f563208667215227e2317c94d13e2044c05280a30cfe1aa4317863713fa))) (q (q (ReplayFast.packedGroup 6 0x8a403389f90206020c040808500d221742e78d648453019c4fc8103010602040428de28147163403289e5022627d42ef83f113b2021438789191772028c4ea8b390f4e043e1e3841a8147279408989f507e22764387891f161e24645dc858d00ca108408781d308f617541e887b701460e9445885cf0b9a06e442e85e707de332a051c67f07e2163403281130bbe01a48b0806713f2040c05280a3013e11448af852f13fa08a43bb877f0f06185c17a82369163247c58784210f6e12bc49187ad0b1a019428b89e500ce27e40818989012a020c040894b010a14fc1d289c90b9e173442e80a70f2a1e6443684030bce0a9c6fe8c9d15ee18c42ae47b78b1a019428b89e51312252c2f085e307de12ac20181b90a5a21b41d287950b9e1734053885c88f7043c4f2811313ea1c3c48f8b0f0b1a019423d85e107de1e9e29a852d1ca20e9223dc06713f2040c320810f04f627942e9811313ea0fc44ec870f12322dac4c480a5014602544a5867f095e11ec02f8657090627c427e86fd1a7e184427689fd139a165c34f81d5079d11ee2578641022627d438789230f5a24846f9891f161e16340328517131202545ea85e707de14b429f87a7139222c464e8ac50d3e1672087c42113ca044c4fa83f113b21c3c49187ad124237cc48f8b0f0b1a019428b89e119d60f5c1e8810f0bce178c1f784ab080614b43d3886c821f044c4fa89e519d619041f889d913c20f441eb842108f61c3c49187ad124237cc5d9891f161e16340328517131202544a58bd50bc20fbc25584030a5a21c45a1853f0f6e272464e8dfd03da07ac004804b018206c40874c9d80ce27e40818757069e044c4fa818b02fe0c341d44bd5854e2f540c5817f193a165c4fe4c9d80ce27e408186410eae0d3c69f89f10da60eaa5eac4af00ce27e408185171312025456287bf11661e9c8af859c8f4f019c4fc81030c821d5c1a7811313ea14fc4e487a713e234fc4fe8761061a35023d3c3f113b2279404a894b0da21964787907b0f7511ee4f2811313ea1c3c48f8b0f12322dac5dc858d00ca145c2ef8989014a028c04a808501be0624297853507de0f1c20d843b0bc2179c29f867f095e0a9c4e48dfd0fc211ec67586410dfa03a44f880a7156e173c42e447b83ce0fc44ec811313ea27944c480a3013e02544a581d3037208ec4e6830f1ea901964f2811313ea0fc44ec8989012a252c4ee84e90e1e246448f891717722dac43c8b0f18422d1c03289d51672326c1ea83f9191e09ec64885010bc2179c290847b02be0a9c8404065810a177c8a089e5022627d41f889d913ba1c3c48b8c2112322ee4274806922c2019c4fc8103014a027c04180810896112403280df0a3e16343d389f1156e173c2e68dea91e302ec2af47a793ca044c4fa870f12322ee403389f902061e9c3a886410cce352a3d3c783196d08a62ef808303ce073c2f182050cfe184417c89f10efe2f744fe406593ca044c4fa870f12322ee42ef80a1013e0194183830105fe073c872861113e22adc2e6885d061a2f544e4406593ca044c4fa83f113b2277438789230f5a247c587891916d6019c4fc8103012a252c11487a70c821d5c1a78cd721160e9c13b80651922278424183a50f7a018c30f880511e2199435382cd0bc606e40ed40658f4e019c4fc81030c821d5c1a7811313ea0fc44ec89dd0e1e248c3d6836513a2335c1d3827712322dac845875109d2020c0408065010a327405382e1029a20dc39989fd15ee0c143b9855e993b0fc44ec89e507a20f5c03389f9020619043ab836513a2044c4fa89dd0e1e246427485df1312028404f809512961ef4031879911e206dc16f88370e6a27b433285cd0d9e217430b854f063a2f560658126967f09dc1d347a793ca044c4fa870f12461eb448c8b6b177217542eb830513ca0e942e785cd10ba029c0e983f113b20f441eb89dd131202544a583710f4e2734845801e8f4f028c04f8cbe8453279408989f507e22764387891f161e13a448b8c21168e248c3d68921176624645b58bb90bbe020c0f381cf0bc608143088225045227c417f8ab70d1a0dc42e6885d05da0fc44ec908b09d2262404a894b017e3564280847f01960ba44e4834f0056430c1d346a78c821b4c3ab834f074d0fc603389f902061a9c1e187a70a1e38cc1f8495f860a08a417f43f193da1e9c03486a7201e0f2c4f280a5013e0fc44ee895f089e0fbc20889e9167e27c4340864311252cfe08989f500d21a9c80787a7014a027c227841113d20fbc59f8b0f123e373a59fc06713f202940518d250bc227f433f87830e01257e1f889dd13da019c4fc81030f4e143c03486a7201e0f0c1e5811313ea10d45a0852d016e2c8c42e81cb039e328c30889cd12be2bfc48f8711061e32724afc7a70d4e0f2c4f2806713f2040c04080850baa19043ab8d3f0b660d944af43f193da1e9c35383c30796044c4fa89e500ce27e408183f113fa2cfc5ea85d10396073c6518d3f0c82325a651c9e5022627d4051809f13e2185c84a911297ab2cfc4f2811313ea01a4353900f07961c3c301891913e22ee466c4b3f822627d43d383f113fa145c03486a7201e0f2c4f2806713f2387c59f8d31222627c23d3c6a70796044c4fa89e50f4e0e944f0c70f162217623d3c11313ea01a4353900f0a6e277422183cb13ca) (ReplayFast.packedGroup 6 0xe3489f51478b521aec3bb513f8d7a1de27dec4e907f20f5426a8fbd191d44be15e86c6a1af0194009801500222412869c44d089e12341f550c7a2aa2a32861ca4f1a962a6284ec19d164d426e0e98ba0a12b0aec78c508d81fa14ba78cc0651e3142067bf873c9b070c2c6c146c580ca059403846c38d860244362494d8e5a253200fc025003d411601c90449d9b1cc47664ef5806e3bd2415c73510553bf64b88efc9fe31cbc7f84fed8e5e3fb24bdc09d12f5406e01c901aa0530ed48144f4985663d224f4c4b913d133ce0e48cf2a03b171c80e507f889a12cc228507b80ca004c0088015111d188605d8620979f01945e74f1980263c62824c56b0e2e24645b58b87209141e65348ab31e9e29e2824c7410e0a13f27fbc91716be3d527cac3710ec93e066d58817022a30d410d4ccf8352333a7b3d0eb11d13d86464855c9cef39dc36c4f5f89aa1a046ed8e9a9eab16446af4ecf870e0bf2748c5231ca32d145ed4e4181ea3902725c6810db1391e3468f949c7b31ac3d38017227138d62ca8bf29c6710a42db8c8e9c5f036470fc31d05d9385e18882e89c03151c6f6c3230e4d37ae0e481e4908f211c1af46778cee011a6f2c5450a1d378e0fa82fc9b9f0c742a280d91d0d372e1d483af05360b3a6c5c30d018a26243828c8a9afb1eb47f34d65802e071c6354d4b87aa15ac6434d459986175a69cc1b90bad34c689786a499ab33540f74d1d8d3e3a6415285e29a2331fc3a04ce983a633aa673cbb90ba933866cf8e4299a736843b54cc78ad635e265bc045061206c416684d50b8622f445f88170f26382c10f8f150ba62b8a651c5471fe932761eb8e04993309dc13e83ae992b120c23e85c4983709d41674bd586260ba25cec5951ecd2c8e6268e98956f192c67b91630bad27f60e381e493f3196465349f5927a308c79049f18cce1d5a4f6c6831d2232e24f4c3c508352796333875093bb22e42e149d982b60ea24ead0071279274663382ce939b005c0a649c98ece26860c3851e93130d742ba874092970b14861465d8cba0b2c36d48b1870e0bfa42ec4e91c091ebe1ea8e0487e30c2c38a43a587f2419c439422998462ff428f420d895e3d7a089cc2116be2e72081c0450612306a052c6551901028e39783550e7d027e1ad83a6812b128425786d8810b11a42ae4081859a0eba034c4530ab9019e1b28d1080cb0fc44ec89e500d227541ea8085022627d403289e90b8e27b403389f90206262404a894b013e27c404087171232245c4908bb916be37cc68285d50c82193c69f89fd0e623c6c3b38763194e02861bc837b213d0206040806513d22c8c08989f51afa0c3407689c8813f044c4fa83f113b2279403489d500ca27a42e389ed0c863262034c08100ca27a403483f122c2029404f84510bde1122042c069010a01944f485c70b9211b403389f902061eba040c069010a01944f485c70b9211b403389f90206325404089c900ca27a42e389a1014608344f283a507e2276408989f50e2624645dc80a11e7e2ce44ea40a1822627d403289e90b8e268404089c9014227c40518713122e308403483f122c22764052809f13ba152c2748603198e1472106c06513d22c8c1f889d9022627d406f80ef1c1a2772051c06513d233a459140a180ca27a42e389e5074a27b408989f50107190c675408180ca27a42e3806907e245844f2811313ea029404f81010a9e154c2088cd308962734301830f13e21c5c5888ab680cb019c4fc8103022627d4051870f1242248c6f987ad041a27f411486410eae34fc1a789f100ca27240d8830d0f6d0196050811313ea279438789191772019c4fc8103041a27f411486411a7e27c455b85cf0b9a217403285df01060204042907919cd1ede86385c28453279408989f507e22764050870f12461eb44908df3176624645dc80a300ca262404a894b0baa326c2eb83d707a227541d2853f0b9e17344e4885d014e3c6c0d8830d1b0a003c66184fb0f7a045c3da804a841b019c4fc810313ca044c4fa83f113b20284387891716be028c8ad89230f5a24846f98bb312322ee40328989012a252c78d820d13aa14fc4e481b1061a36142b482290baa175c1e884fb074a330c08b85cf0b9a1ef442e87b5014e003c0254229822627d4050806500ce27e408183f113b21c3c48b8b5f0146456c4908df31e3608344ea853f1392248c3d686410eae0d3c6a28d38841b279408989f507e22764050870f124237cc48c8bb90146019c04a894b1672326c78383a504f6187c78040a1845201944f2811313ea177c1f889d900ce27e408180850e1e24645dc80a113aa043c59c8c9b0a62074c320875701ea0d3c08989f507e21c3c49187ad00ca019c4fc8083010202144e483650f4e27441838d4304191e9e17680b718d5028608989f507e21c3c49187ad123e2c3c114806500d2458403389f90206029404f844907de14ac2f381e70f4e1d5c050830113920d3c18381b119ae0ea2050c0a1013e04bc17281288f4f044c4fa83f10e1e247c587806922c2029404f844907de179c2f08229078e11440328083010202143d385cf13da1a4c10647a793ca044c4fa83f113b21c3c48c8bb90c82175c0dc85d507a20a9c2ef806713f226244a585d110ba199c05386170f2a081c869422980ca14b429783c7045111ee0d385be8453)) (q (ReplayFast.packedGroup 6 0x54476526b8986068415e80129eb706ac7ad52698b5603f42fe8534a317462c1a25267862236726f3c2cd1bcd499620a841700220102931c0150022004c4865261a3f617bc29a525f84063cf429a525d815203a292dc3531d2949663c7877a97532ea491052578d6e1ad48095255869e0bc2929d169071a42543bf5251847e08f414482d8a49f0c448ae524d949a295c67b8a50a497172c2e4803ca49331ac923c0dd00d60792922c60b0bfd490e101838d05f9490635f86c122d148fe029854b025948f635682d30df9353e6a7863ea13f1a6c84f4d6b89d235ac3874df799661de435a91688e9f1d3c6fb523b86ca2c746fbc2eb01aa2eda1c9c5910e5615ac91d874107261c4c48b892116be37cc1cb8bda872716441c983a11bee2f6a91dc56b0e561644497892912662eb45af8df30e262f6c1cd85bea4731bdc3788292a46f157c2ae814308c201c261dcc3b187a152430c4e7d86ce39f291ac6130a862da2919c311226148c61868a0ea45f1cd451b522d83ea00fa915cc75243648a63a987510b06410a913cae31b8a028a912c38d2359488e19d833705be0b841ac835715c938563498e150f2148861668fe6a43f077c174521d8eaa1d4490dc671208548663608778a42f0d2c0cc814ea42b1d5c909c36924230d9c038520f8f06447a906c3871d9e1dfc182831712ed482e88882eea41333dc3258c68a40f0c2c50f48f98eca2e8c47c4b3f84fa2cfa85dc2792175481612b834496c32d847015203868646f2900c6ab0d5a0042891c5cf110137960668de480cb0194891512980ca44a2898c065226144d60329134a23f019488f400b80ca002a821c0652085404e03290129cff019473f4d8d80ca3632466c06511993cf60328f3c9e8301947a0401380ca004a008c0650021005603280149a1301946844e8180ca3a0243bc06510ed31d60328c74976f01945db4af380ca2bca598c06516612c860328b20809f0194027405180ca0142593c065164d01c60328070959f01945674af180ca2bc24c3c34b068a06644c351ff8c061ac48fec40f0bfd47ee0328f190022005400980410bfd366e18b8d9aa3f3199c31f51f780ca15f42bc8070a3eb03648f9c16f0a1d479618980d923c947c618b8ee6a3df172c2e488f6a3db0194821875323d70a3c1774f7180ca00547b8491b80ca16942d3891aa3d31de484a8304a3cf125424b8512a267019489951e5a0aa0bb48f1c28d23c305d41b751df85220a3c17851dd9f1e438c0514d578b7a3f446ab51db8b92172c44051d980ca181c22584470a92013a8ebc06500e22bcc22e855ca3ab01941b48367067e01c457984610ac13dce03280151ee5474e25e91d18aca2d542ae91cf82d245aa8e6c389068a0adc3bf4e8383423a0a8e5c017167a0c5405b892ca39336842f14cd38d12334c5ee51c78af2158a8e1ca89236b1cac5434eb795561cac55647c380ca44748db87c30c821d3c567866f02d205cc75b91b506960bbc183826103a6259c53e8d5315093ade75b911d236e28da3e1c0651d6e44748db875306ca3a9c52291c30b9e17343bd877910c2130c35e80110f86067c8e2c2e505fd470e0328eb70ea60d9488e91b71d4e29141b59043091246fc15e86bb071e46ea7f1c2cb1fc546ee0328013002200544304eb780ca44748db8567064a3acc8dd836b20861d3c684848914ba470c54291c51d6e46fe8df863ea38b3acc3bc8eb30e0a1af435d8af70e1e246448b892116d630846f984ff0ef605e4382858d0b5636147e88a6d0a3e3dac07380c70fae1f7a8e1c065223a46dc75991bb06d61d3c821848923861dec3bc84c30d7a2bdc0cf8b94a387019419285cf0b9a217c8de863f057a1aec1c78010a3831aa431f8779237f173c8dec2b504c546ee032911d236e39fc3a9817314fa190417782eb03a60c548dccceb150946de032857f0b02410c73f511d80ca44743a851b580ca0d9473f87551f3f05cc1754ab5961e24fc46d88290d12164455a8c8e9bff16446ff4e219c42148a3e1c19f1f3d119600d846504c904d63dd8795018604d43e151b381f60c128d8c419235f006407f51ad8d821dfa8b5c19722d546ae0d091a0a35333dc3258dcd0d36175c67f816104f2469e3dd8597158946960a1834aa347103429651a18332157a8cfc2c1047d467635a8776a337110c30d5199925e324c6485197833a02f28cac56b0b222be4274872b127a24ec4a08c9318462e1c6f98c911ab214746bc87410dd60f5c0ae84010cc2355a8c9c0650466013a8c8c4b11f15463e2748d6295872b0c2df518d83523a528c5c2430c4d462629e89e8a30f380c8c2cc2d014507de0fb823ca3070f544494f538cfe369a6e8c83712761db26d3c72d1ba2373214bc56b1b9a24c44728da71656382c497886f0c961cb46438d050db21b6c1e884cd052e3d4a8c0cca7103e09328bfc3f922fb1a4c449517b814645e66168ea8a2ef38842f15175891211b28b9c4e920bb417439e51718aca15740b4814ca2df01ac2c5516d947e195451c516b8176053284ec0650ef642743bb4e0787aa381a8b4c0650022404a8b3c1e7058208e28b2c4850aca15740b4848f0b151216258848509c5457e63c85650aba05a4249858aa2bb07e417e515b836606d40b5804d02594566733804d036605ac096514d86320d340e68204a27f) (q (ReplayFast.packedGroup 6 0x2a929a7c93101454afe5338aaf14ee13a495f534d92c61cfa9a5c5310b694d2604680912662149c2da53479582028a9a2ca9514d6296455989b521514d0e2688aa8a683313498d533f934a2aca99ec3e907da00644a2533b888212341f6533980da01bc1b74fab886a0efc1f445dd9f5617748d59320a66f078414953358e3625aa8cdd055228a0c748cd4fab8bba46ac7d58012a667149420c533185ea1e2c392532fa1fa4cb676a8ff2a64f258c9938a929f57173c0468fab0036005c956814d26264cae0369329a6160f9a991c3890716004a7d5cfab0bba31e499181a126414c9e552864315554c963ab833f0ac54bd655992f5263d4c8e2b0814926430e0c0095317a5924c5a98fc3f1145d3eae00d801707d631e40368fab0ab94c764c1873314854c6e3b3876525c21a249715319a63228bc5598a95153e29145538aad059a1a041aa8e2aa633260c98bd2fb15652fc65f88ab0a62b231c57f8b5f123e1d9c3888ab0a61f06840cc85609fcb0e3c1c680128bbb17747f2930f0886023c00b905b0a1e4c4e0b2814ca6232d7c87e530f811e177400d801707ce01b40a6905aa61b29ec54f8bdf14b14c2e221850ea6132a4c5558cd91549234e74d88d319bd4c1e53284e914e94c1651a84e914654c0e22184350a594c066478a72a5f32acc5528e1515393f962ee8091011e006c00b83eb18f201b40a68fe507214b362b58a5e9fcb16942b045dd8bba006c7f2860d07ce01bc243848d03961574261905b067e183c04882d70dfe1c6c1744d2f951a29bc5458d2f14993f9682d833f0eae17741b883cb070e4be42c685cf25ee4bec7f28605189e2fc27f2d2cd20b60cfc97c85cf0bba0e1c2cf84b509863f9297fc70f25fb2a8c548899d155d4bee395873115493f963ab809100360f2c6ea806f07ce110c3018fe4a5f31774966905b067e0e1c0a1801b0aba116423384bd09620f9c221860300e2006c1f383cb23463f963ab83710a1e1e2437f82c105124bdc5f880d9226a0c1c7f2871697e32a8c5488a9b155e43f45f8899c9fcb245c4918b5f0f5a3f9439890fd25c61d9a7f2cfe5141d4bde5588ab30e1e4bd658889a4a5e74bc474c52eba5d64bc44f08f699ed22a8a978ca8d0d262a2a966c5dd00364b3430683e8a5df2ac45598f3b14d54b362ee801b07d631e41f4806f091a184496652eb8eca24f44378bad0bb21c3c54852cd8ac6157419f85a509864b32974cab125bf278454a52cd81221d5c6eac2d71ba945f617482ef062603722eec5dd259a172c82d833f0eae050c1a1838707964ba42c6859f0b9e45f430983e325be01c28bed17d25b5487e18f921ea5b7295c96d8aaaa2fb258c964917d25d6401449e886f1b3e17545468a6f15163a6c52652ed863e0ba2975ca59154e2a7c4d2902f19bd45f64b18aad15322a845478a7525aa45f2974c5dd20b60cfc0a183430036157422c83e700e2184c96fc1cb25bd4b9e559859114f14b962c88a6ea5c7164453852e1955a164453a52df81220b6c14952dd9daa488296dcab314f22a9454e92d9956a3a6a96bcaad15322a8496a86931c454b5654c83f914a54b362ee838700360fac63c83e900da110c96652d38e623852966c563067e072c00b8757259a037417752cd8f1630f2961d2c314f54b26395872d154d4afe95f8aa89fef3fdc38752c3a1e229aa95fcaa32586299a79dc56b1c09177682d833f0bba156c00d845907ce1d5c2e592bf0c2d3ade2c88a768bbb4b3482d833f0eae050c1a183870796173c2ae858d25820f8c03892c906e216344b18eb712c616341b88f3b03a64b4c4d285dd0e56313c5484f3b85260b0496989a50e561d9c49e893f175a382c3878f3b0db53ade5568a8f1d6e1d9c5f885d4a5a7231c57f8b5f123e1c3c55190a715614b3600d83eb18f201b496652d18f1a1d42967caa501062a4a966c563067e172c30b81cb002e4b2e17482ef063a0372964caab15662a948018a92a58f29bc53a8cd914e54b1691088d18f5a2342961c56b12994b062e58614a57f077c8af905b07c60d0c0a1913500e208d414952bd86d201c295dd0d72203440444251a5a266469295cc19d032e0d3295bc1a70b7e062408a52b583d64ace34b85e2a4db004c93652b18caa33aa957c36b0ce61d4a956d05b1192158a955d05b0ac6232428952a98d561ab48b452a7992229b20fbc1df03ed4a961708800a06b0c2c1669034a54714ec8a252a18a7642dc06c850f0926342482190b383c60bc2426c1af036242ca1c0c84d070142de06c90b6a53f46341d65035a06a2b8a94ec61d0bfd4a6e1858ee8a48b1044922529998f2112a949c5ab25254a5e9258b54a52b1e0c91552938b523c62677c3d519dd4a4652484d50e2e2d5c76f526f840649ba947c011040646ca946c38d23d14a2e01f8304a5130acc18247a98d6e1ea28d1c53723454a1e4188dcaa50b07e41825283871a0e3c00a52818a260474286527f8c1647f293ccccb0b5649e293ec38f01ee0c128fec6bf23f949ee20a8040a48303f49205279999616a4008526f860a46cc9255107871e441a935d26b24dd49de5a187bca4eb1f1c939c0fb249549c615786fe8f3f28bc54a858d13f6261450b870d14b2011438b891f1242248c13f8bb31be61eb42a981b11f12361427a81171f36057c3cf526f8342130c15e926d8022) (ReplayFast.packedGroup 6 0x14b21f6c49307da3f7c2be850527350f061e0935b03424c3c7b0935b03420da41e0933f0af6141424990090b3e14c48b4934906d2124c7b0860d201d3d869ad858d07820da499f857b26a23d829d5c3910f1249c615e9270a6b74d6c1e0938b07213f1e7ef8fc707cd4bfe9a892ff27531bfc9c6c28905160bba97fc67f25fe1d929adc369012223247e38369267e02449ad84930a0a0f042bd856707960f9c9c6860d274f1e2c5e2538da6a20abc15e878927194e6e299916b0ac90f061b4933f0af64d44249856707960f040d085a526b64e6c1c680150022435c00983e7110a1834643801ca73716943ba877303424e6c9d2d0d712364e8600a80130022230c98a8884a7370abc9c6c6ff273d0f061b4938d00320f046b9538da67e4e2c1b491f70af61414285857d09260f2c1f38445086a14b41c6938d2736181c9d053a39a7605329d0c1b3267a174469d81cf01fe2cf29cfd375273b314c4b9d32712e54e6e2b3837103664cf49cd87b90d7e12f469d8d72a737180c35a85d10eee07440e586f705260d3c9a89393152229045518aaf0c964d3c57f899ca7271c3c48c8b870e823eec50a538da71623240088d72a717023c0cc88c90ac94dd65488aaf190e2aa299fc369264b124c8b0530f8b6a4bce0488390a4d7297c42e8a90a337233c57f8899123e1c3c5338c9114ed406663c8c6f1f8f00646b9c79f0ac931065348a7910ba2aba591c73d125e24a44378b5f267e1754979497397722e1c39e93088f3f05a40cc814c8bbb44cc1774369988217743ab836706d20cfc7e380708bbb4e2c98791ab188225cc59193890f3e17741b88d7307be221404588ed120a40643068607003a134483d501991da2414395808b0b1a4e4a6b9d1ab271216341b88fdf272a19fc261926b002a435c39588b526ea171c83d876d127a367c60b901924c52c8e1c18c4092e74c3c8d58c410f3e17741b883cb010a2c1491b855f0aba0224442808b04b60cfc7ef87570886110486b938b11da2c8c2e3907b09a2007430686111ee222044b9932515fe247c8cd8d7311492c8e47680890116435c1b8867f27322c8c7b8538b870e3102992d0310bb219540e9923900394c3e620879f0bba0dc463c930f22ae15749c593950eea49ac2618015264a16341f4808b120a1cac9c693998c1a181c36553958c7e0d0c2b1538b878602229bac01127153a4e749801098831e7c9ca91ab18824dd43a893970ee60e429bacc4123564dd41c85393989e3dc29bacc410f3e46ac56690d70bba1e7c9ca91ab18822b3400a8011110a2f3c020916916aa0dc41e593970eea1dcc9ad9393088625cc9ba88f692e70054008870f1232248c5dc87ad0baa195400e86ff0c220b04440914512e54e4e7ef939307cd4e5e2ae855f1fbe4d4c9854c418bba1e7c9ca939107863f7c044844318814d0e5488ab1155e4d0c54d539598f24c3c9c8935f0aba130c8b0939380de46fa9afcc7926bd4e4615e8ea1237d4e2e476858d27154e3e6d090fca71b23dc62788eca7171d9c62688f6a713004425d9156a70f2c146a0855ca70329445138a9714e64e045075155954e2acc5358a59155a455454f53298a5e4ca4296538594761a2451f5383954e29645568a7b153e0fe427486811c454e061fc8fa0a6ff1e9c180537d95622a8c52a8a77153643f41fc8bbf9b4234924a8cbbf12a14dbe553864515594cf609482f502611e7e99e879f0bba4ab40a58d410aba0cfc3ab936ea6f71e2437f8614a6df0e1c9b783c32032262a9b7d3170b1a3d861b883cb26dd350646483c101151e7e99e91ab06e23d843ab92ad0ea20d3c9a981671f9645ac22187191fbe15742c6877326ae0e4404882b90b6a14ec5b98301060e1e7c3b3893d12862eb43d687171a82284a3cfca45154e1e7c5584bbb97763c528bfca9115462abc52a8a771536192c8bf53798c9624aa9bbc59f002a00444e2536fa5ee1d9c97fc93d10de2eb497f532981f64a7620980409ec34ca499e91ab0bba0e4415e82b91ec24dbc94e53758a1e2cf48a280d301fd4a76048878b0b6a4a749b886150c324dce29c83190e494dc621a83df168203ec044529d8f164a749b6c53917894a769b684430a4a149c5eb929ca6db4db4287536fa67a46ac9948391057a0abc7b0809126b616d437f878915ce4db69a992aca65b4cb47544f6181223d829b5c0bb01fd3f764678aff10f6247c38a8a5514ee3f7454d5369954a1a4c54e532ba6b61bfc38c8788a6534cf4956819926a64ca42d2838d002a0044995814ca6cf28f451c8a41222628fa9b2c31d05d54d6e220848d09c14ca699e92ad03324d4c2ae848707824ca299ed33d18f24c949ad530196be30843b387050e6229449808a96a6c727144c5535ba67a17749ad5361802200729add35b07860fa430385d0a6b70e1c98b8c7906e20f2c9ad855ca62b1c3c588899ca5fb4c5c98a933f0ece24f45d6871125f94cf699e8c79261e0e4463c8acb26bf158c4a2c015002225141f5535d952a29ac52c8ab31a962ab29adc58d25ee1d9c49e893b175a2e1c3878a6715222a8c6858aaea6b32a8c66c8aa8a6af4d5c399873114794d5e5228735154d4d5654a8aa719b22ab299ec5dd26794d4e05c9312a67b0e34046809118f2158c99e855d0b6a110c63c85631f5614c405d83c300794d466718a430e6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fdc4d480bb25fd441688293f5086a110c94593c31a7e27943ab86e926564d2e1f19042a6574f0c1f58c7900da01bc2ae85631f3a353c4d480bb01224d2a945d28b220a4cac2498c6f0a1647dc1f393bd08824ea49ff85cf010e03dc9ad53a98f124ea435692010d56004c47689051102218447b93fd263a0d541858377174d4cae945910527e64ef4308806d00de121c1f493cd0ac64fdc7ce89a9002e480431f82630a1e0244169932aa7ff051c9f753f3a51644149fa844306d24fcc28793f10b1a4ffa9fec6ad240249b47b991bb27fa3dc29ffc0d30b9e23b4440886111ee4ff698e8f04a7f714c49fcc0fb0b9e00f29fbc55d27ba158a9fac5c70c354fce1f58c7900da01bc2ae8563033626a48b592010c7e3d267a48304a5174414945849320120f9c220939b06d231bc8fb86a921ce169c2aa8ea122fd4fc62af939701724fbe2e78086a7d74d4c17753e78022404c182528b86d2441487385a70d524f9c221843526ea2b342e793eb27da143c8a280d312ee4a2a9f6cc7926be18fc2b182b327c94fae03683eb27d3036c28753e786d244143548fdf07ce18fc2b1806d00de3d249f2d16b06094f8e53c8a9d191e295a9edca73278a2f6a9e3c2ff05fa00f40ff9168a20b44149e193d1278e180c9e193daa7c33b546a153dfa55a3f2c9eec19b26a54f6e3ab904306da121c9ecc5631a7626a29e3d10527864f441b48fdf07ce158c03689a922d602e497fd3d50c360c4486a822506054bd697a8ab0a5fb36843b652bb84060c128bfc01120263c641825105a5fe4aec1b49105088610d422086030c2216341e593d927b645fc97e91e5228945fe8bf93c6a5fb4bf449c898b12ee0c0c0e382ed0a16036c4d492aca5fb167c2d18531129e45a47cc89c4a2ff4d5c18392fd0e22246448b8bb916be1d8c978917f27894f6e1e592f6a7b331bc1f58c790ac601b4037916b033614c49ebc5b50122130c6ea51058b1a4d5c1e58fdf07ce0fa497b806d08de471c8b5819b27ae1814882859f250a4eca9ebc61b27ab17c418253d38e1e316448c84e9177229bc53c899d14e545fe349899d153944168bf870f1232247c48b8bad177221e45af8f650ece1d8c97889e10baa009413d9369133a26cc51e8a73152e44143e48ec6a7a315749cc8c78a79f0ddc51c52ffa79a180c8af844125761e249ab83cb25ee4f1c9cc856725fd4f367ef83e70926157297fc50b23ee1c3c97f8919170e2c8c9e5c37714854f263498e02a78f29041bb8bf0a78b0ddc51e53c38af631ba9dac5a50b4e4e929d9c01102994e662ae9397011e232295dc3692576439c2d385a526b317440e88013039e1adc3bc86f7057d4d065488a5f14de4b3442e52c5a092298a95dc6030d5e3f7c1f383e90ef21dfc036806f238e1bdc2d385a5029a005c008905184ce17c415f4b239f8e1d046e68c30888b11143448683152d111654c869315410f062c6856486d30f0c591836909264d0493583c1079640241f583e70afa142c2bd91f7088a1104309860704b641442e792c508ce0e141c1926d20f6004495d52c58c7e0af49cc84c3180e022a828c37107120e2c9cd81b30b9e00448b490d71ee6007444290510caa1754962910e98e3408c9da853096470da4249934124d631c41e08567079640241f583e70af6181c1c39317264e0dc44b9893b07064ecc98d8b23156549ae30683e6a15b0e0c856519ba33649ac52f8a6519b2298a935d19b258e49ac42e9358a7830e242d28014a6830f0c9a053bf8e1e245c5af90190ece1c1470253bd8c220f9a9ddc6830c8a377a9dcc59114e54ede39580a4a76b167c8b4538b83424e2a9d7d0fd25c54d061b484932682142c1e083cb275d4d6e2e7935aa55345a495484670c7d4ece1c2852d0b3e4ec60099376a75f47dc89985dd03a60a0c0f0834b02964eae44289e111ed2c9e2d09375164e1dda9cdc5a50d763a2a9bac5a10a594d066378368a67f0d0c2b25331833a45a2638c50518e14c962fa8a349ae700642348d72a61f29a42748a78a033298c80c8a6aa5d324bc4948bad16be1c3c3b28ab0a03343f45304f6182e605d41774ba98836023c25993aa96ef2a9452b8a79153a3a6c5554b4196ee32421f6c30d17510f061e183c106d20fb42aa939103424c942e7857b0a0a142c2be84930ace0f2c1f3844516820e442bd81a10ace169499f4b418342183430883910b4a3d821f6c3ed07820da4249900907962d04221844508824064285857b07be4c3c9d993b125d2173c1c8939101124cc49cd52e9a5d20af41c852e98ace0dc474585cf275e2f3c15793910112171c2ac8617017a0bd411b81d325d24c749a09374a76715ec30693ab2763173c9a4c19d03324d6a987c36907822d0480c83df0882124c80483cb261e4d229d7ce8b0b9e435c00891bb11ee22149d6c01d0e5e02929a4c57b26914e6e2ac80bca6b702f404353498ace0e3c1c693490d763f9499f53499d16173c99fd0d7002246ec00e8885267b1cbc643530f86d20f045a08441088a110c24990090ace1aa41e183eb0afa142c2bd8e8b0d522c943088f609f8f2e4c51c4f6186e20e3c1c68fe50366435c00891bb1ee23dcc99e872f114a0d541858ba71b052d062498fc687db0f041b4849320120fb40d085550b3e4e4400a916907d62d041f343ed86d2124c80483ed0886) (ReplayFast.packedGroup 6 0x24144868655120643c22f9c1ff057d0a161f4826718f2455c58e82850c0617cc2e588f71216221400e890511da15ac9db45f387d20a143018267163a0da42f985c7257d0a161f5846f04ce2c7499d83e906d231e48ab83cb050a184479d85cf26e24c5c9cf855d1f3a16342cf801304ba0d141a792f527ae4b14935946b933a2b0467b526b955e28b454e869324d54b165518a2706164b129ebca9114464bc4935539f963a0f2c8ab83eb08de3cec03785cf163a4e7c9eb855ca73f023c04686cd1ba94dc61b4826718f20f2c58e915707d611bc1f482850c223cec2e78acb26e24d629a0d34115253cee47b890b110202244428031109e241404580870e1e15ac79d891913c21c1427584ed16d62e1c00f850302ba1d02142c267163a3eac1b48c7922ae0f2c30b94690b9e51ac98b939f0aba3e742cf8284a8d74dd495f546991ee022404580872815518655183f1144d4c5646193151209513e68e8aeca7a72a449e98a5ea81b2e5418a93ed278d49ae1858bbc84cf49ac9e182670eae0db4821848706d250345ca544d9e9e29c2935c267289a49ac3038fdf07ce124ca32871f1fbe01b41b482ff22d6471a99ed3ed01fd49ae133944d289e4cf4306926b1fbe01b4037849328ca14e42ae85631f3a26a42da80171a7602443559466931b02444c6533d84ce5134a2794611fbe0f9c036806f0926519429c855d0ac63e744c889a90b6a005c99e8d3aa8cf098c31f5465a7ee143aa31c0890116021c8805461a89e1e2c13384431789517e2688a38a8bb080c17e545b8b9e23b2a2cc1cb03c94e0e9c18a6aa8af4fdc95688c928ab023c9a9544f84ce0da4a2b944f0c0e3f7c1f383e909264fdc28785ed28a9515e1338781119a31bc3a854558e321de2a27c36904ce5134a27860d24d61e148738fdf00da471c3bc85a70b4a1adc9d9544fa89e3f7c1f3861909264ce418f93f705d5513e309944f0a16514e18a82ed28a3072c496544f88864e6428785cf20a22e52a26c26718de0fac63c944c8e8b13a43a2544da67201bc9fb82ef0396259aa25c8ff0db52db65188a43147628cc51f8b6d14695126a218a60a88f4b4453c54458ad62aaaa21c56b1539510617782e9064203722f9d3750be63952641cc83118545e68bc8b92a87f260c3a0543d948250ee5c99439985a380aa1bc6891c0550d654e943394f2305c52b5431a6ea3954260841aa85f2a7453c8aab1c12295aa16d199172550ae0789168a8531d0439e8c310c8a509e5c98a3e9c6729ac38789171842247c43c8a7b1e8a21741fc8e32a84b28f45528a271fe6283aa11c1871589508617e811b0609507e1bb8a30a58b4b14552541d8ece5066a0c93c4a8373c648b48302a8331a4ca0154178c8a1b6aa0ac34f282702fc1775411817600f2a07c87b120d50368b58562a6fb29041bb937ca80b290c2b58a32a8070ddc51d53ed833e4fb29f8ceb715614dbe5228ab326de028a9f6c1970ac13d167a28a6aa64b380c9928a42a7bf164451a418386720ccc0c18138a7531b8413b86d8a74704f40384b6d89aa0fe48788b6d08514dc62d3836921cd2d4626a83f916a13cee7b8801321ae3cec485535f94c2296c6478a46a5a315ac52d415f98b2057c70252c1859a288a142c311278d099e14293c304ce3e7404788c925171184882d0430ead25164af84418b9e4142133c267050a4f0c8828369088218542218435128a4d2c3ab5051816e00f24a2d3c307d631e4036855d280616949af86bd27d911062e38267850a4f0c9e8910504ce185422193df07d631e403693a30ac5099e1338285278644149684267850a4f0c9e8910506d216942d088c90ac64fdc22087571f961d440b384430aa21dbc9d983e70c3a4b040fd806f04ce0c7415f822d05d911061f583e9128a01bc30586c105ba172c828428586d24ea49f88285033e257a142d1052516171c30a8443086a4fc4220940326e226442da809108ce18fc2e78cf304c60a14177850b27ed4dc6882928b0b8e18549f884410b8e167c8808443086a500c2e79370a203004486b907b00264404936540398de0fac63c806d00de158c7ce916b1352005c29889910b6a4cf631f809104c5110694593a90b8e441430a8443086a4dd49f8844127360da41e5940528064cf2a05cc5f17614cf699e85670b9e143c06988f6a807441494593a90b8e18541b4844327e210d4220939b26ea50142d39402a8131af47504bb180222ec2a01c3cb2806143c069870f12322ee45d894078b9e02225d8d0d7002622145d8801ca80b169c6378c7926d6158a9f8d10525164ea42e3861522be110c9f894038a1647dc9fec1e321a94fc69f8850e8d97023436553f3828e021a99eca4115222abc99e8aa8a7534a2c88285c70c2d4e7e993939ea6d745fc0fc82fd060a0c5c9b5535b8efe4f542ae52bfa64e0f2c95f93f323354a2e882935106d20f2c945935b27fa4ab49cc844307ce185403693a8a803078c17453fd87d60fa463c806d0c164f642ae539fa57e4e7c9f9c70f12322ee498485d525994a2e882836907961874221928b2732159c9a8939ea7334e6495693dd0a1d4f5625e88c8a77b0a1417753a9a2d64f529adc567273d4cae9cc92ad0a1e169c9a9528b8c2e31bc1f58c7900da15742b189a901764f52882c36925164f0c88293bd0c2201b424393cd0ac6)) (q (ReplayFast.packedGroup 6 0x349448c8693173207a40f58731177a1634788806913ed3c460c584ab11c22e1c01b8731203637f44108b43077620dc82485199e2e01841268f10877712ac28c83bb08054126192832719ee4f2a78bc839104253f23fdc6930e62278c51187fb27ae0c2c3888919123e245c4708b0f16be349495a90fd09560dc480d93cf107244f4121862d1e2e0ee422a47fb94461a4c398861b0ff60c2c3888bbd123e2c3ca7a92e48ff710841858a5f152626ac4f1896d0d261cc43888bbd1232247c48b8b6b161e2d7c3c88d25256a3f8487e84ab2036062c4328f4d1bfa20dc5a193d30ff63bd419383b320914f4e52f8a93000a02b420185171ab24f4c2b983daa9fb1fec00284550c4a18b43279032a9f73f04a7cc86907b153d65de94f50bc153de34988d5127634943b194f587de1634a7854f38e22245c5af891f161e24645b58bbd0bc23f8474c84ab03163d5aa78c5370a5901a64708b871b9a01a459554ef81be0452a76c0fb08120102a75ca990f222a82a74c30b061a27faa73ca3b0d2628f2a72ce031465538e5508edd0db153862298624a9bf239449f54dd8d02379aa6dcc4b11c553662ba8573194d379e1aa8de6a9af151455c54d581da00f2a69c095095624046cf8d24a9a31a245b154cf8a6a533621d852ea95b036ca5654cb8b9a23da0bfc18902fe0452a64c35706b20ca478b8ec696c32d8438754c78c6a0d2aa62c4450ec9337e7058cdea9872c3c57554c1a3ee416aa5fd1f70abd52f66bd8f2114c152ee035903706c2052c8be54b994ae52de2b58a46a7134e24582549ba9362b2a8cec5a5233952d652b83f914f152ce2b284530c594c861c29320a9631cc46e4530196be4c0497190fd277152be1a682bf0292004a617cc2f0ec952b68fb8512a957157c2ae814308ba01c2a54caa51b6a2aaa034c56700d1529e0a58b05206e0d1c2b291f702ea5296244858a9ee300447b854a393d214d2049c01522d2024a7b3c7670ec60aa42b391f70e8216fc1348f66a943143428980d90aa1527e34f87c4a93b15e42ee549b88c6022aa4cc463002945be037916ea92f3d848be5495a15a0d1aa49cc4d21f9104e2b2814b04ae094c02084132919524654d8d251545523ea078f14a91b00540a485649f6329647d88aaca917298442e8a70a913164452d5487a08645f279dd0431e755216363877ea87b50f45585483a2d614d2a40d133288151fe020803d0a6551f60e985dc9c43305c1fc8e20a8f732dc50a4b1786ce2c5aa3cd3510e1e24645c38b231b0a2852a3bc557206e47da113c3c3044d51d60a693531c5a01ac4b354738a8e4512a38ccb914594fd699393f5155551be2cf85a3002931c629c8c70a8db130c36453f5954a295c53493f5152551a6325917aa7d738b49f5544b8ad645e2a0ecc4d281b50743b153f58d064542908c75707c248429d5c80f03dd4e069c08a50a73f4bc46e44add94a22b749c0ca63152e29cc9b8c4e9191d4d8e5378a4d151e2a5455a8d2ea67b2a5c5538a5114e62a84222933b956a305a98ac78519654be698b92f89c93156c72452ff8b4e052c8579388a5eb0b5c37f52c5944a1a4c51352bf89d23b32902c4450ec539d65518aaf28d62a42734c55d0abe121c0a180709cc31cc45de4dff9abe1a0c7344c6986ce1d5a605ca511bfe2a825ddc72d0c8a31a473a4995a85e302c5bb490395561a0c559461da88a29921b4c8e10c4d0a16481801c81032a840408a2684cf09841a6422784ce0da414282270926142c8fb8509a26639842ee4227850a099c1b483cb163a089c30e84430a1214e438c871f1fbe0f9c9e682ed22ae3e7403781cb03ca22d40448885120a022c486898b0c12183c83d8779003a0fe433f8655112518761338285044e2c741e5850f228a034c30e86070c0218242e5801d110222d44428905114a195426a8bbb13291876142850f01a6099c1138369240a3f7c9e6861d0b3e503230ec22704ce0a148a283690a1e48147ef80d30c390e964f589b314a22a5c4ba8a0f144e0e949c0520581b60f8c8998071068a095c12d85d08c3b4cf45ca422784ce0a141b483cb044e110c2848fdf22ae18742e5803d25fd187630d861d03a6077c9d5461da1aa186a113c267163a0a141b483cb0a1e036c0698227257e3f7c7ce861d0c0a4fd42e591ef0112481230ec2850a1e036c1b48267163a089c06992bf24ce187295fc3cb07c644cc0388345068e095c12d8253029223dc902c90501164e82113c2850a1e034c06d8267163a0da41e59205257e121c1f1855d0c36089c47b8885120a1c3c48c8bb9133a230c9b1920d807e50c4354920c844f099c14283cb06d22c748a2850f01b6034c95f84870aba0f8c028861b1f3a123490281df1f562b2c2cf84c3267a089c174823526f5089e30d82e526f6089c18152bfa26601c41a2825704b623dc98a8884a40b0f2c30a83e328d244cc90280709f57077c009825d03e60b4c1a282e5046d0a16637828508860fa279dc2ef024a0ba2481cadb11850a16133836918f2455c58e83cb07d60fa47d5806d050a183430986071e76518c9ba89029e77173c962834f264e3cec2ea8aff177224c447f92bf145a2a745558aa50d0232e2962c3450392510295fccf70e8e49ae2b58a629e774c9c5458a93151e288c54692cd0e5a1a0416689732895240e4858885003a) (ReplayFast.packedGroup 6 0x11bc82187570ace54b4820c9211be624645dc81b1192a171423c85d4a027165c48f8b0f2a3a543c2ca8ac51076219448c8bb917ce248c3d686650f7617542eb81af07b20ecc2f085e70ec208241d6489992461eb44908df30cce226404e8099013617142b390409133108444c89191772244c48f8b0f2a1e2f9c49187ad10322dac8098b3e9133108444c54fdaa4a10ec6654d0fa99a163430d84210d9e53f44f389af12e228945308a9d0e561c3c48c891f122e24845b58b8710322d7c6f9944325c6331c2ca85970e82197c330952b1a1e54cc1878f35141954ce7998e9905360a9410b4d0f83aa174c2818e0502ba343aa95c9af13ce1f14a958efcaa634f4c3dd54fda99a53f44aa899313962874516870f1232247c48b8b872a222c3c5af8cc71a3a1984a91552f8cc20d6c73954fd8e1e533430d830b29f954b62c68a050b223cd452d552b91120564a94c4d70b89549e06f8110aa4b14b4297840901f651fe2e7947e9133247c587951d2a1e24645dc8be716d616442ca8597296222646fe54fd923e2c3ca8e950f12322ee45f389230f5a245c5af881916d61084a9289f714d21654a7e90130eb64c0c7f094b0aa4b24846f99525013a02644eb856b0b89549648c8bb91f22544448f8b0f2a3a543c5f38b872a471cac2ca8597158a1eeca90c57106ba1d02a8fcd790ace48daa8ec1eb0d3e178aa8dc371279644cc1a28e5b068e096c0f286c505dd4c0e49187ad12322ee4981551994d20f5c620951789061752a8ac25b00e1544e2e785cd1219276649187ad12322e1c1ae89d90e8154465c38bb90cbe175423f8d78aa1f00e401b85e6a99b163428c861b25ca173c2e6888501f65334665550daa12096c1b385cd1952542e2e78884aa132bcc91b55078d3e54161bc8764a773118424c409f858e027a44ccb4329e5146630d86cf0a322a3451388992772518448b8b5f2a0a15ec91586f11d522c7451e5505922e2d7c98b8aa5152e1d8c34f8bf312ea26cc4f58421123224845d68bb9170e37cc7c887c92a0215bc32f873caa03018c3dd888d158a135c87585c29b5f0f2c6d78226a77f1eec26b8571035e17029dcca27152e2a344ba89b313d6298c3878919122e24844918bb916be37cc3d693b90e6e0c2c7548f1b147a54043b5869d0d3e4efc9818f1ea77f0f5c2b493be9e3f1eec4238f1f158954061b28371227a2e6c0a1814b22fa37ae1418deaa7731c3c48b8b5f14c64c5c55287670ec61a7c5f98975136627ac48c8bb9170e3e449e98f03931243d244cc519144e2a5c5468975136627ac30d84210e1e247c48b8921124620645878b5f1e062bfc44c87ad0b2216542cb830b14e65404531901329fa1d6c2f18fe103d64ee2a80c57b24563f3c3788226a9fb0c2c2cb85950b22404c3b2869f1bfa2d0ca7993b99eae4c0e59f8912a0270c2c2cb85950ec20de47f094b11bfa244c0ec827704fa1ed410f891500913c0e3878919122e2d7c98b8aa50b1a289c781859114e6404c1878ef9141d404e2c6859114e6247c58793b90eca19fc49187ad0a6e3be4a789303234614bc1f784090a1a03ec07e8cdd007a47dc80981e705a2509412b8383295d4ee63b094f527713c0e48f8b0f1a3a2ee47c88b8716d616344ba89b313d6298c9e98f03060e0c3c5079501174653f479a8a72aa0325d44d989eb06e21d8477385e114e612aca7ec59b158a1eec8d3c57521121d02781cbb914c64f4c48f8b0f1a3a3e4478191a6a9e7001c0f484030bcd4f4e1eb865f0ba9469e5d18b87131225d44d989eb234d3c0e5318975136627ac3b094f28a331cc430d8519144a2a2c9e98c5329fa2a749eb8f02a9fb25c44d789e717722e1c696899d1b9a33dc0ec847f02c23134050cca70e621d8c0508766a7a72a2c4b889af13ce1cc421086cf0e1e246448b892117724f4c5af8df3153a4f5c3b28ba30d3654045308d050b2e53f484f8ac503aa22242eb84d70c9e3bf4a81cf0f29ff06bc2e254fd95161c3c48c891716be4f5c53087310eca1a6c1858b6b17721634a7e8d3b0bae53fc0e984ed106e0b8451d836522fa525c0a1855eaa0315ec91586f1044e3f3c97154ff8e622e8c4b889af13ce17541e887990b2e37f2a7ec7310eca1a6c5d18971135e279c32794b18b2e3d5a9ebc37128060d9489e8b9b0296050c5db8b1d15e615ec1419496a7a7192c4b889e70e622ee45c388e11a5a26746e68cf704f2075423f81610f82018c41288870ff62cac315869b06aa09323fdc4a721311466398861b08421a4c3fd851927a6372276dc7310ec624ec4708b87127a21bc6d38d2d133a33dc595847f04f205842528edb21314f4e4e58993222a0c344ff870f123e2c3c3c881e71c82164450f51158d261cc43888b991232247c48b8b0f16be349487e84ab06f2062c03f8dfd10222d0c0f783bb038220da824c919123e245c5dc8b87161e2d7c696899d1b9a33dc6928d1d21fa09e423f816120411466210830b0a313c4634994b090932ee45c38ab68a331a4c398871117322ef448c891f122e24844918819161e2d7c5d987ad1a4a3c4439b851900ae015404c8059012e026c79c83af1c06074c1a7835f139e43041748849017e0c4c08b91148a3343f40c584ab11c207a40f580370d261cc480d8dfd10422d0c70183bb0a3220da788c711122e2d7c87e891f161e))) (q (q (ReplayFast.packedGroup 6 0x27cc4dd897d0d3e2b143dd81510b16173c58288f6a617197c9e989559582331a44ccf91158254ba28cc61b0a322264985861b0a322264a9989550af64412a89d1f7246d25564aa85191132089c30d94d70e1e248c3d6891716be288c505830f15261caca998f8f147252c41b895130ecd255630d8519113254cc4aa857b0cce44124aac61b0a3222644aa930b8cd63a04809d1f7295a036c9854955a026186c28c88992a6625545128a9d0e56089ca6b8a0d061e1c4448b8b5f0ece0dc4a58940292ab146444c82272026186ca9986cf12a95336a5680709e0b012410f49558842533478289551326272c516950129ae27fa782d4cd0842535c3878919123e245c5dc8b0f16be2f9ca87876706e2546ca588f05139e540450054cd8e5628b41f8891f161e547451683f112461eb44908df3061627dc4df89812a36535c50a8d8503623e6c1d4816129995406387830d1b0a246448b8921177a15c42b78b8716be37cc34e869f2a5e5402809c61b0a322264a99858d20264b8c29b95350cd647dca5f86c50a1d54d630d8519113254cc8098a9d0e56289418595351476500c1aa8ba6aa6b186c28c88992a66404c54e870f122e2d7c3959534aa6719a423084df07c615e424c50138a3222642c690130cd647dca5f86c518be36bc28950138c362264809872b0eb628b41f8891f2a662c3c5e35013a02654e4516554584d201c2a9cc9cb1326255438794f59232247c48b8b872a222c3c5af952f1a3a548a809cc4d0e1e247c58782270c36146444c86cf061654e4809876129ea4c92809c30b12461eb498195410b1a13d430f842129ae4c4c2b39012aa83026404d83aca627157c042862f0a264ffc98950138616247c587951d2a1e24645dc8be72a8228548209012aa832e1ca889522aa5754ac1d655398a3254d6a959512aa671634a7892e6aa27089c30d851911321d9433f8d0f8b1a44cc6878b051f9e1644a894d0fa3ee096caa0863e9133146430d88991a1e289454595330cce089ca9e870f122e2d7c9eb87670e66551c51d553394c225c44d789e708421b3c54e872b2a6611bc334846109be089c24c85670e1e246448b8921175a1f245c38b5f1be6331c3b187671e5e54d2a99d533153954d633082a92a0154ce39583f11e0a245ca998a3a9a1f226428c861b08421b3c6878667044e54f4a9a896d13c6297c387891716be54e43828733147255144f8d21313e1551638789211be6247c587891916d6159c70285bd08f255146ba55398ece0dc495e93ceaa6b199c113953d08421b3ca9a8a1d0e1e246448b892117722d7c6f995390e66551c50c4f7380223dcaa9cc9cb13261d8c5f9869f2a76159c88255358cce089ca9e84212a721ccca9a8a332a8f199c82191050f862bcc374825b2a8247e2a9ac6670e1e24846f98eb92a69551634e9543893e17826bac56715e613fc2df85bd04d235d2a9ac70f123e2c3ca8e950f0e0a24645b58eaf17722f9c4908df310321cdc1858f1b299a1d741bd91050bc2159ca9a953f893e16f2a9cd53d2a7254faaa0c559069554fe1f88f05122e28cc5af876706e24af2a9cc30b07e22ef448c891f122e248434f8bb916d620645878b5f1be62f9ca878eb92a7154f6333846109be15fc24c553b8b7e16f487587c51112135c1eb847d0ba954e63b38bf30cce10841bd9535220a1184a9bc4df09314af68918e7d257954d63e287b10616159c57985bf1b0609a41ce80491eae075410f4d0f9132186c21086cf1a1e25b44f189ab14be2a4c39592cd0e1e246448b8921175a1f245c38b5f1be6331c3a0876317e616f413e869f08fa5402a99cb5f0ece54ae1b894b09a1f226430d84210d9e343c4aa899313962874516872b0e1e246448f891712422eb43e48b872a222c3c5af8df3198e34745f986612a0154567f88ec6a77f222426b4d0f9132146430d84210d9e0fc448c891f122e24845dc8b87161e2d7c6f98be71b5e543ca8e8eb91a1e29a4395952f2a222fcc3b3837b158a1f1444493be9a1f0fc448f8b0f2a3a543c48c8bb917ce24846f98b6b061610843678d0f0e0a1cac78d8eaf299a0dec3ae951b0bc219a423084df0932159c2de849f15ad533648b8b5f1d52248c3d6876b26061a7478f4d0f8f120fc41858bbd1a1e19fc037866908c2137c6eacdd50dfe0ab431f4d0f92322ee448b8b5f0ece343c7c8951aa96344cc891c347068a050ca8a4d0f923e2c3ca8e950f12322ee45f3891716be2fcc3b3951b11f32e1ca888f029133146430d84210d9e1634a668d0f11322894530870f0616247c48b892310322d7c3d6952514761ccc2cb8971135e279c2c6861f2962380c89188f903b23ccaa92d50904b60d9c2e68ca90b9e223aa58c3712a56500a891c59711f21d941618f33054e423c1d68fe703aa08742dc80490f621ecc7848c9d0f7522662c686cf113225544c989cb143a16443878a1f122e2d7c8918a190e6654cc701869f29620c3479a89fea9631c3c49187ad12322ee4a5890bb167e175aa58c5970b2a2b143eb89230f5a245c5af891916d65494a588f0f00be000c82080c71e61448ea84825b06ce17346549122aa670dc41bb952b143154963b2869f158a1f143dd882d059e423a44cc30b0e2222644eb86670e6e163430f84210d9e54b49819525202554b61b88377146654ae73e9508aa4b) (ReplayFast.packedGroup 6 0xb54035806f0b9e09642af855d028e119c900933e84b3021c0a6855e83bb077412c8292a9e32e4c51d54cb972628c2687cb9310c108b62c6824f0c2208b4320866b2a261c3c48c8bb9170e343c91bcb2d1525343e320951e965b295c64d8a68845b16341278b2d045a093c3878919122e2e1c5af8a930e5616342e68435259a4b943a0834f246e343c130825f110a052c2b28b910c764696230817300e108b62c6824f045a2cb621a9512845b093c308870f12322ee45b58b87045a293c5308a9d28860f5457e874109fa140c1a780bf165a3c328cbc56b121518eea539197002108b6127858d086a173491b824f0e1e247c587950f12322ee45f3858d086a18ec1168235234a532c23082e906821592a65c071226605cc1784d0f97e232a41a2846106e2173c31f89050cfe3a6231dc24f0e1e247c587950f12322ee45f38435234a097c1308789049e1844387891f161e543c48c8bb917ce163421a863b08c2123c2b286ff0d56343a31dc0710c76050c2b2463b88ce18ec99fc4e126f546962c68bf108c2173c31f86ab0d5a1594687c14b0292435c42794f497e3469403845c1852632a40e981dd1aba22d221ac36105aa10d228cc03f16e510d612d81e30525093e68786f1049e19cc3388af306b3410c3aa424f8a322a4454d861b155e093c85f858d17e24fc4a7b843529e1093e28c85c114822abc687864115222a6c30d866b1d0219a48bd81511456404c2c68a41155e27cc4dd897d0842299c2c885950b2e4c2c1ac8ec7049d170628c8aaf1522186ca9885191a1e186c367866b1d02404c30d8a9b152228ac557933f02a21cac32089f3137625f42108a67198e15ac9858359125e24a449987bb1b3e2d7c6f9888b2a3a2fcc2e054c7a266531a99fc14302a219044f989bb12fa1634a5f8a670b2a165c663930b06b224bc3dd8d9f2a3a2b12687c51914562a6c30d82271a1e4cfc55187310d26532c52095490ec6250c3d6954b0af61d5c286834f0a8a284caa6c3091a85552e551873115361a4c3b1893d1b3e52444378a2b1c2a07a40f58a41152210845338d0514ce1cc43498763128237cc49e8c93127e27cc4dd897d0d9e09fc78d8ca70f421ef478487db1d9a0b843cc83d107fa14046aa80c6aa9355242bd8fcf27e155265208a2b1522299c54d8aa30d2627cc4dd897d1c0624f449f894310de367c13f87ad1a0a52443c892b50956079c9f885971c822b1450987bb06120d4c6a154cb9a1e532caa3c57b1639532e28c8a9b267e2a8c34987311a1e28ac30d94cb1c2a1d8c0f5893d128221bc6cf8df32922299c5488d0508421b3c53389f3137625f458e856715e609a4a9ecf1b29fb16f43dd849f111654d2a65c519267e343c30d858d06ca2c749f8857f15e61604a678d3b01ea037470d8508a67f146430d8d0f29fa089ca9e933f14823aa44a09043220a37cc2b385cf299635b450954cb86260bac06594caa67f186c28c8d0f044e54f499f92bd03420e0c7b884670d5647e49ca825b15e54cfe28c8d0f0c36089ca9e933f257953f62c693f10b9a173ca7e88f69a1f1464548861b155e343ca98d0bf2a622fc2a7bcaa30e564fc47e785671b9a2e1ca7b5531a17e16345518a9b0d261cac03494f71d6d42fe54d8aa30d261cac4f9897d1db61d8c6d0949097e3299c515861b15222abc551864b15361a4c8c38a4115362a445518693155e22642c689f312fa0c945f88a7700d2533c3f388d51276037c07a930b29224ad487e8a13204206c41848f17818a04425f8ca9b15222a8c3498aaf11321cac4f989bb12fa16642cd84e917e20de456288211e2e09347f081c3217e235278bc64b0c4e4824471835d10de54c25f8ca9b15461a4c557872b152227cc4dd8bf121fa0f5c49e893b1b3e209c4708791256a3f8478b8ac4a9f7052481b94bea8ff173ca65533f870a0e0c7b884670d564cfc31f4f378296529c5c8834d0b46097c00845c1958a135c87585c09bab0de47814d0f8a322abc1138a911456186c6ea94d71426343c5208f372659355603187bb111a3552a25c69d080217826aacac509ae355299bced51d513cde2c693f10a6e173428880d328fd343ea99872b226652c41b88d0f0ece24f44a0894310de308c6f987ad1f22535c50984f513e625f4210830903623f9c1d482c106ba3cdc53b85bf1f361cec03194fb0ba93cde29b85cd1f9e14448fb80d304b64cdc47b4d0faa6652c468786ab0d5a0e147b84dd58a322a4454d8dd50c35093e395824f0d3e36eca8e424f958a37f45a1824e86b33e443308954849f208430f87bb02a23fc41ac858b125e24a42af8d9f107a04cca79824f066d37565338aaf14563cdc6ea9097a89629026eaca2b155e226439584210d9e15ac9859547296201bc23084df1baa19fc35586ad0ec63dc449d8149170e425a6eac7891ba9551e2b5872b13e626ec4be83710ece24f449d89411b3e2e1c6f9951d1312018c3dd888d2a6a126ca9cc38507063dc2a9acac509ae06a42e04f37955e1cac113858d1e6e118426f84990ace17342b281332a3629041bb8355172650ec494867f107a18fc1218336aa37173c0a588f69e6f1634557889914ce27cc4dd897d27e215ac2ca85970b9a4c2ca9a8f9514822e4c49a87ad1fe63cda7cacaaf0e5652c4a8d8f94aa6b226449e893b1b3e2e1ca8e9522aa37)) (q (ReplayFast.packedGroup 6 0x1f3e7f7837b0f891466116824f0c2210d43e78cc123ee118484b94a10b9e455c28685cd0a4e1462884c09d012e276c1fc842ca12f089c7ef903f1d01330621a8cc0a0930614127861114ae4124308872b189624f4a0f8766a093093c1168611086a47dc66084610b9e455c2e688b4998347dca588bf100e20d0ca5694c7044d08b60c2824f045a2a6c6608a909e0707e478c4cc1955e299c660909714cd3306557872b0c222954660889f12761d9c1b8947f26e23cdc53b4cc18c222954395879b07aa2ee45b58b8716724f4c2ea81d304f633044a08df30ad61d042df8503069e02fc17881b1063a284a660c72b13e626ec4be87630ece1a7c781422d830a08b498e8cc10e1e245c5af93cb0ecd3306116931d030a39a4660870f122e2d7ca0187669cd32cb451c4cc1845a4c740c28e690f361c3c48c891f122e24845dc8b872a222c3c5af8df317ce3474a8787671d7233045198faba3525452660c7671772330464d4e69845a0614127861114622cb66268ea8845b187c12786110d9e08b44c089f71526295c5348b2d07aa3574387827b12322dac734870515fa057c2418f009cd3093c308822d14ae29a438789211be6245c5af8a93165a2a746ae827b13ee26fc4c0861f030a1b3c3cd87630d3e3c1c33288eb11de1f143e090eb221108b612781850c221cac734822d149e29841ea870f122e2d7c3b383710b9e173444794431e6e522a734c72b14be1c3c48b8b5f0ece0dc42e785cd110a3cdc1c98a6e845b1cac0c2822d0f361c3c48c891f122e24845d68bb9170e54445af8df30ece2c3c3b182a91d722f9ca8787c92a5e43d2660c66111f108b612781850c221c3c52389d313361cac3678919123e245c4908bb9161e2d7c6f98d1d17e652e4a9d4185849e18441168a9114aa06145518cc114ce2a6c3498aaf0c9639a48c38a409cd32a6c3498aaf0e5629542c6904911aa24ec60b876514ee0dc4a538f6323ee52fca558e690aba144c0a488f7216e1b1402884591f5533065518a9119922aba0c2c1850b1a093c3088cc123ee02142ae93cd08c25332660c22d049e16340c287cf14822abc3958a911536184452a89f3137625f4134866b05aa078c11393f10b2a165c85b805114263304497893310de37cc67f92cb035a50e42b885c50cfe131c9bd52cb994e3b1c3e2869f25d1330666092238ade197c6bc4cc19fe2165c2ca89f3137625f49658ca7127a1f146cf869f19811f3e21a9512830b08b43e78a4114ce2abc127861114aa2a4454d89f3137625f410383d5261615ac854866124464b2c497892910de324c6cf883d0309488e1ea893d127621bc6498d9f106a061659c84fd0e5641d427581b90376178c3b084af244606140aa54158bc60a943b247cf849e18441168a551522299c1ea8aaf0e562a6c985856b215219843e7893d127621bc6498b871672140c3a081d3282910d63358434a5971cac2ca85971fe25454653949f0ec93e5612d8ca903ba23da3e7c58d0b9a16542cb8f9508c2546c2b2422d849e1844103822d262e1f3c4f189ab15164bc452692cb15191f3e1169317049e184410387cf137e27dc54e8aa514ae4da4965c70f197f246448f891711c22c3c5af87911a4a43f415284ab20360fcc0c58dfd1072203c65e81bf03dd1f3e3e7822d049e32fc38750d186c2500265fc919177236bc3088cbf123218448248919170e28f486891a98cc20d5c73950d1922e2d7c48f8b0f12322e1c4f589b312ea2a5c51e95111a3a16542cb8ff115d932fe48c858d20923d8c8fb94bf160a1574a5581430292230c038845900260b4c0f981df0a2603640288cbea0932e1c5dc858d0c9601a488b86930d32279c4d791a9149d3d8e1b08ba983c6385a3e7c22d262e093c30887cf12da278c4d58a8b25e229345468a9314be1c3c48c891f122e2e1c4708b0f16be1e4469290fd054a12ac1f9901b104220e42b58cc70e82194c32894c921a12cb662f8b2c8f9f08b412786110e1e246448f89170f9e2ee45878b5f130226fc4fb8a9d154a295c5348b2d0f22349487e8d5d07aa34143278ba88f9f24647b18b8716d6342c3e789eb136653d454b4f83a956230a7b1ca6114c6275c4b0904897530a940dc902120363d340af47ed83c64b2a12cc08b08d908b62c6824f0c220964320866b1d0208b47b18a930fda297a116c2591d0219ac320822d263a16341278611040e2ea47b1d1f7297e15740b28fdf0a252ea60a8870f12322ee488b891716be247c5878b871ec62ea4739873d06ae16542cb856b0ade29844cf89d7289d09662c682590b9a3e0ca8f91f72a1652faa8fcf83045a547aa85c55d08c201c40a0950aaa3f1c3c48c8b87152653de9668fc69f070964113822d263a16341278611040e53dc7c18f6394d2295c54e8d5d0e1e24645dc8b2d04f6247c587883516d60f5452189f7137e260430f86cf0b2a165c0aa8eaf02be3c020aac70909da41d40dc81bb0bc61d8434f833b06661efc0aa8f62a9ef47dca5f855d08c21b142894f838e1e08b45d48f830ad629844cf89d712c253d2117c1731ec208bc1754ba992b2265c4e794f514750966116858d049e184412c92e70b9a173c48280fb0a6a2ea44af533f81a6435212cc58d045a09641139313045a4c74127870f12322e1c0f185671b02385a12cc22d0b1a093c308916f010a) (q (ReplayFast.packedGroup 6 0x27c60ed907510063d7441b47d7a7922902209c24f0c2202840ab80670216157c0a18bb71639042e5338aa314aa2a4454d89bb12fa081c2b38af304d2104c1b887d706ee290408585570b3e168c58b8f708faf3adc57c8a7688270f5439890fd25d624f46498d9f09fa1e440dc9074821715fc9098af306e247c481b83450aa61564209852c80cf055c050824f021616340338a8b1e222a32033c06726ae1634a0e40678c22019c116c57b02ab2bf488f4067840e0554387858d122e2d7c0338a970e624f5c3b340678b1a245c5af822d12322ee472e806714c508b65278e5d14a105562b3857f15e609a43eb410b82ae02841278611021605541168a8d15161c3c48b8b5f04e34f3c87e422d864a1c3c5468731149a4bc454589e31232247c48b88e1161e2d7c3c88d251cba43f415284ab07e6406c41088390aba32f4229903304e218920aac24f0c2202840ab810b1cd24d5c0aa822d0abe4f442ae85130e1e27a40b2891722d62d7ca06853525c508b651d8a97149e29843878919122e2ee441a8b5f19363cb432093d70eae39341a78c1482ab055c7349357049e1844050810b040e3e4c0aa8693045a157c9e88d8d0a261c3c378816526a6247c48b89230eae45ac8d58b0f16be1eb41a7950f0f2239740f38cbf0606026404d8307075d08b63878693123e245c43c8b0f16be543c4f88e5c82ab3e4c0ab8e6926ae093c30880a1021605542af93d10aba144c38789e902ca4d4c48b916b16be2df49ed4155840e298c6ae870f1232245c5dc8b5f193609eca068a6312ea27ac39b86cf045a05527c9c24f0c22055c5288e69283e524a7b2c37b1df9019e0338c9a9cd30284127861102ae042c6c68afd8de22c724f8ccbf13ae0f547b2422d8ada15a4780410b840e159c2bf8af30af609a4387891716be1f5c9ab810b25e22a349e78e4c821724846f9891716be247c58789190e6e081c367822d2a1e055475c8e5d0ece2fcc5288a63147a042c7c9422d96d6293c53083d51aba140c0c2c1d3017e43520aac91716be247c587891917722f9ca87818513e2247c587950f10f224641ea8d5d1eca3814116950f17722f9c41a8a3d0b2a165c0aa47d78e1e245c5af891f161e246447083250fae278c54592f1149a2a3472685e30bc21cc472e8595054a0fcc80d8821107240cc65e47d7922e2d7c48c8b6b1cd21f5c72e8a5115fa298a72ec7311cb939a65b58a4f14c22bf61ea8d5d0a06074c05f85dc8faf245c5af891f161e24645b58bb917ce543c0c287d70e622bf453147d792322ee448f8b0f122e2d7c5f3950f030a1f5c4f8ca6313ae08b23ebc91916d60f546ae85030b83074c05f90c0845b1a4c65f418593a6294452390fd1a4a1e442c885950b2e341415287a30f8a329c438840307760f440af41578142093c30885c1030a2a4452a822d0fae2904965857b02ae299a3ebc667044e4ba487a866725d24852116c24f0c22061452a8a910b820284333904914ce1f5c520822d02af0f544f9897d0c3e1cdc367856715e609a4754893d127625046498ce71be6140c78385bf02ae3c023ebcf952a1106162e080a1049e06143eb8e6925d227c423091570b9e173444252e995e6155c66047d78c221f5c965c667044e1d4437a928ba772441287ac46109321bd43a847d78ace2bcc2bd85570e1e246448f891712422ee45b58b0f16be37cc660928b0ece500c5f3950f0fad33061b38bbf84b60d2a0c2c5c10142093c0c2870f122e2d7ca868ea9147106160c2870f122e2d7ca928cc0830b1844824861f0e6e1b3c387891912422ee46f98be71d7243d43828733030a28c451983d5193635747838bbe830b18448248184a1eb1c3c48b8b5f0ece0614a96870f122e2d7c3b387630d3e2fcc4908df3123e2c3ca87891917722f9c7548a311936357413d90f4a5171ccc5188afd14651f5e57982690ec61d9c5f9869f283e3aa487a410b8fae20ec08550f59d7228cc7838f1b21e942fe0d880c69f2b0b5433385cd06ce3e522e0c0a10b82093a824c667044e15ec2af855d0eae021428984610d8a4ffc1b39352977f057c5df4edb8b2229225dfc27b1e01257604e80990b89042e387891f12322ee44908df310f22dac1ea8c9b1c0a140c33284ed00be133c64a842f0216031a2e0c58d0cce0774116d28b0ab907762bf8af320862ea20c2c6670b9a54241b382d504b607742e08ca9121502860c2822d01422a4485f8aae82b7056c6e5494592ba274c52886930ec63b6c5df40a1845a4c5c0c2824f0c224e7c98b89452092279c4d78971149e2a5c3878919122e2eb45dc8b8716be1f2467f8f670141412698b8945189a1d8c3b38bf30d261a7c4f589b312ea29443878919175a2e1c3e78f678cc233ac13c8e72928b4da46e4451987f2159c8fb82690a3224f449d89411846367c5c38df3182e148ca1f85bf0d3e05ec474451987f21cac3cd87630ece424434f90490f7e227c45d87e31dda16fc7b681ad1d8d08b64a28519148206145578a91045a3d9c754893d10de36bc84bc62f28fd41265dc8b8719fe3eaa7b3ca410ace45e24a2c185128a2a4c395870f122e2d7c3b38519279d2516626894499833aa451d49458a324c740c29049045a093c38789211be6247c5878919170e2ee43b3837128062f9ca878daf1982144c2e6894499831d9c9e58eb91ecd) (ReplayFast.packedGroup 6 0x134453441f394ea134453c4163960a05562e7946280cf2efc0b1857b0fda093c37882270a261bdc1de861107fa019c0aa82e70c5e4414a5080d905ca4fdc2cf85a300a208dc22e926d03e600fa127c57b049d058e0338a95077a184452c8ab114d60ff45df870f12322ee464d86cf0e6e16344908df31e0e357413d898513f63c6c3e088ef0cca187c3de8805194e1fc441a820702aa076c522816326ae312c1a787ec877b019c55883fd177e186c2108a2f0b1a2a5454f89c313f60c2c3888919123e245c490892317722c3c6108bb31be61eb46d783bd09ea15ec28987ed1f9e143405f834f14f6151450b81b11f7624547cd85c3022e04440c3829b042a08442ec85e31f82128c603cef107b10ef60338a95153e2ac4517830b177e186c3888919177236bc5358155148a058c96587ed154e4d5c1a790431a0a0ef433884df08a612620b1cbbf1c2a301a0aacbbf07fa0d940aa8af30aae33040b14bbf80ce30243088a59152a2acc558870f12322ee467f8daf124237cc5c383fd0b1a3cb45df8a451726028c2b389b50c5e39a25dfc067152a0ff46048ab10e1e24645dc8daf177d3d7637f8f8b0c7d2efe54a858d0c222964558870f123224846f98ab3177233fc7968f5d2942159c8fb8435177d3d7654a858d14b22ac43878919124237cc5598bb919fe3cb45d990b7142e0c346c281b10ace170c289862f017e045c2138e6925ed3cb65c38b6b15622acc4c289fb14d615ac78d83d51b0a41643de92ef0a061f6475bc4ed018d39a62e6945a9813186c2108067145e2acc1fe858d152a2a7c558898513f61b3c604931f117a246448f8bb9161e36bc7c88e691c66535c50b4e339b0a06c42b785711c66170a734c58d130a27ec53593d30ad63c6c2de8e338f76222c26b84a32a8532fe2a291449903477c1134afd994e27c678492a515d10ff657e89f1197e3854821836d0ce2089c1fe855f0a2645ac9a982e523560bfa1fec9f115fa410c0338a95153e32fc70a8671044e1d4437a849908a60db423792cb154e4d5c522834f156229ac1de8a5913d20f5471994830abd0ef6535870f12461eb448f8b0f12322dac54a89c3130a27ec3088a2f061609fc95a8c810ada3c3c65387bd0fb239a496f81d51e12140441b82e1003e031c1de81b107fa0ea4750c375158939a61e884f7106e0b8416f8ae89c2b15fc8214cbf95fa0d944f8cafd13e2301c3f6c7ed0ea9301e0338a45152a2a7c55885670af62bcc53582690e1e24645dc8c071a0a32fc640c70f12461eb44908df3123e2c3c4e1898513f61b3c2108611145e0c2c95a8c3919e206bc1a985c519020ea2678cca70f761f1444581a92a51301e5588269148a1cdc6038cbf9752186a603ca6b0e1e248c3d689211be624645b58567152a270c4c289fb0d9e10843088a2f0616301c1eb904125be140c50b81d319e1301e2b38c071e3606bc1a985c5075212841b98c8186ea2b5a603cbb90f8223bc3328ce70bae0f440e9801f014e525a4f8cafd00ce27c40b181548fdb1bc43ab416380ce2a9c2b3857b0afe2bcc2c0806714d62a54558870f12322ee468289230f5a24846f9891f161e2dac13483250e6e2a7c6038163068e0d2c1b88283226a0c1c1d481b10626285a0b1c067153e2a541928a6b04d22ac4387891916d6247c58789211be62ee46828c070266052c0b187ed0c35058e38789230f5a24846f9891f161e09a419289c3130a27ec36784210c2228bc18592b5187232040d78163075202fc1b885089903329c3dd8f1f0f8a222c0c5953498731a542f084ab2a79305612b81e12471301e4e1898513f61b3c4238f1b211205740d784ff0a0617141ea84a109ae2964444861110d63c24a798a2e93e330544f88af295fb019c54a8ab3181224bc57e834f19ee2a9c6038983190250fc39f85670c8232fa603cc0715660d3c67b8c15154d301e559834f19ee2a9c2e691330912173c60388ec95fb3024497806715662bf461c8a45014619044da8c81197f089c9894c8180ce2acc604892f18eb29145c9856b14d5312e00182df0376060a61cc067181224bc57e8c1500ce2efc604892f156626d4964873f02c20d6c553832511c62a5454f8ab1130a27ec2ae8453165618ac675856f0d2e06ec8c04c15960a0214a2d4afd9566159c5df8b9315fa2912604c06718962ac25dfcab315624b244da8c8095fb17345df85cf15fa30244764bbf829230545df94be982b05241a3834b033a098447680bd0aca05cca524afd8b9e49b4476825f195127c612d85cd0b9e32a44764877856a0d1a3ebc0bf1ab1104e129834487e715ec63a824f93ca1d445db887702ce4aaa116c8df29c1055e74086ad1d41042e00b80dc814330e448c4067849e1844050815700ce2a6c52a8aa30d261cc4085857b07e6163472e8e15127a367c60b8a770b4608b42098227255a1bc469d8e2d18e9104e0f3850d0a4e2dca1f9c0a1021615ec0ab8067049e18442af855d1b1a3f7c4f486f10a260594aa3948326f9042e0ab806715461cc454d824f0c22295454889bb12fa02841038a6707aa042c209858d1cba385449e893b10de367c59c85d5292206e4320864f07e62c744f88a408827093c308815700ce29545488a6707aa2a8c3988a9b137625f4103841314821f5c49e893b10de367c59c85d529221e440dc864f07e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2c48c50f580d6079406a8ccc9fab00ac1318fd50e1e24645c38f6502de173c2e69115159a412487a90e70b4e493c00850f58e1e43d448c51158c36013c01586a90b9e098c38789191eca05bc11385cd159a3e2e7c590f5a1ea2e1c824838d00213e2e01590e70ef239544de86f51f1543d62d391a09fab3d940b7802b04c63f543878919170e43d4038836f08c24fdc9b250f584c6173c0f1831d0b9a0bb406590489fab173c7b28fd4a09324148cb8d0e9fab00ac13185cd1ece032c189892c9ecf241443091970f493d960158f6506c70d8c0a18b0c9ecb05bc0158f6304b60d845684f63844e1aa4038846127724e5437a877882df00ac0b782638f0622ba0b7c567005605bc5348f630c361c3c48c8b87172628cc11782630aa63d9a783c38b26463c1a131c6a904c6173c2e68cb30ef24674485838b00213d8e0b78a6922de159c0158611143a0fc448c8b87172628cca2c90491eca3d841314f07802a00444854263a2de1aa42c585cf0b9a1184485863f1e0e032c0a594a7017a097c87685a722d105be0158f630c361c3c48c8b6b02de154c7ea822f04c54336a658a5684c745bc354858b0b9e11848df863f249e098a7eacf67045f05d41174f67a2de159c354858b0b9e118431f825f1ece0e2c9018f070aca46742c68d85221d3d9e2e685cf21da439c2d38011241905be18e8fd50b9a3d9c0b9817502de0bc40ef82310262049c2a580ef81de00f27b3d16f0b9a0c74354858b06de173c23082e926ca18fc7b38cf29fab3f540b9817526c93f5618e85670d52162c2e785cd08c218fc7ea8e1f05d202fc065833d1ab239544864fd5844a3b3a7b1d16f0c223d8c8248f9322de00ac2c58fd508c24702824c61122de00aca2c8f651faa05a40ba8b0c9fab1bd4308804f22de089c01586a90b16173c2e684610c7e3c1c8738e55137a3e2e2a784489ec718440158f631f1605cc0ba8f9586260baa7c9c5cf03ca3d827c5d16f0b9a1aa42c5836f0b9e11840f2863f05de098c7b3c0cb01113d8e015861122de51647b18f659ec245bc354858b09be32cc97a4f638c2245bca2c802b0d523d842c585cf08c218fc12f82051e0e43b487385a727cd3cb675c8b591f222d1c6ab4f078ee6480c2b24ef1961e382c34685e305321b6a734c68d0da23f545624e158af61d543a88365208612542458dc9a7ee144a42dc85b21f92bc6567858115e21d526c5c25b195133062bf92130ea532060a5808a98d71c2427f4c53851a0a2c11b4c09959e1d5a31ac1430c6a2fc2033c0d5159d00ae01580670f1a185c45781dd1b1a1d443aa8d9506ca410c58c93d8977f138c22448f99dee3904773859f0b462f3a457d1b722392016188852d1a760f1c2e881cb18d5030e0f180708057030c0338aad152a2acc32a8a9f268618542108617040e23e450b81b10e1e0c349588919123e245c490892303a62ee45c38b0f18422ecc3d68daf014629144028a7b115e29ac5df8705168e00ac05f949d0a2500ae4e189fb040e045c015804b0f62385c3e2834f058a0eba5dfc65512560d3c70b48af8e1e24645c38b6b2562074c274856b09fe428405f834f06220bc2402c70f12322ee45c381b10caa0c3449187ad1a8a24846f98bb3123e382c4c289fb0842145c4028a6b0a6e14447e780bf0ace045c850904100960d747ed4805861a19542b5880527a6361465387bd012a22bc3da859d00964ada47cc0c3152a2acc0338aad2686185430b831d11f21c3c958891903a62ee45b58b871b5e535c5358f450ad613fc85080bf24a923e647c8c5292ff477c8fb48f98caa2ee45b58b87174236bc0e990b714d615ac850873d069e1c14477cb0b05e120162ba8d8a8cb732fc06c94d7190247da0b1d0d123ed030e03393430c2a185c0618163151e2a2c54986890e5637243448a931356278c4b6870f1232247c48b8b871c162d7c32e8e9906f2548c32d82fb8ade35e20b1c16315322a7417d870f0e56195448c8917170e2d7ca978d790ec6420c3b3856f0ae21a447b242fb953a25c44d789e70e1e195448c891f170e382ca978d790b6e15bc36c86912a45058e38782fb15561a241038919123e245c5dc8b0f16be36bc5ee880529ae079c50a830d02c64bec477858d11f21daa477cf632a25058e555868902c50bee38784d1136e25e44f7872b08422464a7a8bb92a0236bca6b8a108187019c9a186150186185a0b1c7630b1a2aac3448b9913ee26fc210876316ca420c2cb911506e20de403f8aa5294e20442e69463036e07ba061c1630186163417d8a8f15261a244bf42fb849e23bc555870f0d12247c48b8b0f16be2f743b581e711f1058e54c8a8b153a2984a2193b68187030c4b689e313562a3c54992cd0d121cac3878919123e245c5c38e0b16be35e432e8e990ec6196c1bc95228187093c4778aab0e1e1a2448c891f122e2dac7058b0f16be30845f08bdd100a079c061907925ce037c17d876a8187079c55586891e2627dc4df89810842145c47c876b0eca2fa42cb870525f61734061856702c5030e27f8e0507a2100c436887110d61e8c16281ed0db61e5432c80c3194d23e61b890cc91df134439589ef12f226dc3878919122e53d45af8bf317722f9c5c387630ece1a2434f89ef15563d9c47c4805955650dc52143fd82d605b417543bd94022e4c50a424f94ca) (ReplayFast.packedGroup 6 0x290c5528a6908863d7478b84e90c2220045a38a2d05be4ad413f830b233a3d5c0bc906521ad110e2d08f6521ce467435b899921ad048603c816f00562c9c0908a930e1e24645dc8daf08864674a6b8d3b1f16169c4bb928d21ad3e2e3bb90e70d6e38ce1c790d6888705bc0908a93005601e45938a790e1e24645dc8daf123e2c3c54e861b14ae305c33f94a10ace47dc2bc82d50eee16342d2947909c20c7406c91df0dfd04863878e330c221084221858d02de4d443678919123e24845dc8b87161e37cc5918567197e0482719c02b00f22c9c0b793510e1e24645dc8b871646159ca5082271b5e19040518a38888700ac0b793511c661c3c48c8b871646159c7c98443265538ce9a8870f12322e1c59185670aba3f7c7c94b278b423d948ce90e70d6e26645938537012526662d0819d03323e2c2b2407982de00ac3c1935100f216342d089990e1e246448f891712422ee45c38b0f184237cc61c8f5d1d7226044df8a9d1526290c5528a6909d2546478d8f171002147430882df05c20ffc516879904fe1ef24ccc02b00f21dcc2d385a50b1a05bc3c186f1044e1c3c48c8b871332435c71994d728f2159c289935907924fda719d24f0c35266601580790b4216340b7878326a21bc411386cf1646159ca5084210c22535c3878919123e24845dc8b0f1be6048675c812112da2a2c51c8a8d1416028c3298e3282433ae488a8999152e25d45138121141d44564ac8a3b14322804090cf911c6501e60b7802b0f064d4436781210e1e246448f89171242248c5dc8b6b170e2c3c6108df30f5a30e44c089bf13ee2a745498a43154a29a468280791eba13a44008b4705be439c1b88f1708421844516830b256a09fc8458f570f76164c0d4888b22953c5e54e8a6909d22d1c5498d0513ee26fc4c08a57246e4f8c1fc8c1707aa193c2c985e7054e057c576407982de00ac3c181210e1e24645c38c39154a2ee45498a691a0a290c54e89f7137e26044908df31766247c58780790d9e157c2ae90e71f16066406f916b01764d4c71681511e2e10843088a2d01ea0e3417a830b256a09fc50a90d705e206c424d81d3022233c427d85d89e2f29a4549861b14ae27a459c852d03a6154c18e82f098734d445919405259a2664935412180f200ac37882271f2501e60b7802b0f064d44367856700f21c3c48c891f122e24845dc8b6b170e2c3c6108df3164626044df89f7153a2a4c5218aa514d234140908a79188213a41ea83d110022d1c52b82df05c218444f88795145a222418592b504fe54d42c98f56824305bc015878326a2159c03c870f12322e1c5918aa517722a4c5348d05153a27dc4df8981124237cc5d9891f161e20d45b586cf21ce0dc409084210c22533c51680df01ea0c2c98192b5142a30e40d88f1719e104865348a4315262a744df89810c36433491b820707aa2ce4327850309fa074c05f870920ea06e412585e706660fbc1a785350a5a0484178407982de00ac3c193510ace1c3c48c8b871646290c5498a9d123e2c3c8fb82690de2089c367875921ce0dc403c9181071e44528c0d35112322e1c5918a79154a290c54989f7137e26044908df3123e2c3c36784210c22535c5168a1528f24e4c95a858f06a64104678511594f22a745c385670c3643340f183f90bce079c824cb7321aa4794809c0b701fd01e64fb898112461eb44908df31766145c85b8a151b0a06c4820830d07520eb42e2835309421e843dd88b3105e222c2ce84d700f23f560bf8045059d3e4e2af851326a606648734f8ba99e528a7b1d3971b9337242af4363802200541b14db7871a36da6e4d3530a25343e113939b08ce10ec2b280b90a2122961c38db68de71aa43bb466995262ce45344263870e439a117ce4921cd05be0b7822f1d0219ac2a590131f5108be0b78227045e1c3c131854b80d652b2131c611044e00ac131806f08c215e47b18dc884c701c421a826329421684989426383c610d42e78919170e098c2b385cd267e0d8a117c16f0c3654cc11783eba02601c2117c02b04c605bc30d82270e1e24846f9891f161e24645c395330d5209a42e7822f0cd2159c1f58777233a152a334d4d70842098c36785130c5e4c4c9fb858d08d23ae44528905108638cc44743eb8ace1bd401585cf044e098c1f590ed21ce152e2d385550b9a5024008836287d7159c30d802b0ee643946b9836301a6144493e838d08764e6c00843639a1e2412117c387296105be01582630d5205bc3788f650e1e245c6108919170e2ee4334866b1d0219041b186110a960fac1178bf1246e36441a785cf1f163d947ae87770b1a169ca5e80df0de606d40bb81410b9a4122379c31d0de604b27c5c0cf27ee11a48244bf194ae52e4a65422f845e3a02379c23105e10fae30886a9028652c45f890af04c20e2c7b28777233a16349e0801124c641ec485937111690d8e01582630d5205bc37886690cd63a04379861b06c63e4c1f58779233a3f926c8c7470e7e1cbca0243eb9eca1c3c6c8804f0a9e17341f58449159a107a6c8c5cd1b213d962d087769b23035448c8b87209205046c8436386c63a027aeca79288e2e4c51a416f9eca3f542e6816f044e00ac13186a90b9e2b347c586110e1e24645c390490282157c2b185a70c7a00441698f5d21eb1dcc9274f8b8056186c87a870f009e)) (q (ReplayFast.packedGroup 6 0xc4c07f5215a67211b2906c08f011a1b1a8e9ca3b147e28c451a8adb147944869ff8564a0bb13048e94e4f8176393c2b284890abd3d9e0088f669ec701e43dc802a9027417403c8617040e00ac7b18aab153a2a4c3878919123e2ee44708e0b0f7219fc7898e3315262c3c33f85e31556126c35d9351264e2a949848ef11a7218940f78813213138ce3bd82bd1c653d8e82e807900561dec3bb82bd1ec61c3c48c8b8724061aec941838f2241480e5c38c389ec700ac03c905d0ef61ddc15e9203071e3d8a901c6bb0f3f12f42b2855d1a761e7a8f8d24f0d8d47061aa8a3892bf506c078895ea36f064c0ce812ea30346ec83080a2a2971cf43a0835522d944860088013237641848cb90e6a0c3004400990611109442654c8a8b1476512432a90e78e5e1cf27b1c015002246ec0098885003a1cbc05285671ec5204e4098886a12f4b3c555505d80f21e3a824c4970ab90fce3c183f29a1f0e2ca53808699e32984a2194f099ab247c48b8b0f184232ce2f3802f0a4530560b3836e964f12242b242638ad62982109c55f0a2606649a940798056084c5938078845f2bcc339912080f301e4015821304c6246c1178aa307120a542d085a70b4a16345578a9b152227cc2548c15230237da60ac8bb113e192c3968a7713e625f453384e90ad6342c57c8f210a3a16fc82e892f14aa02c40bd886f0c22411469681d5145508be11786f1196508be12f86b7071208bc31f49e592360e24a3f947725fd098e0158263042512a65dc8b8711c212a2379c3611829084e03c802b04261bcc87387a912351bce03c802b04261e0c1f542b5856a47e42aa89e484ab1e0c379421380f2290455783550e5e2a6c54889bb12fa1b3c015825514ce15ac3a0892f125224cc4378c931846367c6f993d304262b7453b90f109d235641ea83d110022d1c05682df0f2a222c1f58cd484272abc5338a410e5e0d542b58741125e21bc9e989331be6367c6118c93125226ec4be86cf0dd2084c72a8a7721e213a46ac83d507a220045a380ad05be1e544458cd589ae439c2c685bc84271ba43788aaf14ce290439783550ad61d04497886f27a624d43d689331be62eb46cf89f3137625f436783710ee61bdc52a861114563e441c7838d1ee2126c66a9461256a34b467881af0425335623391bf22de157237bc72f0ad61d04497886f27a624a441e8c9307aa2ce485484fd0a06198438484eb066a0ccc0a981bb15f9095603c802b04aa0fac873891b0deb1adc3bc43eb871e0e348ce8f7084ab095403c8aaf152229041aa8cf7125e21bc4998df31b3e308ca3583cb0c96187c54d802b0dd20fac72a90e70b1a16942d3891b052a1bd430d854b29ae284c69d9359036205341e485bf0ace158a37aca77137625f4103861114aa0fe41e68c8f0bce13c469c8cd487d7095403c8aaf152229041aa8cf7125e21bc69681d3126a1eb46cf946b07962a6c015837107d61bd430d8a2b29ae284c1848f888deb29dc5578d2d0796184452a83f90bce52840e981e7071e41221f5c02b0ee60dc437b8aaf1482266485b8a131f120c1c1848a2b071a0bb4308935301a601442b28237293248b212ac07900562a8c35482550de61de403c802b071a246a12ac02b00f22a8c3548a9b0de2089c8a588d50dea16843b9891b0b9e095430d953307d61734a0480890aaa18ba12aca770dee184452a83f90bce079c15f825523ee442237ac02b21ce01e45578aa30de200ac8a59097044e1bd49898d730b9e23dc8db861b1a1e0e3c1c68f70a36f2a8c6b991f70b9e23dc113861103c6034c70f91a18aa2144284bc853044e00ac3548079148239541b885cf212e42dc2e691f7142623dc7c480d3060e0bb40f1892ca2971bc41138a41155e2e1c5c98567212d442637882270c2252827b2c2df15f93c7e4f3816fa212274a090ca5b1a1629e203cc02b024201e40b785a50b4e37de1c38df723d13c5e009801511092c9e9078af30ce60d9c69e4add8b423d94593416f8056098c03c412180f20c940b786cf00561e0c8a5858d0b4a169c2d0877323021c3c48c891f122e24844918bb9170e23845878c211be61eb475c81210842184456e8f17130226fc54e8a9314d229e4a8c8a2d1e3613a4790830b256a2d1c79687bb28463c7a796c64f12253c5e39684a912da26ac5458a2314be4d0453792cd256a13a44c485bd21b21cf45a3847904fa33c2254c72d1b9a267467b864b1a5a009c23f834f02c209e41a28ca7048621fc31384a90c552b7638789211be6245c610891f161e24645b58bb9151a2a5c5528a63144e29cc3f693d309d20c2c7968d5882431c3c48b8c21123e2c3c48c8b871772186c56e8f930242468478b94469f273e4c52651a199ee0d3c9b58346a30300ac3b985a10b4e169437882270dea4d641e4801528ee528424c83eb2266104a8a5c02b0dd22c7c03c4c418a2624b417681e123ed1fb69358aa4824337345348a5707aa310203cc02b00f204843f692af15e544561c687a89ecb3d94a67919d21ce1adc9984f939516297c9b88a6e8fdb34fc90d87ec9f1728ec51a8a31260a323a7abca6114b6305c5234daf871e35269d980151a912c9e2d08f65233a439c35b89990125110e8ce8f8a824305bc9a88079005604843878919123e245c5dc8b6b170e2c3c6108c39130226fc4fb8a9d1526) (ReplayFast.packedGroup 6 0x1cf2723c72f1bce287214bd3d11489082e13881dd052e290c5498a6914f213a45b68613145a50749a88aab154a1a049938a9313ee26fc4c082cd1972240447f890910de367c41388e10f5a4c2468285d70bc60b8431383d10416003c196908e96db29e42748aab13ee26fc4c08a5707aa0fe426a8fbd285e0f942c7859310ea21cc5dc8b3b1672175460b827b1c8d0a5e1388b6d26a24c9ca1189cf147e28f451a8a33260a265c51c94050d020a5c39e8593125e24cc6118df30a3e05ec2df542396da09c40ee945f0c26508c5268a8f218e297aa11c1dd28be184c18f82712845517e1388b6d264e4d44a2f8a8f151a5374511545f84e207745b6932726a230e4497886f0bae516e0e9831505da0ba405f834f0bca51149f98a1f14e64c7c6f3544594c6537450e45e594ea17945324b6d84e20774a0e86130a4228cc5188a3907aa2db2290c31f288a29345478a5f259a29bc1fc84e909aa3f1c497893319261e4c6118df309fe10b429085c5017e010c06f81050346049c5054f1780223c5aa22c31f2847508ca1cca751492296c32a90a8a8471cbc72993f323314d1e9a38e3aa333294c30e83d52332452a729ca65148e135432a83f9014624bc498886f0f26367c7058ba1085a179c57181d30086394aa0ec44303b94fce2b5914b125e21bc6498ba11ab233ee0e98cfaa7a3517c51f4d89a7a229345478a5f259a4b946c48a6ea7a31d640f9824f09a2511452992e115f14f2626893e715414ede9719178a73f02fca294fab8b224cb25f5c3d505d60ba405f81d317d5388697291789a5f52dc76d917899930d541bb8c2712ca276c4d186f714b5309e1fc8c26987b28d45198a31280a4f22138c1dd04e22f9630784428edb4edc2974443862a173ca2983a5a2721734828427183ba183c3068443074a1c64378822704e228ec5128a8b153e2a5c5278a9d0c960d54051946b126a0f543d68a611fe62ae4506427183ba0e9438c84430c1a09c45218ab3154a295c9b48e03127a367c6928c1707de14b453c4271874a1bc411381dd0e32110c307860d04e214342888567017e1db45178a59152a2a9c6e6892f1b562ae46958a168edb4d443b68b2312522d7c9ed869326491db69a8902307de2c8c49789351b3e1eb46928ef928490e9622181dd19920e9451d8a8b153e2a5c54e864b0eda4b8ca34476d8a721c941838c3d23ba28321d2ccc9088607749a8860d074a2acc52b936926da4b9c53c8c171c422c3c06f893f17ca1db21d2ccc908860774307860d1a5e0e945538519148a28bc7618315142e212442988d5261a0c249e88f88928b305c03488d48a332cdc9cf9022874b0774306860f08863324697935126da25149f98a3d12ea26cc4f58a730b221e6c28c947314e616441fc8a2713d626cc4ba8a0f074a419c1e988c712523e447d58ff117b6329c49e8c231b3e148ca8e80e30f894fce0ee860d26a2110c6648d2f26da25143258693230e4fca4a2cedb12894fce51a89119222305a9f3c69300d24f6646a893b0f2243f49e8c1e71b430dc48124d2f952a2a345e2853925ca34bc6d08e5c9993077430693d115162a5c5308a4f19922a729ebd03b1a154f460ee84430c1e18349a293b904e22a9452b8a9327964da487e8315127a24ec4378d9f170e2ce460b812103a625567a38e3c84e30774221860d268a4ee461c892f125221bc6cf8b5f180a543c138895514a2507c87e495592aa28f44f58c31278a1bda138c271151925561ea864b12aa26729e4c59115f14ee65348a3314c6297c5358daf0c96461a827d04f03ce0bf29dbc52d273f27a4409539794f61a4c539539594a21a4c52c51cfa5e22a526d7ca630d2629aa372c4590ab9110e0ee87850ef646743bb86b70dca089c22182130af215f46d7444383ba1e143bb86b70cfe467456e877b0c1a110c1c78fe5250641ec9318011116a2214461890b07f2192c8c14f638af636325ddc7770ef6417489748138aba473c2b241dd902601e47b18aa91482185c5488aa30c861cd45dd920d153607742af855d26a6114c4d688e310de175c0e990d483bb01e47b188131552290430b820703b93d8e7b18813177600ac35e86bb1ee201e430b88af0b9e495497fc08527e6157a7b1c813177600ac35e86bb1ee201e41c79258977700ac03c881314822aa430b82071ec62eec97f881300f22aa45208617040e3d8c0eec1dd17754df636d8e2b91be23f25ddca911546190c54d86810e6a2abc05183551c5624bc4988e7517760b2c4378e0b11ca092c5d086d9135a11e424e9099251b221c404c80903b53d8e7b1802b00f24a3430b51738ad645ca78ecf1d14ed4dee162868d1c554d661968abea68328fc65c8a18a62712f423651f18362283a66dc57b1b91204e03c8cdb1026185c989855d097a44bc8f8533f9472020c51f481380f2336c409802b26264bfa995ca6f14ea44ec98fca710d0229d2989c0790c2e0774409530386d62ea296fca5f25be298297fc55f25de34ec716814d25ef36543ab52f5871a1dfa977c38f0efd4bae047801908c605342b252df8d0244ea967c28d2597059c0384cdb80f2336c30b52a588c2157266dd2a519b6204c92a88aea55711fca8b52a58056204c946c8af24aa1dfc566838d071e2f3c8b48b729ecb0f447b2525595e648e63a68ba8a46f2a8476f8a26a45b))) (q (q (ReplayFast.packedGroup 6 0x44bc25e855d0afe13948218e1702aa0774021878106ae22bc570877b225e12f42ae84e51876196e18a8e3c89cb15fc5799043051e1d4a265c0fb227108965238a5b156a3d5a082d00b09f9010e0ee815506ae0c541128a3b1532298454f8a8b0e660ddc265861312aa293c53892e326360f5426a84e9127a25046498793184637cc280842f1e9e170c05f804301be04140d181271419132e1128a8b153e07740aa8357153228ec512865b08864b8c54b84450c863772112c1dd0996184c103815506ae255411284e516e3517c9ab9363267a190c5b8921501be34dc3218e03127a24ec4378c231b3e238488b950f1eae178c5978cad1a72091c2eb8edb149241d428f4b7194b2454453544e5844a132c4aa81dd02aa184c4579255010a0fa42728a39149a2a549e78a5f14de1ccc2748c2689cb05540ee88af24aa0c7c3098b7109ca34de51a8a33146216447de4b7194b23d145358beb13334a9482144e5915e49541ab86891c0624f44378d9f0bc6079c59e9025033a0e4404884e5251619043368d7124650896265895503ba0c7c309815506ae0894547495583ba184c0aa876d0e3222bc6c68d3b0afe160457981e3290d08960ee815506ae2994529930717d6410c2bf855d08c20892323c28f05d1132ea0e81dd02aa196c26586468cb7077418a815506ae18644aa94cf1026072c1e4934689970d5ca2f831526ae266432d8d37130a270c4fd8a9514f628bc7a28a6b154e1e7c32181d31972132c1748901017e410c4378c93104e35645b8846f05c215b41e8800e9a6f0d5c61d86190a920c54701893d127624fc6118d9f11c2382c2f085e307de079c59e80df18a634dc50e8f4f143d34de06f82cd19721b8432084c7044e112408c82eb0e9a410c24c845325be3d3c9954c5394c63d3c539465b933238f40e9865a933328d45228a39143228f42c88945859a190c6ff465b8cb628bc5118a271c06190c69b465b8cb62a549e78a0b25ba380a32dc65b0f3f2a9c3218cb9205e175a32dc3771c0624fc4a18e0b0f5a32e49108643141d191e0ee8155283a0d5c30c8a3f155a299455084451c0624f46118d9f29d634940f383ef167a191c29e852c8c8f037c7a78a7486af1e1c9578af32439082e90d875482ab196c1ab827102aa07741058a3b153a191c309831f28f2152c624879f28461c6444781cf157214344b5805118a647da32dc35702aa4e3c0ee464795322a2c32a872f0c3228946f380a30cfe24d43bb877f0f5a1c6c1b892210cb628320aac20b153a09c454c8a8b0caa2a7c1ab81dd0c8e184c0aa8a4f152e111426a80691ff5191e1058a9d151609c454c8655153e0d5c51d872f144a25142228de686af07741ab820b153a28ec397827115322a2c4cc8a710c8e184c5278a61153a51248c74647841629841ab899914e213a454e827115322a2c32a81dd14761cbca24873d125e21bc64984ff017e110c54b8d2d03a6132e18a8ccd1c790d5e0ee820b147609c454c8a9f153a396454b84450c8a298439789e7135e25c4545903b0c26293c03483d511fe24eca358c870c8e1b640b0835709963b1c3b2503b841628ec1388a99153e2a7472c8a97088a19143978de714493966138820b153a298451d8a9903ba2a2c32a941d0c26293c1ea903b0145391e72c8e46a333503c2165155947e1cbc8cc4e539ca628ca66fccdf22aa18749fa84d1259951862e78535199600f2646ca7514ca2a3c6468a5299bf4c9c8aa93f51af251844988a8f149a337c546549195561a24559548b951e1a2454a46cb811e1b2aa41c4970cf951fe043808b011235220aac1dd063e184c138815528f33f7c9e682270aba0f8433e850b23bd05560ee831f04e217346248154977f01040458bbea8bf11143408aa6928b09c430c8945044e0f8c1ef867d05220a3c6d98154928b09c40ee86190a86144406985cf0b9a518a105c1dd062a082c138894513324e3c33a8d3b044e152ca1185d1039e072c59e902505da0e3c06c80fea8474bac1e4928310262e523cfc79f0ef54e3e2e784430b9a184c9e6938f0e3214440699051279300fc59e538fa8461dea4a2c94525b7150c9d34945a71e25149e492da928b25149e4c539274d25169b1933d27922ab452c8a7b0d0225129c7c3150b9e110c2e68613279a518c624c62f01a631248fb48d394c6234c52352d780264d82469c8d314b5412e82585e0a42b2cf45ca81e706e24e3c575422594ea4c1c97092d6841709c40ee820b13324854559945f0c2608949fa545fa42a2a4c1388aab04162664559868903ba1864a0e853d264e14b41f785e111aa2ee499ac5d72633074c4aac31512a94856105899904e20a5c98c8a8f152a1a2490a9335044b2664112533584e2266454a941d242b4c9c8c3499983ba09c490a86130eda1c643bd8bbb0eee26648a382bd012548560ee82710c3214f4a67852d10261034204909d0e364d1c2e7921526694d1e828892ca63309c40ee82972632184ca2f9327268e2a8455694698d26461aa30d15509a2093c8548a52a8bf4c64112820aa85f0f5452c422583ba173c30982710b9a518c66580fb13d2106c59e8565011e08949a990d4a63309c4a0e931903b91e7e3bb879f225d4c669e49318a8471ddc35e86bb27a30e3c84a916916794d1e32a84d114d64d1c52c504f972a037c8275001a002) (ReplayFast.packedGroup 6 0x494e07e925293db190c4f6495fa49e257a870c30b21c1132e00b84caa6ef168c9bb484d813221329c7c38d24dd4a8618e92a0a63b1b3c98e53839d7254f26aaceb91aa9355e75c8d5691d33ae44744ec98d323b226eac72b1ba904d67a68134801f445c00753638cc235129aed3990a192ec600a8bb0a2571cbc89546358c6a01c231dc14b0c754a461859290a233026c88c49ed8e6227b26c8c7371b212efe01d8bbe92bf0c744af533da62e4d72671cce328512c8e6718b229c8b16647224c258802309283ac02520e9440600a9100909b00844265261a2d249828f6c06f23d9418600a9060a6670af49e8450980de1422995c50b28ad48263969208a3a316848e84f4184063d0247cc31311f1055e0358156a63b177ca2f4d739ae6021279ec1a127811fee1018f3c88e711cc3fd52df897e4cca232c09108c942662399098a5b31d6498e4065852201928c7c7bb194e2b148c78ae883af3cc46fe81d70f3142ae1ba81a921554b3e04c809b075d48ce6f181f5071a494290dc593035216fa8c7c68d03da178a897c68d219e178a3fec68b1589115e41487fd0a3a163c22b47a58ad61e92805c3790d3e1daa596c59116593fee2c88e5c87d71e0c1f590f29f631dfc17f86b70d6a50aa112cbd11c0504160828225115e402c22192550aba121463c8631251508960aa912f1f7244bc080900b1ff6055418d87270a9219dc222822518172a2c5308b7195322a5c81d8a4e844b4d5c8c78fb126ae463c222822516e229cc537903b14912dc69ab918f044a1114701893d1b3e0ddc2748c0b1d36293432189ed16e1463e51f930714ea294c1bb8c269f6328d451e92d9146119de53d8a9f138627ec5538aad14b21a041fc8e9b09aa4e0c8258d9f0b1e164c4808fb1059a0b1433b51898a5e462429a515587921742897d12f062a157c2ae8d2f079217440e582eca25f04147e18155225e0c843a68af324aa1c9c17482eb03c2047489c512f9f8604143a68581062a0bac69d80dca1c714f429794ed0a590f965358aad152a29ec54f8f4507ca2962112ca6114d636bc112503b8c864542805c35702093a3e2bf858115e62edc3a9828b0e063a3c2704ffb820a05543c08d929f572e4c8718f8e9bbb1ddc3bd919d0d6e37727d2c4d520013e7e585834f287d347e2788d1e958716445614f579276393276ac1d305e1394e3c58d929b531e2c6ad46f79daa2f6a290c177032606d2082c3150a422a4c534810502aa1c9c37b8b6d953a15042a48b6c8a430c5408281550e4e394c5458a8f14724b347e3892f1b3e36a42a0854914de293474d8a8d0a42110a6d4d2cd1f8e24cc6f9892f1926297c5478a0b0362171426a8a4d199236a45378f571ab1394e0aa8727020a1bdc2a085491ca615ac7cf8a3b153229c4527872f231d3e7e2b5943909d245541f28a310e5e4fca729c1550e4e15242a0810514c2299452d88d31ca6110a7abc55f017e45bc8f082ea8def1bdc664856522de12248f08f9f0b15396659c8e2199f638da6f3c28d23c2157a082c1050f0a3f0a6eec53d012606640ce94a30ac930f61c79262982b297c5958a62820b0c54082878b02aa1c8a127c24f14bd041618a810483bb260c5198a5f14b639641aa85910ae215bc8bd8661182904160ee8105153a2a7ca24940329e2260c4948b5f17b630f4538410583ba30f40824cc99a5e0bac1769339259d30f60aa87270a821bda082c105148626044df89f714d22a4c5598a7925ce4f2c98e84e91d5224f449d89411926308c41388351be63abc83c851d05be0b8478d80df07fe10045ca8b3d0f3a1e6415c87f70f7a0e44057835102f20cdc1228dfc820b1b3c0aa8983020a5014a2392cd0ad615c42b78a6b0b220d548bd86610e4e30564b089d700c622343e08831194e1fc453594470b223aa44a187ad128237cc49d8835127a308c1bb8c15084215246ee8a05040e06c42e183ab09ae01f41674c15a88e52e49af83f90e123e94291410583ba055439381050def157c69782ed05d6514c0f18c14820b39642a48105130a270c4fd8a45152a29ec7a28a5906aa0fe437b8371209d04164c18c3d020a1c246644d2f8172059406e41dd9f8607740aa85671a5e379a69bc5411bd934be2b38d2f0e4e0c1c1908faa9a5f45bc8f0871d0a7a150469741dd82aa2fdc0ee85410a7a3f0c38e916f23c234ba585c70916160baa697c2eb02e6037400c8ccb01f6253c20d8b3d0572023c1c841dd9f8607740aa8bf683bb055438e81dd0a9a45bc8f082eb05d205cc06e858b002e006405b8493091e079459e8b9504460ae42258391011e107a0eec5491a6e15242b38e59020a1c242a4916f23c2159c17582e9017e047406584ff167a224464981c7184224bc01f81dd0b9a30e2664cd2f1992388272cce591465041672c81051cb24c747fd8a93279e3d5a7fdce591ff629e49738af914ad3fee1bb8f569f8705546c94fab94762a7454f9403141a3f0ca78410595662a547a28a5913060f540824f579a5e38841ea810506aa13a44b289db13461bda72cca6914d6296c2c891789bcf28ec54e93b7153d37765348a6b143a296c7d58a049a6f291461ecc3d1471077697393e282ab07740aa8043119a15ec38c850f0abe14340b28227159e515a4aac4e907cb0fe426a83e48087010c0aa81dd0f021dec5708357115e)) (q (ReplayFast.packedGroup 6 0x1a9a56ac04315a91d1602781dd0a9e010c5488a9b14ee299c4aa8a550e8a021456ad0d3083e12e42ae4745915e013c3a6874505de34bc2b28467114d1d160e987450b9a0f2c869904708a1075e1888a2b15222aa454d8a6715461a04a2b864303ae295465c919b120e0f2c6f98ce2853f0774105858d14820a7c1d2c7ff15aa0e948819148874b22bc579874d05d207841d24ad58b9e24b23ffc8af24aa42fa14fca770b26163c2c68a911552299c2748a9b137627cc4be8aa30d02190c0eb919b1afa0f445158ad519721ffc48082e11b3e3bd457541d78c862a6c3408a770b26163c4dd89f312fa15b42db86d9120223fc4378c931b3e3c7447085d50bae2bac1708b2f07a213ec14f81d69afb2a8c5488aa914ee299c2748a9b137627cc8cd83d115aa225c3ff8d59161602fc1b6836b05da475c0ef85d095ab190c3408aff11ca3bc47a8949c8e1707745338a4117fa2abc1058a9115522a6c53b8fbd14aa3944457870b13331dcc2d2891b249e185c3f483130a9e013c453c5cd2282434a3f4d24f05fe3e642e693468e17077454d8a4114ce2ff4557820b14ee25f44dd8aa9152239447de8a5509d2010c4cc83130622284c2a7804f145606c4166870b05c20b7c3f48567010a434c1f7841f0a3a130445388a11af91fa62748ec10b7e324445e83cb18462b54226470b8e161fa46f983ef1be126665338e711f3e159c85f89990eae0ba433785cf03c9440e2e792fea17f42fc8819149a6a6157a881d2ff071e378a85fc99905d53e7e52082df05c222bc4dd897d14ce3b0458590430e9a4a92760c4e911222dac61088bb1e42147490d85bf07fe06c47604e7189d21c2c3f488291be60fbc79080df06020bfc15c838f1e324e6c25884c71ce216f2728ca6714ee25f44f989bb15522a442748aa30d024e643218e23145610041ff83111ca20b8416f8ae90f321f544418f9f0ada15a4653845505964df489d4f9fa336426489d88e311ce324c6f98d591e3642fc2df4e5189d21c2c3ff8829161e3c8461a8aea84171e0c9578af3041634fa5fec1dd14ce290453b84e9153626ec4f9897d0e5e413c2b58b930b1e164c4978c931e3a43c46ac82e105be2ff45484ce386260c44509854f009e06c422884c70b892ff62b58b93126637cc4978c9312520d543978eaf07aa0f444f887950faa2224562937b09ae17140d881af018d257e64984fe83bb04142c681dd14c229c451d895f131a2a7c6768ea9127a308c5fe8f4e92bf257c54c8a7114c228ec08285a50b4e41ec18a838d249e3e6481282bb0ef21e04a218a9d220624bc6498d59017e24b24afca3b14e22984082858d06ae413c54e41dd820a077451a93051466257c51f8ce3131a29146768689204a2e540f380df22ee3d3a671c1050b1a16942d391bb071a493c8128b950576037c3bc851f0f02227c5219405170e110c671495f862a28d4519930506ae290ca0293b7131a29144c18ced172a037c7a7889f16d62e1c7cf883683bb04142c681dd1ca2257c4c68ced229229ec53a90251d521a240f391c8a29304144af898d19da452481281cf040945264af8105131a33b48128b9503ce037c274858d0a3e228c6118b0f127a3aa48278ab3261a067c4c691690976503c73392550c42158a87fc0df1d6343fc49e495f9ca204142d285a72292257c3c092631d620e34927495f8b1a16942d3878112be3ac64578315187638f427294530eaa34ec0b880dc92bf1e046c9940f283a3ac44af838d28f14e6632186810e6a13a47118cb907fe2404483886f104e37cc68285d705c23c6c00f5149820a169c2d28e510b1a452453c90d7155613a41c6924f204a2e540f380df0a3e228c5878aeb08862a928a4c1051ca216942d3872f2292498c53a8f5d071a24bc927886f14de459c32a945b17414526082858d209d440e0518b930caa4b326c0cb6b170e20dc6c08b0aa09f15ac274872f172624bc4998c931846209c6f98b9721e235647fc8fc105c20b7c78d85bf15d206c43ea80c69ca304148818357131a33b42c68b9501be067c8b484b50986413c53c8ab3279641e43998e50a09f2e5406f9025062a4e6427491490a3e227c5c38bf107f2413a8a4c4e901be183439385490a3e1e9c44f81c7170e081405182212291440e08285a70b4a2f96a4388d3a2d23c6459e41dd820a234c0ee8357131a33b45328a6b06ee163466981e720490776535824f0d9e29a453581dd062a4ee45f2872691a704142d285a72856234c5348781071a440c81248d3820a169c2d2942b290e297c5328355020a169c2d2942b0caa3644497893110de367c7058ba103a6234c1c69167a49e110a469c72f11a6298ca228681282e178c18f861322cd527689d8d0508a90ad615a87a8a92f05040bb4b5d8c261c82380c70116ba1beaa43c38d0de951e60088015002650e47de8884a8bf34ec716542b80220054a1546f58f0a1bd2733c549009a184c74f85b5033e065473354578d0240eaa1cc011002a004c45a4eb1951e294c1ea937115f23ac444f542b8026242aa14c68114c5507618c940f0a9a1c92a07c6131ab53ac65dc8eb0a7eb1e1c5bc53f38f0a2de29e8c28b0dfd4f066f98e648923124427153b78b4a169c3c2906523754e6639b944722f229ea3fbc7f7015d4e0e01c93829aaf008c6ab512b9fda44aa98dc7592635) (q (ReplayFast.packedGroup 6 0x4fcc98b8c8d14c225844eb8a5f14d636bc5318a690b2217d43258da7127a24ec2b7857110de367c5c388e1182e1cfca978c15069e1ef4976886703a640a42ed4c8d89d20e9418f8357067a2de43c29317191a2ffe54f8a9d2892360444f893b17fe3d3a646c70d00860c9419e83a50d9e0d5c18f8b790f0a1fe42f2931715f615ac39e892f10de324c6ac80bf1ae20bb257dd31709d2260455992e7137e2a949b48ecd1ff624f449d8c2311c23d3c28e862701620ffc0e182e28ff3179498b84e90ff226d4325865f0cc215ac2c8897513d6360457c9195113e22ec80593830a391fe698b84e913022acc97389f7154a4da461287631d9a193c326893d1276250461188e11be63d3c28e8f1b01620ffc3de8ca70ff221fc0e18cbc8bcb4c5c2748a951526473c2b5904d0be90e9619e870d00860e941f29327191a179453089d714be29945318a69143a1a0465c88ff070e12a22f2c70d00860e9418a8ecf039e1c3402183a5070e2e5406f83151d9e079c646833d07ca4c9c4968205017e0aec1598b1f15a216341a78afb15562a8439685e495f72beca2184e90a3e2bec45194c30fd932361d2870d00860c7c8628c8d070e378a862c31f067a1c3402183a507ca298452f8a6514c629a4340884911aa3e62646c33d191a0e92652cca5151d3e0e862877e9d2f2c147c14e63868245542b14c8d8e1a010c1c3924f191a099414194ba991b1c34021831f1d9e079c1c38b9507ca4c9c1a692b91a764dac31085a529362c7c2b3867f0a9232346529151149e294452b872d1cc532965458a93218e29321f2c3650f021d4c3aa8d9515e613941438ca928810e9619e83a5264e091498b83e5194a2a7c54a8aad15662a9c517931d1a16371465c4ca5a64e11142c88763127624fc5c38e0b198e30eea388aaa874b0e94386804306ca0c544b543a58e1a010c1d2878b07ca0c5489c892d18761e9c3108deb0cef0b9c1a543e58f160f921d2c33d0cee1c340218d3b06ca0e940a194411bd644f41b88e6703ca0a3c58e856703a60c5489c945301be02fc6524e6794be29945358a6313da2872652cafb25c23564448889715fe2db454a8ca5154d2db66108b5f088a39346294677867a1744386804306ca0c7c97682eb03a6078c5799495163a52ac69786410b1a263473381011d2e19dc89e844506e21dac980893d118e308c2eb8f928e8b11143b543a5a92a0d2c037806b1bd6520219ec70d00862db42e7833d13321e14614919d0b4e17a219ec44316da08862e683570e1a010c1d282210706459a110c74524020c7c2e680112712119c11092ed05da0194828863f067a2e52110c7450022052c2338565096a4804307831f0b9a447c65482eb0c66414437e82211679447e3a280110296119c2b284b52712480430782e700ca02f495486fd067a08848124745870a03dc5ca43a58d9e1d144768089010e0e92075c0cb01d602f25b6c70d00862db44cc8d890686362c861cbfd0bd1362e4cc8013264630426c4c781115d2db638680430b9a173c31a878b07ca110a4adcdeb03ca0a3465443e5848a0c7ca0787250a9a2db42b583e51b121cac8618a8a8c6b0d9431a8d8b12b518d65798b1d0cda18d2122c24514c12db65b68a92a2171e146c94d0f8b4e343a85fccb9143542be899807102865252826cd811275411e26f844a9fc74c543c2919d1e0e498a36fc567074e0eb41a785bb0dbe1d5a2f4cf1922d217a27eed03704c91ede32088bd10aa159c2dd8757069e1eda7e2c4d51f893a3e747911e9f8b252c3704fbd87fe17827cfc1e71d9d3e6618c8caf1d9d3c1e2d3838b0ef53bc62b8856f1295212e98a8785233a212ca1585a70ef53b062b681ad0b7d0e7645e89010dc20b141ce85970b2a2b14a81894a873b24f448088bd073a170a738c1a90b850e763b5839d0dc13946a7f87ba9c3b0fe47034df183623e6c6aa4ded8f02503a6bec2c50db53306660875099c70e2c60849999332052c8574c118292099c5fec08d0b4e2b5468745498a92184c6f64ad588d252324ccc5cd280d0d0e2d290ed08ce1aec565856522de520c1a1863e90970e2478347ff982e178478983ff07b11fd62748e23080222f4480893d2216402c42587c51fc6329a117c787045e447a3a2c5cd0b9e022a385c2ff229a0c12353c5491f890e9686b801120f650ac78c9169002a004c931872b060a2214421884f232a3042127c1f314dd09161278a6a83bb1cbc3998ab280870774520804314ee2ac49f88a9b14ce13a439983771d5224ec49e8c230a3a3d3c4a08df31e36250c3d68c9307fe20d453384e9137627cc4be8a911d5e20dc17082df15d21e6465387f506a202bc19b826b048a0eac0d49044853f2bcc2af404383ba299c5208bfd155e082c5548a9b137627cc4be8a771522010c39a8aa30e1616342c785930d4e0a7c1d28a5514560c1c18984d507aa2554509904d1fba07ac59c8ac503b23c3a385c1dd17fa2abc0218a410e6a2a8c3e18a9114ce082c5548a9b14ee3ef452a89990d4f07741058aa9053e0e94189854f009e1d142b3808515a90a7e18887fe83af155457987492811010e0ee8a6714822ff4557820b15222aa454d8a770e161634021829f060e0c4c1888a130a9e013c51581d70e8a159c2db808515aa29541fc83d51c3a01147ee887d209617543d6867f1142) (ReplayFast.packedGroup 6 0x1c6c79242d983e60bdc2d082d90f0a2b746ee8720874b023c584838b1822483216cc1f305ee1684082855903e60bdc2d08105074a014458f867f19e20e1ca53877b063214a42f28de31ae203f48b493271816526c994916f0e320b6412081d31832329452f4c198bae30647cc4cf18b421e0466fc3870ef532365568bfd8caa2a52578c975136627ac57649f592da26ac4f18aec90ef010401e853489a703d418d84d31dcd0b4e16981f9047d19a66788a9c89b715ac6b683bc85ef0bdc1ab81f309b604142d1859f0b1a0c5443b89f526ae2bc471e81d316da149c393860d0cd250349a24669927a24ec4378b87187219a45f84af18a8223e24fac1f305ee136c082859f0b46110c43bc60f17fa2da23fcc877069519de3068bf689b7136c0f9855993ea0c5471e94531bd634bc33b44db83e6323417b860f0ab2136c3fc934491af1d0473987ed0c964b322acc7871d1d14a629483191ac214d48c482ff03ea15941c28bcf02964a72294c3191ae215646c444db85ee4fd40f98af100a20c646b8860f16f217943938d3b262e14a42ac853501fa024c3d381d303c6077c857803d00da116426d94ab01ba13142b382eb0cfe1bbc1a7823f03ce235c5308a8b149e2a7454b83d50c96373456085da91af235c52f8a6327ce29a246bccdf0e82235c4974cdf9526295c5528b3918321e422acc3191ae21562578c31915ea2bc2361c44f089a1234271465ba2122a721b3c5d70bb219041e5928a85ef07cc17b878b06ce14f45e2436785ee1b0c1b342f783e6196c17b8cdf09970c5471e84cb28a6072c9234cdf8a7a23e217bc1f305ee04142d1859f19be149c5b6cb6d1679337e32d83150c321c9a660ca311e16286232dc1f30cb6323629e8ba48cb707cc17b81050b46167c32d8bfd8a4e2dc65b98b6d979e2e5257dcf1924a1196e18c82f70d864d5c0f981050b4616346c4872503f2196c2228c0b240a24f46cf85e107de14c407d80f524aa4dfc0ef85d128ea0f242b146c3888607cc17b81050b46167c18c86c30a4e3c0c18046c3863207cc17b81051b1207e42e78b730b9a03ec1f242f783e62db417b86c30a7a0d9a3cfc56522ea157a361c2f7274d0d9e122933d194a337c2228b7085ef2db40f98d3b05ee14f432d8445181615043618367191a2bec2c6859f0a4e1e7c77092d303ce0c14990838328de174257dc1f3088a302c69d8afb17fa037c29a9189021e0f1c2b2855d0116050c2bf81cb29013236733837106ca514c697834697fb11140f98c8d17fa294c5088a2903620c2402281150fce2ee498c8b3897fb190c5fe890110de4cd2646caa114a2283c5138edd07aa523c7854bfd8c86515c85f4afb951e288c5058a4d008a06c418484d51e16412c48083ef1b562016a7785348f3f2a3c5468a0b149a06c426a8bd08cb72ff45354367863235c429483670ab3167c2d185271e323582294c53d0a52043c1e38d6103ea022a1b3c3191ae2150429e80510a6a03f48b4836708b20f24909808b03ea0744928834b0e3215646c643678aba13142bf84e685ef32345b686c303e6201457d8d890706398c29582f7153e2a545568a2f263a1e7c0e9865a85ef07cc6c4859f009e0bdc1b38c150e3633042488449092a4582731ce9d1b5f073c1824c15889a0f0c869436787060bf4159913c85ef11140f98d890706167c2c68619021e1c843938531182a0bdc6d78ee10e621d8c49d88e11e6e1d5c1b382dd057e07447314f378c821d2c8c54ee1954229445078cb7144d36be5478a8d149a288c7708d5e95f714b41e389c5039e074457d840d264252bc1a2828b05b92bee297861915f61c84393874d05ea0d12402c1f3191a2db418c8d71100a36262cf85a3276135c61c1915c991b07cc4fa8f4701ea0e9418d85a322b131763218cb8982b2bcc2ab874d17ff094c1a54bfd953e2a545568a5928ae2a9a5e8c5c317a239725b6c1f30b9e173431a94631e6e052c5c88383070a440257dc52d13d21572158c2b1047d2bd607a8c5c95e315047a38ee707064dda4facf4701ea0c6c773859f264244e2425caf119811fe60f985e5863217342e783e5129e052c07d83851722134e5e7830087cb00f401f8300874b15047a380f50b3e043c2984343952a522c2fa433d8e5615ac2c8876715ea3562171c4670ac508864fa8e5c83e71c3402182e314b629c40f98fe314ea29bc1108a7307ca4c9c98f944714f204843969001125e24c464384d3099a21bc70588e507a22e8465c865d135a2cbc22a81bb251908867f189991b120d0c6c58bfd24c507ce1718a7114b61c340218a7b044229cc9cb8731067a511c53c8a6f03e6342c3258da7126224a4854858d11ca2d7c52486270eca090c1b894a7069a052418a8b950d4e03fa19ec2e314e20884539939714f61c34021835714ea29bc32183650e620c5490a82e901be074c2eb88c711be2db45978371048644f2110c2e314f629c43868043067a29bc0f985cf0442110a19ec5cf0b9a18d2171c70d00860cf41d2835705c6298452f8a6314d2212c5358ffb062a212449d42e3874a1c3402182e3262a1e148ce8f070bd10b8e1d28357067a4c5c2748c150d9e1c340218325062a2ffc18a85e5262e13a43fc8afb0ad645cc39e8d81125e227c6498ff9172e43c46ac83d1017e02b449681b705c530561d28357067a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1062762c7851d89407e2e492de8a33058c2e383150a31255e1c692ba8a33058c4bf85190b96255c7ef932b203e1414956855d0c42438c391877305fd407e7fa87271f9642fa4abc16312fe146402885cb12ae407c2d285a721c61c8c3b9945d2835438e2d385a50b1a18243008719207a45248878f7328723c5c0088cb7003940f61c69218a03f058c2e59225207a1c8c3c290c30a9624e4a1183e492af058c393851112ae407c2d285a712ee2db215dc2bb22e1430e0fe9250a07b058c38c90c50ef64ccc3bb495782c61c9c4ab8511203e508c2e583e4a03f02dc2f883008a330e1c2e582ff248618847ee42bba932172c12c416382c6168459b82bb2346438c7f2925320490aee0b185a1204614e428c8387078e50c20b1c2bb246a110c0b14c49a07a1b0a5f2ca0b122a288a15dc31502c62f9462482bb088531260b1844317ca1e143c0901f21861c9c8a685cf189217341f2514da79a141404250c38c320aec0aa501f870e26642e790ed2185058e4bf8162857716942d3877322ba506a0b1c3151a76407c0e7803f07920aec0fc83c30a964524a1181630ab945262d285a700290aee10282bb21ca44e44bb877ea03f0c5459e901f05f93f0e2b38dcc9903169423385650b9a320201dc011002a00ea0b5c1b302d647ca778c4d5117623fc85185c30b8a2b8c2c98ef095f7212446a4ab99a7645c2158cafb212a0ac24bfc547228a0364190897f0a8e0c8455c82270e4d2f965f28fc3229244fc18c872302aa16942d388d2a2932f944cc91489bd337a42e151499e0e447e1c390ed0bd144267ef8fa90c7d44062e6862f01113f0e2218be597ca16943bd83871f8541c62a39070a18f0c7c8684fc397ca16947e14be5a18e2f9436387770ef2169c8b48bcf16792f96880877b0b4e2f92880c38f17c943e67d48226a18f418c04682bd212a40925aec54316b943162d28bd8a17f19d41134ddb9bb6305a857d249125942b623491709d1f15942ae816925d5256e082822f12b6169c1c581491cbe4274747834ca13b052456ac38b2099256e117810512b618043c29315233a1abc8fd495b845e04142e5895b15aa16942f48c2d862a490a4adc22f070e04144ad8c2d0b4a17a4921871b2431256e117810512b616946ee85e8a05f28b4a3d8a569f33190c656902f1c71329618f8ca49bbb172404443fd87fa06ca616c1050c0e2b54117898b0b9217b480e8e9d003a242c0458885116a2b8448683d521ae13a48cb894c95ab0414117898b002e052c58280110aca1afc233845915c23e624c5c3892359256e08285c90b8e407400e8041007e00ec485808901163c5c2ff867f207622d46c48c6f0896149624784e2845f041461685cb0b8e08bc0a481a1209908be292822f020a18042e385cb0b9230b44ad859f131600441c1928e9317172c2e4924b2791256e2da898d131612fc25a84c302964e242ff8fdd22de07f416b90ad128b019437e45f7840617fa292c1050a4a17c43048c2d0b1a472c2e585c9203a476c00e88ed128a2212292c1050b961724616895b0bee12fc02091fb0b6a052c29585250ff202f4172872692b704142e385cb0b9230b456a80910986022c2ff814b27123f740fe82f312b61c8c3c5874d1bb92b5656a8bcf0d9217fa56acad523f617fc04482b317e92b56a3682b715a941360468fdc9bb31cac6ec8762a0971a0c5974fdd9fba0d327f1ccd70ec936366c68a649e6f2ab465c8a2e9e4f05243cf4ca99e4e2a52616c105185a180411785cb0b8e33c40a58b05164e15948b7809108b232a2678ce9d1e6d2c9e0a58b27160930b60828c2d012217242e585c70116052c5828565091233c47ccd16f1953162c1328175195133c661681050b961724045814b0aca12e425e8b05091233c4579921319520a0c6ee86091cc717c48e54ddd8bfe331617982e8985b041461685c71cc637740a58b27964e3312774cee9145d30b60828f990c0e171c6ee8c2d0afe33127ccc1050b8e172c2e48ddd0afe31bc2718cc5007601042258c2c8d930af43644f538e621894a6f8e4c99e30414678822f294e3a74678822f294e04143008f378b92172c80e88ed121600fc4868041120a22142b585911ea617fa792c40f23b1398e73181049bbb2c1408285c90b96171c6ee8c2d0c123622781c015002621da74ec5c90b9621da678c10519e217242e5808b0296529c582903715e53a3e0e690249ccf024404794990ab933c60828cf1294e398e2e485cb185a457c8b28041007643e2678c10519e217242e585c71bba15fc9e184e3198a30b402091d89bbb04142e385cb0b922c142ae9387185a010424291d89b1b1a0c5314d89960a15749c38041007612142254cf1985e0412652c727087a08fa617c3191b3930b62e585c9203a23b400e890b110a22d4341903a96e330445b84c19a72a293a5b8d16916e1304618c8d70981712e42234b099a5e0d2a1d2c3a5142927b65598a93155628b44f68aa495bb117424c4ad597ea0222390c72b0ece30b473945e5960a097412994ab0111156651c8a3b148a28fc2688a428a531cac617424f849e29c21d2ca0d1422134450542f7a1d60ea216cc1f30292529c133808683e702340478ad4820b07cc17b85a1020a0b6429e93750a5e103484e87810f0a45941d291690712395484a915f0a7a134c5d28ecf009e) (ReplayFast.packedGroup 6 0x47dc2bd8feb00164d441348a9d14ae2a9453c8a43137e27dc4c085670e1e246448f8921170e2c3c6f98c17243619fc34b86950f8a47943bf83bd06e206c49c985c506a6133c6534feb916247dc7f5838721f5449e54b8dcd151543ee00590cd963e40dc35b86b5217f05242f44feb82c622c42bd878f070e002c3bd48b1801614642ae855f13d222c459085350176065c92b8b1f1fbe3722590c00b231522c64588519001615744f4855f02c62c8429a819722d212f43dc8b1f1e7b3f7c66d4e9d9b9248347694b21801615740b18b21219a4f543dc4b2182c6002c2ae94a1090e3ea4882434186822c843ab48b19162002c2ae80911192023487d8dc899c30b4480f48b182c622c43c7800b0aba0244464808d1b920e243bd48b18122002c2ae88c9011a37241c485e522790d26387891f10f23c7c4908df31c1624645dc8971135e293c54b8a99151613543218dad1f4639dc37185c325561a140d4894a80171694458857909c247dc2b3800b07e6058c28c85a10b4e01e474e8f7114aa29dc5518aaf15361adc168834907f21cb438086fd14820d543b98641050e1d0c15f8ce1125d3a76005851902c601e445891f704d2159c1f985a10b1a3a7414a8349217e1c3a74ec5a70b4a16842c6914920f6498c00894390026435c1fc88c3108600c4427872d0e1e245c4908bad15a637cc7f786950d2e486c3e243498b4a1adc1c48348916322c400583f30b42058c74e8aaf14820d54a5083cb1ce93a76458800b07e6058c2d0858d0a324d44a5083cb26564ab4099850f0aa23cf474e8a8b14de29345468a3907f20d543878919122e2e1c41a8c2115a6028c64786230e120ce279eca931d3b2784665c1d319992dde38784a9123122c64588d8f22ae14642d085a70b4a3e941e185d1039e0e249e38305062625da458c5a102c6144c28685512502049445849a985aa090414786fc932b004c12e932306890a165518aa9155e1914665400b8b1a058c00591f30016169c2d0851902c60a141e592ad1d3a0b7669d8e2d25ee26a2142c5a12199002e0b185190b42163400585670af63cf47f5870f123e24845878df316ee16f43968edc8017058c28c82850b423e9489383cb0786174412e8345069e002c99389951cea1c3c48c8bb9170e17549a6872d1519002e0b18519050a3e9489383c30ba209741a281cf201e01bc95685a10b4e1694005876f295e4dac16e51278a32058c14285a10a2614342a89281024a0bfa7d2c5a70b4a452400985d09e7b2a8c5548a910c86332a142c5a70b4a168479e83892646246c83d926300220a14a1c4e9da64e332c3878919123e2ee458792c70baa2a2c5478a4d1d362a32665ca5514ee2a8c5548f5f153514662e385191d3a1abc72a838f0a3216848ae8e9d0d5e39547d2857905760e3493042bb8b42024420b8ccb05753e9674e915d0a321abc72a85a10aba3f7c1094e9da2ba3a742bd935102c64c9c8a685671f493a768ae85190b4215747ef8dc9224e3a728a6d15d0a3216848a685c9279a336c90a515d8a3216848bb4fa58cfe3e9228cc5c70a3130de35c877702c6457228ccc37231214628cec77b0d5e1e3a28cd19d0af614642b392470cfe1abc0b1932726a23e92923d19d0af615e40b18c370a321dfc8a691a1071a0aea8a6c08f229948663bf838d03fa47ec25c85fea40317242e580869f4b48043878a5515523e94557521582c61ee28d0d1e501a64682902ccf71479480648c891f170e382c39e8aab18aa295a8ebc6c10f71467661b918b8aba3f7c866c16329413b4e109877e986f462c2d385a50d5e30dc8fd85c9083217da61bd18b07e6058c2d285a70b96163428c8c370ace47dc1348ed3123645248ce4ed3852a42fc387897d137627cc52a8a7715222abc591892f126621bc6f98cff0b7e16f490d81af1da542fe48c8921170e37cc8668b231d7226044df8a790b7e16f490d81af099e3b4a61bd18b07e616942d3851902c630dc00890bf294130de2e48c3720da089a61bc5cb0b9202240b18519186e4d7285fc227255a414c0a641fb8d8207ec85f85fea317462c2d285cb0b92106490085a70b4a50e48fd8011003a230c26a91d6a4031b042fb518b82c6163428c918b23e7159c2bd93511fd74c9c8f98a5515523fac55751f38e1e24645c3873d23b72aac6d68a56a3af058c48d85a50b4e19fc78b8e778c8639da28cc5c70a3245da8d6c0d322a914660b185a50b4e172c28c85670af617248cd891b233b004478b90d7118631fc6e6519b871251da28cc5192317058c87c94a0a2bb15ec3c745198a3245748c4c5c92799457628c83cb02c616942d38d8f0b9617247d4915d22ae02248fd876f0ea24ed228cc51922ef262c58f83870d7e53ec2f44c7d9e2e3dc486b94db165514660b185a50b4e14643578c7d23f61dcc1a485130a1a15441019420a03f138437e494595462a443258aae869347dc2bc855704a60b442708945069114662d385a502c617a4360903d04061e3c2ff901f1fb1058e28c917302c545d62e58088a2e7150c4e2c60717ed14660b185190b422cdc8118417082a27142e39167902611b43cf806d22d527160b185a12046105420b85390b96459c59389c4a2cf171c0b1515d8af2403a8acc1fb0bfd31f663e91faa2ab17741b08283069545363bf819921c717243cf50bf8b92)) (q (ReplayFast.packedGroup 6 0x18944d6824b0d0a347c202851c85bb169c2d2800b02c60b7431780d307c64ab40a080bb00e2338470dd105208647aa16ec00b197e169c2d285a102c625dc16e8ce1871a138216ec0930b4e002c67083df255a02242e582dc99c3002c70a8773197e024c2d089770a264fdc18281ff079200fa5efc3c5137911fe23f84790b792c863c7903c86cf0e341b348b18c2e1466027844a8127169c2d280930bd113863c791e8891b17248ba409382c6024c1c483678f1e1de2049cb1d071216840058675197e44f45cd86212511002e005836701261aa45ef851902aa13840b1848d00160d9c04986a917be14640aa88b10afa47dc2bc8e811d1e33847b848b180160d9c5ef8f3c8127058c2468a55155213545ef8a4106ce2a4404985670af62abc39786551ec64002049c51902c6024c04783670016021470d8e7481272f7c458809101262c82458c163091a2f7c1b3800b1ee21af44584bdf891a0d9c00581632a262664640866f19c63dc24f2ca5717be29e2246c367001614640b1848d0d5201e44f284e1811e440c2be91f70af23a042e784e10dfa0a2c14485cd1b66021a4f2c48d13ca002c35483671e7a15f48fb8e811c963a3e2e7809108ce3a3c045863f01a633cc9de4e4b891a1c3c48c8b8713ca14640b1807900160d9c12a8f3d0ace173c1b1800b0d520d9c725877e9e7b02149e68dc89c9735cc15793cd042615f42bc8e81203d31a60cc877e93cb002c1b388a4891b0d9c00589e51c9631a42e7848d1faa024e00583670a32173c246816301261e3c8a3448d8af64bfc2464c6982c6002c1b38e4b0a323cf44f28b2118d23e0c7eac3670016058c3dc85cf0b9a021c31b8fc9828e15927c1d1bb24c650e4008801320f6005439783f9003a13543878919123e2e1c43c8429079637242b390610e7931a60b1800b06ce146479e8a9d0e1e247c6348f638cfe1ee279ec57b010a39d69e694a09c97279400583672a260d8403791230716447a640c5cf1901386e042855f0836065c5aa4c69961e50ca590c3670016146456684671d1e15e420e84e7273519be2bd866f18d12c0651d90e7153927960b183670016266435e808d11631ee4246c57b19b602149e6436782c6002c2d283670d52146403c8b211236279452083f3155e22c42d094a107962c042e683bd9fbe0f9c31f848d07792c06320934f16022a42590c5190016058c2d0836707e61694354807916420f2c70d85a70b1a3cf47b1870f1232247c7258b8710f246eca1c8f1922d2498c05183f90c8210a426383050ee61be2725c1630b42002c2d2851906ce392c3548079116239d27b1ca5714f2435c1fc8d7b0e1e037c48f838d161e390c1824f3d86ce146400581630b42169435480791162169c83d8e4b1ceb173c04480d30a1e15441c680ed0991392e2e6800a9c37169c2d28ccb933217a2590c00b0b4a0d9c354851902c601e445885a1294122c62be91f70af2155474084e1115b18fc14086fc877b0ab437e436782c6168428c858d00160d9c4dd89f314aa246c54d8a7715520a541fc84d507ee10a41e583bd0d4b1e3c89f43f789aa0fe4439887918422b4c45f8c8f0a461a2c2e184f102f606c446043bda0fa3f642e68551019a501a1b3c1630b4e16942c6800b06ce1e3c1fb83bd0d4a159c8ed870f12322e1c6d694268d4b16840b194a106ce1c3c48c8bb9079616942d381630f1e2ec489f800a87ef058c2d085a70b4a163400585191332362c8a48011287241ec931801d07f213543878dad123e159c43c88b0877b44fca1c4367801615ec1b387510eaa2b3c0b381710ac63f7c83e43678af61cdc4e081630b4214642d385a50b1a002c30f84f50eb21dcc14294a107963f7c1de93f728ca1544387891917720fdc5268ccb06cd0fde387891f10f23c7c4908df312322ee435289651346498c53a8a6f1b460a5426a85d506ce4aac21485c304f60fdc66746a59af6037c264c31305fd0ef64d789e7149e29c454c907b052a13546d6870f123e248470588791be610a47d185c307ea06a43d188ad11f615dc3528fc8850b1dbc3b9857b257a3924336863f229e158a005c28502c60ef47258aaf14aa002c28c8feb0eda29048a6853b06aa284c59085670a0e06c45518aaf0e5a27cc4dd897d15221d044978933126a39d44378dab1be61eb41e68d2d0b8a16fc0e984c9084e0bb486a830714560ebc0bf8115022e0b0c0ea80a9158d2c8628c855d0abe27a429a819701764d4c92b8e2d1c363952142c51902c60ef4725800b050a2c842b38aaf14820d5452a8a9b14ee0fe44a28b23269e24d473a8b0f0f5a0f2c8f291a1182e284c813867f03620c1c7c14285877a058c28c8e4b050a002c59090cd23ed392e1de800b0a32058c2bd8f630f06157c2ae89e91c9614d40cb8f3d068315ec2ae855f02860d041c3913c9c97295454d8aa9154613542bd8a7707f23a6c46d887b116310a41e594a0900b135472543bd877a14640058feb0eda14ec45891f704d215ec2b38163229a1b3c87d8a9d130227dc4df8a57154a290c50a830d0e2e06c46c2891f1242248c5878bb31be61eb42e284a1099e20142f0867f0d2e39541b883a9075a0d4c3dd882f1faa2b12402c3ef084a20128a6c78f177543361c390cc877b3fac45883bd21f731fc87d42d585aa078c12050fb8ace2c8a1dec5191162) (ReplayFast.packedGroup 6 0x104c0aa85f9050a18ec0478147045a157c07580bd0a0a03e4624855b009d18ee0088e930d763a3c8fb4285801606341f182db01260d9c2f682848bf3223c33e45ed802e15ec97f876e85b706341b385f90126002c1ef83e30bda0b6c1e5816327de3dc462f8bb08bf3024c2fc800a86cf002c0c683e30126058c2d285a70c76004435e876f06cd223e148828f1b651dbe069800b0af644148218de5036a525c567463b8b4e1694005818d07c60f7c1e5809302c617b431d940b123518ee049800b031a17e61ef94068bdb15ec88285cf12dd104e4cc84128bcb1af497a44e399a228021caccd114190b6e6408340845b4e8ca5f418d8126002c0b1818d045a47dc2bc857b186e535c16d801901a6144429b8395096e156c27186bb1d1d138e271841f1161156e06993fc896f01948f543959332320431d42db81260634116857b0ace058c16d8341096e0e542e693ee89c3178454e44b7811a42b4a0342db8af615e40498163133232046c58ce305b6005478b8f7121ae141c00e947d2561104e6408ce300210e567b8801321ae46ec00a93ad1e2d0d06047846722e10b6e049800b1902362c671876e850b058c35e87b8845b06340498acd010a157c2a5862f045a42fc9f78dc8845b02344cc814c831b16942d3818d045a0b6c1a0914900220a121a0c0930aaa47dca048065051e17346d9828485b708b40c680930c5e144c9fb8469050b169c2d2809302c6501c48d90d70e1e24645c3918084bb0e3494242538b8e024a116c5a70b4a332c049418d812615ec83e818d27ee11842a58acf22090636142884a8127002c0b18093031a0d045518aa914821cd412e83cb07c60b6c54882531536190c5578681190e26742b388c7045a15721a0c00b04ba024c0c682db07c6094c9a883cb0682159c9ce4341a64e1574229870f12322ee447085d5151a2a3c4d68a8a85b7002c1f1825302c61ee49ea855d0afa0d02129d32b0af6094a12ec18d0126058c2a5825d0f720d0416d8d3b241a15e48b883c926250d060b187b923ae1afc2e485f90f3e459c182819927650b6e0c680931d390a4e5528aab135a2a7212ec18d012615ec2af8cdb04ae15ec317920119b5096625c83c50f3d095e9068c68846b01b422e8087029906360498163046a2a8c5548a91031a0f2c1a08aaf04ae1cb42b38c86831b058c11a8aa315222aa432189f3137625f4049800b084213d41a08aaf09c21cb454d868100d2235447f86db0db23c4c266855b0ace15c42db85bb0aba157c7e78453026629dc4d6825d1f7a2bac47188e704ea0a6443787bd1d2a34e43cc80e5072a063211ac093001608d41ef83e30bda4c9c12b91f70a1645542ee814b03a60784675888484af002c1f183df02c626542ae42358016535c2f686750bca47dc2bc82dd046a09640a591ac846b0d84209825703c2004c14991350bba0b6c8c98507046a41fa12cc5e523ee0d8420982dd0ace058c2f6809304b2002ca6b888f01160f1c3dc84b7175222c2447c0151ce9104e1c484128bcb17b40b1809304b215742af81490e1e2464470888f00de0d842f29499132b4c4c3dc45e58bca42f2447c55f0aba114c289862f264e058c3628459111e4c8c92c488fa956241474b888f003a1cb44d645ed81260d0212cc00b02c6262c2e585c904b21ee468786bf0bda3c5c59390d71b12407400e85671c9509662bd8b1d0aba18bc24582588edf00545df455b8e5a3784643893111ca25cc59544e182c62abc554898b0f7219fc35f8f710292157c2b2856708a637845948b2a85bb0e2c0a4903684bb1cb43128b29269906b69ea8b1e8127058c0498aa315522a440d683cb0ede06b46c7800b07c60f7c1e5816301262a8c48d85a70b4a4ab416e932b04a62c842704253a20a386c33c41ad82c6024c48d829515222aa455189bb12fa163400594d71426094c2b391f70af609a45578dcd126637cc2de85bf035a069c74a42538016535c04981630b422a8c5488aa90c8618bc28991ef1536094c52093f70e6a114c2428bdf135a22c4472893104ba028c557425d82c6246c87a8e1484a7058c5518aa915361a042d0800b29ae18bc4bb854b1522190c48d89f3071226545578675095223fc36c84c704a60d341a2855b093244ca129c25304ba01c456e88f6932b058c48d8389251244f23b7c5670af62abc3968c8685bb2a442d385a522ae23dc4ca834f242651ac55740938b4e1694005842102c613d4049867f0ede385416e91490022004c78b801d118639dc63e93b5099a25ce8148b3321310b7600580930ede38543ba85a70b4a1b0416e83cb07be0f8c6c784e10ac6159ca3b93512739138669d808903964fac899899485bb024c360829500161dbc70a93270eea19fc2d0858d09ea535c3878919123e24845c38e0b161e37cc75c84e10ace51dc9a88b010e7a25cc16e950f155629e45498a150ffe16fc2008ef289c316840b1800b01261dbc70a85a729ae1dd42d2862f12ee1382049c5a70b4a024c2b3857b19c2452400880131ceb3c5c86b801d1186392e39680a499c3024c2bd816306cd0b7648c891f170e2c3c39e94a88127169c2d285a10b1a002c21084f501260b748a480110026498c8dd8f17003a230c42180310c861cd43878919122e24845dc88e1184237cc2ea83cb1f8211fc1ec886310d6144c9fb84530c56))) (q (q (ReplayFast.packedGroup 6 0x308479080df091a052c05e8347017e0d3c62c83d52499055e30281fa82432e1c090412589aa3e62017c00b005e024e6168104805f055c049858d1536002c2d08a7714ce13a45548aa30d02388c1f78043071200bc5c38bb918f6295454886431a1617542eb8aaf0796074c09240938b42055c005858d0e1e246448f89211772382c5878df31d72024c538896514b629cc53a931f14de4b1ca2b8f1b1b6a39dc789864307a2133436d8403059649da049c00b0b1a055c2d0870f122e308414a85a5012605ac7da8f2107de037c1c682ff249e0c4c30b854f009e1b0a092c3890b4a002c1b28b9b0252430469d82e90eae050c06e812502461244224416b8e1e247c5878e0b12322ee45318a6514c2297c321808319b21a0457587ff19721b6c69c886905962022049c70f124237cc75c89171842247c5878e0b12322ee47c9834927022f9c0498fb51e36341496a86430d022bac65c86db1a720b2c4054157801605ac2d08aa315522a443218a6714ee13a44f989bb0b1a0e344ab924f091a037c51580a70a3e227c6118bb9117a34142eb85d51e36055a0b5c00b0b4216343878917184205ac531823b14e505ae00585a10e1e245c610858d02d6299411d8a7482d705ac2d0858d0e1e24846f98eb90426094478d89a30e1e24645dc8a6f258e020c68283d1071a499c50f848d014e007a128c16b042616343878917184208ee11d8f208427002c2c685a10e1e24846f98eb914b628cc52f899f12c21c3c4908df3122e308448f8e0b12322e1c5dc85df0c863364051847f1f82084c1ec886304a208ee1c6823a84a321ac48b8c211232238428f85231a3e10141258685094a18a211dc0df2575084e6d68fa315c615dc16588aa82d71b041c487790f1e2e6c0a5848c805f227c46a8f21005e2baa0b1c60b22b1055e1e8801e828f294c64d8a8e82532bcc2ab8b1681a30f0c1f4409394b629945238e9b14c1002e04981470d52173c2e680d10016021c9ff80d3017a06743bf400b82d6002c04981470d52058c0ff815723ee15f474082130b9e159c09483f31ee2435c01d91bb172624bc5d68713060e0c2c16a8f728427137423388ac82af051c06880930d52440c0948acd001632fc8878e93002602140b18f7122d201045aa926307e6435c4278031108607fc186815703621c4c48c8923170e1eb410991bb06c6028c7f88f890ade32643dd83731ee9084e0a380d102522b3485f855e82d7051c0688093219a544a094c0d1012636dc0a340d18b4e16942d0858d02c6002c04981ff028e1aa41f980d1123645248fd916921ae004c01d89bd02ae443c06c854502d604a20abc013007647ec1868d8503621c4c48c892112462ee46f987ad0b86131c225914307963c5c2ea86410e76339416083ae81a3051c0498157028e44fc2d3800b197e06d40b185a1028e266414a858d012607fca9986a90c3e0fcc36784210ee6173c11d83cb07be022405380d30b8e143c21f825102a203440a0834f0ac602f431880df247a33943f482c1060e084c4be89bb15222abc53b8a13153628ac48a885510b221bc6118df31f22148c2008df084271c4c48c891f1242248c5dc8b87106a2c3c6f987ad1d72138c1ca950f04b20b445f2872f176625444f0827b0cbe329c3de87f110fe2ecc4a883af189606c43cc8a0709de084a168ca15122a28b212cc5d501462a4a128ce8100e20b44672423b8b9e44020abd1f70aaa055a109c3ff08ad03460a080d0835b08ec12081e7060e2e620a3c14702c6002c04981ff035a15f48fb857904a20f7c2858213096e4e3412c86af27aa1ad42e888131fca36ba12cc09300164bd43bf86fd271613746a4425185b6002ca6b81ad0af247dc2be814702c6024c0ff82510d5e1adc35a8d49071e1dec3768259057e450212cc4470896141c9fe804e84a315e42be809300164bd43bf838f1a92094469d80d323fa0a141798c4084a315f497584dd29ae15e48fb9171029a51fc12c825103c2112c28390d5009d0b6e0d691f7028e084e8668092835b051c0b1800b012607fc2ae855f0426232404781ad26560b6c69d8d411c5a072c17742dba656157c0058cbf0aba23248d186210b962f5c8fe935b05e624b20d6c1470aba06b4109c00b197e051c2af855d01263f3c31082db0d5e1adc35a90bf04260c141e481cf0ba10b6e0a38ed3028e2c7a15fc53721190a160fe91fc84a709642b2425189ba302a0c6c6b725e9051e0b1800b012607fc0a385a50b4e00440c686b71b1e09441f192ad22ae51940a0807105a2223c6724251812647dc168800b0d6e0e3469d82030bfe0afc21882870df907fe3018078831b024c2d285a7028e004435b800b0c5e034c8fb8511096e0b4469d8603040608b421b86fc828f169c2d2809307e6058c0ff83cb274a002c0ff83df01261adc044818d00160f7c04485a1197e051a0ffc5a70b4a024c00581ff22923c6400980411f4a08b635786030bfd07fe00594d70b4225dc0b185a50b1a024c1f981ff0ace123403c919b071a0bfc12e9141060e013c22584c7045a1c4c55785bd1b7e2c8a116ced9124107fe289800b29ae16844bb81ff27ee03e41e4808883ff0e2417f830505ca0acc1a2418da3ee0b44128838d0be5051e4bb80f9871a07fc18240eb862e013416940938126002c0c683e306ce094c16d80d30bda) (ReplayFast.packedGroup 6 0x2c4a0ebc02f0bca0e340178517011a024497a9095036b0c1417e83131c9e03fa0c1c485253105de01792248243422c03cd54112961eec1a883a680630d443dd402f806216942d3802f11a500c62d385a5005e1684931800b2856163401890d70bd2413c8dd4031805e16942d3801322920044090802f00f216942d3907b1e2e002c2d285a7285617a48dd801322920044427803122d23c642d092630b1a05dc46188af0ee60c120bbd1691e324e640abcb731ee501e6017891b001616942d3942b0026452400880411e32171c03c90d7232e055c00e822d28723c5c1ea93a082af00440098c8280f3246c8a485a70b4a004400980790243082c00e4079a292169c2d2801100263c642e388c30bd246ec39a800b28561684931884f108600c48b4858d060a0c0478b870f06e20c1c04191131242248c55f83d707a237cc3d682e105be3c6c85d8ae4805f00bc0908078825300d44604121801603462e3810480f3002c2d0812901a200bc4cc804305a2002c2d08129005e2664021870f001616342d08295005e2664094804301a21a9403c8121071a055c0bb86cf1232247c48b892104762ee45b58b87103230846f9803907fe3c8406f80f91d722e5c274838d04263c6c7c380df0c3e493c516830515260c2c0f38eaf08ee3c0400741778e1e50146c289cf132e246448b892104762dac6108df308023564790921b0305055e3349449125e36146498c23175a28346ac8f210e260b6c189924f017e037c91f4121801616342d0802f1332010c1c6896113ae267c52d8a6114d228cc1aa872f0e1e048448c891f175a10041ff8bb9170e206458787c9172615bc2e685cf1216029c9278a1d14be0c2c85585b08243002c2d08a5b071a163466a870e81a300bc090802f00161684094838d0b1a16940688a7514de493c3f48a1f0c2e0c4c2a78a07009e32dc4538a4881a300bc00585a10252055c2e785cd01122664021870f122e30841c6913f03ae16342d285a71e42037c17f825d0c2e0c4c2a781b5009e229c4e080d125162b3c3a58141019e05da156c04f1829084e05385cd0111060e7b588c082af00bc4cc85a1001604a402185a50b1a296c530838d0b9a4504387891f122e2c3c6108cb307f2291c92787e90c2e0c4c2a7804f21a504a62e3802e82431af43c182b4805f1694005802f0d6e048408286f50f0a180415c82af179217fc380843718d9048601785a10b1a002c0908079042604a40218157222a511c7ae8d85125e281c5d68713061603ac50f41578242168400581290086084c01780790b1a055c0c182ad0e1d0b6e67e830b141a03ac51242ada6a2246448b892104762e1c6108df30cd23c8475c82ad147a413c55242ad88022dac5cb8039170e13a414a8837055a15ac87890d908fe15ac78d921b0f8a0d6c65342ad8162037c14a8a4305be0e3482282ff01c60c4c50a4183a6a225844eb899f14c629845198a6903061c4c185830d143a03ac502418386aa246448b8bad170e20d461087c90146194c3288ca7030620dc28e82e105be0ab20c1c7f10e1213c468f824b0305055e88a802e8253084c21085a1024200bc00586cf052a16340948157137627cc5518a771536299c557856b09d22a44685892f1266324c6118df31d5e3ed42de921b08022b5a0abc02f02520e242d0815713b629cc53c8b7714dd055e005802f0252084c21081210d9e1634387838902ae13a414a8919123e245c4908bb916d62e1c40c8c211be62e5c7da8f211ff23ae416d834908020d8c54687ed1e364f4c82c94fc86c73ae45c38b6b0e5a12a4966898921e2436490d847f06b627d21a4d443224d0b6e06f8295154a2a745498f1b0802341412e82ff060a28b4183831303ce11dc6aa8a14855b0ffc57442138242002c2d0802f0416084c02182ad05a331fc7ae42ad801616342d08121005e082c1098043055a13a43878919122e2e1c6108bf1191e19a2156d35112c2275c52d8a6314c228cc5238a6906aa35ec1fc870f1232245c5d68b87106a308456987c91b224d7c31186530e120ce48068fee842700bc10581210b420a542c68213055a25f44dd8aa314ee2a6c52a8aaf0ad64dc4396889f18462e1c45e874124360d6c47442ad801600bc10585a1052a16341568965134629cc524944714f21cb4387891912422e1c6f987410b7e0d6c0d488e8855b084c005802f04161684090858d09d21c3c48c8917170e30849c093e31a163e4a109c389001600bc1058a6702af275c5318a690e1e24642548a5e82530e24094920e8243002c2d0802f0b1a082c09081ff0b9637740ab8213055a29dc557904f14810ab61019243045a0c1c1f787130477246448b8b8718423ed47ae4213946629a41aa8213060e490a0abc6b70712052c5fa8347055a44cc26f86fd00ca122c8ab4121805e082c00585a50b4216340ab812104762a4454982518e1e2e2461c423b85a209443878919122e2e1c610823b1eb90b469a88a6714c628cc52f8a1d14d20c2c1aa93788243002c2d0802f0b1a0e243d4820312ae3b3c18383130c420d1c1a7821302422a445498a0b03f715ac6c241218016168401783890f52080c767830712ae0c4c3108347069e084c128871303f624640908a7284a32954557894507aa4f5c551421394ce298c52f8a690e5a4de20fdc4e90b1a1c3c48c8917170e)) (q (ReplayFast.packedGroup 6 0x2dac09089230f5a06a471f8118865b23845dc8a970e6a13a44d789e712e22a2c41b8cd9195a0b8416f83d10f2a00243cc886d110e1014a4e8fb50d0e164c6fe43298d8e4bbc83d42dd8d9e01e4049802f00162c7c16dc387241a0a7e1b2913d1736050c0a5825d22fa073411dc28304c9084e2db87b6841b100414f417b8596192436d40b587161dfa03cc02f1c4a002c049821300f229944f789b712f229d45548a3f15424c1c39a817b151e28a418583f1157e246448f8923026e0b8416f8bb916d609fc3d680b50d7e1dfc1b8908b194e1e8457487db07a238142ea8c590ace190486580c6816b0fc449187ad124237cc48b8c21123e09fc48c88e116d604dc53a873506162afc4bc89b713de02043bf867f016a05e41688a11036233d4106908b1da23f9a106c73506e60cb4562862d10721eec84c815e816b004478c825c81030e3c7f2928326c101e6109808114ee2a8c0058a67148227cc4dd897d005e177c0498a9102f628ac1068f7109361afc86288a1016a01e41838309142608ec821874d0dc908ee17580cb23dd02d632187350d0e092465c8e2b165d01e632182cd016a13a409b8ac51bfa1ed4407807910aa215c4378c93102e09fc65681f10f763c3c02480c51ab101e68478078841b0b343218735071e1dfc33f8cb911fe242447087ad165e0b4450992210652245209bceaf16de341205ac4e90b2606a41d6885510b221bc6f98d050baa175c90d8f1b07a213ec00f82e1026e039405a417ba4ce0e3c11d4119924237cc48b8c210b263c840bd85c28103024c0178081061a0c2c106838f023208ec5134119860e002c712811904763dcc511870f218a020c48c81d317720ba466c8cad20861d343a583cb1436116426c849884772f5c1a49168841b0c1c3bf86bf2836499c17f80f113fd046652f8a1d0106074c08c40818016084c0178e2501261c4c48f8e0b041a0b6c0bc838f0efe19fc1b182dd010208ec9338a2707da283c168c0f1099108ee38989230f5a550448b8c21072a05e448c88e10e6a08ec8898e7722762cbc266909904923d4211dc38f0e26247c705926705a2288c2668ede81031c4c48b8c21072a0e3c3bf867f02f2248c3d6891f1c1624645b58373047625d45398a8d24ce289c91b90e10cb23a540d79089010108ee389891718420e543bf867f123e382c933823b14de317450f423b8e26247c705873512461eb448c88e116d62e5c1b38a2304762afa1cac039006a43bc4d143678e6a4d6459742dd8e26247c705891911c2275c4cf8a6314be0b7439a911306e644ec73b8f13076a133426a8c0686c728f451c864324ce4d02106c00b0e26248c3d6891f1032382c48c8b6b042600bc71285df0126126c35f877f06e2550410682dd069208b41688a2712ea29cc54682cd25360fb4274908b1d5e0eb41a78351141e1ef465381a906261ed43e282e903a6087c7998fc500910b46116871312461eb4aa089191772245c48f873506c6259453792c7143e020c68283d1059a09fc0ea82d086c71c4c49187ad123e382c48c8b6b09d2422c1b18a2325824a6c1f683ad069e0d4450581a906260bac05f8c8b0ad21b7c34389f486c71c4c48c8b6b12461eb48458b970e6a55045dc89170106444c6828abf21763d921a4d0c51c4a002c5eb92550232399c0ef88f101150c9e0fe927e85bb1c4c49187ad123e382c4b0899f14c6297c321808303a642ec08c8a1d059a438471c83ad211e1a1c8c6411997ae07f486a8e1706221e9c08c902d046d083638989230f5a550448b8c2112322dac5dc8a33260a25644cb8a35147a28e49b3933f1d5e422c1068cad07a242ec031859310e210147da42db8e26248c3d68917184224645b5891f2856498c78c801122d2005400991bb1e2e13a45cb8ff916e6213c46188810e6a020c889825d1d5e0b3413f81d507a20dc4168d08f15f908ee166837106e60c9c3bf83af0cfe06bc11d429f8b1e3ed2106c71312461eb404190bb12322ee432191171a0a550448b8c21123e382c5b584e921160a7c3dd8687041a2b1214fc6431cee43dc36d422d807200d46b589a2842700bc0498b1f0d7e17a40a482dd053d075e0d88a02831b0f546ae85c118b105de35f85e881f329541ea8a90803b50ac00a801328723c5c461903b0039024e005809301f200bc1c6877b0efe1adc3c740f982ee08b4017821303ae29dc005808d01224bd41c686bd0d8242540aa91b322e203e424288c9078a0b6a0bbc02f0bca00bc0c6817681f302448b380f901110ad62b384fe836b18c47d74177856a0234048802f036a05dc97a838d212a46cc8b8848511920b44387891f161e0d2454c42d18122023401782b5036a0e3497a9095236645c4464848502ee1c3c48f82d1161e2a5c1a4d2f50cfe0e3400585e107de2d5429680f50aa6493c45842d18122023401782b5036a0e3497a9095236645c4464848508a619fc0bb81550016246448f8b0f05a217841f782db96aa14b407a85530896493c02742d191c228ec39a913b151506d60eb808d012200bc5398a75244a29c4387891f161e06d457542b5805e063411682b4856f1c3c48c8b6b172e4224653827d04f233aa15ac02f071249620dac1e7071a06d2090cb9702422b1212ec2fd245a0c1211dccb91dbe192474a422d871208b415b913c845b00bc97a42138d6e) (q (ReplayFast.packedGroup 6 0x4860ce819904a62d5208cc02f0126010c0408e5521e61b1c920926916aa365c8d9927a8103004478140798086024c0178b2702423c0a021c00b00f2046404085c70085020608c8079005e020412886bb21da1ddc3c7825988ce1aec0058341159a15948b781411d0246fa12acfed29b244aa128c02f012601e40058081023207446b98fe5071e3d9a0e8c77f21721dea040c02f012601e408c8081036b1aec2338777011e06d456685650c7e1d349a98cf305dd0206005808100f200bc12a8a750126171c538870f123e2c3c931838f0efe19fc08c81550bc617840f383ef060a0bf407888130a9e121463c844725220c4450f408180f2046404081d10ee222ba0e8c079005e046404085cd03a2024c8bf41d18c6e4482040c02f0126171c0aa825500161dfc6b980811fca0e3c20f801120f61c3c48f887922e20044a15803b110a060c70e9438816b03947b881f30716074405a411980f2024c017811904170e1c87682d90bd1046603c8093005e0462072c6bb01ca1dda0e8c14904ce021c31c8bf482330e1c8768e7d257a17a4579846102921582072c467159654243a4825b0c7d01e603c802f001604640728043163e0e1c3bd878f0d6a024c7b8909d02920e2c0e8834c81cb00bc049800b00f2046453b8aaf14ce15ac0b580e514822e4c4978c931ab2324405f838f1ee21afc3dc80f904160bcc8ff420b81f20c9c09b416ba33a1dfa072c02f01ca1abc58f41198e1e04640b580791232002c90141198e1e00bc04980790416046453c816b1486094412e86b50efe0dc424d86cf154a2a742749351123224845b588e1106e37cc17082df069215a42b684e9123220dc16f82e1170e2ee44df898113ee2a4c196829f04b227843278e8c853f246447083d1053e00244468328869326fc4c089f71922486c549829f87a200243ca8887158a426412486970c59097603c809321ae0e3c12e8cfd05a2285212ec02f012601e4005820b023229e40b58a4304a2435c1c7877b0efe1bb433f8a9d02aa246448f8b6b161e0b442a7825d07962324648856727da32bc182425d953a50d45e3844684a32a9454e84e9137e26044fb8aab0f721b1c38786810936246448f89171246238458787ad0bc63ef41b1411982d6002c03c811904a229e208cc07902d604640058250826f172c4964119841601e40b5802f04ba002c09b8093005e1abc3bf838f21ae17241a4871312461eb448c8b6b1772245c48f849b06e22a9452189bf130227dc274935115262afc14f82e105be159c2b4856d06ce28b413f8f0f194e1ef44f887d907a217542808641018e3f9c16082c30dfa2b14263811886cf1dfc1c7921915950d26186830b142a28b45eb82db8b96535214fca43137e26044fb84e90e262afc48c891f122e248c16f8b6b170e1eb47578c9121160f541e88bf113e20c9c653827f145904de5528a43137e26044fb84e926a21c3c48c891f16d62e1c43c86030c0a2fc45498a2d1aba20dc09b83d504fe0b840af85010f7a007c3ec8833008a031a12ec78f0f722f64719420b80f205ac005825114d105de076924a82d701e4049802f163e0e1c3bd878f0d6a17a4090d09d0292006c3cf40e580f21e3c017877701263c1c0bb407981ca002c0498079008600bc58f83eb05b50396049802f01ca05ac0908a7521e62c5461e416b954243cc58a838f1fca4a0c00888c2824301e40728121005e024c105829f04ba0dc4005816b162a28fc0aa8979136e27bc24d808f151e34ec1968a2905ba1ddc25e9170865b1c3c48c8bb91a0a13a439a883705be0b8449187ad123e2c3c5b5830b04fe422c031888d06524ad47a54329922e30842c9811926e2135a16ec31124aa526c0ef81f51c2e40b411c425d805e023c03c870f123e2c3c69d825c853f039403c820b011e002c0498387053d082e017809304160204a4242b7963e0e1c87986c682d729948798b15071e50aa090c20b1531039603c800b012600bc36782dd01ca296c539931f14e228d43878919123e245c4918bb911c2382c58787ad15d6048424d816a8427423c94f416b94e605ec4d189db12ca1b3c53792c70c86020c1e88cb91a7241d41b141218d8e4bbc93140e5801600bc03c82dd02aa0ca4049832d093605ac1b38a3d0e1e247c587887912322dac11684e9011e1b3c5468d3b1c3a3abc528825d06e20d242f181e701ca0c1c1859231144e013492840e58e1e247c5878fbd09d224645b58eaf13d62e5c49187ad1c16422c072894b02420eb436f83a703d647c46ac834f144e02fc9b240e589d224645b58eaf172e24846f9891718422ee45d685932156486c08c8f21056e084c0728d3915d10d264f5870f09361b3c33f868d0eee0d24183830b2462289c02692552466526a12ec77f196209721b3c49b0e1e24645b58b9712461eb448f8b0f1c1623845dc8917045a13a401781550d9e1a046da8aeb1f7e3ef41f781e706c6474c367800b14724cfc69d864319b239dc0e993410796131c70b90d516e6111c1b6811d01b90d8e39a880105c20b7c7eb836282d7002c03c86cf02d50d8e39a82e105be1e54004880d110e32f4124832b253607ba196c6cf0d8e1dfc1c78fe52506004401d804111862b6c45a86c307ca0c4c2a74329805e1b3c04983290936002c5308a3b0e1e246448b8c2106590d2649187ad1232) (ReplayFast.packedGroup 6 0xdc40ce85c7249602ec1c88265262e4e241a58ea5069e2a1c54085b30ece2a222d9c93b170e33dc53e411d862a3404762860117ee159c15d85b3023a2e042d280bb2495047615d895b062a2fdca29811d06022e542da82030b8306641c845b58576256c18a856706022e541018ced0abd16ce18a8d010576256c762860117ee159c66485a50b66169c29385a31e820c022d9c567062a340415d895b1992157a2d7c92d016e42ba2d3c315131a33b48128b9504024d1c00c89768b4b2e042af85630a4e12ec1b145a194be3734531458b94f229bc9688a5b149233bc7ae45618b222f6c5a28fb48ab705ac52292c317c62e4a2aacf4500160c9a285ca39240a290a27dc9b51565136653e8a870c962a02260ca5707aa2a4a193c32714b912a66b68a0689232854516954d148512161aa874288af183c5b4418f90c621a43e28063095a4ea20b6c16d031e06ca020c53900822da2223cf59204510fe2b39124877f1cc45404041a6e6010489292391a1101069b9871b008234243a69400808314e49b987810c261c6c304843101f603f4020852d15ce036c1df9043086f500403843bf892a0f841138b1d07ca16cc6f1809119d9010680483bf180601042c184950122378c58e8390886314e48088b36885f195c4fc441f820a2a22209c22b14890ece1d984028413175c36d8d3904e6082474643f380ca48a21f5c6090e450fa682b80d90e9a410c1e2c3e30a290ed608e902518ee24b21b3ccfb0a010d8e0cf834086932d6c38743418b5e002c2da432d892e161a015c00b00550ca619382bb09fd0c9e2748a6c85bb1c3c55742bb9efe2a1a127c24f14f50ade0ef81f504790a7e16183731fcd09760e985d884b302b40ae8ae48263036c190854723ea04c2128c89716d621e445d842f109a171211cc0bf10aa36ac088423585d644d406d828f00e108ae4ad8a888417041451b41b5801628da0b5ca6b285e2a520abc0f914cd024e0498a64829b324c6ac4121802a4b5a072d1691e32055a021ce0b098e38e201dc0150022004c461401d869e092c199400b8086002c08285c7003900be1e5894c803b0074017803b11b102d63048d5a8127391c53440799ec2510201dc03b0ee2002c0178043003a023c08290e3032e2e5201dc01d005e4bba00ec00b0086256c0828093005e007403c877100760d2493040798086002c4ad8105012600bc5ec8015002602d201dc01d0076010c0058105012600bc3c2877100f2181c8fd828522be459479240798016010c0828093007600bc2e4878522ca256c00e877100f2172c072916f23c202d426284590b1604660b98966816b00443cf80b522e10396005895b0abe15749a980b528a6002c082860906cd02d6008823508d901e6005804312b600ec082802f0b92106412984b926a645c42ae801722de47844b3401d8086002c4ad8105012600bc3bd877f0f0a19fc35f8b31003900ee01780430f021dec1c780790016010c082802f15c21ae433f878117b238944ad8093003b0044009803b003a181c0c1917080f3002c021802f0f021dec0828ae1071e2cc2021c02f008601e405a80e50232002c87686bb08ce2e445668341028245bc2c59049237d046608c80e581ca002c53380b5155e15ac03c8a410086024c017812120ba39541b8814d16aa4744231816b02aa2e4c1aa927901ea0bd417c893511ee284c3d681b11f120eac18482c11456077c11c416b8242010c03c814d23a2116404782ba829b010c09080e51546002c53380b5155e15ac2068a5519122a42090c0e51546010c049802f1ee2048472a867f02d61b1c3678a91001602d40728a67155e15ac03c8a41172624cc6f9893111ca0d540bc89f31376010c0178c8924122cac52a824908a603cc2ae8565142645bc09e81b100e21714237849d15ad02d603c8093005e02d40da80b5023303940218093005e3dc42e3838f1caa03f45aa825d053d02d603c800b0086024c01780b5011e2c5482e8777064e055416e40b581ca010c049802f1ee2048472a90f30d8e03f49348b551b2e49f47d3407981ca010c049802f070e2c7c3bd80b5065200bc049804301ca02d41058078816b0e1c58f800b016a046425e84c10aba15945aa8af301ea34bc2844119963e3dc415b9269220d0396196802f0086046482e8e5501ca1ee412c834902aa002c047809322be0d8c5aa91d124f203d417a845909620944225804f029a157c8b791e10b1619ec0b9822a829b013c9a98e2d029a414c115c6fd04560bc21b1d05d1caa1ee412c8349011e12e455c4349811e105c15d845923a10cb60728119005e0e1c58f877b06531ad43c74327811e105c15d845918c5039608c802f01260c9c07281b4864f002c08c8043005e2c540478093064e0ca40aa8bbb05bb2ae425c84b118f22d54296927901ea154c16e88b0865300bc08c80430016024c1c38b1f097a13042ae8b5524f22bcc2c080f501ba1422193c1190086024c20b9279252d094600585530ed904660178043012602041c780431caa00bc08c8093010203f45aa825104bb102412e4251805e024c021825101020a7e07e810f16a909762e786371f9221da079c0f3210d09462e38119808600bc049808101fa2d541f781211caa05ac00581190cfe01e417f83070e2624646fc8b870cd105ae017804301260204090811902d5))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc40728f7306161c5c48b8b5f21fa00ec33783412a1118ee4698f7101ca3dcc185864924da1c5c48b8b5f0c75039610380e48cd349b4324c00b15ed18ee00a801300221d9c5ed858d10ee498a311c6230e4918e618f811c8c530fe455a8be08c471c9c307878a8bf329ac2b58ab28be7031427f45ed840216ba1fec3211b723b9c0c983fc8bd3135465b8f1510fa1e4c3d6890124421d84785458b89aa0f544ef89a712d2162c5e68a37017e36622daca5d150e470c6a545b3a4e62f5a2d0c37717d242447ff894b0f8a329c1a8865912a60eaa2c5c4d507aa2f342e280c5117622e46738b5f0cb2195c5f490911ffe2bb22adcc0d0e1d136e38a8b111a5912a64ef800b13f5124676c8940890b1a2448844138a8e04c44bf90b7228a124c2c443b59b9a2a0219ec4fb04ef002c26c41f7862a04720a9c06b0b1104763008ec51a020cf41da811d1d4a2a1c7dc8a891412136c51b411d8c0200fc7fa8ec51a0207dc1da81531f7214f402884a90b8e047498b84fb152a2acc52c816b148a1214497886f192638842ed411d82a6171c300803f1d8a34040fb83b51fea0cf47dc853d00a212a42c686cf0b2e16542ad8a93142a295c2608aa5279606c408e82770b16226c20987ad0921162e52193cb137e27dc96c8e3709fa380c2c5870912762b1441a82490665104e44d87ad082509de6648a4314ae26fc4fb92d9069e09dc562824905d602fc281889111be52ca13bca4306a20d4c50a81b1130227dc3dd84cf0b162f3208eca150362290c9e58a57137e26044fb85950b2e1a6c84f8ac5105a162c5e68503099e225c44d8aff0fde1eb408e820704ee0eac018c353006109de167827704e6176a2c5c7f3142a06c452193cb137e26044fb92d9017e030406281390b1613f444d87ad19920bac176834f051a47842d284908b1720e438484eb1e9a092c19d88411be6171426787bb08aa0d44415455b9a0207dc300803f076a054c2e38b2312522d7c4978c9325b23b147fa833d1f7214f402884a90ab628045188a39036238dc05f858b0eca0dc45ca8d9d204a31dc2d7458b8ec2232ca1f89350f5a0eac1d482c1061231cc50c455b9a020ed496c8601007e3fd476281f7067a16542cb81531f7214f402884a917260ddc1aa892f125224cc6498b5f107a37cc4ae84db131e282c50183d509fa140c701870909da0cd43cb833289b734040fb8601007e2e4c49a87ad125e324c1aa83771d8a0ed47fa8fb90a7a014425481b11fe60eac1608c731436288c71b80bf026d12a65358a69146628145c9837706aa3eac0d8893506121eb450e8413875607f48cf41539d8a07dc19e8153291229aa0a9cec5076a340419e92e7130600fc0fb841302023ecc2ad92e50b2e16542c88edb13b6268c7ae8a350b160f54497892906ee0d5438484ed19262d7c41e8e03066a0ccc281815305463aaa209cd011d8a0cf4973803f076a12a42c88a45172624bc649841289533fd40fb854d1a023b1419e92e7007e0ed42c68a7b146a281c7d58309143e07f45c085c70b9247fc8b34413807e34040fb833d076a16346ac80bf05da33246f382ea876b0cf40fb8d011d8a3fd401f895b1d4a14f42e391c309b22a1c39e892f10de324c52e8a4b14fa38dc1ea80bf1a4e176a19ecd0103ee180401f833d076a29a452d8fb9140a06c42df88bb170e171c2d043b58c0200fc7628d0103ee0cf41da84a914f63ee450b81b10b7e22ec5c38b93082512a6300803f1d8a34040fb833d076a12a45b58c93117624bc6bc85b31eba3ee426d45b39a0207dc4ad85ad8b8e1362254c601007e3b1468081f7067a0ed439585ad14de16cc4ad92a706520f5405f8a4905d63ecc1a78dc1095116ce8bc8a348b5b180401f8ff51d8a34040fb833d076a1cac7dc853d0b66140c2d680bf12762e1c46587408b6716cc4ad8a4b07aa29f22d9c5b307aa280c8358bf08b67282c8358fc68b5b3ee428180bf0ece0dc45ca8d9d204a253c63b90ae876b2acc53c8fb9142a06c42df85ad11710cf668081f71d8a00fc19e8fb3076a29a455984c1192222442d6cb5f1d52290c4ad8a86876b0cf47d9851703ee3b1401f83b50456156a1dacff5067a1cac2d6892916be2f6c1b88b951b3a0ed22d6c03f0b5a171c59145ad8c021cac01f8d0103ee1d041a78ec5067a145c4ad82eb0b5a032c678433d807e3b146808ff503ee16cc28b854d0b6a16fc0d88a17140a45e450085cb067a499c0fe8b8118220e142f2d1ff22d10cf62d7892d172a02fc1b8833c8b6b07dc762803f11762e1c2da8a951b9a171c55345b591722d7c45d8b870e561d045ed834f06e20ba46ce9025172a071c2d745b38a2e285453481b10b7e22f46498c231ab241e405f80df05da0bac5eb85cb124d07de0fb8ca3124a01447fa85390c021c8c6808ec5007e499c0fe8b8106e2171c2e4823f01be188498b86ef0bfe0fbc96f82531d4a2a2474884a914e622ec5c385b2891b06c450441f79fea18046808ec5007e07dc33f85c9091916ce5378dcd14f1123649c85390b9640744768905121a22142c88da683ef24e42e485cb2402123404591fa823b28545168d2b14ad00fe18a811d03ee24e49008315023a07dc49c860117ee14e465180ff060208042e4803e83ef0c5408e8ca3124a01443008bf70a723404762856724ce2e0416982d503ee) (ReplayFast.packedGroup 6 0x1e1e0828a5c880f24ec43a84d517d2101a1abc325119a29fa07bc0f706ae23c452e44cb85fe0bf44bb8017040903de265878701ee24dc27a88d90c1a23ca07bc4cb09ea1e1c957921d064224dc1ab88d90c1e41943a782d710ee123c37f86b501ee4ccc16844cb86ae23643068a4b09960d5c46c86010f0e01e44748a7f1512239c75388d11b62309c53648d186ae01e451b8a8911b218043078a2107aa13d42658a0906120c5471e8beb03a60d3c2ec88d11a8523ce2a68bc489972364300835711e2183c19387871b62132a478c787245523b60718ef491d30d5c53e48e786ee28da05ec0bd010d1ade3bc81a10eed03de00883410d6e2c9201ec0f7007923663c38d92919748bc54048c3863e0baa05cc36521820d2c05c81650c9120fe1268825107e11ca460c00b144122d6513864b144522c6204853f157522b681290dd167922ae51f8a39146217a450c48a79452286486f8a269143294c528941f214d227e1b9837506a2496a3d5c7ab1c510cb63aa832d0ea51d0e1b687429137226c54a449189223aa244dc00b14f9225e7588f54911f03547be48859c623aa2440c105150d21de3a88ed70ea521a606a8f9490c7032c7ca40cf819e021a430c4c30681217e3c5800b14b9213e2c880df1d2121363048d36908712fc0cf8010816f0c445eb9267023a0dc4558924b01da02dc50b82eb069e3eea420c7270e4a18343c540c9822a045c05480c88d571aac356801090570c6c7738e4117de3d1a406c60b1b51202e3c5872290131a2caa186d88fff1b3c79b8a2f094638e23f4cb4f1d311ee62e384428f6f1c7429747a9a2660b9428784930a211e9e1c190b48f2f023c97947718ee248d45354771863e13d420f80790edf04747d9861317ae499c0fe87a7033a078c1c890e9057a32942ff42098cb20822323c64700751db63828a83150e292c6a58a7c8e8b294c52b8a4d09a2293a2daca830b6a29f23a1cd950ea516ae2d580108e0338a455646f58afa0412042c085160a021a377c26106950df634f837d0ec91bb6a1e8aae8dcb285c3418a0e8dbf1cf455946c7a22e25b2362c5350a5e10442a9443d834223ca045c6831551020e53e8a8101062a0a044c43d0bfd021e043808b01120042359c16b258504f609e85628c2f1acc35880108a4b185c29284508d732abc6ec8ab08d4b002c54146698e4e44a474f463b80162a12319c3131dcd162e18890d11a122c72142c38d071e0a140084195809a3bdc07a8d9b032a456a2c3c76305521d9a1f2c319144d04661c7801081bb50a4532407986ca01e408c86a50d721e043c380790c6a037431983710cd202dc00b8d2f00d6033c5678b1d0ace177c1f28315088638645448a831412297453e8a4b0362162a1f2cb3d03ce0f92035c36506965254035858681bb037403c8635002e1a941b2863b0cd234bc067834b0b0e52542e38a7e8b0f01bc1438587163919a631a8079002e0d944b3806f00d6161c70d463b80f2034c020945281bb18d403c86a506ca0374319463580f2006400b86b90f0208bc3638b0522ae18bc31a8d8e8c6701e400b8365173602e4284896681bb046418a82eb01ba40aa08cc0d304c9037653f831505f22f5c17482eb1bd62c2203cc6b90f0e1a941b28079163a046418a82eb01ba34bc6ca863306950f967528a8919a62a0a132c31505d5046608c8079163a0f9413286b9163a1e1c3628679092a3f6431d86690e362fda362d3e9159d099635c8787121e1a941b2871d0e32150c174823500a207246f5866d04ca0acc11f43e58d7201e458e86410f0e1e043528365227a0d2c1b88199062a0bac11a91110cda122c24a855d224a3f642c6854312d60f9481585c903ce1b145568aa7153e29ec7af8a588d8b11143a29301127a22e46cf85e30d87283454c8d51149d0486286850f092a1b1208cc079163a0d94037812080f31ae43c086a506ca1b1c4c380791a120a0c68d407980f20724141811901ba259a35cc3650eaa1b0c35c800b0d8f15ec11746c386ca1d4c3aa8497002e046473f80711cf602e48f6411980d6046235cc3650ea61d5424b8987050e3424038807902e607244b346a586ca0c8417580d505d241544ad80cb0c920a0c0e483e51bd630442e682648c930d94324466f94ba3564536466986ca0ba417589391bd6036c324d217227918ee1b2831f243e5004175823501a6036c3368e7b029e02340cc82652279048618a823481cb3a7c3614081953e002c53f403b86d61d4a008c0110cd100562b980138ca235e2008c0130022171c83d40139e3245a4008907b19ae234c7b880e51ee60c2c009891716be00ec3988fe30cfe1d9c2c6926117b6498a009c8d30e263dc2008d1691e32335c00a80110026234c7b880e51ee60c2c324926d0e2e245c5af90fd007618ec3958733120a217c430866f24c602042c6876b0d12048433392e9163919be31d88d31ee203947b9830b0c9249b438b89171842247c58780150026004428b866f12161a949b8875b182d1a9600980150022145c337890b01ca3dcc4698f710c9249b431d830b0e2e247c587944b0e66218442f872b120a1c1448b8b5f21fa00ec4908df312322dac427884322d23c641a085910ed61a2409083050cce47543ab85671aea19f623f84fc8cdf005400880130c9249b431d873310c2217c395890511a6)) (q (ReplayFast.packedGroup 6 0x2eba105c1b504150fce49c83f322390a5e6118d9f0a3a148c2f380b311d9082e4498a35052e03dc5938a43147629141058a3912b2273c4cb8b310a8628c42c883f912221e6c34f8b411846367c29188950bcd2d06497952f1667164449e8fef15ba1f12598c29701ee2cc451b8207052e082c44980f712fe0c545fb82710997263467684ca96632864580c3190c45224e1058539052e115c105853914720a5c07b8a43147629142218a3d29ce192c58091250796175444988c716be0fbc296858d1cb92c0632585671af2369c497858d1b3e2f1c8114297948a082c51d8a3f052e290c51b8b31146a01045804b319476082c3148a31246a2c02594c5470e4d2aee4bf8104879b28c451c85c7147a192c4e789970b96172405388cb143207dc5208c970616136c1e983cd12560d7400f48cb9576232a593ca4303ba002c4a44b2596061c42590c705162f4aac64e4b11895e2c42589c4d518aa1b8c04a8b11853a1f12584c3d50cb20b2c67388ff15c518d6882928b08c218d2582c65903b23caa4e2c53d13892c0622180ba87b70f6c73784d695fb15d40628c8a95f702fc05e4aed8e2624645c38573168212046bc4015931200546538dd5213e1d92572d511289d2b761bd8d6895b71a44a824ad78b1a164477c8a34959b165c87585be88f7165c23d4acb82ba140a55dc00b26ad065618b853f03292ae62e485cb20a12ad60438512936b0fbc72b4209aa1e463a030c0610411265639b89b491af2654559476fa46a1dba194c4f5065122b697d88d68d5b1cdc61c425989a24652011c02304b1156e2c88e90877b1ab41de437d8ad6156a12bc19b04ad053e456802a82971ccc1be40d3828a4132043c0d3010d04fe09f8086828b051404340fb81f6021a066c0cd010d032e065808681ff052c04340a7814e021a00cc019029d005e00b814e81bb005c07f409394c228cc06e809294070c248374533881a14fc29949ff95062a2453f8a4b090a29b24fcc7631d524e124f3c12f142127066e28ae2937b06c450a49b5814650124cccab329222d8a4cac68914f24cec52b41418282021a0eec1dd1306290a4c3c7a7002125de0a585cd010d19262748112850705cc684857b01a60a0c324496f8e0a1cf4493c4f70ba91a9635292e0845f0c040e7913882b305640b085be825f08bc097892692d719fc60b495780a60ff24a9c0d91999253e3528aac92731d542c28e7e845f08bc06bc5a70a8e035a117c4d30d4a4b8449c889116be2ab4754822f147d25367548a3e92732a3c269812f14ca3ecc5298a7507aa3244541861d126f171c05d417786da0baa097c97f1505035e18d891d00a605dc17f812f025a46dc06b81b2845f08bc54144d38636150477b8abb082e24dc0d084d2926f253c93d852b1b2d249e0828a82921f010448748ad852618620c8c0d9032121061f28afb182d201600581b1145e0c2405d8ab3154e473c082831510921f9c3e78c19008a4e7c08b47cf8a8621021f2c5df0016473c08280bb0f9e14e42a38543272e0f945538ab3063e212446a880526191f3e18c82930c1e1c9a1f2c00b0cf230641fc869f0d3a1a4c05d91cf26d2122c103897f07ca54bc3e785e7100b079c69d88ac8f9f16444868b0f1b3e24fc3e4897513d626cc2c8890d17b61f3c4378c2319fe148c0c38af087cb1644486892f1252308c6cf8b5f0a46179c5ed80df07ca079c707462f8a72115a149c679091602ec33a89270c26089c00580bb264e2434149862f049e44942b3873d125e24c44948d9f1c162d7c49b8aa7155a2a7c4028a58926f4c9c222874529c6315454c88cd9cba2334692462fa64e18bc22287451222377c54c4927863202ec005880a852702ec99382928c5f2a9c3178aac921f1e2c77f4293952602ec0058ab309ea2434149890f25cd0a4e5558a9d26d22a948029003127a24ec49f8d9f11c2382c4048292921f02ec5558a9d00162acc9b48aa509ea24342c694d320460fbc5f0889311aa367c470890105270a4c36c84d512e523362c683ef2045218e29c86228cf302ec00580ec8b4f151c19190a4891702ec005810501db18e43048da8817702ec579836b01da078c97640ed891603b408285af0b4d191e1b5871f0e32191a2d7c3150b96398c85745a781da013c24580f7020a002c11785af119a514c5fb85a7239634bc2a685fb030615922d7c5af091603b4082800b045e0c54a2985cb215e253c69780190f2e1e7a2d7c48b01da04142d1859f00220c5410191cb0b9642ba076c48b020a02ec579836b1a36218c0f08678817702ec2458105001608bc18d800b119a03b417f8927060116967658a2e8177122c082890f002e002c1178315126e16bc05d86090b4a2da249bc00b172a2cf4493d1ab17d9246e0fe85fe921f122c08288cd8b92172c04346798b92021a31ac9c10ab918be52c8f5f153d122e07b890f0c6a15ec317875720fa4fdc2458679051e346a317c90f1fb2151c2bd863520fa4fdc46691250e9618bc882845d010e073c456490f8af618d49958fcb0a863f7c2ae88cd15ce3e741a0800b0f2e4ab42a386210e3a0bfa486c90d00164c5c03c9356921b232c03c88f692170c8c1f549058716004247bc9b9150d23c61df8a8891d32ab45598a591ac62a521d2c3a5142d23665558a151c52295a468c6bb0d7a004243bd1b3010d) (ReplayFast.packedGroup 6 0x420bcc27704a62b0c14080b30842258c320860505861724686841903ee05e2129c25305160bdc3fd83f506090bde145825301fa17ec182425385161cdc20b82f7002206640d0825285ef0a2c1b8828112c6190439b829504060e341c182af09f64b241e682f707ea1bec18087b70f110bde4b187370c0a0bdc300894485ef1cdc44087111232245c49189d9170e2d7c3d68b2317461cec24182f7164d0f361458737071a13ec964820306e216342958301060e258c39b8b9f08150a2e14080b30842258c39b82c311020a2c1b8843d24e614d42c685050bfe18044a28711122e2d7c285838d070613ec75483cc8a17163439b801116aa16a447b876709f51416320896305020a2c9398535087a1cdc10185f1179e4a4c25a86f903ee1e22145c9630e6e0a2c205c1f712890a2e4b1828105160b0e302891a851702cc39b88b511021c444908bb305860a2c29a42c381be03d477d88aa85174aec5aa84d885030b0c4b1861705022b0c39b80fd05150b0e39b89630d5e13ec22789450c2e0a0456180fd0cfe17f41808305060e0dc43f4428b96fa1362140c96303ee1cdc4b186af09f619fc4a2870f122e2d7c2fa41798e6e25140bc84fb25921c4c48b8b5f15ba1cdc4a281790e2602442e585c9051622d414082c2851717242e589630d621cdc0fe85ff097e2f5ca08825384a613620bcc73711020c342e588ab0b9253545eb40b392c6190445f80b30d621bac227817885030b5c1458281069603fc26c41798e6e0cf439b87590f1102ce2e48963117e180c05981790c2e17dc00841fb870a034a0bcc9630c06172c39b8b5b110207dc4a2840b0e2e245c5af850501a605e40fd8ac30e6e2d6c44088b5067a0b0e48c8b871646120c39d88cb12461eb448b8b5f0e6e142c75483770b3227641d382c3164d14161b88385071e0bcc46584fb1c2617fa205c73708160bfc0d081990a09069e30b8bcf0bfd02ce45f80b30626102c2fd830081670fbc45f81fb15861cdc5ad8881116a22ac22789450e2e245c4908bad16be30845d98df312a2136400584fb2592164461987c90a4614740d38eb9006a02cc27786610cbe007c03194f913c1113e0fb8962881707ec227840f08160b6c310873706c614163cf84d8889f172c22785c90079113e4b186030b962d6c32087370c2e17fc2e4820329aa5044008804f09ba112c22786fd05ae01bc8b0850520b613620fdc5cb16621cdc2088f4311561f1c29a853111da163429e81fb12892d6e3208963062210e60fe91ff0c0636745c0819d0022185c15782d302c610e437e4b558b46167c008472d9516192c54b42778e6e09da0d3ca8d0ca2194c39689e312da258c36787370f92018c653888d034e135c5c7833c834f278c4d58a8d0e6e170c0d384d9001613ec84f85f49663172407d43f5882a172c07d4109862e03d45c0407b8b221cac389891712422eb45af8df30f923bb403d8f2f166101ee2c88713090624846f98eb90e56245c5af87631842247c43c8571166201ec34c811317820fd44ba8a8d09e2148c33087bd1eee1f8408480e696631cac389891716be161c56e8b27964e2a343308af0964f194c32589f49393166c4e44ac394e6192c53748ed94c6192c52f48bf94a2192c5264881917e0c1c99388ed145a0c2c4a2811d0d4e014c078888091db22fc1839327116a0c2c4a2811d0d4e014c07888ec93bb244453740f181b2151c078493989ea23b608284d8917f22fc45a8309115522fe5168309142922ae507864b14151bae30184dd0df11b462de85bf08fa333a105c68b0da2394473441b597e61a7485841318d3a2d4a01fca37001629140988939148600fc593840722da1cf44998df3125e082c0da8fb3140228cc375853d158628d2375c78b1d7506d610586eb0b6604c45198a3114720f5420381b5148a082c37584d311562802375c1b5148a28c42038a3f026228cc01f8a350b22368c45e8c9319220f5451c440783ee082a0d9c6eb0ec2101a098c20b118a082c18a892501ae014450088ed023a00fc17582ed051a04c4304926721d231ca098ca31147e13541e58a191e2a21e445f8e28825b151c06c805301e304b40988dc701e206ca476c20b11da2774462851295af0c5417e8b3d033a46ba4eec3150a0e0bac176828d23ee28da476c20b0a2223162e585c9010d1a3e0ce80dc831f173c043403f831e28fc01f820a831f082c0da8a45118a063c2b7868e918b082c2b8868f948624dc51b43dd8a863aea0c7cb551466063c51891730415063e5aa8a33041627740c785a704161084660868311d9063e4ee8b5514661a3c26a87590d9e082c50081b1031e18244878a350b22170c45c8b5f1eaa23b20c7c4d5084225644e789971432330471c80450d222b5c462887d168a10b4598818f07b92b5e18482cd03621eb448a8c990e76211a4eecb55146613542b38901120e1e4c6f989dd140206c42e1858d0b2228d4892902307963d624eec42116aa28cc10585a70a8e014c18d8ad70b86068c6e3468f88421a3c4ee8cc111fa241c6f9820b1c8a2e7451a81b109a628024eec59509aa1d64367820b0c12169c4878a01146a06c472289dc96ab13d4a028939927228da5a2c5971ce12cc626a894b1f8a1b8c34887c5085d24e649b820a91db171c51e489581f610c2449ce5d127a308c6cf8523186a))) (q (q (ReplayFast.packedGroup 6 0x39618282ff0bf61c7407244bf8bee0d5c097867f0df61edc25f8a868f8f0a1493347b786ae1db654486fb801602ec55946eb819602f22a6c89d1aa2282208fc6fb0bee04bc33f84bf025e17dc323876d023e1bec00587b706cd047e89681fd0dd6153408f8d608f6f292c54082bb14420b3454386450f8d1db637d800b149604bc37d831b00161db450444bf95c22b7c3c0838d03421c8c00882f3097e17fa3b6c12f0bee0c6c02886eb001628841b384d50cfe0b34380890710b238e47f3932706e22b7a380c309008a06c426a8bb310f637cc08b8f151c5202fc68a46fb86ae04bc37d8d9286370c6c59446fb85161e2a375d01703fa0c6463982fd051243a2372c29315111ade04382ea8d03230451746518b96172404381368c8f04bc18a8b85121a30ac39187270a7a191c005878105764c9c34088cf15fe37cc49886508d0324340978315170a30ac39187270a7a191c0058781264e0d9c3408a63151a29446a58aa48d030aec3408a69140a297c52388490d6322ec71446818d021db454384ff0e7a02fc49982ed1be6074c3588d2d14991ac66a58e291415191e18a812f0e4e14f45c283570c8e4cf2340cb6b192622ec49786518e7a23621f2c53915ce0f94288464786ae0a2a2fbc36706ae1c040058a7f06ce0d5c380800b0d010d9e4a7835786ae1d640978e5286af02ec1ab8a8283672ee45b583670bb104be0d980bb150204bc0d980bb1dd50d5e3418a80825f17dc0d9878101760d5c75a812f1d86191c30481259502292c5108a7d024a2972323c1b301761bea1abc1b30f02191ca0786090cfe2b843c0906304a6194405d8a830cfe2b7c1c3803f0f0202ec34083568ceb18c430c4647836619fc570878120c6094c35b86750c0e0c545e285430c8e38f40f289fd01ba2cf233acae10f02418c12986190c6219463c088f28bef06cc145c0bb151106ce3db800b0d621edc0058ca903664c9c145868314a617dc53a86750baa0f5453285390ca119d60d986830bee29d43db800b120619d4113932715fe24c46bc8567224a18722fbc1b30d061edc3728a3f0bee256a372c1b30d06145c3db800b12064c9c970917a83671edc0058aa70dd632a455286090516294433a8227264e177c76e81b30ace49ac8928a730a1a16442a38ee083672a840058aa70d22289c4f589b3121a1cf44998b871be61fa43728da308f606ca3f4c90d1542352c4bf8a628f6f1edc54147c7938237823dbc6eb051618245109327121a2a1c02987b71efe15c42b7856b0e5a277c4b48a4b14fa282426a8e39061206c40228901121221bc6d587ad26c63afc06447b7859a1edc50487ab14951ede16680530e5a42044988e0b15c6292a396c32101e11bae22286eb0e02002c37d4701a63a2a7a37dca7f0d031a0454046eb888a253a145c607088a253c30384450dd60a2c55346eb8c0e111434080808d632ab498e8a9f0c0e4cf43588a888d6b256c9b746b180162ab498e8a9f052618c2328c00b01764e9a318c8c528a517f618a82768bef17c414980bb15562a840058aad151e0c54a2988c504ee2a622f8c5cf0be214ac2e685f5a3ee03fc12d8361069517c60058aad13ce28fc2f885670bea4b8444245f58b9a173c29c80fb27f62cdc25f85a316d917c62e685f10c6251949fb85430a26479c1f345f18b8e16bc2d59235088516be2e78ab48b57171c2e7800b1fbe0f9c9e6889500de26444c694668a5717342954599a9222a72299c44f0b9e0dc45bf80848a57173c04280ff0f4e158c82d801123563922292c0f5045d142e29e8a4b0e6e14e42da44e58e022962091c7370a723dfc08285410b6616bc08281f71ca5046e08d87f90abe158c25d801082370524583403b801613d40b583cb0d9e1c341a78a450a16159c579857f0f1a00ec38791ed09ca44c41438919017e0d2c5b58d590aae34bc53d8f3b063a048c08d8f3f0a661492285c00b0d9e1c341a7878d0ea914163988683227513ee3058c72889f52c42e784610af225dc2b1443f8eee1de41c48252887b2aac8258aa4883307e492782af046e078c0ef807107c203ea1fac68d0ff90cf615e9330852f195405142819516473c52689dd152909de42493d882631ad4482877a825b2ee45c385d50e7a0f2c21f40b38a8e0c6c39386a70c1e04b203dc737016625144b1807b11da04c445f85430ced01ee39b80b3128a01ec49c40b38e6e02cc19e4191863a0642059c0b30e561c3c48b8b5f2a0e24645c382811c6a102c1fa413184ee4b2439b84fb052e2514387891716be04c4205c37b1cf104c6059873704ee4b2427d891716be541c48f8b0f026224645c3828107eb548459343e58926403a153c5e7054e17821e6c31320a90a5e39b829709b10b0e6eb8740852f0a5c561807b12c61cdc005810509f614e4161862f224a144445a88810ace47dc05f82f7062a1c9447c88ab0362011408b8dab10aa22f47c785bf007e16343799023078e021a17bc53917ed0b0e14b8ac300f6041429c8641044e2fda14bc73709b21cdc161831501660fe4486807b1886002c082897f09f622ac44989b313d62a3433089110f361a7c1f28b33116a1e4c14b804510650b0e2c8833c8517002c54042538b5216aa0bcc02b0df102ce396807b84a62b0c39b827709f602cc0bc8881089e01ec4a242818cbe194454641fb83f6) (ReplayFast.packedGroup 6 0x412215c3cb0a29107ea088534883b26ec4be8ac6880b0fe444943e58be22a0a1dbc00b134d0e7e1db883686af39048728ee681a3002c054831901a2183c05b810523ee0c6c91a805105a903460058aad152a02a40688609020a15ec55986550c2615e427382930b9e47dc27a8a9f14b2159c2e683e706ae14441f28c65083a0fe465d90690cfe16340aa8e8b04b603fc5b892b901790d5e00580a90632034430481050af6141c31142c583c60bb4155c5cd010d034600580a90526034400580a9063215ec405428f81fe0d2a143c0cb014b0c3450b40a1a0860ba41778307017e0284389402b8a7e11242288411005500ee54a8aad00760a1c52c828f15662ac43878919123e24844918b6b170e382c5d98df30f5a028c5228a8905560b140528ceb0e8e1c1496481d3069e0d741ab8a6b282613fa1abc3cb13f626144e194d705d2285c17783070362361405f85c50b1a025408884792a260624037894b2a550b1638789230f5a24845d989171842247c705891917722acc2fc856f0ae215ac2b383cb14b227ec4c294d7142e3f3c289830d036229ec05f9363022e1ef43da886700960f6471c85b71f810aae64b8ab0851f00ec5568bfd15650a1e54a8ab100762ab438789211be6247c7058919170e10845598655052e2a2457185a5206a29141658cb502d60f4c14392b12592074c21089fb130a38bc50b81b109ca17ec2b385710b1a3a340db8084850f2ac401d8aad0e1e24645c38ab30842247c705865515c60b2c65a816b07a60f2c4908df3176627ec4c289c30e7e02941cf81610746159c65385fb2942144c58990b7017e06240888a1680771e34558803b0e1e24645dc828702d64d544578a88850f1e3470a8a88807700ec544422b880a3b941ec416385be200201dc03b148a1e345588aad13f626144e188af1c2a2a544658aa714d6190c3878ceb1232247c48b8bb911c22c3c9aa8287051e2b642aa82c5045606e40dd81d515d62cbc3158a2f153e19fc22984111e86058c5aa88130d8908ae27683d1130a270c1158f090012200c44382aa858b13343428e7685570f445538aad0c862ac44fd89c3213252744d8862b0d0e3d0c1238ac5142e076c1ba83ec851f0f44387891f1c1624644708b6b0c8633ac16f82e118d600242b6888720be09b40bd862b0d0a4262143c3d112461eb448f8e0b0c8633ac0e989fb130a270c05f84f915b20b7c17082ef05da1e541a7830706223ba414387ff1d410a1e49187ad175a0b1486783730d0e0924155422b9e9a200201dc78d00762a9c4258a8880771e345588a950c3e2ab41b287430ea61d5424b8071051e12dc1439135017244f41a583071c2a0dc438891131a5e248c01d831d0f5a3ba201dc325069e00ec535857b0ea904f60ba8171027a11a405e412f83ce40aa08fd51d0d3e0de46dd40a986ce02a2081c0d920aa14441f19132815302a418a81030f9e107a081c0f708860392054c357156608ac50b80a9152a040c09781f7155a195408f412f81520d5c0818a2f0456285c18481b114b2011453d8a9f07f22a2418a812f1676305c2218804825f1f944398117085602fc1e58c4082072acc53585550bf204bc08188e886af08ac50b8a59015228bc07b8aad01ca2a5465b8ea506ae29645178aad152a32dc2c6857b023e15743208fdf0c69047e52c8a2f023e1692203c70110350bde5679210825f04bc4c1422b82fe107c0bf8103051505fe029872c8153255c17b8a6b14b2285c28b8a2f13f626144e180a901ee2acc2fc8a9502d608ac04f410383ee107a054ca17061206c45358a59008a27ec4c289c3155a135454a816b196e3c5443a887d0f262ee45b587ef103a1eb44808b051eb6103c08b817f1afe040c9108f0b01520a940ea84af1e95027e18481b1008a1f9c40a885310ea22ec7ad840f022e4adc2158f150b7e02a407484ab099e1f7c3f187bb0f7e11dc152809e845703dc5598b87172608ac20342f7945e296450b80450a720bdc298902301be16340d8840f0fce36ac5dc88bd0bf603dc2df8567151244941e58ab31fbe269429594648bf7303c55642f7945e296450b804507de0bdc1e583670862037c2fbc42b10fa1fbc207c1b10612045217bc2f706cf07dc14542f78a72144405f8a2f14b2285c02282f7062a2a5430c80f7156606c418481170fce21242218aa686af034454442c98b9e1ea404382ee8517171c0724285868a0e141c18010825f256c8e140e5805e2a9c07289311c161b94517828b155a2acc3228cb9155903961428a17154e2ab4072828b1566191453589fb130a00bc4868a951b9a2a242b385710ade0a4c517812f14b2150c28683cb0baa231c5dc88df11fe2cac59782c9282e1b6422987c100c61334412888708aa001c59a832528c90a1655380e505162acc5358a951b9a159ca39418381c60384563412f9e16047e380890681cb1db439b84f50d6a2a22017c11f0bee12fc39b802f101a00bc08f85f7025e010e1428c2e805f0d5c34084bf0e6e04bc017800b1ca500be1ab8a89097e0d9c39b811f0bee04bc33f8fb3009e00bc1c3838d071e004420791fd264e0bcc49287230d5a060c3b9893100861312017c5f7023e19fc0978fb3009e191c3bc877f01ca0d8c3348543012212fc7bf864706ae15541b184b506ce1cdc08f85f71086476442f802f1501)) (q (ReplayFast.packedGroup 6 0x3b637f927105ad0376180868f05f9016659e9025071e037201cc36520720cb201bc0cb01de04aa01ac7c3077d00ce01c89bb01da264c185803300b2263a019c039137603b44c9830b006a00e44dd803700661c4448f8819043604fe0e9895281db05144d785cb0b922f5c01c89bb29aa03b201ac039137600d4076c98f061a016201ac0ed006a264c4cf8145135e245c6108109072903b601c8218806b267c01c89bb045a00e44dd830b007226ec38883b7138603b44cb873312422ecc48b8b5f06ee1d9c2c68145135e081c01a8e4101ea18cc1898f43040214d492f819300a610540658126806b00cc01a813e81db00cc4908bb3006a03b4319813f881e263a076c145135e0e0c1c28011082e49cc29a859f134d00e60768c21043a268c01a8039027d03b63f28145135e09844cd8607006600d47d98315131e103c4c9804301da01e43b74261876e270c10e89a30b2208744d18261084200d401c8523114621e475e421d828a26bc0198035007226ac10e8f29133609c44c782f713260d244cf83d50bed0d26138898f05ee264c1848145135e0874794899b006e00cc29c8bc9136e101c6bf42f7828a16cc4d74271828a134c4d7421d843a05144d78937134d087610e8261936e05140fb89ae843b1b3c1db878a80b300cc01a81b100b105be18b8af4828b05140b742198e1e26ea0a2c3b7138626ac01b8039043226dc10e86931366179c07b89bf138605144d185df11aa2c3c5c3893f04c2265c7548b930b1a269c091827117ed098607b89bf0e56177c2e785cd134e041429980ff010e15e48aa91f6843b03dc4df872b0bbe00dc01c85eb11aa2c3c49f8e030eca1d8c01f83710b1a269c0828069089e26ca10cc3b7138626ac01b84d10d122f744df8b0f00f224fc701899682df26ec01b80390691051601b80350072179c46d8829027f269c00589c30b22148a09dc141017904361888bd715720baa078c949150d02761c583471cb617340a2409b84c2096c0a2813b08be01c204cc08f050901de54180f7150901d66d18a4a809715cc756402180aa00847ed804a80ab01544f9807513be041404c89db01e2272c03b8eb9117a1e4c91a8f1e813303c44e5805513e60c6402a89f301e2272c04c80410a720d9c311409980ea01540b789f2812f0dc4933407580ea12a43ac805513e603c407689ca80eb12a407889cb00aa27cc03c89cf06ee1ccc03a85b313b501d604c809d00ee3a245ed4073827e01c202ac07300aa01d404d8099013a24844918df30f5a170c1d683710c66276c03bc591095101d602a871280e7271c07889cb0622015404b80990e2a24845d98117017e0bac02a82f680b32f0c08a40558952026404e8055021a276a02bc7310ecd0156039807500ae01dc02a805901e2272c18689c71c8207f477e830715ea07e40f386330eb2026404e8c47161e1e444f5870f124237cc2e1895d13be16342b380850b82157a086c5911796170a078c0f113e60c2c07889f3169603c44f982f7012e03c44f98f3903a6026417482ef062602fc22440f1895201cc03a805700ee015402c82191dfa03c44fb80f713de1a247df88fd16be24046cf8bdd03ce01e481289cf06e21ccc3b240f181e227bc039807500ae01dc02a805904323bf41b389fb09a2278a078c219040e04341838309138e1a9c02980f102df04144ef410d8432081c08692cf2a820d3c1aa8371139e346c81281c7040a02441598284821b21543c988171b5601cc03a805700ee015402c82191dfa026c04b80991e7208740e981e7062a2cf417680df017e04344e386a71c8205ba190c3df0a19086610c89f30642074c22842198b8e015c02c807300ea01dc02a89f50642074c10c805700ee016403a805500e62bc404d809d1e72205440b8bb9120234b44fb80f713de00bc32186dc8433015c02c807300ea01dc02a89f50642074c2e38af1043220545dc8d2d080627da10cc3070642074c103809b012e08640f385cb0b924d1c59e44518e1e247c40c830b1e71100e05d89de8643171c20189f306420bb41778307069e4b3c42b8e0b08a10c8620189f30b8e0c84228c45103ee27ba228c6cf005e3efa190c321138e02fc04b8099120236ac69443218b8e100c4f9805700ee016403a805500e62bc404d809d0642247406c811d13a6275c4f7802f0dc224044378cad13c511263898bb5138d100e1858403017e025c04c870f1242248c5d987ad022e271c5ea834f259d100e20189c7061e0bdc177440386161c4c49187ad259e0d3c18982f086cf1d6425442f7869e1c445d592ce85172acc9b484e083d3535405e40e59fc207a42f384ad0805034686485be815302a4145912d152a0d9c22480e5051602a42288771151203447ec8fdf0ac651940a185cf05ee03fa228ca8908922ab45598655153e114453d83670516034428683cb0baa233c43d8e0914b202a491a836688a30d9c224828b0152243c3098a8901a243e428644498152115c145c0a9089218e4145444995120d9c22480f701ca0fcc2a1807901a2173c2e6808704ca144c3a585aa88930d9c2a18a8901a21124072878b1b26173c2e6808721f2144a224c3670a86151c54f8ab315120344054831f00a2183c15b84490a56173404388c30a264ce4807444986ce150c52c8a9501520c7c27a8c6510822a9a1b3ca8906ce) (q (ReplayFast.packedGroup 6 0x292c31480a90f022a1c32a831f12d2151c38c8a0900a206c43d5863505822ee484d8240830b01d452e923514960c7c53e8b8307d62de45368a7f1506061454383f3150200bc3218cba830b29f4541862901520fe432a90691ace32ea03aca7d00ea28241048729149602d45bc8db114fe0614541420984122a0c112863914fd08961048a830f0a183c03a8a0914fa08945258fb914da3a9457c422584122a0c03a8a0906461a9a104c209150e01d45048a7d0caa42a42a48a4a841301d45048a7d040e1c3403b854914960f5410487810152089453f884d254e3a9460f422594fa2c2426a83d512d225543448a6d22a2150432b8251073a13f43c987051c0e26d45e9420980ea28242a48a4b0e1a01dc53e890b20e629fc0c2c95514d901d60c28a8700f200fc3868077063e29f44b48075016a1e0405482090ede292a104c1b107aa13547148bcd117622e40628ce716be195c2d04075830a2a1c03c803f0e1a01dc18f8a7f041229b470c8a4b00ea02a434482251c5101d618f820914da386452580750b1a061454380790e1a01dc3c08a7d14fe515c35d8a80841301d453f870d030a2a1c03b8a7d0a2e25547528ded149501d653f8185150e01e401f870d00ee29f4104893d00ea29b44aa8a4b281e1e0475480a880eb29fc10488bd030a2a1c3868077063e386403a42098e1a0614543807714fa0c7c4378c93041229b470c8e59149508266cf8c23192621bc4b484e9192235647908eaf168e0f4405f80c1018a038c176820903a62bba0c2c4f514fa11ec5258ba50a7a29b419386b127e62a0c3098a7f030a35b482788bd007e0e1c11441858caa06c44b48593030a22f4480892f0b8a1e84850905906ba101a0c2c65510de324c2eb81851ab1184e23d8a4b0c261f1c358c47b14962e9429e8ea50e6e470c27a8327063e36046bb447b8e6e29f44b486b115064fcc31c80a9238629fc642930b0cc211ec45e88bb1172367c5c38b5f036a1d2c2d2840b0eca1a7c17b447b990a198498581b107aa11ec6b68b9d100a140c27e80c1018a13ac0c9838f05ee0de434f81ed23921d92402c89119262d7c49785330b4a1a7c3b246b194fa0f5432a8ce70d61200e33f90928e0321643808a4a826300fc98a81310eed1c2e1c387790986521c6fb819f03361c2a35dcc290d751ffe5408a83005e191462a46bba27e1ddc35d877a82ef37a4647408d812202341a0417382e605da3fed3ab06911fee0d88309081e497408b46cb90ca0d9a155c5cf05551aee36586bb02311fd607d91388fdf2b9c89280bf2a4e10c23f4c87f03251b2e365839082a701bc0a947e783be43523e2c31d21651f06043850e8f7f281c6a88a488f7b160c33883e32a6d1eee2c68d2315090e3641c836682330e3408c4771875a145613a84e488eb1a3c1d742998a8a1452137d13d146d0006000820f8e621a24a698763127a24ec6cf88e10bc212944d64001989a357ca6d82990ee2062c1a4880f05ae221c1b387310d1226b43138001125e24c46cf8bad1c161e4438886db037e083c0f740019ce61cf40b0826f08ea086400084548ee31cc4a6842998e621a2414c893f214e3ff41508771282d0a663448e0b161e1b6c14c8790811700bc04547b7930a25c434989748f5306640b3833f139904f63d485cd02791ea609e801b029202341c28fdc84cf01ec39e413d829204f4a5f8385206d07365588b99153d04f60e681a1033e51dc09e8f9c839b023c79381a128ee05241a680d3039a3a0c0a492ad0a26067c0d082e50605022e0458aa2827b05241a3903708c2099c09e80708f470ec4043441d86020bfc0f3841c8f431a346be479d81fe158a3ccc1e103c60c4ca6a91388f2b18ec9f8477186d223fa3b6c1af03522d240c9474baa5e26240c9471d80f200fa37fca7f191e292a20ec37108391bee1ea8b390baa09ec334466385ee064a20ed2fd0bc5015602a841c830701543314033806601540c1409f80aa00cc04f420b80aa00cc10546d18066015436843f5806601541fa46e580aa00cc58846dd80aa00cc5a046b580aa00cc57240158066015400a406180aa0182018c05500611a3e019889e885f0154217402380660154011468580aa00cc69845a180aa00cc2d046818066015482f466980aa3a32323c03300aa3d2a109c0330425095602a825487ef00cc02a83f68c6b01540198ef08253015409446238066347a104c05504110e7602a8033073917ee02a8f008bef00cc02a87f48bd700cc02a894a8b8300cc4f845b1806641d22d5c0331aa9169601980551ba914ce02a80332a45139e0198055213d096602a8258826b00cc02a813489cb015442344e180aa00cc83344d38066446200fc03300aa007a267c055006616c2266c03312f5003e02a8033001d12b602a901a89530154822447780aa4082234c03300aa3eb222fc0331e99115e0198f0888a30154787444f80aa00cc764444980aa00cc798441580aa00cc76343cf806601541e7440780663a52201c03300aa3dd2004c03300110efe019879c876f00cc3ca439580661e621c7c03315d10d9e019805515890d2601980551bf90bde02a80330f890b5e01980550f4509c601980550f7d01fe019805500fd098602a87a0845b01543e0406380aa018a10ec0550f79086602a87ba83270154653414580aa3bd2095c9950e79) (ReplayFast.packedGroup 6 0x3acc7538a4482cb02fc2154131862e04bea6a8300824b013418e888f03210476116883081e31f841a440b5847a0a2411f409f8b1a3a8c7cb8a5c80f30d6c64c892a80873bbc019ca7d0086288403b8033150601e45438781059a027c54084bf0c861b6c48487430f5a02d4092832d069e245475a8a08816b01e45438033008601dc3c08bc51b26150c33a409f80861ee204ccdeb15a101e602187b900662a0c53e86550086288403c8a80806707dc53f8a7d01ee2a1c03b8785008628844b480990c1a292c05a803f01e22f1418a811d141200cc536853914ba0aec1ea8b93170e027a019c1b106120d54097856f0ae200cc42a88bd07520ebc14f90a306ea0b1c331403387f201140d883091b561e4c6cf8f81081e3ddc41982a703aa00ca097c3551726370c161892f0b1a0dc46cf896b0ef9047605a803f008602643068053149601dc07b8a8714fa1e143968db114ba0aec53683d5285902d60fb80770f0a0c9438581308133442c03b401785d60ba46f5834b013234bc0b280170032032a03cc02f197223fc18a884880ef02a403b91c300f23a9a03bc0a90e1a02d403b8a871506010c0fb8a7f02ea17f453e40b580ea29740548a7d0d9e02d454384d114fe1e2c1ee8a4b0b8e29f432a86cf15021ffc9dd88ff025a29b205ac07514ba047403c80b4823b010c51083091412151c76183e902fd02d605488e7007e010c51082cd14fa25a405a8a7f0d12047c701893f1286382c3d68cb90dc2196410940b58152239c03a8a5d0086288406b831514122494380922080eb01d405a8a8701520c54097811d0a164e9a097c315008629f453f82770f722a0205ac075015201e44158079007e1c3403b8a090086288453e8377244221445af80b514962714a1b8a7e816b0f542f4407594fa02a43868a6d1d4a01d452583d5016a01dc3149003008e29fa05aca7d09ea0aec57c80b50b6901d67528a6d0152010c53e896900ea29fc0978a8704b23fec0bac443150104be53f870d00ee1a2407b8079062a3a9c4fc90ff083901d618a8fb31412181c0548ea50e1a1c8c02c807700f2010c510803f11ce4b74754405983ee1e2a023c5c71501010e386804714ba016403b812f00ea292c02180a90632171c70c8b81150229b406f8896808701d4525812f0c12010a03ac70d00b201dc09780f7008e297403a856714fa05d43c085c7030a00bc8a84175825e16cc054804714ba1c3402c807714fa0f5475290031502171c097ca7f00b204bc5258ded00b21c3403b80a90d1205d44638b5f1c061c720bac70d00b201dc0548689008e297452580750ada29f44b4831f00f2386401f88e71d4e0c9c7528e0319a6374449d893f05be0b8470581b300c21a02097c70d00b201dc0238a5d00ea15a42b68a7d14fe081c4b484d5025e1e04054868922a219641ce886f1b3e2ce45ee81b90df504be02c870d14fa011c52e807700ea159ca2b911d150102d60fb8a7e80b3011c15d8074808f01645048e010c1e2a0c2d38a7f064604bc53e8047015218a42688a6d00822a1a023c059141238043078a8314fa169c53f8323025e41c403a85670f022a1c32a80471976315453689011b4a4492023c059141238043078a8314fa41c43c08a870caa01d42b8856f064604bc26a85a714fe15242a38567040e25a4017868d0d1602d40bb8a6d07f205d42c982f70bd61ec45718047233105de8928ae708620f0c220417589aa0fe42e183f7085a06a402387b5069102d653e8655117a21bc818405980ea159c53e870d12d2040402c8b5d149602d453f831f16f22e0c3928a8314da13541fc817501520614104867f005e1a3434583f3150e1ddc2c682250bce15340d888bd02ee21bc61184ef1a7200cc291422591aa236c6cf8bb91be624042eb846904e62b8a104ccbb1505061653e86410caa1d4454340b5816a0166080831f246a014402c86390c12499c63982af2185016618f812f020248d402880750ace29f453f822514da0fe402c90d503a6144c1e585d9118e233c59d8c2110f6179c21481e70b6e34d202cca7f020248d4028831f025e08945368209150e0fe453e896900b2183c3c282b701523a948e1808712221e6c56b869f0309016653f8101246a014418f812f044a29b41048a8714fa2a0c4ff84d50caa376c01785cd010e07d402c422594fa0c7c0978a7f246a01d42b380410c5e44945738431150e2a0c1e580db09aa195426885d5083202a4467825310f6111a104c70d00ee1e0405481758c5205d20c2c1e70dba367c2f34175a46a292a097c70d149622746fd407580ea297453e831f246a292c09780410c5e2e145438a83030a38a4504872d216e0364a398231092616240ba82f0830b22f445d886f170e2e848b190a0825f061403a8a5d246a292c18f8a6d041203dc30787850c722a1c59480a923863a9453f8a0903620fe48bc85bf1b8600fc45e834f1b3e099409785e684132a0c536818500ea297491a8a4b09aa082454380790f0200fc0548ea5092108265418a7d0caa01d452e820914fe169c5049235149625a40d886350b8e2e1c1da420980ea297491a8a4b09aa061418f8a7d12d20fe431480a90f022a1c32a90691bb6164c1fa82090e4e0894504872d01b208c470f42258caa06c43d5863505962ee45c38cff21420d7410c420994fa061403a8a5d246a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a141888e17046a074c336808288f70d3c086446986ca0432190c3210f8105165258033150a3f4c4b48a7f0dfe35ec1fc8bf309e2037c2f381e7028a0c0c1888a2088cb0c4c5cd8d2f2181116e15e809b8342130c008407384be096c04d801108b61194039444788320602220c65f043110c620684c4885b22c4193442b85ce143a12acfff05ee09521f5caff07d510660198a8508320c2c5104429987e010a20cca7d00662a1420c8a5d0e6e0aec18389690e1e246448b892117722dac5c38c211be60c345c99059141228dc21586550cbe2a0c214874123860e1c7d8863305fe16347db8a6c88530c1c1a7835d074210a403183d5111a0342215c70f12322e1c5b58bb906fa33ac4b7834f03a623ba214c4fd0a0602fc76a8f0c883300cc542841914960c1c39b8a7d0e1e246448f8b8710922c3c54085c714fe0c3450480d920aa38bc1a7828d03a627841e590b70a2629b42b391e107f21d042f38f9f238510660198a85024a0c345044417836a1ad2092c545024a32fa207cc571ab10fde1688a0887d700cc6238a8480d725a47e8806a81db1e0c83283e904a603b43bc88610f0600cc54282d1243a28242b38d8481db00cc542878320ca0fa41298a6d02321dd425a9295255e297490e856714fa361450483130e9e1be40768611183a21721f4d0f3162a046213dc96904f6064c0198a850ba613d4389891916d6115c7bf84fc830300cc0c043c38a02057c06343b58e26245c395811315da198a1c0c07f07010e762f382a70ff901ae20385c280730d9419680391ec205a40e4806a8647487400583651a7a0cb43a780391ec20c746f542ed8e7a1d044c4827d0902060a0bec3a702fa0eba16ac6bd04a502162e78084858f24846f9891716be2b32147cb3f217633aa144c0b30209004e2b7801284ef235449d88cc834b06941bd885a84a301d43c3423f872a220a0bfc5cb0b92032c09b407582fe01d20bbc609005e099c6e2807b02ed08c69c78252843730b4129821b062a16cc5ca85ed2049086e08c841724e614d203ac03300ea13d40fb810480eb13d411484f500ea256c2e3803f005e02a42b5943a82cb256c019407782fe059403b4213a26e17420b2c165020a084c2e3848a842705fc5598165020a07dc4ad93cb0b8e27b20b2c17f156608c41288165121a4b648da852b027a173437a91f70d56173c740825b0425059611f8a1502fe059453c8539137a2c04516830904ee295c144804503ce0a3c46d88dd1766207408b821b017e0c54693428f8a7205fc5808251153a2acc2f1844326d109de29c82768513059453c853902fe2c04516823f142a295c02282890b1a408c59b80df081e1fac58783ef04a205fc221828a851308fc50a816514f214e40bf8b01145a0c244de825115660a246d08766851324f44a08dab1be639943f7416584a22a740b2854302fe2acc2c88517296a08fc50a81b1051e079c4f282892782236a147cb3d204a0dc4427428984a22a740b2854302fe2acc2c8851725f22794587893f150e2f6c29593ca82cb05fc55985910a2e094454e8231047e28544c08b01145a059445c84e10cee52d20b2c23f142a05fc5808a2d0612094454e89bd1566164428b89810b7e159c13b8a57296a011427087e510e6045c0b28fa084ef19dc118427389ce064a128c1f7046109065c782f7277d08c6118853902fe4e9a118c231048228b4304817f1b5109060bf92e704622aac11f8a93040e1e2c1ee902e846305fc559823125b61d12118c421153a05fc1188539048218646de42418a722c0211fc17f12fe01da11ec9d51ff508a60bf82288463235c5554229820a01da113c1c704090896022840e8323002c1c4825f20ee18fc2448588830b20841b340698066016600581850e6e1e2c0348059032207dc2214059801602a4112803f06ee0d5402c92e321fa24ec5c38cf725c9016600581850e6e0162034c069020a171c33c40698632061439b800b0f16183c0548225007e0ddc2c68e01246a014403485cf0b9a4f3416a854b010e0dbc4b340698322002c05480690cf24b8a034c00b0152163434990fd127601a49724225801602a40c287370f1616344ad813d044a064411386e90c2e0c6c114823d063248d45b882ff097a0dc42ae9301046108f62c681850e6e002c3c5895b044a089c374831b045204f430b8315045d08a64ad813d0c4246bc2b284bd0f3d089e4ad81850e6e002c3c58225027a08a411e87190e361bc411386010a2208bc0599012847b0c544ad831b030a1cdc005878b044a08a4393823d039e037211ec58d047a157c2b294bf0912141c8aa423d8c4203fc2e491388453256c0c8813d001602a42c6860f0632380491a8b7100a208a43108d6117020bfc0e7837101fe4c04733823192523f0c97242298aca52fc25889a8844b04f42c695130d56173c335825b0b9a084e31f80ff08ce261a0c2c1851b250646539859102fe02a20c2c17f0152064435281850caa4b920c2c6a501521644752858d030a00fc0aa86090c0e287c52482cd244d061675280a90b221cdc0c2824e832305fc05485911d4a1634300860d14e205540828a6f032217f45394209808a0a7c07887fa832304f4a8985cf0d5619ac12d85cd0c7e0a3c8c893d0830b181c304895b21f22314328871f0a2105fe005803282ef32e462a8a1a82eb) (ReplayFast.packedGroup 6 0x1c4c48b8919177225a42ea80ef87a21702050c02114ba00cc542871300062a1c54480f301de11bc1eb8a5d00662a1438989191772097405040f3924237cc48c8b6b069e29741a9815d1e3628dc281866f0b1a0f548e68a4b0a7e03cc296840d002103be0108a5d00662a1438989171232000c1a7810112d2008c1ea83d1020e139410e8193168603bc27c81cb82c61702077ca4b14ba00cc5428713123e2c3c48c8b6b12d213fc6ac866f08ae06dc21680cb01de4d9479f8a2101ca29fa083c033150a09e413e8d52806f28dc13490c126ca5162011cb6b177213f428184ed018e1f6c130827904fa176a001c10100662a1452e896908323dfc389835b06ba24645b58b870e7a197c10e87d9000613f475b85028007040420c8033150a327c3898919170e1cf40838a21063a0d6c4b4835d0cbe018c446821d0fb2064c4908df316d62a0c39b83cb07aa0f4452580d1009a18440d18023036e000c06383290a7e00dc204844c80472e1c39e865f08ae20dc0118c8a820f0d6c4b4835d0cbe018c446821d0f6a00cc54284190e2624846f9891f103224645dc80c903aa09ea064cb3901a201241d1821e804300cc54281cb150e106411f80210e2224645dc80c901b2041c1a782ef03a607942ec81531a25041e06480d900662a140e58a87083200843888919170e2a24650873f0ace190426c8655197e144c5418fdf0d5218fc6f58952819300cc54281cb150e10640108a210e22248c3d68921176608fc27a8a8912d228240d88079020e34444958ee3122a159c2b8856f0c82136454182c1043a1aa43ec80c9008a292c1908ce505b5041e0e58a8700662a1420c802114421c4449187ad036201e44908df3176624645dc823f09ea25a41a7835d020e159c2b7873b043a33ac2ea886703a608c417787a307b1041e38889230f5a06c403c89211be62ecc64f8d832082171410e806309421f64446848909ad00860e58a87083213d40198a8512d2085c53f84471232247c4908b87161e2ecc6f98021193e373439e874120b2197c1a7835d043a064c03187d9020e223408b8a090362361406485c501a2128421282a70d46178208bc0d926c900860e58a8700662a1422389230f5a24846f98bb3040e08fc20c85670ae215bc12b83cb0462144c05f80d9141206c408b80790041095e22389191772175432a866104ad08c601984210796144ca5080bf01b208c40438a0901be0f1c0d881170a6a109c5fc425792d215c42b78219105e111c49187ad12322ee410384190baa176439d81d31b9638bc246423f8396173c26c8a87083200cc5428a89088e374c48c89210ace2ee45c38bb30baa028c1e58a370a2608c406f83871b5d072e0198a8503960c2c1868a2114120fac12b41cb80662a14544929515061c4448c891f1242248c5dc8e0b176637cc3d68235146e08fc1888257141206c40e582e921aa0d3c1188c010751072e0198a8503a6072c0f185d9010634241e582db8b9a2ad212bc95301b2074c0f185d91a12344a11fc033150a25a4510823f1412254c06c831328a108fe16681b107da3b8c1a7868f0dc6345c2e24235808e4a541b28ad1161a08d46f590c12222027412b4235846a162a118c0bf01b2341c504422b847e115210bc047151106462e785cd0c7a12ec25c841f069506060c582f682b34a8c504412f887e1dcc129825f032241dc5b3404782b228dc1c38033150a0b6c118812f150e10643898917184229b42c6804714ba0aec7908d8501be13245044047808e056451b8033150a0b6c0978a8708321c4c48c8b8714fa33dc26d834f03a63a0c9058b0c82b31314097c159025e00cc54282f305b608c4536858d0bbe03b4541926703020bf41828a210b8e246448b89210626037c1b18a7d15022ee46108bb31412383428f8523044a126c6c29113255613bc115415980662a1417982db0b1a25a40fe8a21042e0c4c50481b102b203b45418181059a0fb449089231be61eb423a85c282b3085c1898a09036207f451081e7025e0bcc39b82db0b1a25a42588a8303020b3448f8921124620646f987ad14063e6c1d78cc302b21392258c7831719085e0fe812f00662a1417982db046229b42c682ff01be38343288a5c825f00cc54282f305b616341b880ed0b8e2a0c2e58181123e248c40c87ad097a2824189812f03ce07f4510929b059a0d3c28d8216825f172409742f380662a141798a2103fa0c3425f42f380660c2c54242db80662a1416d81fd14420c2c16d81fd1442079c2588a3700662a142688e2515060b340c0891f124612d440c87ad0efe085c1b882f303a632ac94d44d180662a145ba84b1146e2e1c54385ad01450b6e2588a3705b62a0c71284c5950e29f420c8355030224645c38cf7008d0b6e0198a8505b60c2c1868a21097f28242e485cb02610b6e0c085c90b8e12c451b89230f5a12d43bf8371097a282418982db060112f60198a850d9e06c491083a914420d3c70b81d3010512d649187ad123e382c0198a8512d219fc35f86c10232004493382d11442282476f83ed0d1e3b8a258c98b070e2c7c72f86bf002212c418281970b962b52258c033150a2c7c4c586bf00221abc54183871cbe2a0433f81fd040228847ee819705fe0c1c38b891f1c1632e43218a7c8923061c0c58f20891703f429a4489808a032211ac3650066)) (q (ReplayFast.packedGroup 6 0x14d4462810e828b34bc15f911081df0bac17f8d2f032e444200bc0210816000c504806b0ece1d945d180ef002e2a1a077c1b100662a14186802112d21c4c5d38f791242248c1ad8df30f5a0eb414e809f8a66027664a82fa802f06c40198a85061a1cdc389892112462ecc6f987ad075a0ea414e86e504ea20b4422888906be017c0ae81610b8a1b544e884d680070274189806b146e000c1b283cd002d000e04e8a2100662a1453e83f112322e1c5dc8313150e000c06c8ab7125a173c540409d862604040108033150a29f404e8a8708321c4c48c891f122e2e1c5878b5f1842102c00184f5024a027c3b383710c6636740a28a6c8007000c543409d94fa0c4c0358a3700421d64019836510d20bac1e680bf14ba0cb43c6923b0ace010c48c8b6b0a0619bc1ea81951495000e15d80030e8101ae0108033150a01ac185830d144228240218759123e245c5878b5f1d52163475280f51c8214d45eb81e707de179c53f4083a08621a421b407386ee134c1d187f3043209ac7c6406b80662a1401080730e26245c5af8ea91c06248c3d689211be601ac163891914ba0ddc4b48a7d010606c46a183ad06a20d4c372819307ae3254673408380421d640198a850e26245c5af8ea91d4a163450480f51c82020c189809d14fe03b6100892d1716032a04ec3130eb23a9407a85df045d020e72081e701ea00cc5428bd714fe2fec66e407380d600cc542802109ea1c4c48b82c716be3aa453e809f122e2d7c7548e0312461eb41bb89690362350c1d6835106a61b94820819280d700cc542802106ee2e7c0198a8500ce0d4c1a8837712d2165c2dc87131232245c4918bb916be1eb470183ad0dca064c9558a7c80cf0ddc5a7911b1d5100860108a7c806f00cc542830d0e2e248c3d689211be6247c70581b100662a144b483ed1dc60dc434785c310063b7a010c067004200cc5428037141233f44908df312322e1c1868a89150e0aec5c98c9f1ada099c51b8a830b1a2292033c02114ba00cc5428037141233f449187ad124237cc5d9891f161e06c41868a8912d2019c1a7836520860ebc1d48a3708de0a6c1b88375008e29fc0398a831dc60b2c510831105fe0bf406f81e70222179c03580c508ed01ce076858d21e5019e39b802100662a1401b8a0919fa248c3d689211be624645b581b1061a2a244b480670c82087c64c8d3d0eae2a0c2b386431c5236142e28a811496163426386d7075e0eb43478371146e13941378347013a097c72d815d11a2004403984310cdd019e0108a5d00662a1401b8a0919fa248c3d689211766247c7058919177206c41868a8912d2019c541808303a6330c17780bf0222037c2ea83d707a203bc19384e909ee36142c6809503121b142ce8a7f116e1e8416b40ef906e322c0de80b10ada007c3344083806646e2033c033150a1e0c90e832d19d23d8201bc033150a008452e8a89006e020c387837d1232247c4918a871c161eb40338a3706ca08c4077831d144205f45418783064505f60198a8512d20b3465c8e3925360ebc0be82a906e206bc1378407048607643e840ef806603bc542423180662a1418380ef99d20ba2033c037004229740198a8501060df4543870f12461eb448b8c21123e2c3c705891916d62ee45448969008e03cc53f8a830baa33ac40487a119360f5c1e881d31496333405f8067061628840ca80ef14da19bc0b188370ada19a417082cb076e1b8c1b385bb09220eaa033c96900662a140108a5d006e020c38789191772245c49187ad06fa2a1c544804714fe33ac0e98ccd017e17541e883d7123e382c0798a830f422c3c404831316d608c438482df05c231ac03383b70ada064c1b382cb02f908c6544804714fe0c4c0108a5d00662a14387891f161e246455f883714da03bc29240839512020c10fc64108de197c32b8a871506410c69e40839512008452e803700662a14387891912461eb4041821f064e13b4384883512d208c41d48b3f0eda0cd451b83870c6508c61b88632843f020c0108033150a297438789230f5a245c610891f161e24645b5803702322a2210bc21d0d021f641e1411980662a147578969008e0c4c53f821714da390431981e706e204645cc83a9074e2cfc24d81a9035e0a743314217808e29fc0198a851d5e25a45a38107042e0dc417f82fd01be079c79088031731085e1d38b3f2116064c17b90cf053a2e62083c1a909220ea2079c3e90b1a03b2041c02100662a1452e870f12461eb44908df3122e308448f8b0f12322dac01b8101151225a4183841906162a1c510804714fe020c0778eaf09fa13fc41b83d507a22c2c0568a4b06ca065451b8a6d02c6019c90d8b47076e1f544448367018e0dcc0d785c507561b5c06840ef864e390407a81e703f24a4c050cabd0a69020e5448033150a10645438307004229743878919106a2ee448b864112d2159c2b68b1d1a7e28dc541842f0fe2019c27b845718961762033c1b302c603ba01bc033150a008452e834f00062a1c01b830b1442385c9b281d303be02fc3878d5d19d6032c48c8a4b0c8210b45b582b50ead00de0108003150e0d3c0198a85151202842b387570eaa1e0c079835104f200dc033808281e700cc5428a87069e159c3ab8641004229742b4856d0e2624645dc891712d213940c980f3124e058a079c033150a) (ReplayFast.packedGroup 6 0xdec1d4403587961262019c03f148100b60548ab080331a1c6be400380062a0c0168a7c800700d400c8091150e000c3c187c3243a00e4465402d808e28240198a8500862884185871312461eb401a802d01222a1c01b8ee3146e0d3c04c90c0808f00cc5428043144200d400c8a5d06161c4c49187ad122e308448f8b0f12322dac01680030e0a0c4c66682eb03a60d3c08c8cea808700d40168033150a006452e8091150e000c3838969008e43541888a7f03a60bac53e83650e1e27841eb8a371196246448f892307a21f0c5dc8b0f0f062a0c577804306e20cc41ba82ff05fa037c0f385e3038a04d41fa404380662a1401a804714fe006452e802d14fa1c3c0018091150e43540e9831105d60d9446587c30f062a0c49187ad124237cc48b8c21123e382c6ae8a4b069e33ac3f3896901720c34504819514da083406983ab0dae170c02185c481a7068c73685cd29a902e60198a85006a006452e802d14fa1c3c49187ad122e308448f8b0f12322dac18882eb069e43540e98ceb00061c1408c848d075100d6001870500662a1400c8a5d01222a1c0ba88f1151200d43c68667163a159c016836505d60c1c389891916d613f449187ad124237cc6458eb312d20c441898a21141206c40628d850b8a1d7c23c8fe70a2a0ea2016c033003229740488a8700061c1405f802d151205d447880350f1a199c58e8567085213fa04fc3011aca44e2016c0bf00662a1404f8a09061a06c467e89211766044406f89230f5a00b42b38091150e000c05c831116e60bfc0fa8371070e0ea4465834f1812173406740b9817e00cc542809f14120c340d8801919fa24845d9811101be34bc023802d0ace02445438a21045e0b943aa8b0d0f0628dc01b8a82813f011c53f80bf005a00cc542801914ba024454380030e0a25a4079831315061c3c48f89171c162c3c610809f045e29f406f80f514da2d1c0218f20813f00cc5428003008e29fc00c8a5d01222a1c0798a830e1e245c610891f161e382c05f870518b20c4c016896914fa0f54525819514da2d1c021851f01be2dcc17f81f5070e032c2e688ca808715b42b485b70b2617ac37186e10cb211441fa402d80662a1400c8a5d00061c146b7401981222a1c0018019005a08d4081402d8032024454380d31a12000c0ba88f10506096c05c401981222a1c0698d0904d2160c8218a7d0b0a159c001870500662a144b48043151205d44788035218214248aa825b0f1a0bac0e981e3033200641838a210d56171c38891f914fe246448f8917124211ac5dc8819161e30846f981910bae00b45368ea5013d010e0488a870006010c11a88ca808702445438043046a28da021c61f01222a1c94a8a8301a6160c8218d0901de29b40218a09006e2ea4510404380662a14069856701222a1c94a8043124237cc90d891f1032382c54187591a1209a42c1904314fa25a43e28a21061604bc1e585110a8a292c1e98da31e1640d42c7820b0ba63ccc342412f80662a140978a7c81df00cc5428a7d01de282485b83cb025f04fc4f040ef81222a1c94a8a8301a6160c8218d09006e28840f182ee81a70244543800300662a140778a6d2546282418681b10e2624644918bb90f5a04bc289850f079614dc53e80d300a22c743ab817511960d3c2ea825d252a171c1d78a8314fe185416086d3059a06b4510412f81222a1c097800281df0244543800301de04be06d810306ca302411a88f082070aac46540ef81222a1c00185130796034c58e910502ea232c1f192951496171c541804316a229fa069ca7d0c822c0c021409181de29fc00189490e6e470c4dc84190e0a00cc542896901a6024433f86a911a22a0c3c7838b0e221dec48c891f122e2484491858d05aa3a0c5c38e0b161e30846f987ad14da0d3c3a3865d225e027a048c0d30006252439b91c3137200cc5428091071607442c68d8507ed034e00189b90e6e159c15d8739088e24642e68bb9031e29f468985d48123000c39b91c3129200cc048878f1bdd024600189490e6e470c4dc8033150a051452e809115ee0e243bf858d0682361409781588123000c4dc85cd0e6e470c04880d30b1a094c536800300662a146c28a0901de111c4908df3122e30844dc85cf12921cdc38285bf03461bfc2a28cbf1b9e040c0a981e5059105f610c8d32828b05f40a2801082fb10640198a850e2624846f98919170e2dac00187051916252439b91c3137225a41c4877f0b9e29f42e6858d20b23abc0538fd11b0a33e410e414580061c140198a8508321c4c48c8b6b09fa24846f9891718422e1c64586cf01de29fc39b91c31292126c0a28a6d163e16342de8c8f08fe3f046ab905907b505160018737238625242d48b1e81df000c39b80472385034e001873723862c7c4a4409f8b7a147424f86d080d71e44010c1ef037e001c65e40178b8e172c2e480d301f6497c182400380662a140018a09061a2d340018a09036200cc542830d004225a45af840b002e0de40358a870e2624644908923175a2e1c6f987ad178201e417b809f011f1f247cd819280d72d7c00b8371000601ac51b8b9b011e18841b8806b146e2e6c1378365000603bc18283111cd60acc1028145118a34ba047c01706e201ac51b8b9b04de0d9400180ef0622023c0a2cdeb2181023e1b28d2f2222023c74180fd028a))) (q (q (ReplayFast.packedGroup 6 0xbc2b580fe820b00bc3b3837101ae25f40c9835b01ff370c0d88633142500ae0178e350b8e2a6a011c02f14ce15ac06b897d0c3e1b3c49e893b128221bc40b8b871be6000c39e87411ada16fc2de864106b6284c0d183a1098e11f42e782190306008c3d9888b0ba60f2c0ab80c903fe173429f802b14561c0c06582331d0d03be0178aaf14ce15ac05c802d12fa002c30f86cf14ee1e5427480d722f200cc00180f306b603bc23781930b8e2a6c61280f7127a24ec12c8c93170e0bb487840f78816161c17b40f389d215ac3a08dc3125e24a40d881a91926308c5af811309fe147c7b58587025103be017856b12fa0d6ca5883710ece158449e8941192637cc878847f0b7a108c24f817c81cf05f471340d786ba06bc6e140d3a0b22b047c8403d87fe00f47de40cd8a2632fc1f340bb81ce0ffc1df87e28153143c289853720d9010602092a2807b0a9c351400b807a23dc0059316813f0f2c673409b8d46024e16b88fa807b000c00581dd007a173404f4065805e0b7201ec5cd0016077401e834706961bbc12d811b00ee01940494077834206742b291a501790196017800b03ba00f41a5825b0dde046c8fb8567068e1fe4382872b005a00ec5358a950d9e1c3c702891912420f541eb8b6b170e37cc27f9059017e02f40ce80110936119c1e08d56807b00bc03b800b03ba00f4395913308c2173c3ce8065091e1e2401d85c702f100f60178aaf01360c3450a85cf007a1baa04dc02f00162abc0ee8705226611848e385cf0f3a29a42b385650126322c0cf8afa807b002c0ee85cf0f4e00f4008809305c501de31b8565005e002c0ee809b0cfe1c142c684c30b9e1e742b391f708b60d341a3825f069e2d5435c8363017a02fc03b872b14d60a1c645409ba06e0af404d85648127173400581dd0126027e2e780fe8127173c01785cd0ace2abc0498467172215942c68d85142a07a406680768127002c4c381dc80ef00bc5348aaf14f202fc207407592ee2e42034c4fd09fe0314340405986c22ffa020d0b70926045c71792a12266478a01fcc13000500be069804100ea046401f8075005e03dc317825100ed00fe0208059007e02e40548069012603dc03b807b22f5024e020811900e901a60348ea3017601da03ac0b9005e010406b80ef00ee01d404f80a9062a01644868069281a24ec4a187ad284a2124140407581de01dc03a8041005e016404980b90f164db407780b90f1600bc02c83150006364c265815481df010407740d780060104017800b020a02ec18a87ce808300bc1148041246a1ee204cc57b0005010601780d701320104221409980b200fc06b83f30f0202a439980f701a600bc2e6813f13f225046f986c3005e035c3dc80d301ee0fcc3c08059007e02a4399831f0b9a04fc4fc8145128237cc02886890246507c669841d01e6079c2b380dd204a1f041628087007a1e5c8de8719056202620a2c0f707c904fe2c68ea3279a063c83e41238d1227e449e8941200e37cc3df40d7817201dc091806901ae016401f872f01a600bc05487b916f2093c4fc87451282000c6f985f1090a1b0a091c0d7005e2e0c77f831f013e186206bc02f01721e2c18a80d7028a027a06bc059007e01dc05c80a900d21e2c06980510f720c5406b893b170e183c15b8b930ace1734043851304ca4ce41f340d780b23aa401f40d3805e2aec001402f827e00bc02c803f00ee01d4069812314b601a406b81f714ea1efc45d8b87052e29ba091c0d3029e182402983fd024618c410d412381a607dc0a7831500ee01d402c803f0e5e1e2c5e28b83024629942e38176829f3ee40fb83151b262e1410d878a81a7271403b8075005e296c1ee81f701a500be0fb80030a2e171c00580a900b200fc05d9327005e01dc8c29324828b0104431413f8b8e03ba096c8af0005027e07b807700ea014c02c803f025a28740828a471efe2e4c4978dab07fa0c5404f8a0501be0892096c0f700ee014c209812d144a283404081b10612016401f8ff31f5621542b38dab0fdd04b607b80530826016418a8b830f0a02a4096885304ee110ca12412d8152016401f83770152014c20980770886016401f872f00f604b45118a0b265e2a3209ec1c9047504d60c2824c825f02e401641198526000a081c57d000503ce2de85bf09aa075a077c0bb0005034e3c580b98016000a059d03f0005026628785130a864422048c0ff000501660b2800300b2173429585cf0be9016618a80030176059400587cf00b2000c0b28091170a2e0c87c912523ee02641e385ef0fea1bcc0a7409982ca000c09e8c7120460e0ca3b4091800602ec03b8069121a059400580a9027a02442e585c901fe02641b8838311a6416c2b38f7b04cd0266a2e8fdc812301640018165027a08bc048837105fa073c2e891af063602cc0a74091800602ec03b800b050201a403d80a926021c84463834f1be90166001816500b2431c8fb405981220dc40b292350632000c04c8b85001602a409e8b710636014405c8b812602231c05d807700b2126c27a905b067e01ec70b81d301a6175c5378a8b080a2a32069cc19149a29447a989730bb502e617c8621016a530204cc60f0c12053a048cc110632000c0b2813d185e378c17f8fdd01fe0f1c1498c7105121882023c5cd27f1010e19f80bc8073513453040378352) (ReplayFast.packedGroup 6 0x24f487e802d023601dc0178ecd0b2a165c398883711aa209c471837906ce2084101824d037e1e42101c36710721cc43168cbd077234920bbc2a3023605e401687310c9e193409f817701de06242748827117a24f456e8f1b04e61d8a0bbc175003a00cc15184f50c820162099c37103f5016658e85cb04ca095c2e48071012207cc02c80cb157207240bb40ed8e62102c2738764803b0a8c08d817902ea193c3268641003a00b42ca8597058a046c398813f06ee03b403b802f21fa24f449d88271e4620d447084ed02660924125805482670ccc65e83530fd103b627a82dc803b190408d864d0c9e05d40bc82a3058a007417185b309ea00b41bb83250e6219040a280ed010a0c242e585c901f605dc0e4820306020b6c2b38757069e0b946a180bd10a604cc7b742db9ada0b6c45c42ed84060be4676817681db0c4c31982831c8203d467680ec85c700b407784e906ee1cc4413893d033d0b6e5af819e803b05d408d864f02f200b415186410c9a0b140178077005a1cc409f8ecd1cba13b4275893d1276250461188351be60b8c1bb80851ada3b042b381930eae00741c742c582360b6c087c02d005e0b7c19282e10e12380c49e89411286324c6118d9f1be61eb4162858d0312165c2ca82ed05763bdc31985350a7e1e5c08742ed810a0bb4179c56d0be50bb603b813f0326009c323838f0a0254741d880bf028a1f9c2e842c5805a00bc03b811b0e6204fc17180851ada3b042b38193004e1d5c1c78501069e0ec405f8d430ba21f9c16242e3805a0c4c20e82bb81be03d415d42db85be0b8427a802d05b624ec4a089431be61eb416e817f005a0b7c1708709010a3c6c6b680270ace1d5c1a78d43060e06ca16ec58d03120b662e585c905b10b6e1bb87311d52380c2058ba30b1a062434d80550762172c16cc17f01f605da16ac7532086095c3a842bb9e9e03ba151c175015605e4151864101321d5c15d82d305aa144c15e81d10006066ca2f42d5805a00cc1bb811b00ee43f44a187ad005e0d3c39882c9058e143416a82750b1a12ec16c853b0a4e02146a1830708390b662c6802d06ee046c03b90fd12861eb4077808d047a1b3407f8545010a06c46a183ab17a20c2416084c7028a184437e42d582e24d4c8b5819923890b4e46282be859307449ee8002858f363c464945504e90afe01680990eae0d3c08d8513057a000c0b3916b057d0b161848144857f0614019837700ae250c3d68bd702fe194404283071a850af624391048577026458e423d823601dc017823c8573084c1d441fb802e172c93785c9047e07ea0d1cc1701de178c0f381a2856f0d941e64213835e06a433140c18182009a0b9c3110eae385c175817303be078c6848212856b06c450842b18ace1d3458542ab881a14d2151c11b0232190c03a429b94e6190c537417f8b96172418994d5170205fa149d0cf25650a2634a8b52850f172c18082fd23fe06742e48ab900224d1c175838308720a1c3389338850f0c442e3843923be01c433d836d02190a0e72082b90c6501862c8806080b7017402d428186220b12119c00b0465035e2b880d684f7232c9ed427780de386a000c6450001000e2b1800284eb157c00141418282000a137c463000509ae2bc800284cb1604001425f8aae000a0a1c143000505260a4800284b3117400142578afe000a129c5a3000509462338002847f167c001423b88b2000a11ac4610005018634485f680b7016c03040e5800e0392119c999020908c639b88ac8453232ca064225801610f210fc00b0dbd086e32593d68417425c0824205a0da0ef20ffc30f18cd07de1898356804f009c3404025804a19a20f9c06f22a9020e189808281d7184407541e98b0640520eecc5b027d0766918811a83af2d6409f40b5809a182c05a41d18aba000a0e6c60b170202d416985e483932d5400141c58aca000a078c70f07f2245c6108ad31eda1a7434f80f0816b07f427d80b521d236720d6c5350966318420d41a381ea0c5c18041a1888a046403b811b00ea397439894df165d067e3998766832f036c054402f805e3da20c8c02f039906260178794830b00bc3dd4179805e18ea01dc02f007505de01786c480ab00bc02a4157805e055a07cc02f01f105d6017894482cb00bca9c4159805e3c720aac02f2941054e0179342829f00bc9b34145805e28aa09fc02f12f904ee017878c824700bc2a7411b805e2a8a08cc02f155104160178aae81ff00bc52a40fd805e1542077c02f14ed033e0178552815700bc5334085805e284a03bc02f153501d60178a90805700bc30d4023805e002c05c8789155e299c0778023005a000c2cb85950b1a15ac4be802b125e24a449a8c93107a1eb403a8a410dda0ddc1aa808502662e442b2855f00ee11848b781b700e205440558367052a1a7c14e801115360e9c18380fd188902ae3f9845f027202ac27f4085805e290419a83370e120b8416f82a309fa01541e88a9080ef15945bd855f08c245bc03880cf01f604ea03ac0850b9e45bc4bb856508c252c48998b910ff22dec03b8010805700bc05c802d000616340778aaf14ce15ac4be800b17261d04019835b010a173c8b78a91244614cc14a807500220b640a481f300ed008e0178a670ad602e401691790066008c3b38371005603dc082846f01fe0d3c891800281ff)) (q (ReplayFast.packedGroup 6 0x504054825f1196048401f871312461eb44908df31766245c5af891f161e246447085170d9e11bc1a784f50e6e01cc1b88277051a285c5228a59154e02040d8837506e60a241d782f704e2082441688a911660b3c2ce805d0aee3612146c8cb06f60de41bb93c51402138c0d88bc100fe2094a0c94030f22080c0df8b3484ef410c3388583118a49bc28981c9057a074212fc6710b0608d42e785cd03a203ec12981c906464e447a440739232245c4908923106a2d7c5d987ad12a20e9c1d4807303ff06c450b4073a1d606c40d78073140102a604c904306ca03f42c180a904ee143a0a0c099208604ec2c1832d23ce48a2097caad06ee28fa054c28d0a1d026604c80b903fe02e404c80a9053200fc09087550eae097c28785130276190437886e707960f7c21982ef03a60adc0a18141038e17fc388812f19d6245c54693cf26222a2a15bc0031b1e09d214cc0990651097e12f8bb70ead08ee11d8b1c851b0b24163850c8153026405441ff8eae199c09d83f2815302e405441e5836207fa054c7550eae3ea40544197a1be28d2097cc97152902a61938512807f048405483f3007e0d3c1b2874d025e02e482183f30e9a061404281e901de0d94019834f005a0ddc39993e117b5061606c8298825f02e4019802d06ee1ccc09780ef17b6250c3d68d43010a254c06c80330e662f6c49e886f00ea144c1e5825c825f00b495185cd031e144c0428fdf1a86061499b403f817202a41f9813b0cce00fa054c099003a046c05480d9056e0f347e6904301de0a6407f812f02323d7c0bf8076825f4a5433882bf005902a605480850242065c1b2812f00660d3c0458d4310a22d7c18a8768832f02e412f80a9810a046c0909295005a1cc40cb80a9069e0d94821803303d20ddc6a186f701dd02a60cb807508424a5401686cf010a06c408d813f0eae19cc5db815101b60bbc1758311028a07946f5801b036e02a4077818905a60a3401942d39d5224f449f8941184609fc6f98f9b0b86064c0be862319e90a360a1834a832f046c94a802d010a06c40908197069e0d9482180330ce20ddc42d82d300ed065e07f819701de03f414693e9176d0a3694a802d047a2c7416941978eae19cc5db80db032e0bbc175801b128d09de11a82c883f302e409d41f58b9a063c177412181720482098c1df04ed0486098828d05ce07d40f4812103f253a2191c6ab23f10b9e090813129d20a342c1806d06ca162c11dc3230ea907d6183812102620a342c181f505ce0dc417f806d22d60b2411d836304e90b9e1868a01142e314450341f583ea03f42874131851a160c183895301b20f3417381df0a260f84a6a80bd02da049c111813086670c2c50f8b2d14310cc61858a2e85330f8c14c42e792a603641839450851b04841839043079a0bac17480db00e2078ca74412182420b9c0a28309010a254c06c83cd0a8a0a348218d0907890cb63aa8b1906ca0b22173c307024202e49818d09197e07d406d807103d2037404382590f7a0b2409d8b1a83eb0bac9a58512824302e409040dd83ea0372090c307024203bc0fc81450ca208bc18480f5010907e604c830725420144196836520860b9c28987e71fbe0f8407d81d1060207e40e442e785ce0b2413b8259010d0cb618382eb06531d543ab832781b60c8e5db813a84ef07d46f18301046e067415783908243145c183827701b20214184814501b2026407e81551fbe0b2400190d102422c7213bc0990a2e00b407f830705d609dc289836520863f7c24a800303a2066c430808d1a9e0afe15f823c8643026465f813b02aa48a424a8358863f062c4d0431b92ea1b3c59f85fa86333f8402a431581321d642c6813b05231d443aa829103a209d458c92ca861f09440e842fd8c56189c34c845485f7173c2e686b685f317342e7809085eb488c5608cfe85c71c3c5ab8c5485b708d40e842d58cfe353a162c1c903a10a8e48b8b5f123e382c48c88e1177213d421086830e6239346af858d03162b2497286430baa1414597809520520a84365425f82761d520bbc92f127a05da125c0ef03124afa09ac2a1026905e602280d082ef169487e417584ca0b6a0b4c0910005053609d82d4803b007403a40f796be044c07b413d88a6074200ec64102361934327817502f20a8c00e8177049600cc016864b163a0b1409e90c1017e190458e85670e1213d4398895f127a43f45ed807700b203ba09ec3070ace00cc1b284f5023600b409f813d02d20c4c04281a303620bd412f80910b920f1c03b853521fa216c077893d09ca05740a6416982d2078416d42c5803a00cc0ba8641163a046c0bc82a302ee092c162802c85b7095c038413d86961fe409e42c586ca159c27a8731161622445af90fd0ece0b7403b424b80660dc41258b1d06ca0c4c89e82e91bd609ce12b808284970dc427a803303470d9489e8b9b1a5e0bac17783111bd505de0ba801d00660a8c27a864102ee092c27480ef03460dc43198365227a05cc6f584651c79068e151824b09d613b408d8179005a00740bb8077005e1cc4327813f21fa24f449d8d9f11c2068c0a28fe10bc617841ca8823110640cc31684a51979068e151824b09d203bc0bc802d02ee00bc03b8273032a068c07f427382ee05d400e80330c820d940b9424b82f200b40bb8077003a046c398864f104e) (q (ReplayFast.packedGroup 6 0xfc53187311d521d9c0998a32829b1c3c01f8a5b0e62245c5af8ea917b605d45194055829e053400c86cf007e05b402a816f151a1c3c48b8b5f1c0639341048a3882df16542cb814f007e16340a6816d0e6e0064367805502de0dc41bb83790ebe0254319807f05ae28ec51e8a0110222094443870f061a246448f8b9917722384587802104063cb4819416f830a25d454b870f1bf2246448f89171242248c1f78bb9161e2d7c5d987ad0a6a0284701876501be076450791f11642044414783a9018a13920a3c07f042620c414640558b2e16542c687b7239e1d8402a8a970d3e1c3c1b3891f12462c3c3d680a103b2051c14784508143390407a81e70141051e38789230f5a0a3c4908df312322dac16b888d141e47c482083a901a2051c57840558d261a6c273836700aa0c341858a0d258a03d40b781ff0a6905b65318a6129260dc41bb80951465053e09d814d8b2e16542c88a7314de1cc40a692e30d261c3c6fc8919123e245c5dc88e1161e2d7c2f190fd2a0e380c256807f0406208441c881120663cb4010414d807e164452d8a6f0032053c9ef8b610b220534186817f140d05362cb84e70b2a1a6c1b383770b2225940a6414f807e1644537816d0e26053c48b8b5f1c9a05d61b8817182fe068a0b6c469240d053e2ca85970d36139c1b387610b22259401f8a5b0032053636780558e262464490892317722dac6f987ad111234140a184510326015410984d70752051e1ea8aca8287193c85d85d6827700fc2c682d880b3172c02c8365176e050c73d412fa43a4abc0ba411584ae0b6a076c37b06f209da00cc019027604b202ac21308a21712029cb9712c90066029811b003201dc01d87310116007401f80ab023201d481d820f00aa145c076893d127621bc6cf88e10baa36d44d683b310da042e41c909881db00fc01d80530032015408d808b0e6253147018061844600ca02ac075023601dc00e811901de06247fd92d3034237fc801893b128206fc1658df301d9006601d80530236022c00e803f023201d4030893d127624fc4a0886f1c1637cc39888e10c4a189c05585d50bae05ec00c86d907a206ec24e85c90b96029c02a80270b2e3c6a076c731015603bc0c484e9112e3c6c41b80b1004d0186029803f0076022c030803305ba1da2030c053023200ec08d8f5501de022c01f822305ba1daa029c70f122e2d7c48c88e1007603b4222803f1c0604bc0298061021628f2030c03f007603b409780530a2e111448b8b5f12322ee4602891f161e018408a8a970bc6079c0a38e4103b1051e0a3870500a6245c5af806102760d9415287430476125c2b38071191602fc25b4147807603b4029891716be088ca624115922e2d7c48f8b0f1c1624643988e4d1abe05ec2058adb21060d9c16b883908a221c484284d5022a2a2c6da83bb0766381208ac8e11772045466c406181da00fc111901880a700fc01d80ed025e24645dc8c05124237cc48b8b5f123e382c5d68445053201847268f5500a607a41cc86da80c329cc5468a970b223c6c0304053888a245c5af8e03123e2c3c705891911c22ee43988e6102f63d5497292e303d2178c69c8052825f111448b8b5f1c062a8451f8a991ff639341048a7481db03b40a6410b9196420c34190a7025e380c1b8830d0c662802076cc4d007e042c32080ed007605c414d813b0e1e00fc0a3830d0616229c0a7810903b1053e341825902d9051e49187ad12322384465908308162b6c1b38d950c8204bc4ba8a8d278a28f43b3858d0522125c673807107ae09a401882b8825f232c2058adb06ce20e434190a71c064f3c0a78115a1321412076c03b0536232c550812f147e1c3c48b8b5f08161d9c3b280ed0b1a20b434d8a8f12f22464490892317722ecc3d68147082214b429a853f01be284415a830d1a860eb4146811506a60d4410a844e82e336340b8429b989a065e01d827b05363d540cb429b8d4a2532085c13b054a00fc6ca83650536125c03884b70b96042c2e480ca854b0d943a940f78b221cc432780f703250a6e1b2823a853300ec01f8a6314ca3fdc52d4135863e0e04154813482a319045db85d502a2009a146c3ad18360ea213bc36705ee08642178d0284bf12042418c90838307040f742599c0602d45004223807e08261b8809483ff0f1c2e841e9853629d20c2cc4d1c99024e04986a082e33134a72416d922e2d7c48c8bb911421a0c85393cf195a539204ac6330345014e6af90a70d0602540c58052828f051c532410b821634bc73d4141903e064a09ac2a50321005e2e580170b920e0c1c280fb24ca14d2093c23505f2000a05ac317016904860b8816701c3144c7ef8002815311b40e84099856e144a029c135165d00fe05c80992086160c01f92a306d60d94054803f0626254c04c90430b064a8c0c280d906da0d9419085130ce20af415b81d102da45ac0468ced024e0c0c111805281530fcc09d866d0b0608d40e88003011a066c3558d4e807f02e401f405d837a009201fc099208601740f483e30b060d941a7803f0242144c05f82e5059208d412c8087036e172c389891f122e24840548b0f16be2ecc1b889510282285c5228a7b01020dcc85581b10222037c07083030952390a0a0c37727be08a2054c91712462d7c3d683a923e207fc9d7822880bb02641b2904306d6) (ReplayFast.packedGroup 6 0x6dc27281cb0526084a06ac3250a2e24645dc8a6b152a34144908df31e36247c58788e1130a031c0d481b1142e030c5178f2d256a064c17b881f10d61a540728df9049a129431640c792322ee45358a951a0a24846f98f1b12461eb44c281a0812b24645dc803f14d62a5454f8d05124237cc78d8b6b122e26142aa8a7b106e38340588095148a04a40b181a901c6073c10b4095953e00fc5358c3307fe383405889171842083448c8bb9152a34144908df31e36248c3d6891f161e20644c280190e6e0c9404a8a17018628bc796816d099d025607180f6803f0064034803f007229ac4908df31e36246441a8b6b17722a5455389851a0a025402c8a45003e285c7a18a5902d6357464d86410c9e064c13087f10fb603542768457018e312c7f4850281ab2dac41b82e10785007e04a8059148a24645dc8a6b154e2a5468289211be63c6c49187ad106a261408081b11ada159c06a84eb09da13dc4f085d51986007c32081930b621d5c3f8834f1895035602c8a4512322ee45358aa7152a341448b883702c60b8405b814f145e0dc4796807302a2351a04ac919177229ac5538a951a0a24846f98f1b12461eb45b58917130a155453d88371c1a30cc0588133148a0b7c05b8a2f1e5a064c10b85c101c60a7c1fd82f680d300e4553816f00d2232c00c803f012a0cc418680c3142d02565358a950e0a063439a891917722a7c682858d123e2c3c4c286cf012a285c0618a2f1e5a4ad406a80a114f503564908df3122e30842c9820d05ae0d9c109888d08a2034204ac919177229ac54a8a9f1a0a248c3d6891f161e2dac4c2873703620bcc04a81cf09ca086453d829308063eea034c039154e05bc0c28a9f0b1a247c5878069061a0352034c039154e05bc0c28a9f0b1a247c58780d500722a9c0b78185007e006403481e9148a1c2428b8919177229ac54a8a9f1a0a248c3d689211be62ecc48f8b0f175a26140d881cf030228bc95a81b70ada0d4c7ad80c50b8a0ebc1d487cb04220854266832f0f9a117a0dbc4ed09d6247c58789191772064c00f886b08ae2ce40724181807e00e45538a9502de2a7c0d881cf0202061400c806903d229140978919177229ac682858d12461eb44908df3123e2c3c4c286cf040e06dc2b683530b8a0a4c6e583a90942060441641b7840e064c1168457106206dc6e585d1069e0f240b9874903a107a654f858d123e2c3c01f809501ab028450b40c386ca0c749b2923b05d2035412b80c2812b24645dc8a6b152a34142c689230f5a24845d98b6b130a06c404a81a1070a0e0c2b680c50022140c088816b01be0aaa0e7c9230f5a24645dc81a283971394116928680d304bc48c8bb914d62a9c54a8a9f1a0a163449187ad123e2c3c5b58917130a20dc0508a1703620bcc0d08a4505c20b7c0f48311145e3cb40c9815100d2072c2b383b104ea1d5c2e8836d039e1ea49f241e985be0b844708b6b056206cc0e8802708a6193c123862a83431cdc192809506e206820d1c64f1a89061648c803f14d62a5454f89850aaa29ec41b8593025203de522803f14d6245c6108a9f041a24645b580190e6e04bc0c28331061a03dc50b4129922e30841068919106e247c58788e116d62ee417082df034635ac153839d02520d9c796845100d1068e1ff84a9072a092434b88831979061648c8bb9152a2a7c68289230f5a245c610891f161e2dac4c28135051e422c272819305260bda0b7c039007e00640b78705119602dc198817180b229ec099ca6b152a24645b58eaf130a04cc0b8416f8b1a00e45538019007e02dc19882d91232155453d88370b1e164c48c8bb914d62a5405b8d05145e05bc0b8c17f142d05be49187ad12322dac48f8a6b152a26140998a4505c20b7c13f829f00d215b4323413392461eb448c8b6b0e6e0c940b883712116015207bc31d056248ea02ac1b10ee23eea01cc70f01ee015448b8b5f00722a3472e8a8a807324645dc803f00aa03dc09980190d9e245c5af822900722a5c0c28b2102de25d44908df31e363aa449187ad123e2c3c39b8223012a0e0c0e480a103b247c40d0c28f09ca0ea20c2c16f122e2d7c02a80f70452088c3b3416f807e0064367805501ee246448b8b5f124237cc099822900722a5c8058c2118a629cc274820d26e22dac757814d01be3c6c75489230f5a247c587816f0ed6178c1b881e703460c4c181416f952e006439b875d02de0c1c18581d9247609cc962416f841a25d41478af102db1394083414d881620dc12080b10b8606c40944039924237cc48b8b5f1232015c1b8809516be1cc43b186991cba25c420585871e3630845b58bb914e200e4274814c8267298c7888a6081ef1c3c02a80f7151a00fc48b8b5f1d52015c0ba8a3881ef1c3c02a8133122e2d7c75480f702da28f400b81c9070649ba0b6c055007e015c1b8814f85b249bc0e440f792322dac02a80f714e613a47578917184200fc62980df16be09ec4908df31e36248c3d68bb900321cdc5eb817106ca289c1b88383070a0c2c18d80111936175c52881d3198a47fa07bc91916d624846f98f1b122e2d7c7548bb9007e1cc402b876308160dc4273805324ce05c450c8a35260a3abc07b89130325053641b8eaf016203dc0948c9b036209042e1413380aa00fc531814d026624f45d68cfd07e228140848a1c8267))))) (q (q (q (ReplayFast.packedGroup 6 0x248c3d68a9f051e01645228061123e2c3c48c8b6b130a199c30f86cf0e6e163403481910bc20fbc25580b1012a030c0f581ed00ad02562c685930b9a518453d40698b1a04b438789230f5a2a7c30f85cd012a159c13282570e9a01c4034829d075a06c450b83130f320ba2034c4af0e1e247c5878985018e1a8c2c988f514f6086407b9041142d00d600c800f00b200fc03493cf00b20ddc51986670b8e28ec3878919123e245c5878c2101820c1c185830d1432280404180f704ae08d498293df1f1606cc26f803481830ddc02c85c714761c3c4908df3122e2d7c48f8b0f06f60de41b8866701823c6c06a875d173217840f380df220a02c411a808d01cb1aac0cd8002811b441411a806f0b9a353c2e788770119037e38789211be63c6c2b3953f0185035602c8667036a2ef433f85cd0186441404a806f046a353c8fc85cf011a0acc43b40c38ace099412b9545018d03061b8876127be2e640f380938b9e030c1824069812601a400c800f01820c2c18680d50e660c1c007812d0bbe00643338c4f0b1a173404a826504ae1d3403882e903c61e64a7440d580b2199c50c8a010e1e020c48f891700de08d40598b0f16be163407b876b011a0b52060c0590cce1cdc3898919123e245c4918b6b106a2c3c5af87ad01821ccc754909100c2052c5d18bdb0b1a0d9c04a85cd0fe6159c132825700e209a4063896d14de173c07d80a70a6a04e41e783ef05be0cec0df85e6818f0bdc3ea871312322dac5dc81d70892064c58b90411d6d030649187ad124237cc48b8b5f123e2c3c48c8bb91472256414780c11642031c805876b1e361a7427282b8818f16343ad93df0bc20fbc2e785350187173407d40c192461eb4147895912422ecc48b8b5f123e2c3c3b38ba308162f6ca8393df05ee0d9c1a485cd01ee11443f085cf1402029c0d8904101d20ea4088815d0325024e00c800f00b2199c36785c714761ccc049830b061a289450680830166163462740b384ae02c6333809481271ccc30f8713122e248c5af87ad1d52380c5d190910b1a4b8c0498095053a095c2e783ad0362283404181f6812b045488240698032003c02c8667007e297c51985c714c21ccc4b0870f123e245c4918c4f161e2d7c3d6858d0b2a16442cb950714b60d9c08a910501ee159c502830d1a864104018405985f2016412b812680b31e9c909834706960e1412d801100e2094413280b280af015c757805880c306bc1a983a880b300942fd8cea80af115c2d888eb19d627841eb866480ab16542cb8146807303940ea8d5c803f15a433e400f803e00fc00e811b00ea00e403b802d005e015c05587090496003c14181c900b1003e00f802d02361cc400c803f003a00e401780770156015c384824b00aa24ec470862508a6189c4a08df3127a367c437812f00ea13b427580850362018478d8d6d1f36003c27b85db037609b42d8406189da13ac01780770b1a16542cb81d10e9a1d240b981452a3a0c6202cc0f51dee14d429f83ef230603fa02bc03f003e00b40558019003a046c03a803900ee00bc0268731025e015449e893b1926209c470862508a6015c042831305060ac41624057803e00b408d8731003200fc00e8039005e02ac03a8077009a015449d88e10c4a114c49e88270c4e070c1218c931d5e21bc179805703a208fc02c803305c2091c0a8810e80b30d9414240578ace099412b84fd09fe01c413480c080ab00b470180611c990136398813f01de062412582211ff63094058893d1276324c61188e11d5e3ed4313862507fe070c1154039803e00fc055803909d203bc00c801d00ea02ac16c814f0b9608fc12985c902fe2f3c30b80fb010a2dcc0a2804d01fe03e40678c9b0a62233c1f7887b1f41013630184110bfd00e600f8019007e007408d805500ae00b43988075015604fc367803900b2172c49e893b127e25044a1803310de324c41388e11be61eb47578f1b05b2053c02685c903920bb404280fb052a0c045b98307028a350c13f8c9b065616ac34c862680af03bc0168075007e02ac00c8039127a21bc6118f4f1f6a037c1f78bd7193603fc301817f02460ab202ac01f02760622026cf43193603fa01ccea900ae05d4019401f8e1e01a448f8b0f007e00e45358aa70032009c00f870511961cd40268a9f00aa29ec06381b10251015654a8a9f12322dac75789211be63c6c49187ad122e308448f8b0f1772261439b820d00aa285c0618a2f1e5a4ad40c984e5020e0bda02ac91718422a7c1068a9512322dac75789211be63c6c49187ad130a04d402a404d807e00e40348027003e1c1446581710031009e48b8c21123e2c3c48c803f14d62a5400c830706620c3450b80b701062a7c07b855514f606cc7da83cb02d60fbc308804d208d007e01f803914d601a448f8b0f152a2a9c4c28019003e2a7c04a80d5148a009c0948919177234144908df31e3620d40d88d6d039e159c27b81930baa27843f884570c82351c62540278a2e247c58789171232261441b816305c2009c094ca1701ef0284071c2830391009e48c8bb91a0a24846f98f1b12461eb45d981b11ada073c2b38193045a054401387dd100e1d5c4f081db069e0ebc1d4821506ea1fea06ac51712322ee45358a951a0a24846f98f1b12461eb448f8b0f130a1b3c39b832501aa0a2464d818d0c9e) (ReplayFast.packedGroup 6 0xc4a7b807312322e1c09580e98cbe19844908df3122e2d7c48f8b0f1a3a06d40a6812b035a14cc3684073948a092c7c2403184c653c2015c02b028e0474061811501ca1c4448c891f122e248c5dc8b0f16be1eb40da805921220d9c0398035025a350c01892ab208101ce08a80c30e22245c5af9091123e2c3c48c88e1040e02f4035402b81d21c4448c8bad123e2c3c48b8b5f124237cc01a81671f0a2e1c051848300f6159c1aa8291005601cc1b883770b9e173401d80fb0b5e081486d4167977230145c38a3b148a28e450080592a2254bc13882650362023e29982f7011d00d601a895281d3081c3888919170e067c051807b017b0c442e685cf031e0bec07d8281017a059c074429186aa14dc38882271232159c5c3850f1f9e028c1ef818f00f5067e0018a3b12b2291451c86cf0129054e05c815282e7163409e40f18b360dfc0cf4057839e041c08e810f00ae03c20a6cb871fe24244034400d870a003209ecb8711c2038c06a85670279017e02f80aa802f072400b401f84e22dac08381cf042a05cc9b8801f02990a360818070806f040c13580708017002c01b414d80160532039c00b00e50a2e00582fc8513002c627400380061562011c0030045035e00580d68043002c010408f8016023a120c00b048101e6005807884cf002c13341638016058a142c00b1ba509fe005839e84f7000c145412b801604aa13bc00b234d0896001822484e7002c16141b5801606d2138c00b1c6909b600589c8823f002c08f42698006478a132c00b08150966005950684af000c481425180061662127c00b1a21092e00185f88493002c56e424780162b6a122c00b0c9108ee00183a48467000c1194239800626f200ac00b0029087e001821e8457002c56c422980061d12113c00b1941088e00585868443002c2ad42178006130210ac003261d084e001824e8417000c1054211800630ea107c00329210826001824483ff002c2e041ed80061fb20f5c00b229507a6001865a83b7002c61341d7801627620e7c00325cd072e001861c8387000c9b44065800601920a9c00302a506ce0019308835f000ca2341ad800650120d4c003264d06860058bbc8337000c9b741918006510a0c6c00b2635061e005934c830b000c992418180064f2a0bac003267105ce001907882e3002c55f416f80162622089c00b022505b60058ba682d7002c495415d80162e8a0adc00b10010566005883682a3002c5ed414f80162f020a4c00b16c9051e00189808277002c3b1413980161d9209ac00b066904ce0018aa4825f002c3b3410580060412096c003142904a60018a688247000c555411d80062a7208ac0031565043e0018a56820f000c53c40f380160ce2074c00306dd03960018a9281c7002c39e40df8016189a06ac00b0c490346005873e819f000c51640c38006290a060c00b1cba4b4c49d903306d102ee33084408167002c32f856f1ba502c61358126814f072404dc251038901ae001800b153a06d41a4880f05ae221c552936900d502560058711122e2d7c48f8b0f00b22464a888bb9170e023449187ad012a43ac1bd89d9023a0a3204ac00b036a0164034807f06ba20c40ad8ca0811b002c330873f04f2175a041c00315261b3c5529309044a14146af90a70542129c239818b071901be2e3807a80db040c01340698016105a02fc003001600b4082818901e603ba02cc00b0d3e505202bc00b0b36313c0c38d7a807f002c389891718422d7c4e483b48017000c00540378b2a1a645de40358506089c720402783920c3c13a81490021006651c8a33193628c2007cd5f0a0a163409e4009964a2a3a001c0b9004e00640078059006600b433386cf007e171c01b8307006a017c036846f04ae08d40048115000607248b5939105fd00261bb819f128237cc49e80770e6602ac09f80ef02b213a42b08c27184a0b8416f83ff0012223426b8b450b8606c40344035831200d482191050b9e09942e6807117521fd201bc0270032003c2e3802d00b200cc1bb8667007e015c0cf89430f5a017c12b8757069e350c01b80850166038c034c19f127a308c03b8733015604fc077815909d2158428f82e105be02ea02fc027005a006400785c700b200cc1bb819f128237cc49e8c23007e02ac3339043220a159c1328d6d00e202145d482bb062608ba02bc5c700ee016401983770e66199c2c681890b2a16442cb8035208644142e782650b9a03ec03880a70a5e14d40d683ef175207dc04280cf036210ec6a6867f0d3e09c43f180e90dfa0b049c68239075900d62c68114804f00d401f8a6b001e2a5438789211be6247c587801900b229142e38a9f004e015c1b8837506e6017c78d80690ace037c06185bd09461782034c667220a02c411a80e50cce441411a806f00b202346a782b323f1017e02c8a4506e60dd454a870f124237cc48f8b0f12322ee454f861f0d9e1cdc2c680b10ace099412b807104d201a42f084ab095a0bdc061883b1112017c0d7866519360342034c4af0135009e01a8019001e1c3c198830d004e285c2c680b30105015e0968a6b152a1c3c49187ad124237cc48f8b0f12322dac5dc8a9f00b22914030828f00ae01a42b3874d1ada285c18980f705d61f5c53d4069952a2614333861f0d9e1cdc882846f046a17ec2ea83cb2a6e05aa02bca950e1e)) (q (ReplayFast.packedGroup 6 0x6c028c0d906260f34496834f0b9e014204dc49d02f902260598985049629ac10f9059044e05bc05d81930f66222c06485d303aa115c70240878062099c9358ab72599019e38789191772301448b8b5f123e2c3c5c38a1d14be019c5308265023e2264059808700d1020606c8545197e1444081826b07be01c42ee81e1012207ca00dc01b01021c3c48f8b0f022a04040bf805701ee0472040c12502520454367817f032a04740e7870f0512246448b892106f22d7c6108df3003d014603d80f28037006c18e800300c21c3c48c891f16d62c3c02880b70d6603dc040405180621c3c48c8b8704ce4b3442481ec8063000c17c87a700620142043c53301ad018606c83cd0fce44cc058826b0a260adc1f080908037049421082070d9e065405780eb00360404387891917722dac5c38c0500c229ec54a824b0aaa087c13b866102b23564025821d015a33e2030c70f12322ee4602891f161e2e1c5d6803100a2099c0f692cd0ae606440d7808d289605da028c00305f20d1c1b88385051200442c6809a80631c3c48c8b8700060d3c899824f0462159c093401b92c229ac52f8a5b14c21c3c2c880951232245c49082892a222d7c6f9839b06f60de412085c2800702e4001401981e6458c6754009869e03ca001c009060e033400194e9066200f400c801b00ce00c402880cb240e13a438781dd1232245c5c38b5f18420914136825480a3000c004830b1431006e1858a288033002400d800380c2002400180cd060e030c0fe926717ae06741c882af010e014411b801903a6171c10540878012000c06680c324ce2f5c3cb833d03fa171c922829a80c300240018307014a0334061926717ae02241b88797033a018406e91af010e0a2486a82eb0b8e16340ba82690151030e186823a800705fc00140198e1e24642e380188007030c066800300761c3c1bb8919123e245c1448b87161e2d7c2c6818d019a02840f441098e1e24645dc8a991c762a2a07dc22914b103ce3878b8901a103360188009019a03a40bf94e881d31814057926717ae1e5c0ce81a702fe46c2066c03100120c1c2d994e901973b9c141879719da03d45c580ca80cf0c2c50e403d8616033a018c00900620cc401e83330011006ea7483cd12a609a40ba80d9060e24b400d80cc807b0024a7481f7050618cc00d879719da4432018c031022a0604079803100120c3407d812c8063019c084870f12322e1c0188c7529ee1c3c48c8b8702562dac01e80e88213019c00480fb061a28043d28a0481f70654141863301ea07241c88535033227a40e240678012019c061830d142e28045968a06818704941e6895302ea09a40f1812100e1019e00480bd00f601040ec830d141a285ca348a00801302e4004406186222f5c08485c900a204c407d402b8822094c24540098012030c08a810d021e1c4448b8b5f12461eb448c8bb9030200ac08a815d01ca051c13280610b8e04cc0a18d1900cd04360868009022a030c0158713122e2d7c754858d05b2073a086c009022a0604015811524ea03ce0e7828881471a6c09c406783261054086403f84c21fda009c4e9007d002605c80670012004c5ba801980f62ee45c380d106aa0062009c06700f60024009871302d624645dc8b8704ce47042b385d507960552009c06700f6145c07982850ace4a8c033807b00120a143888919170e03440b08c3117721b1c4908bb3122e2d7c0518a45146228e450c8a012a5e0994009804503261f743fd410d89ce04e2079c02b00ce01ec23d816a819718cc7208201179e032c9a4400981720022033c5c70055002600480670e2224645c381eb29ee04ac32a81ca81130c4430588c51b3a43545eb81fd0b8e04343cb86c9033a0734134808908550026033802b0e22246448b8b8716be07ac2b385c700f6014c0cd8c31032e00ac7e782a307960022078c4111e861462063c23f1e6902be0fe8311050d019e05c80670056171c3898919170e1ab2033c02b0d9e108493a87131232245c4908b8716be2ecc6f980af00ce25442e38b2300f603446188161014629149ef8a392a5e06142b782230d3216aa057c12501b20c4c09b4073998e2812033c02b24ea1c4c4908bb312a2245c5af8919170e285c5008a0b140e03c48d492231fe2171c742819309ce283a015c0b90055014e3888b89030d00f60298960805700ac01e80c3022a1c4448b8b5f039e3aa201ec02b00ce2a7c4c28a7b148a2a541aa87111f0a246448f891717722e1c5878c2125560a5c0518cf7011a01cc2aa8a6b02c615d45a380bb032623d401e81fe80e7019c522802b152a2a7c388891917722e1c04680a31f0a4aac49187ad122e308448f8b0f106a159c1aa8a7b130a3fc485580bb03261f7c0398f8902da285c7b68cbf07f22962039c7f106e6100c1b38401168e179c29187090c4602bc039406780ce2a2c51c896d279e05243888f851232245c49180f3170e2d7c3d680a321fa2cfc241818280cf031c51d835500ce3e12063c711122e2d7c48f8b0f12322ee45c3808d180a053406340f386ee075a063c711122e2d7c48f8b0f12322ee45c3808d180a00ac51a824900d20d742b8822680e706fc079402b805601cc0a3811d0186045407281290e1e245c4918b5f0f5a052c848827106ce0604030828f08a2031a039c02b0e2224645dc8b87180a) (ReplayFast.packedGroup 6 0x426406a40258796000c28b8025296e011413287fa804b180c015841101e2185c2ff81fb09ba2f3a003c16100f61b1c0f6824b259a34b413c92ab0326009443f800703760a2a00dc01500f6002400b94e9050a159c00080030033172c46285c90122026200bc001002a01ec23d80f2802b171c00040138006006c0084005918a172c2e48091006d000605c8001002601ec002800929d21c5448b8b5f12322ee414280172556092c000800929d21c5448c8bb9180a245c5af891f161e2eb403d80f306b60a140f6806701120642002c003002601ec0008009064a13d4a748715050a03cc48c89170ace05845dc8b8716be30141ad80170baa175c955801507960874116815510ce006421081d507b200143e9827e802f01ec5458a95151a4bc40b98e5c802b145c079835b001253a438a89211766245c5af891f161e24645dc81610ace13d42ea8057255601241e585370432144c3ef80bf002a285c0f28a58802b00241328069141a293c02287fa8027002400980010e1e246448b892112462eb45dc8b8716be37cc3d68c0529d2002411d803b0362099403c814f002a09641238a98802b0274047401380020024a74871112322ee460289211be6245c610891f161e20645c38b6b0026005c00a8a6b145e2a5454f8a1714f6092c9618d8702de083490d904102e20f4405684ce802f000400494e90e2224645dc8c05124237cc5c3851700261b3c00a8a6b145e2a5454f8a170496034c6c181b1208205bc0db85c50f5e12840be40158062004e0018001002302c417c9133069637ac0fa400d81620be489987f90696009c12d828c800302e400b82070012004c03d800d0d9e021c06180010e22014c1428d5306ba0d6c48c89170ae600945dc8b87037a25bc0ad400d802601ec00b82070012003438780f31232247c48b8bad17722e1c4708b0f16be3014133804302c215cc1ad8063110e004405980150baa0f4467581d9051606ec01240118aaa004454a4015802601ec00b800d01e6081c387891917723014021835b170e099c2b9891716be247c5878bad016602a404a824900290046675805d04550036009807b002e00240018311001a35c4008870f01e624641a78b8704ce159c0e481d104ea09bc697809103be0bc2009c0170012011c0258213018608242b582090e1e24645c38b6b04ee13a45dc8c05122e2d7c48f8b0f01c6093c646825f04fa092408985a5002601443488e988097081c00b8009008e1c3c48c8bb9180a1b3c02189211be6245c610891f161e2e1c5b580310aaa2a5454f8a1714f602941258afd20b2012c3d78b4701cd010e0048a0514d6297c0218a60808f000c17c803d862200343d380a70021005e05c801680330a14068816109ea002404685d50bae015c10e802501fa219c003842107b1005e0238017007a0c443878019122e2a2c54a8a8d16be4b9472e4047807a03cc1a7804186220bea00bc0b9007a005c020806500032a3c5458a9500022a3200bc017008d0196188801880af0a1438885671232027c2864049970e03440b08bb90bae0234955802504c213cc0de8158808f000c01e83111ae2072438780191232226c54692f10279005e00b8002807b00f432a804714de1c3c48b8b5f0172195454586cf0685011e03d80418082000a01ec0b90079010e186809480830c442e780470b9a0bec17f818f008500f603d82070012006c54c8a8f191a030c4bc80948037000c004843501620be48998071068e036c0818520802f10d405882f9226601c43fc806c8013002407280570036048c08080b9022a005c0838041025208540328919123e245c0898bb911c2382c40c8b0f16be020c123824906921ed440780a1007a033c10882cd041e07c464d80488143081c2e380570012006c128811d0bc633ac0dc81ee808302e40048041016d005e05c8313003600240918003002e3904773800d04a22f3c17180c7021d015e004801b0352028409480e50246051c08080b9022a015c01e80cf0e220b3448f891710322d7c12380b5020e0854122824906920bdc3da842f02be0f542e98f04816b0c4c00180170a49015e00480b9022a006c0d480a1025203940918147040e015c083821500ca247c48b8b0f16be0914124824706920bdc407842f02be085c05a815b04a204740e085e280af02e418980090036000c00b8ee7023a0dc41194041801204540808041024a05fc02b40a180060f3489980090036040405c85c7010209ac01d92a300ad021e5308a6b0002298a028ca8f1532198435a403783e600dc070400982fe021c00d800303f200241c38cdf1bde0b444304009803600ec004808704120e4c109400980a2000c1e69133069e036400d80090fce06a412785670a2608d41f08168810f0c4c07a822f003602e404382090e1e247c5878195050603ec0e480a10211021e0208034803702e400d40098012045a00acb5f14e2298454b84e902260054329835b01a1005e14180168037021c05d8129003600f438889211be6245c6108b5f123e2c3c48c81150d9e05fc08e80f704b2007a05dc087003602de06c803d0e22245c5af81150626254c49681c71c82041c708815081672a2c546835b011102a65398a71011306d40bb40878d9e006c054870f12322ee45c3891f103224846f980890626021a044c101152a28bc19880888153))) (q (q (ReplayFast.packedGroup 5 0x240a28899023e003c0428ff3265a06c4184885510a609cc4378b87255614ca007c003000201d4019802d06ee036401a80ef031205448bc893d0ace21bc28983cb04ba254a005c001000600b400e802f230d002600080050006081c019802d06ee0d5403a86cf001202140d880bd01de06240a8917b22f2035c4a089430906198410c8df30f5a20bc44585c307560b3c03e829d1222135a004c00100060014019802d06ee0d5403a812501fe0bd405e80ef031205441fc81db22f6035c49d82210e12198401f88350269001e0008003005a046c0178da6800b000409f4003820a000605c8009000204b40728003064a045467e8919123e245c5dc88e11c162d7c007813300360014091820b04ae06cc11285051abe05ec00340058d9e000408a8005025200240968cfd122e2d7c00781330036039448c8bb91a0a248c3d689211be62ecc18681470472004c132800b0346005400b80ce80370de4051401785ee0d9c444819308a205e47ad4015801204b41868115028e081c04b8139025e1a6c02a4013800203940078133001204b41868005025233f449187ad12322ee411c81a3022a002c48b8b5f04ca247c58788e100060c9408e81c300b23fec03f82d700d6080c412887100720932007c001001204b4072800502520c3467e89191772247c7058b0f122e2d7c4908bb3001e171c0918115028e04741288bdd036a08cc0f3805b06e203b40d580c500520442007c6cf0006000417c800f0b8e0472007c001022a00140948009025a33f44908df3122e2d7c11c814f04ca248c3d68c21123e2c3c48c8b6b17720c3407281470006016400f82f705ae0d9c28b8871007a033c01c845f05e63abc0c98c991225001e0dd883e800b02e40038001000a048c004812d061a1c4448b8b5f123e382c08a800f026606a412b90a7012e0842007c5c7000f00040728005017204740918009025a0c34388891716be247c5878e0b123223845dc8003064a0454128824702922f845ee813b06e212b40f3805b104240cc1128093039d001600380010026001438789211be602e400480030472073c2df85670031001e000811d002604cc0728009025a000c19280b9022a070c186871103422e6448c891f122e2ee44708b0f16be016413d81b521fa062c256807f0406208441c881120663cb401040018172006c3878919170e00541338001122e2d7c4708567007607b40e5800f259900160019275000900060048017002a01ec000801b01e61c3c48c8b8704ce05845dc86c712422ecc48b8b5f11c207b412592cd000e34b42ea80731e5a0754955821903261f7c43f802525a2092431184e70226) (ReplayFast.packedGroup 4 0xdc447283450486037a002c00100ee00b403a800d000a001c08d801d005e000407780ab09d20132003c00100450016001800100120034077832500ee01d4016800f010a00140a280111132047c1848014800b000c000802d00120034077800f010a01d40c481b101ae00140098006800b0004001800501de01dc367856f0026046c00e802f047a3fec5e8893b170e2384a97809b01a9004e05891330081003e00080d9010200dc07f82f9047900360018001001e02140098145061201d40168077023e22640048325001a00560008003000a01dc016811b003a00bc00a837b034a165c2948161018215bc0a040158002000c016802f003a046c03b8075002a099c003892f1262165443788e506ce267408580d4802b000c00285710ade08b410c882506ce1654060400d801a008a009c001000600240078085036201d401686cf062235c40e480130156008c2b5811b003a00bc1338007191214a409e89310b2e0de445d893b11ca171406a84710481004e0008003001201dc016800d02360074017813d11aa24ec3c88d211c99003e001800100ea003c01a80ab004615ac08d80070436163479a80f8801f000400480750002000c03081950156008c07f801d2151002e63c8c6f03a100260008005000600cc005802d06ee0d5403b80750046)) (q (ReplayFast.packedGroup 3 0x171c005400f801600040b29266801700140008152801300140008118800b000c0008075001202ac011811b001e000c0008005001202e401180ab0ad6099c4948b5f126637cc0098011010a06c42e284c71ada16343018411002a013c2e4800b0895005605780048027000c00080ab0ad600b4077818900be0e5c0a840118006000400480230156046c03a80051e86003e0ab821a801302e40048005001b171c2e58019118a17241358103012207cc03840098002000c019802d00120214002800d028a0c2403791dc801b00142d980e8801305fc002c0b90009001e000802d00be0d3c0008003015615ac66385291262) (q (ReplayFast.packedGroup 2 0x440098015000a002c0008017000600b4045800d000d000e00280110026002c00a80010006005c00680ab005a022c004814524ce003c1b8823f027a3d5a004c005002200240018015000201d4016808b22a6317200bc0110026000c0008005006600b40459186802b0044000811a8027004403d80028023) (ReplayFast.packedGroup 0 0x172))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h45 h48 h52 h58 h59 h64 h90 h91 h105 h112 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3486,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z939 91),Z4018,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1763,Z2678⟩,⟨⟨(R u71 Z301 71),Z3663,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1086 70),(R Z4135 u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1924 6),Z2807⟩,⟨⟨Z527,Z3828,Z527,Z527⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R Z2141 u44 44) u58 58),Z2910⟩,⟨⟨(R u7 Z697 7),Z3935,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1560 u27 27),Z2365,Z3291⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3519,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z978,(R Z4039 u45 45),Z978,Z978⟩,Z1799,Z2703⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3719,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1124 7),Z4158,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1967 7),Z2829⟩,⟨⟨Z563,Z3863,Z563,Z563⟩,(R u90 Z1417 90),(R (R Z2194 u44 44) u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z732 71),Z3958,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1599 32),Z2420,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3595,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1003,Z4087,Z1003,Z1003⟩,Z1837,Z2753⟩,⟨⟨Z425,Z3762,Z425,Z425⟩,Z1163,(R u71 Z2003 71),Z2850⟩,⟨⟨Z613,Z3885,Z613,Z613⟩,Z1462,Z2259,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3976,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1673 65),(R (R u48 Z2459 48) u64 64),Z3378⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3629,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1048,Z4117,Z1048,Z1048⟩,Z1886,Z2771⟩,⟨⟨Z478,Z3803,Z478,Z478⟩,(R u57 Z1235 57),(R Z2059 u112 112),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z653 6),Z3917,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u90 Z1512 90),(R Z2326 u125 125),Z3231⟩,⟨⟨(R u90 Z876 90),(R Z3998 u45 45),(R u90 Z876 90),(R u90 Z876 90)⟩,Z1724,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3496,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z952,(R Z4023 u45 45),Z952,Z952⟩,Z1774,Z2682⟩,⟨⟨(R u71 Z309 71),Z3689,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1095 70),(R Z4139 u45 45),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1940 70),Z2811⟩,⟨⟨Z532,Z3832,Z532,Z532⟩,(R u32 Z1392 32),Z2158,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z704 7),Z3940,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1575,(R Z2379 u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3531,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z986,Z4044,Z986,Z986⟩,(R (R Z1820 u44 44) u52 52),(R Z2723 u49 49)⟩,⟨⟨(R u1 Z370 1),Z3742,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1130 7),Z4162,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1974 7),Z2834⟩,⟨⟨Z575,Z3873,Z575,Z575⟩,Z1430,Z2205,(R Z3103 u123 123)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z3962 u45 45),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R (R u32 Z1610 32) u64 64),Z2425,Z3335⟩⟩,⟨⟨⟨Z163,Z3603,Z163,Z163⟩,⟨Z1019,Z4103,Z1019,Z1019⟩,Z1847,Z2757⟩,⟨⟨(R Z446 u26 26),Z3776,(R Z446 u26 26),(R Z446 u26 26)⟩,Z1176,(R u48 Z2016 48),Z2856⟩,⟨⟨Z622,Z3898,Z622,Z622⟩,(R Z1478 u125 125),Z2269,Z3198⟩,⟨⟨(R u65 Z824 65),Z3980,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u113 (R u65 Z1685 65) 113),(R u121 (R u113 Z2528 113) 121),Z3385⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3641,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,Z4121,Z1057,Z1057⟩,Z1895,Z2782⟩,⟨⟨(R Z500 u27 27),Z3809,(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u57 Z2067 57),Z2890⟩,⟨⟨(R u70 Z668 70),(R Z3921 u45 45),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1517,(R u48 Z2340 48),(R Z3235 u64 64)⟩,⟨⟨Z902,Z4004,Z902,Z902⟩,(R Z1743 u114 114),(R (R Z2619 u52 52) u59 59),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z957,Z4028,Z957,Z957⟩,Z1780,Z2692⟩,⟨⟨(R u71 Z313 71),Z3707,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),(R Z4150 u114 114),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1947 70),Z2815⟩,⟨⟨(R Z550 u44 44),Z3839,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 (R u90 Z1403 90) 91),(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3944,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1584 u96 96),(R u48 Z2388 48),Z3317⟩⟩,⟨⟨⟨Z88,Z3550,Z88,Z88⟩,⟨Z993,Z4078,Z993,Z993⟩,Z1826,(R u113 Z2732 113)⟩,⟨⟨(R u1 Z382 1),Z3752,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1146 71),Z4166,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z1988 71),Z2838⟩,⟨⟨Z579,Z3877,Z579,Z579⟩,Z1443,(R (R Z2220 u105 105) u123 123),(R u57 Z3116 57)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3968,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1640,(R Z2431 u112 112),Z3351⟩⟩,⟨⟨⟨Z189,Z3614,Z189,Z189⟩,⟨Z1031,Z4108,Z1031,Z1031⟩,Z1851,Z2761⟩,⟨⟨Z454,Z3783,Z454,Z454⟩,Z1193,Z2023,Z2862⟩,⟨⟨Z633,Z3903,Z633,Z633⟩,(R u32 Z1483 32),(R Z2274 u112 112),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3988,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1701,(R (R u113 Z2537 113) u114 114),Z3405⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3651,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1067 6),Z4126,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1909 6),Z2793⟩,⟨⟨(R u91 Z506 91),Z3817,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R u90 Z1321 90) u122 122),(R u57 Z2080 57),Z2896⟩,⟨⟨(R u70 Z676 70),Z3927,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1534,(R u48 Z2345 48),Z3246⟩,⟨⟨(R Z924 u27 27),Z4008,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1748,(R u113 Z2624 113),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z974 u52 52),Z4034,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1794,(R Z2696 u114 114)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3713,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1116 7),Z4154,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1952,Z2820⟩,⟨⟨Z555,Z3859,Z555,Z555⟩,(R u91 Z1410 91),Z2181,Z3095⟩,⟨⟨(R u71 Z726 71),Z3952,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1592 32),Z2399,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3559,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z999,(R Z4083 u114 114),Z999,Z999⟩,Z1832,(R u113 Z2739 113)⟩,⟨⟨(R u65 Z399 65),Z3758,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),(R u71 Z1997 71),Z2843⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3881,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1453,Z2252,Z3166⟩,⟨⟨(R u1 Z795 1),Z3972,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1653 1),(R u48 Z2439 48),Z3372⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3618,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1037,Z4112,Z1037,Z1037⟩,Z1880,Z2766⟩,⟨⟨(R u90 Z463 90),Z3789,(R u90 Z463 90),(R u90 Z463 90)⟩,(R Z1213 u96 96),Z2038,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3911,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1491,Z2311,Z3211⟩,⟨⟨Z858,Z3994,Z858,Z858⟩,Z1715,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3415⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3656,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1074 6),Z4130,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1918 6),(R Z2802 u114 114)⟩,⟨⟨Z513,Z3824,Z513,Z513⟩,(R u91 Z1365 91),Z2126,Z2906⟩,⟨⟨Z686,Z3931,Z686,Z686⟩,(R u32 Z1543 32),Z2360,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u91 Z929 91),Z4012,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1754,(R u113 Z2633 113),Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z942 91),Z4020,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1768,Z2679⟩,⟨⟨(R u71 Z302 71),Z3665,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1089 70),(R Z4136 u45 45),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1925 6),Z2808⟩,⟨⟨Z528,Z3829,Z528,Z528⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2143 u44 44) u58 58),Z2911⟩,⟨⟨(R u7 Z700 7),Z3936,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1571 91),Z2372,Z3292⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3521,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z980,(R Z4041 u114 114),Z980,Z980⟩,Z1800,Z2704⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3721,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1126 7),Z4159,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1968 7),Z2830⟩,⟨⟨Z567,Z3864,Z567,Z567⟩,Z1421,(R (R Z2195 u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z739,Z3959,Z739,Z739⟩,(R u32 Z1601 32),Z2421,Z3328⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,⟨Z1004,Z4088,Z1004,Z1004⟩,Z1839,Z2754⟩,⟨⟨Z428,Z3763,Z428,Z428⟩,(R u32 Z1168 32),(R u71 Z2004 71),Z2853⟩,⟨⟨Z616,Z3886,Z616,Z616⟩,Z1468,Z2263,(R Z3182 u64 64)⟩,⟨⟨(R u1 Z809 1),Z3977,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u113 (R u65 Z1676 65) 113),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3380⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3632,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),Z4118,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1889,Z2776⟩,⟨⟨Z481,Z3805,Z481,Z481⟩,(R (R Z1237 u26 26) u27 27),(R Z2061 u112 112),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z656,Z3918,Z656,Z656⟩,(R u90 Z1513 90),(R (R Z2327 u105 105) u125 125),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u90 Z882 90),(R Z4001 u114 114),(R u90 Z882 90),(R u90 Z882 90)⟩,Z1730,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z953,(R Z4025 u114 114),Z953,Z953⟩,Z1775,Z2683⟩,⟨⟨(R u71 Z310 71),Z3690,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1097 70),(R Z4147 u114 114),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1941 70),Z2812⟩,⟨⟨Z538,Z3833,Z538,Z538⟩,(R u32 Z1393 32),Z2161,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z706 7),Z3941,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1576,(R Z2381 u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3539,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z989,Z4045,Z989,Z989⟩,(R (R Z1823 u44 44) u52 52),(R Z2725 u49 49)⟩,⟨⟨(R u1 Z373 1),Z3746,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1132,Z4163,Z1132,Z1132⟩,(R u7 Z1976 7),Z2835⟩,⟨⟨Z576,Z3874,Z576,Z576⟩,Z1433,Z2214,(R u57 Z3106 57)⟩,⟨⟨(R u32 Z751 32),(R Z3965 u114 114),(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R u32 Z1611 32) u64 64),Z2427,Z3337⟩⟩,⟨⟨⟨Z164,Z3610,Z164,Z164⟩,⟨Z1022,(R Z4104 u45 45),Z1022,Z1022⟩,Z1848,Z2758⟩,⟨⟨(R u90 Z450 90),Z3778,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u32 Z1178 32),Z2017,Z2857⟩,⟨⟨Z625,Z3900,Z625,Z625⟩,(R (R Z1479 u89 89) u125 125),(R Z2270 u112 112),Z3199⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3981,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1693,(R u121 (R u113 Z2529 113) 121),Z3386⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3642,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),Z4122,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1900 u69 69),Z2783⟩,⟨⟨Z501,Z3810,Z501,Z501⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u57 Z2072 57),Z2891⟩,⟨⟨(R u70 Z670 70),(R Z3922 u45 45),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u90 Z1525 90),(R u48 Z2341 48),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z905,Z4005,Z905,Z905⟩,(R Z1744 u114 114),(R (R Z2620 u49 49) u59 59),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,Z4029,Z962,Z962⟩,Z1783,Z2693⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3708,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1105,(R Z4151 u114 114),Z1105,Z1105⟩,(R u70 Z1949 70),Z2817⟩,⟨⟨(R Z551 u44 44),Z3840,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u91 (R u90 Z1404 90) 91),(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3945,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1588 32),(R u48 Z2389 48),Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3553,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z994,Z4079,Z994,Z994⟩,Z1827,(R u113 Z2733 113)⟩,⟨⟨(R u1 Z383 1),Z3754,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1148 71),Z4167,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1991 71),Z2839⟩,⟨⟨Z580,Z3878,Z580,Z580⟩,Z1450,(R Z2221 u123 123),(R u57 Z3118 57)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3969,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u1 Z1644 1),(R Z2432 u112 112),Z3352⟩⟩,⟨⟨⟨Z190,Z3615,Z190,Z190⟩,⟨Z1032,Z4109,Z1032,Z1032⟩,Z1852,Z2762⟩,⟨⟨(R u90 Z457 90),Z3784,(R u90 Z457 90),(R u90 Z457 90)⟩,Z1196,(R u48 Z2025 48),Z2863⟩,⟨⟨(R u6 Z638 6),Z3904,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1484 32),(R Z2275 u112 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z845,Z3991,Z845,Z845⟩,Z1705,Z2560,Z3410⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3652,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1069 6),Z4127,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1912 6),Z2794⟩,⟨⟨Z507,Z3818,Z507,Z507⟩,(R u91 Z1353 91),(R Z2086 u45 45),Z2897⟩,⟨⟨(R u70 Z677 70),Z3928,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1536 32),Z2346,Z3247⟩,⟨⟨Z925,Z4009,Z925,Z925⟩,Z1749,Z2626,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3514,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z975 u52 52),Z4036,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1795,(R Z2697 u114 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3715,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1118 7),Z4155,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1958,Z2821⟩,⟨⟨Z556,Z3860,Z556,Z556⟩,(R u91 Z1411 91),Z2188,Z3096⟩,⟨⟨(R u71 Z727 71),Z3955,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1593 32),Z2401,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3560,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1000,Z4084,Z1000,Z1000⟩,Z1833,Z2742⟩,⟨⟨(R u65 Z405 65),Z3759,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1155 71),(R u71 Z1999 71),Z2846⟩,⟨⟨Z609,Z3882,Z609,Z609⟩,Z1454,Z2253,Z3178⟩,⟨⟨(R u1 Z798 1),Z3973,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1655 1),(R u48 Z2450 48),Z3373⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3619,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1039,Z4113,Z1039,Z1039⟩,Z1881,Z2767⟩,⟨⟨(R u90 Z466 90),Z3791,(R u90 Z466 90),(R u90 Z466 90)⟩,(R Z1214 u96 96),Z2040,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z648 6),Z3912,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1496 32),Z2317,Z3225⟩,⟨⟨(R Z866 u26 26),Z3995,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1716,(R (R Z2566 u49 49) u58 58),Z3417⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3658,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1076 6),Z4131,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1920 6),(R Z2804 u114 114)⟩,⟨⟨(R u91 Z516 91),Z3825,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 (R Z1369 u89 89) 91),Z2135,Z2907⟩,⟨⟨(R u7 Z691 7),Z3932,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1544 32),Z2361,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z931,Z4013,Z931,Z931⟩,Z1757,(R u113 Z2636 113),Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z947,Z4021,Z947,Z947⟩,Z1769,Z2680⟩,⟨⟨(R u71 Z303 71),Z3668,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1091 70),(R Z4137 u45 45),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1935 70),Z2809⟩,⟨⟨Z529,Z3830,Z529,Z529⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2154,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z701 7),Z3937,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1572 91),Z2374,Z3295⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3524,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z981,Z4042,Z981,Z981⟩,Z1806,(R Z2721 u49 49)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3722,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1127 7),Z4160,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1971 7),Z2832⟩,⟨⟨Z569,Z3866,Z569,Z569⟩,Z1428,Z2201,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u32 Z745 32),Z3960,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1608 32),Z2422,Z3331⟩⟩,⟨⟨⟨Z161,Z3598,Z161,Z161⟩,⟨Z1006,Z4089,Z1006,Z1006⟩,Z1841,Z2755⟩,⟨⟨Z434,Z3764,Z434,Z434⟩,(R u32 Z1172 32),Z2005,Z2854⟩,⟨⟨Z618,Z3896,Z618,Z618⟩,(R (R Z1476 u89 89) u125 125),Z2264,(R Z3183 u58 58)⟩,⟨⟨(R Z814 u49 49),Z3978,(R Z814 u49 49),(R Z814 u49 49)⟩,(R u65 Z1679 65),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3382⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3633,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1053 u69 69),Z4119,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1890,Z2777⟩,⟨⟨Z487,Z3806,Z487,Z487⟩,(R u90 Z1307 90),(R Z2062 u112 112),Z2886⟩,⟨⟨(R u70 Z664 70),Z3919,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u90 Z1514 90),(R (R Z2328 u105 105) u125 125),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z894 u114 114),(R Z4002 u114 114),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1741,(R (R Z2617 u49 49) u52 52),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,Z4026,Z954,Z954⟩,Z1777,Z2690⟩,⟨⟨(R u71 Z311 71),Z3696,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),(R Z4148 u114 114),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1944 70),Z2813⟩,⟨⟨Z548,Z3835,Z548,Z548⟩,(R u32 Z1394 32),(R (R Z2164 u105 105) u122 122),Z3052⟩,⟨⟨Z709,Z3942,Z709,Z709⟩,(R u91 Z1578 91),Z2382,(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3545,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z990,Z4046,Z990,Z990⟩,(R (R Z1824 u44 44) u52 52),(R Z2726 u49 49)⟩,⟨⟨(R u1 Z376 1),Z3749,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1139 71),Z4164,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1977 7),Z2836⟩,⟨⟨Z577,Z3875,Z577,Z577⟩,Z1439,(R (R Z2217 u105 105) u123 123),(R u57 Z3110 57)⟩,⟨⟨(R u48 Z752 48),(R Z3966 u114 114),(R u48 Z752 48),(R u48 Z752 48)⟩,(R (R u32 Z1612 32) u64 64),(R Z2429 u112 112),Z3339⟩⟩,⟨⟨⟨Z187,Z3611,Z187,Z187⟩,⟨(R Z1025 u5 5),(R Z4106 u114 114),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1849,Z2759⟩,⟨⟨Z451,Z3780,Z451,Z451⟩,(R u32 Z1181 32),(R u48 Z2019 48),Z2858⟩,⟨⟨(R Z627 u69 69),Z3901,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1480 u89 89) u125 125),(R Z2271 u112 112),Z3200⟩,⟨⟨(R u65 Z830 65),Z3982,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1696,(R u121 (R u113 Z2531 113) 121),Z3388⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3644,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),(R Z4123 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1901 u69 69),Z2787⟩,⟨⟨(R u91 Z503 91),Z3811,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u57 Z2074 57),Z2893⟩,⟨⟨(R u70 Z673 70),(R Z3925 u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u90 Z1526 90),(R u48 Z2342 48),(R Z3237 u59 59)⟩,⟨⟨Z911,Z4006,Z911,Z911⟩,(R Z1745 u114 114),(R u113 Z2621 113),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3509,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z963,Z4030,Z963,Z963⟩,Z1786,(R Z2694 u114 114)⟩,⟨⟨Z315,Z3710,Z315,Z315⟩,⟨Z1110,(R Z4152 u114 114),Z1110,Z1110⟩,(R u70 Z1950 70),Z2818⟩,⟨⟨(R Z552 u44 44),Z3854,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 (R u90 Z1405 90) 91),(R Z2169 u122 122),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3946,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1589 32),(R u48 Z2390 48),Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3555,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z995,Z4080,Z995,Z995⟩,Z1828,Z2736⟩,⟨⟨Z391,Z3756,Z391,Z391⟩,(R u71 Z1150 71),(R u71 Z1993 71),Z2840⟩,⟨⟨Z586,Z3879,Z586,Z586⟩,Z1451,(R (R Z2222 u105 105) u123 123),(R u57 Z3123 57)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3970,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u1 Z1647 1),(R Z2433 u112 112),Z3353⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3616,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1034,Z4110,Z1034,Z1034⟩,(R (R Z1874 u5 5) u45 45),Z2764⟩,⟨⟨(R u90 Z459 90),Z3786,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1202,(R u48 Z2028 48),Z2869⟩,⟨⟨(R u6 Z641 6),Z3905,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1485 32),Z2304,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z849,Z3992,Z849,Z849⟩,Z1707,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3412⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3653,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1071 6),Z4128,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1914 6),(R Z2800 u114 114)⟩,⟨⟨(R u91 Z510 91),Z3820,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u91 Z1354 91),Z2117,Z2902⟩,⟨⟨(R u70 Z679 70),Z3929,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1537 32),Z2348,Z3257⟩,⟨⟨(R u91 Z926 91),Z4010,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1751,Z2627,Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3515,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z976 u52 52),Z4037,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1796,(R Z2699 u114 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3716,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1120 7),Z4156,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1962 7),Z2823⟩,⟨⟨Z557,Z3861,Z557,Z557⟩,(R u90 Z1415 90),(R (R Z2191 u44 44) u59 59),Z3097⟩,⟨⟨(R u71 Z729 71),Z3956,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1595 32),(R Z2408 u45 45),Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1001,Z4085,Z1001,Z1001⟩,Z1834,(R u113 Z2745 113)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3760,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1156 71),(R u71 Z2000 71),Z2847⟩,⟨⟨Z610,Z3883,Z610,Z610⟩,Z1456,Z2257,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z800 1),Z3974,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1661 u49 49),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3375⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3620,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1041,(R Z4114 u45 45),Z1041,Z1041⟩,Z1883,Z2768⟩,⟨⟨Z469,Z3792,Z469,Z469⟩,(R Z1215 u96 96),Z2043,(R Z2882 u52 52)⟩,⟨⟨(R u6 Z650 6),Z3915,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1497 32),(R (R Z2323 u105 105) u125 125),Z3226⟩,⟨⟨Z872,Z3996,Z872,Z872⟩,Z1718,(R (R Z2567 u52 52) u58 58),Z3422⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3660,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1077 6),(R (R Z4133 u45 45) u114 114),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1921 6),(R Z2805 u114 114)⟩,⟨⟨(R u91 Z519 91),Z3826,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R Z2138 u44 44) u58 58),Z2908⟩,⟨⟨(R u7 Z694 7),Z3933,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1549,Z2362,(R Z3261 u125 125)⟩,⟨⟨(R u91 Z933 91),Z4014,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1758,Z2639,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3495,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z4022,Z951,Z951⟩,Z1772,Z2681⟩,⟨⟨(R u71 Z308 71),Z3670,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1093 70),(R Z4138 u45 45),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1938 70),Z2810⟩,⟨⟨Z530,Z3831,Z530,Z530⟩,Z1375,Z2156,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z703 7),Z3938,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1573 91),(R Z2377 u112 112),Z3301⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3528,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z984,Z4043,Z984,Z984⟩,Z1812,(R Z2722 u49 49)⟩,⟨⟨Z368,Z3724,Z368,Z368⟩,⟨(R u7 Z1129 7),Z4161,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1973 7),Z2833⟩,⟨⟨Z574,Z3868,Z574,Z574⟩,Z1429,Z2203,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u48 Z746 48),(R Z3961 u45 45),(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R u32 Z1609 32) u64 64),Z2424,Z3333⟩⟩,⟨⟨⟨Z162,Z3602,Z162,Z162⟩,⟨Z1013,Z4102,Z1013,Z1013⟩,Z1846,Z2756⟩,⟨⟨(R Z442 u26 26),Z3775,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u32 Z1174 32),Z2011,Z2855⟩,⟨⟨Z619,Z3897,Z619,Z619⟩,(R (R Z1477 u89 89) u125 125),Z2265,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3979,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u113 (R u65 Z1682 65) 113),(R u121 (R u113 Z2525 113) 121),Z3384⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3635,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1055 u69 69),Z4120,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1892,Z2781⟩,⟨⟨(R Z495 u27 27),Z3808,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u90 Z1312 90),(R Z2063 u112 112),Z2887⟩,⟨⟨(R u70 Z667 70),Z3920,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1516,Z2329,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z898,Z4003,Z898,Z898⟩,(R Z1742 u114 114),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z956,Z4027,Z956,Z956⟩,Z1778,Z2691⟩,⟨⟨(R u71 Z312 71),Z3703,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),(R Z4149 u114 114),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1946 70),Z2814⟩,⟨⟨(R Z549 u44 44),Z3837,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1395,(R (R Z2166 u105 105) u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3943,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1579 91),(R u48 Z2387 48),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3546,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z992,Z4047,Z992,Z992⟩,(R (R Z1825 u44 44) u52 52),(R u113 Z2727 113)⟩,⟨⟨(R u1 Z379 1),Z3750,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1144 71),Z4165,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1978 7),Z2837⟩,⟨⟨Z578,Z3876,Z578,Z578⟩,Z1442,(R (R Z2219 u105 105) u123 123),(R u57 Z3112 57)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3967,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R (R u32 Z1613 32) u64 64),(R Z2430 u112 112),Z3341⟩⟩,⟨⟨⟨Z188,Z3613,Z188,Z188⟩,⟨(R Z1027 u5 5),Z4107,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1850,Z2760⟩,⟨⟨(R u90 Z453 90),Z3782,(R u90 Z453 90),(R u90 Z453 90)⟩,Z1186,(R u48 Z2022 48),Z2859⟩,⟨⟨(R Z628 u69 69),Z3902,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1481,(R Z2272 u112 112),Z3204⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3987,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1698,(R u121 (R u113 Z2532 113) 121),Z3390⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3645,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1065 6),(R Z4125 u114 114),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1905,Z2788⟩,⟨⟨Z504,Z3816,Z504,Z504⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u57 Z2078 57),Z2894⟩,⟨⟨(R u70 Z674 70),(R Z3926 u114 114),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1531 u96 96),(R u48 Z2343 48),Z3245⟩,⟨⟨(R Z919 u27 27),Z4007,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1746,(R u113 Z2623 113),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3510,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z973 u52 52),Z4031,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1789,(R Z2695 u114 114)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3712,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1113 7),Z4153,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1951 70),Z2819⟩,⟨⟨(R Z553 u44 44),Z3858,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1409 91),Z2170,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3951,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1590 32),(R u48 Z2392 48),Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3557,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z998,(R Z4081 u45 45),Z998,Z998⟩,Z1830,(R u113 Z2738 113)⟩,⟨⟨(R u65 Z396 65),Z3757,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),(R u71 Z1994 71),Z2841⟩,⟨⟨Z592,Z3880,Z592,Z592⟩,Z1452,Z2251,Z3158⟩,⟨⟨Z792,Z3971,Z792,Z792⟩,(R u1 Z1649 1),(R u48 Z2437 48),Z3359⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3617,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,Z4111,Z1035,Z1035⟩,(R (R Z1876 u5 5) u45 45),Z2765⟩,⟨⟨Z460,Z3787,Z460,Z460⟩,(R Z1210 u96 96),Z2034,Z2875⟩,⟨⟨(R u6 Z644 6),Z3906,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1490,Z2306,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z852,Z3993,Z852,Z852⟩,Z1710,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3413⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3654,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1073 6),Z4129,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1915 6),(R Z2801 u114 114)⟩,⟨⟨(R u91 Z512 91),Z3823,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1356 91),Z2122,Z2903⟩,⟨⟨Z682,Z3930,Z682,Z682⟩,(R u32 Z1538 32),(R Z2354 u45 45),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z928,Z4011,Z928,Z928⟩,Z1752,(R u113 Z2632 113),Z3446⟩⟩⟩,⟨⟨⟨⟨Z35,Z3517,Z35,Z35⟩,⟨(R Z977 u52 52),Z4038,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1798,Z2700⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3718,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1122 7),Z4157,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1965 7),Z2824⟩,⟨⟨Z562,Z3862,Z562,Z562⟩,(R u90 Z1416 90),(R (R Z2193 u44 44) u59 59),Z3098⟩,⟨⟨(R u71 Z730 71),Z3957,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1598 32),Z2419,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1002,Z4086,Z1002,Z1002⟩,Z1836,(R Z2750 u125 125)⟩,⟨⟨Z421,Z3761,Z421,Z421⟩,Z1158,(R u71 Z2002 71),Z2849⟩,⟨⟨Z612,Z3884,Z612,Z612⟩,Z1457,Z2258,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3975,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1670 65),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3376⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3623,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1045,(R Z4116 u114 114),Z1045,Z1045⟩,Z1884,Z2770⟩,⟨⟨Z474,Z3801,Z474,Z474⟩,(R u57 Z1234 57),Z2049,(R Z2883 u64 64)⟩,⟨⟨(R u6 Z651 6),Z3916,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1506 u26 26),(R (R Z2325 u105 105) u125 125),Z3227⟩,⟨⟨(R u90 Z873 90),(R Z3997 u45 45),(R u90 Z873 90),(R u90 Z873 90)⟩,Z1721,Z2594,Z3424⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3661,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1079,(R Z4134 u45 45),Z1079,Z1079⟩,(R u6 Z1923 6),Z2806⟩,⟨⟨Z522,Z3827,Z522,Z522⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R Z2140 u44 44) u58 58),Z2909⟩,⟨⟨(R u7 Z695 7),Z3934,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1550,Z2363,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u91 Z935 91),Z4015,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1760,(R Z2645 u123 123),Z3479⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
