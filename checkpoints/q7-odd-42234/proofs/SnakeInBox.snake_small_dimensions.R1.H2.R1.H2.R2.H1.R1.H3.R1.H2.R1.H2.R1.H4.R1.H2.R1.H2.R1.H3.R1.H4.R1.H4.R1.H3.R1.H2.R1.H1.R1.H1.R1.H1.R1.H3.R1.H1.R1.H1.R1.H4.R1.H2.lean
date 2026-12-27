import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2477714 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 1053962173263995074) (lf 129758144315562)) (node (node (lf 1695919) (lf 14228185172) (lf 1695919) (lf 1695919)) (lf 103366241058964) (lf 1794195) (lf 811059)) (node (node (lf 720660063086346376) (lf 138548666662936) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100906021021) (lf 68725718605901) (lf 3260687)) (node (node (lf 8191210140627843104918) (lf 15034122324) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8412670170696942895236) (lf 6913040483) (lf 3391829))) (node (node (node (lf 303109) (lf 10201636888) (lf 303109) (lf 303109)) (lf 7315365933) (lf 15906480331) (lf 8389500973)) (node (node (lf 10134659219) (lf 16912539772) (lf 10134659219) (lf 10134659219)) (lf 991287) (lf 188022327394326) (lf 16980353213)) (node (node (lf 10404368998033204142098) (lf 100067638165556) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705591) (lf 139103322218701) (lf 3277089)) (node (node (lf 3422871587) (lf 125358956118106) (lf 3422871587) (lf 3422871587)) (lf 118211393167559) (lf 1603340847750348836) (lf 3342685))) (node (node (node (lf 79790579942186610048679940) (lf 14630821978) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11745452199) (lf 7449731143) (lf 7449960551)) (node (node (lf 117110136283283) (lf 14228267092) (lf 117110136283283) (lf 117110136283283)) (lf 34638576115755) (lf 123709622493337) (lf 17114833121)) (node (node (lf 6241361947) (lf 117659958689846) (lf 6241361947) (lf 6241361947)) (lf 1441185969645944864) (lf 12913148743045081579550) (lf 3391797)) (node (node (lf 125906229436579) (lf 139653278580836) (lf 125906229436579) (lf 125906229436579)) (lf 119310502125765) (lf 131407277777095) (lf 3457383))) (node (node (node (lf 1679533) (lf 1187847) (lf 1679533) (lf 1679533)) (lf 3557187619) (lf 114912858317001) (lf 131407411994799)) (node (node (lf 118207768879251) (lf 16912621692) (lf 118207768879251) (lf 118207768879251)) (lf 104466155389082) (lf 1558297154291458074) (lf 3416479)) (node (node (lf 2080595991) (lf 128655343566906) (lf 2080595991) (lf 2080595991)) (lf 46734412161093) (lf 140202699579599) (lf 3211591)) (node (lf 127005875364007) (lf 58829979607107) (lf 1925227) (lf 3473779)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 129205167055019) (lf 5167996997) (lf 8389501035)) (node (node (lf 270353) (lf 14630838362) (lf 270353) (lf 270353)) (lf 105015642742935) (lf 186923151433748) (lf 16712016089)) (node (node (lf 972865490711134344) (lf 12482723880) (lf 972865490711134344) (lf 972865490711134344)) (lf 1135011022429913260) (lf 12839352759550854397980) (lf 3522835)) (node (node (lf 88521357631641) (lf 136353669906516) (lf 88521357631641) (lf 88521357631641)) (lf 47833655337027) (lf 7181492323) (lf 3539285))) (node (node (node (lf 1351813) (lf 12080685108) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 15906480325) (lf 130307900350669)) (node (node (lf 1237139) (lf 10201735192) (lf 1237139) (lf 1237139)) (lf 434217) (lf 14430036119) (lf 210015244632158)) (node (node (lf 120409073885339) (lf 117659824472116) (lf 120409073885339) (lf 120409073885339)) (lf 69823216672799) (lf 8265136760400524181660) (lf 3309861)) (node (node (lf 11476967587) (lf 138553095848026) (lf 11476967587) (lf 11476967587)) (lf 127008023044291) (lf 130307497435301) (lf 3318163))) (node (node (node (lf 368657) (lf 15301910628) (lf 368657) (lf 368657)) (lf 16040452263) (lf 16040730831) (lf 8523735143)) (node (node (lf 7822122132367603810436) (lf 14630920282) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11584834534455804051482) (lf 136904298930377) (lf 17047716088)) (node (node (lf 6241624093) (lf 126456051843126) (lf 6241624093) (lf 6241624093)) (lf 6644359235) (lf 123710025195727) (lf 3440955)) (node (node (lf 1026919682631049348) (lf 139653412798566) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 128107132035269) (lf 130857454854310) (lf 3441003))) (node (node (node (lf 647185) (lf 10201653272) (lf 647185) (lf 647185)) (lf 3691405331) (lf 941365585509941392) (lf 140203773452463)) (node (node (lf 100615985488019) (lf 98966247473176) (lf 100615985488019) (lf 100615985488019)) (lf 68723570860085) (lf 122610379350219) (lf 3547567)) (node (node (lf 6375596055) (lf 116561655005256) (lf 6375596055) (lf 6375596055)) (lf 97926090784102505085681668) (lf 9371954918371161194654) (lf 3408201)) (node (lf 1035927981531652230) (lf 113813212455107) (lf 13355938164705535475786) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (lf 1053944579064430763) (lf 6241787981) (lf 59930565189709)) (node (node (lf 1319057) (lf 15301927012) (lf 1319057) (lf 1319057)) (lf 104465886920854) (lf 14564368533) (lf 208915598770268)) (node (node (lf 50029859676187) (lf 14630469672) (lf 50029859676187) (lf 50029859676187)) (lf 1564735) (lf 139103322218715) (lf 3277079)) (node (node (lf 725166411895472272) (lf 15034138710) (lf 725166411895472272) (lf 725166411895472272)) (lf 56630687899719) (lf 7181459491) (lf 3473751))) (node (node (node (lf 188423) (lf 12483338298) (lf 188423) (lf 188423)) (lf 8707709976289488486564) (lf 5436465227) (lf 139104127590605)) (node (node (lf 46731190509587) (lf 12080783412) (lf 46731190509587) (lf 46731190509587)) (lf 8120606745) (lf 123709622509769) (lf 1720444884026638398)) (node (node (lf 120409073868947) (lf 126455917625396) (lf 120409073868947) (lf 120409073868947)) (lf 140200551866543) (lf 1826911) (lf 3309863)) (node (node (lf 55528088969251) (lf 15705309290) (lf 55528088969251) (lf 55528088969251)) (lf 8486466154191170060422) (lf 129757741613220) (lf 3375461))) (node (node (node (lf 630813) (lf 15704563818) (lf 630813) (lf 630813)) (lf 401455) (lf 14966972615) (lf 8523735087)) (node (node (lf 47830836387863) (lf 15302008932) (lf 47830836387863) (lf 47830836387863)) (lf 105016045559979) (lf 9150593986187843240136) (lf 3162371)) (node (node (lf 14832345243) (lf 139650191573046) (lf 14832345243) (lf 14832345243)) (lf 1614019) (lf 140202833862871) (lf 3408193)) (node (node (lf 56628540153895) (lf 138555109113976) (lf 56628540153895) (lf 56628540153895)) (lf 7969930299079227113608) (lf 136904835916005) (lf 3408241))) (node (node (node (lf 1302673) (lf 12080701492) (lf 1302673) (lf 1302673)) (lf 3557187621) (lf 1761493) (lf 1144045712696787118)) (node (node (lf 7896026202252887867526) (lf 116558433779736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8389107757) (lf 14967070923) (lf 3195149)) (node (node (lf 10805829783) (lf 125357748158536) (lf 10805829783) (lf 10805829783)) (lf 125907840311491) (lf 15101321437) (lf 3162443)) (node (lf 58827831877675) (lf 129206375243971) (lf 13355938164155175485482) (lf 3473785)))) (node (node (node (node (lf 873787397950718084) (lf 1187845) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234859) (lf 7315628109) (lf 8389501029)) (node (node (lf 1812111379) (lf 15704580202) (lf 1812111379) (lf 1812111379)) (lf 3691421721) (lf 990910679573102740) (lf 1711436585126035516)) (node (node (lf 32437673615379) (lf 15704342568) (lf 32437673615379) (lf 32437673615379)) (lf 8523341883) (lf 139103053766813) (lf 3277083)) (node (node (lf 2617548835) (lf 136353804124246) (lf 2617548835) (lf 2617548835)) (lf 98531217785703672605851654) (lf 55531981545509) (lf 3391835))) (node (node (node (lf 1237127) (lf 14228168788) (lf 1237127) (lf 1237127)) (lf 3154468903) (lf 5302214727) (lf 1067481769849749676)) (node (node (lf 83417800140907063963435012) (lf 12483436602) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120508441) (lf 119311441666201) (lf 17114587327)) (node (node (lf 1286173) (lf 139650057355316) (lf 1286173) (lf 1286173)) (lf 860289795624386718) (lf 69825364451407) (lf 3244331)) (node (node (lf 88253503491431971867082756) (lf 126459138850916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 44535120437257) (lf 1612349146651181094) (lf 3506533))) (node (node (node (lf 1417361) (lf 16912523388) (lf 1417361) (lf 1417361)) (lf 11879694480) (lf 1712209) (lf 69826438291535)) (node (node (lf 47832446984211) (lf 15704662122) (lf 47832446984211) (lf 47832446984211)) (lf 104466222637226) (lf 1794139) (lf 3227907)) (node (node (lf 14832345237) (lf 119859250413626) (lf 14832345237) (lf 14832345237)) (lf 1613893) (lf 122610245099727) (lf 3424579)) (node (lf 88858040197222780681601030) (lf 8560262142083443753096) (lf 136355080093924) (lf 3539313))) (node (node (node (lf 1433735) (lf 12483354682) (lf 1433735) (lf 1433735)) (lf 12617949348) (lf 1794263) (lf 202317522370608)) (node (node (lf 1677910037) (lf 125354526933016) (lf 1677910037) (lf 1677910037)) (lf 103916399665325) (lf 1810525) (lf 3326221)) (node (node (lf 14966579355) (lf 138551887888456) (lf 14966579355) (lf 14966579355)) (lf 125908377215173) (lf 15101304993) (lf 3211601)) (node (lf 10994520702001000833058) (lf 129207314800843) (lf 131407411765419) (lf 3375485))))) (node (node (node (node (node (lf 548899) (lf 3506557) (lf 548899) (lf 548899)) (lf 129205167038635) (lf 1053962173398212802) (lf 130857655943338)) (node (node (lf 927837191354318982) (lf 14362001415) (lf 927837191354318982) (lf 927837191354318982)) (lf 1499191) (lf 981902380739608722) (lf 24831082546)) (node (node (lf 7969714099905612644488) (lf 139648178307096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905971885) (lf 68725718605853) (lf 3293455)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (lf 8412670172895966150788) (lf 7181475939) (lf 3424597))) (node (node (node (lf 565253) (lf 327685) (lf 565253) (lf 565253)) (lf 90673421238059478307651620) (lf 14027432133) (lf 68726792429645)) (node (node (lf 10403094675) (lf 17046683655) (lf 10403094675) (lf 10403094675)) (lf 3691323417) (lf 1540282755446259734) (lf 139104060407996)) (node (node (lf 102815008792731) (lf 102266661453876) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705583) (lf 139103322218653) (lf 3178789)) (node (node (lf 3422904355) (lf 126458467762266) (lf 3422904355) (lf 3422904355)) (lf 127007486189767) (lf 130307766132933) (lf 3162463))) (node (node (node (lf 684626317392527492) (lf 1835013) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819226795) (lf 7449862223) (lf 8523735147)) (node (node (lf 99516339658901) (lf 14362001425) (lf 99516339658901) (lf 99516339658901)) (lf 34638576115739) (lf 136903762026697) (lf 17114800353)) (node (node (lf 2214830101) (lf 119858981978166) (lf 2214830101) (lf 2214830101)) (lf 1597507) (lf 12913288357382577569822) (lf 3424565)) (node (node (lf 125906229502117) (lf 128658296356966) (lf 125906229502117) (lf 125906229502117)) (lf 128106595147973) (lf 131407277777063) (lf 3506535))) (node (node (node (lf 918828892453732484) (lf 1105937) (lf 918828892453732484) (lf 918828892453732484)) (lf 3557187603) (lf 123709085573325) (lf 140203773485263)) (node (node (lf 100615985504407) (lf 17046683665) (lf 100615985504407) (lf 100615985504407)) (lf 1548349) (lf 1558296054712582170) (lf 3449251)) (node (node (lf 4228112411) (lf 136351925076026) (lf 4228112411) (lf 4228112411)) (lf 55530505183301) (lf 140202699579551) (lf 3227975)) (node (lf 819750800901554310) (lf 12175256455500821782594) (lf 59930565173291) (lf 3506547)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 6241755211) (lf 7315742797)) (node (node (lf 401425) (lf 1835015) (lf 401425) (lf 401425)) (lf 12752183462) (lf 186922681532436) (lf 16712007896)) (node (node (lf 972865490711117960) (lf 13422362664) (lf 972865490711117960) (lf 972865490711117960)) (lf 1135011022429913244) (lf 12839492372788972978204) (lf 3227925)) (node (node (lf 123705863954589) (lf 138552693194836) (lf 123705863954589) (lf 123705863954589)) (lf 56629748359235) (lf 6913024067) (lf 3359063))) (node (node (node (lf 1613957) (lf 12214255621) (lf 1613957) (lf 1613957)) (lf 12684992677) (lf 15906611405) (lf 130307900350637)) (node (node (lf 1269907) (lf 327697) (lf 1269907) (lf 1269907)) (lf 434201) (lf 122609976533143) (lf 210015244632126)) (node (node (lf 102815008776339) (lf 119858847760436) (lf 102815008776339) (lf 102815008776339)) (lf 105015911309487) (lf 9298167940976811278492) (lf 3326245)) (node (node (lf 11476983971) (lf 139652607492186) (lf 11476983971) (lf 11476983971)) (lf 127008023109831) (lf 129757943210180) (lf 3342687))) (node (node (node (lf 630801) (lf 15435874309) (lf 630801) (lf 630801)) (lf 16040583343) (lf 13893198023) (lf 7449927759)) (node (node (lf 7822230220957683957892) (lf 1835025) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11584834534455803985946) (lf 123709622395033) (lf 17047716064)) (node (node (lf 10805813403) (lf 128655075131446) (lf 10805813403) (lf 10805813403)) (lf 11880144576919061954627) (lf 140202833862875) (lf 3522875)) (node (node (lf 1368103) (lf 136355146301546) (lf 1368103) (lf 1368103)) (lf 128107668906181) (lf 127558852591782) (lf 3457387))) (node (node (node (lf 385055) (lf 327687) (lf 385055) (lf 385055)) (lf 3959840803) (lf 1008921229322190992) (lf 1144045712696983758)) (node (node (lf 118209782145171) (lf 100065759117336) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860077) (lf 14832853195) (lf 3383707)) (node (node (lf 6375858207) (lf 117661166649416) (lf 6375858207) (lf 6375858207)) (lf 97926681079912863791333380) (lf 9371954918371161129118) (lf 3424585)) (node (lf 26940786663461) (lf 120410416455883) (lf 13355938164705535475754) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 7315529805) (lf 59930565189677)) (node (node (lf 1450129) (lf 15435874311) (lf 1450129) (lf 1450129)) (lf 104465886920854) (lf 14832804037) (lf 208915598770236)) (node (node (lf 32437539397651) (lf 1835048) (lf 32437539397651) (lf 32437539397651)) (lf 4228341815) (lf 123709890977949) (lf 3162395)) (node (node (lf 1008894837821505680) (lf 125358687682646) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 56630687883331) (lf 106993846205060452603936802) (lf 3490135))) (node (node (node (lf 319495) (lf 13422362629) (lf 319495) (lf 319495)) (lf 1433647) (lf 5436465223) (lf 139104127590573)) (node (node (lf 46732801122323) (lf 12214255633) (lf 46732801122323) (lf 46732801122323)) (lf 335897) (lf 136904298930391) (lf 1720444884026638398)) (node (node (lf 837756402579759250) (lf 128654940913716) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551866527) (lf 52232909938767) (lf 3424553)) (node (node (lf 55528357437477) (lf 16644833400) (lf 55528357437477) (lf 55528357437477)) (lf 8486466157489704943750) (lf 1892455) (lf 3391845))) (node (node (node (lf 630829) (lf 16643981317) (lf 630829) (lf 630829)) (lf 3288703017) (lf 16040714439) (lf 69826438324327)) (node (node (lf 47832447000599) (lf 15435874321) (lf 47832447000599) (lf 47832447000599)) (lf 105016045559963) (lf 8265118743802991411352) (lf 3187075)) (node (node (lf 10805813397) (lf 109963645616186) (lf 10805813397) (lf 10805813397)) (lf 13624729795) (lf 123710025162911) (lf 3522881)) (node (node (lf 56628003266595) (lf 139654620758136) (lf 56628003266595) (lf 56628003266595)) (lf 8560226109437932765320) (lf 128108608659657) (lf 3441009))) (node (node (node (lf 1433745) (lf 12214255623) (lf 1433745) (lf 1433745)) (lf 29140480991253) (lf 1794261) (lf 1144045712428351662)) (node (node (lf 7896026205551422750854) (lf 117657945423896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8389107741) (lf 14967070875) (lf 3244301)) (node (node (lf 12819112095) (lf 126457259802696) (lf 12819112095) (lf 12819112095)) (lf 125908377182403) (lf 15101321433) (lf 3195211)) (node (lf 32438747488291) (lf 129207314784459) (lf 131407546245323) (lf 3539321)))) (node (node (node (node (lf 1089541) (lf 1089553) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 14027432139) (lf 7315693645)) (node (node (lf 1812127763) (lf 16643981319) (lf 1812127763) (lf 1812127763)) (lf 8120623157) (lf 1761367) (lf 1711436585126035516)) (node (node (lf 50031738740763) (lf 16643981352) (lf 50031738740763) (lf 50031738740763)) (lf 8523341879) (lf 123709890928845) (lf 3490079)) (node (node (lf 2885984291) (lf 138552827412566) (lf 2885984291) (lf 2885984291)) (lf 98531217821735768159698950) (lf 1603340847750594628) (lf 3440987))) (node (node (node (lf 1368199) (lf 14362001413) (lf 1368199) (lf 1368199)) (lf 4228243499) (lf 6375989323) (lf 1135037413930401964)) (node (node (lf 83418980732527781374738436) (lf 13422362641) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1531963) (lf 136903762043033) (lf 140203773386943)) (node (node (lf 2214830107) (lf 102266795671606) (lf 2214830107) (lf 2214830107)) (lf 1144019321196232862) (lf 69825364451359) (lf 3309867)) (node (node (lf 88255274378863047984037892) (lf 128658162139236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1477220814650114056) (lf 1612345298024710182) (lf 3359079))) (node (node (node (lf 1679505) (lf 17046683653) (lf 1679505) (lf 1679505)) (lf 11879678096) (lf 5436465225) (lf 69826438291503)) (node (node (lf 47832447049751) (lf 16643981329) (lf 47832447049751) (lf 47832447049751)) (lf 104466222637210) (lf 52233044189259) (lf 3293443)) (node (node (lf 14832607389) (lf 15033909306) (lf 14832607389) (lf 14832607389)) (lf 46734143692867) (lf 140202699612375) (lf 3195205)) (node (lf 100617059360931) (lf 1663051) (lf 128108541542600) (lf 3359091))) (node (node (node (lf 1695879) (lf 13422362631) (lf 1695879) (lf 1695879)) (lf 12617949332) (lf 1761475) (lf 1657385143260282928)) (node (node (lf 88520954929301) (lf 126454038577176) (lf 88520954929301) (lf 88520954929301)) (lf 103916399665309) (lf 51133398294605) (lf 3162383)) (node (node (lf 12819095703) (lf 139651399532616) (lf 12819095703) (lf 12819095703)) (lf 125908377247941) (lf 15101272225) (lf 3244369)) (node (lf 10994736874783114616866) (lf 129207314768067) (lf 130857723322570) (lf 3391869))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 1679437) (lf 1941613)) (node (node (lf 1187857) (lf 14362402902) (lf 1187857) (lf 1187857)) (lf 34638307680295) (lf 1744981) (lf 2039929)) (node (node (lf 972865490711134356) (lf 12080021544) (lf 972865490711134356) (lf 972865490711134356)) (lf 139100905971869) (lf 68725718556749) (lf 3326223)) (node (node (lf 2214846493) (lf 126458065109076) (lf 2214846493) (lf 2214846493)) (lf 8412670172896167501956) (lf 6778806339) (lf 3473749))) (node (node (node (lf 1122437) (lf 1089576) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 15906513101) (lf 68726792429613)) (node (node (lf 1220755) (lf 17046757502) (lf 1220755) (lf 1220755)) (lf 8120623145) (lf 1540282755446259734) (lf 2089087)) (node (node (lf 120407194837147) (lf 109963242962996) (lf 120407194837147) (lf 120407194837147)) (lf 69823216705567) (lf 139103053717709) (lf 3195173)) (node (node (lf 6644129827) (lf 128657491050586) (lf 6644129827) (lf 6644129827)) (lf 127008023060679) (lf 130307766132901) (lf 3211615))) (node (node (node (lf 900799099506311300) (lf 1835141) (lf 900799099506311300) (lf 900799099506311300)) (lf 16040452267) (lf 14027448523) (lf 7449960527)) (node (node (lf 117110136316053) (lf 14362484822) (lf 117110136316053) (lf 117110136316053)) (lf 94902964506261946789871642) (lf 119311307448473) (lf 16980582625)) (node (node (lf 4093878293) (lf 15033876534) (lf 4093878293) (lf 4093878293)) (lf 5033730115) (lf 12913288357382309134366) (lf 3359035)) (node (node (lf 810742502000967812) (lf 136354877866086) (lf 810742502000967812) (lf 810742502000967812)) (lf 128107668906183) (lf 128108608413863) (lf 3359083))) (node (node (node (lf 253969) (lf 1187975) (lf 253969) (lf 253969)) (lf 3959873587) (lf 123709085573321) (lf 140203773485231)) (node (node (lf 118208171548823) (lf 17046839422) (lf 118208171548823) (lf 118208171548823)) (lf 4094124085) (lf 1558297154224209946) (lf 3482023)) (node (node (lf 6375596059) (lf 138550948364346) (lf 6375596059) (lf 6375596059)) (lf 55531042054213) (lf 9371954918371161194702) (lf 3342663)) (node (lf 1035923583015338118) (lf 12175328513094859710530) (lf 61030076801099) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 7315497035) (lf 7315742765)) (node (node (lf 663569) (lf 1835143) (lf 663569) (lf 663569)) (lf 12752183446) (lf 1531274456545656852) (lf 2072701)) (node (node (lf 1269787) (lf 14227767336) (lf 1269787) (lf 1269787)) (lf 1135011022429847708) (lf 123709890978005) (lf 3277077)) (node (node (lf 123705863954585) (lf 139652204838996) (lf 123705863954585) (lf 123705863954585)) (lf 47834058006599) (lf 6913024035) (lf 3408215))) (node (node (node (lf 1105927) (lf 12214902838) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 8707854109071898132676) (lf 139104127639757)) (node (node (lf 1220629) (lf 1187880) (lf 1220629) (lf 1220629)) (lf 991285) (lf 999917878962077846) (lf 210015244501054)) (node (node (lf 120407194820755) (lf 15033860148) (lf 120407194820755) (lf 120407194820755)) (lf 105015911309471) (lf 9298154428528259072156) (lf 3211559)) (node (node (lf 93469629776035) (lf 15302656100) (lf 93469629776035) (lf 93469629776035)) (lf 7896134315035445444742) (lf 129757943210148) (lf 3514795))) (node (node (node (lf 368645) (lf 15436128358) (lf 368645) (lf 368645)) (lf 8781505959783715651750) (lf 14966972619) (lf 7449927727)) (node (node (lf 1237015) (lf 1835153) (lf 1237015) (lf 1237015)) (lf 11584825526706189451290) (lf 136904298930329) (lf 17047683296)) (node (node (lf 10537361557) (lf 136351656640566) (lf 10537361557) (lf 10537361557)) (lf 13356277955) (lf 123710025195679) (lf 3350935)) (node (node (lf 56627600613411) (lf 138554169589866) (lf 56627600613411) (lf 56627600613411)) (lf 128106595131529) (lf 1071984270166769830) (lf 3285391))) (node (node (node (lf 647199) (lf 1105960) (lf 647199) (lf 647199)) (lf 3959840787) (lf 1008921229322158224) (lf 1144045712696983726)) (node (node (lf 118209782210711) (lf 102264782405656) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860061) (lf 14832853147) (lf 3227913)) (node (node (lf 86441664369572614550798358) (lf 119860189937736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 112713432342723) (lf 9371954918370892693662) (lf 3457353)) (node (lf 10920688686960707141640) (lf 129206509478091) (lf 13355938164705535279146) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 1105925) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 6241755205) (lf 68726792478797)) (node (node (lf 1712273) (lf 15436144742) (lf 1712273) (lf 1712273)) (lf 450613) (lf 14832803989) (lf 208915598639164)) (node (node (lf 50029725442067) (lf 15301640232) (lf 50029725442067) (lf 50029725442067)) (lf 4228341807) (lf 139103053766869) (lf 3195163)) (node (node (lf 1008894837687255184) (lf 126458199326806) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 56630687948871) (lf 1876069) (lf 3539287))) (node (node (node (lf 581639) (lf 13422862408) (lf 581639) (lf 581639)) (lf 3288719403) (lf 6376005711) (lf 1135037413930598604)) (node (node (lf 46732801155093) (lf 12215001142) (lf 46732801155093) (lf 46732801155093)) (lf 991273) (lf 123709622509721) (lf 17114718431)) (node (node (lf 981871590655615122) (lf 136351522422836) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551833775) (lf 69825364451415) (lf 3162411)) (node (node (lf 55528894308389) (lf 16913268860) (lf 55528894308389) (lf 55528894308389)) (lf 1646665) (lf 61029808365639) (lf 3424613))) (node (node (node (lf 9887797121271134814212) (lf 16644087928) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 401453) (lf 16040845519) (lf 69826438324303)) (node (node (lf 30238650327059) (lf 15436226662) (lf 30238650327059) (lf 30238650327059)) (lf 103916399583387) (lf 9150593986187843240088) (lf 3195139)) (node (node (lf 12684894365) (lf 116560715481146) (lf 12684894365) (lf 12684894365)) (lf 1630403) (lf 140202833862863) (lf 3547567)) (node (node (lf 56628540137507) (lf 139654889193596) (lf 56628540137507) (lf 56628540137507)) (lf 8560262138234951729288) (lf 136904835915977) (lf 3457393))) (node (node (node (lf 1695889) (lf 12214919222) (lf 1695889) (lf 1695889)) (lf 11363464594523139899412) (lf 1745091) (lf 7449976913)) (node (node (lf 1253401) (lf 119856968712216) (lf 1253401) (lf 1253401)) (lf 68723570810925) (lf 14698504347) (lf 3260685)) (node (node (lf 10671579287) (lf 128656283091016) (lf 10671579287) (lf 10671579287)) (lf 117111747322053) (lf 15101321377) (lf 3342667)) (node (lf 58827831894059) (lf 120410416439491) (lf 131407546245291) (lf 3187075)))) (node (node (node (node (lf 73733) (lf 1187973) (lf 73733) (lf 73733)) (lf 4094042157) (lf 13758980293) (lf 7315693613)) (node (node (lf 3422740499) (lf 16644104312) (lf 3422740499) (lf 3422740499)) (lf 450601) (lf 188022797295686) (lf 16980484317)) (node (node (lf 50031738707987) (lf 16912449576) (lf 50031738707987) (lf 50031738707987)) (lf 8523341871) (lf 139103322218709) (lf 3178785)) (node (node (lf 3422855203) (lf 139652339056726) (lf 3422855203) (lf 3422855203)) (lf 113812943986883) (lf 1603340847750594596) (lf 3195229))) (node (node (node (lf 1630343) (lf 14362386518) (lf 1630343) (lf 1630343)) (lf 7449468971) (lf 7449731147) (lf 1135037413527748780)) (node (node (lf 99516071190675) (lf 13422960712) (lf 99516071190675) (lf 99516071190675)) (lf 34638710399019) (lf 123709622493385) (lf 140203706269886)) (node (node (lf 1946378261) (lf 109963377180726) (lf 1946378261) (lf 1946378261)) (lf 1144019320927797406) (lf 69825364418639) (lf 3457325)) (node (node (lf 99517413499043) (lf 136354743648356) (lf 99517413499043) (lf 99517413499043)) (lf 1477224663142137864) (lf 1612349146650951718) (lf 3408231))) (node (node (node (lf 1417373) (lf 17046741118) (lf 1417373) (lf 1417373)) (lf 3691421747) (lf 5436448841) (lf 140203773485287)) (node (node (lf 84022336846697872777953286) (lf 16644186232) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855787295844155546) (lf 52233044189211) (lf 3326211)) (node (node (lf 1302559) (lf 125356808634426) (lf 1302559) (lf 1302559)) (lf 55530236715075) (lf 140202699612367) (lf 3227973)) (node (lf 127005338427555) (lf 58829979623499) (lf 136355080093896) (lf 3391859))) (node (node (node (lf 1433759) (lf 13422878792) (lf 1433759) (lf 1433759)) (lf 12148048020) (lf 1761427) (lf 202317522141232)) (node (node (lf 119307280507029) (lf 128653061865496) (lf 119307280507029) (lf 119307280507029)) (lf 139100906021045) (lf 68725718605909) (lf 3211535)) (node (node (lf 14966579351) (lf 117661971955796) (lf 14966579351) (lf 14966579351)) (lf 7822338331541218279556) (lf 15101206689) (lf 3342673)) (node (lf 129204361732267) (lf 981897982156300482) (lf 130857723322538) (lf 3416479))))) (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 129204361715875) (lf 5436448843) (lf 7315742821)) (node (node (lf 139273) (lf 14630469639) (lf 139273) (lf 139273)) (lf 34638307581975) (lf 186923151433796) (lf 3080313)) (node (node (lf 972861642219094152) (lf 12214255656) (lf 972861642219094152) (lf 972861642219094152)) (lf 851282596235411612) (lf 68725718556701) (lf 3424531)) (node (node (lf 10625473221738958618640) (lf 128657088397396) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1630279) (lf 6778806307) (lf 3490133))) (node (node (node (lf 1220741) (lf 12080021509) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 14832738501) (lf 139104127639781)) (node (node (lf 10403111059) (lf 10200743953) (lf 10403111059) (lf 10403111059)) (lf 8120623129) (lf 14564384919) (lf 69826438225983)) (node (node (lf 102814874558611) (lf 116560312827956) (lf 102814874558611) (lf 102814874558611)) (lf 69823216672815) (lf 139103053717661) (lf 3227941)) (node (node (lf 11208532131) (lf 136354072559706) (lf 11208532131) (lf 11208532131)) (lf 127007486173379) (lf 128108474179749) (lf 3277151))) (node (node (node (lf 237585) (lf 15301640197) (lf 237585) (lf 237585)) (lf 12819226791) (lf 14027448519) (lf 7449960495)) (node (node (lf 117110136348821) (lf 14630469649) (lf 117110136348821) (lf 117110136348821)) (lf 11584834534455804051498) (lf 136903762026649) (lf 139654890193120)) (node (node (lf 6241361941) (lf 125356540198966) (lf 6241361941) (lf 6241361941)) (lf 5033746499) (lf 123710025195735) (lf 3391803)) (node (node (lf 1026915284114751620) (lf 138553901154406) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 128106595147913) (lf 130857454854342) (lf 3391851))) (node (node (node (lf 385041) (lf 10200743943) (lf 385041) (lf 385041)) (lf 3691405347) (lf 123709085556937) (lf 140203773452495)) (node (node (lf 118209782161559) (lf 10200875032) (lf 118209782161559) (lf 118209782161559)) (lf 8389107771) (lf 14967087323) (lf 3514795)) (node (node (lf 4228112407) (lf 139650460008506) (lf 4228112407) (lf 4228112407)) (lf 55531042086981) (lf 8265145767599913156766) (lf 3375433)) (node (lf 1035927981061849222) (lf 12175328519692063703115) (lf 61030076801067) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 1053937981860438178) (lf 5436448837) (lf 68726792478821)) (node (node (lf 1187977) (lf 15301640199) (lf 1187977) (lf 1187977)) (lf 12282282134) (lf 14564368581) (lf 68726792364093)) (node (node (lf 32437673631771) (lf 14362001448) (lf 32437673631771) (lf 32437673631771)) (lf 1135011022027194524) (lf 123709890977997) (lf 3211543)) (node (node (lf 123705863938201) (lf 119861129461846) (lf 123705863938201) (lf 123705863938201)) (lf 56630151028807) (lf 7181459523) (lf 3424599))) (node (node (node (lf 73735) (lf 12482723845) (lf 73735) (lf 73735)) (lf 15906349229) (lf 1695823) (lf 139104127639725)) (node (node (lf 46730922074131) (lf 12080021521) (lf 46730922074131) (lf 46730922074131)) (lf 3557105689) (lf 119311441764505) (lf 1720444884026638398)) (node (node (lf 120409073901723) (lf 125356405981236) (lf 120409073901723) (lf 120409073901723)) (lf 140200551866551) (lf 9298167940976408625308) (lf 3227943)) (node (node (lf 1351717) (lf 15436873830) (lf 1351717) (lf 1351717)) (lf 8486430125394151096454) (lf 127558718357668) (lf 3228003))) (node (node (node (lf 368669) (lf 15704342533) (lf 368669) (lf 368669)) (lf 3288719401) (lf 16040714443) (lf 8523735119)) (node (node (lf 47830433718291) (lf 15301640209) (lf 47830433718291) (lf 47830433718291)) (lf 11584834533905444192282) (lf 136903761928345) (lf 16913465568)) (node (node (lf 12684861595) (lf 138550679928886) (lf 12684861595) (lf 12684861595)) (lf 13624713411) (lf 123710025162959) (lf 3375425)) (node (node (lf 56628003282983) (lf 139653681234026) (lf 56628003282983) (lf 56628003282983)) (lf 8560262142083443769540) (lf 130857387475110) (lf 3375473))) (node (node (node (lf 9961593105864873607174) (lf 12080021511) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1482805) (lf 1008921229187940496) (lf 1076488969238724782)) (node (node (lf 7895918115861830975622) (lf 109961363914776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8389107765) (lf 121510733373595) (lf 3178765)) (node (node (lf 10805829787) (lf 15034024008) (lf 10805829787) (lf 10805829787)) (lf 125907571876035) (lf 9371950412022486253726) (lf 3490121)) (node (lf 1400875) (lf 120410282221763) (lf 13355929156955920744490) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 1089543) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 7315497029) (lf 68726792478765)) (node (node (lf 1543675923) (lf 15704342535) (lf 1543675923) (lf 1543675923)) (lf 3691421737) (lf 14295802005) (lf 1711436585126035516)) (node (node (lf 50031738724379) (lf 15435874344) (lf 50031738724379) (lf 50031738724379)) (lf 4228341791) (lf 139103053766861) (lf 3244315)) (node (node (lf 1335331) (lf 128657222615126) (lf 1335331) (lf 1335331)) (lf 98530627489893313900199942) (lf 59930162520133) (lf 3359067))) (node (node (node (lf 1122439) (lf 14227767301) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 7449747535) (lf 1135037413930598572)) (node (node (lf 46732801187861) (lf 12482723857) (lf 46732801187861) (lf 46732801187861)) (lf 991257) (lf 136903762043081) (lf 17114718399)) (node (node (lf 981886983818403986) (lf 138550545711156) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551833759) (lf 52232909938719) (lf 3195179)) (node (node (lf 55528894341157) (lf 17047486590) (lf 55528894341157) (lf 55528894341157)) (lf 44535120453701) (lf 1612349146651181126) (lf 3457381))) (node (node (node (lf 1286289) (lf 16912449541) (lf 1286289) (lf 1286289)) (lf 401449) (lf 8781650092566125297862) (lf 69826438324271)) (node (node (lf 47830836371475) (lf 15704342545) (lf 47830836371475) (lf 47830836371475)) (lf 105015911211163) (lf 9150562459341049888920) (lf 3219847)) (node (node (lf 12684861589) (lf 117660227125306) (lf 12684861589) (lf 12684861589)) (lf 1663171) (lf 140202833862815) (lf 3391811)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 136904835899593) (lf 3482023))) (node (node (node (lf 1302663) (lf 12482723847) (lf 1302663) (lf 1302663)) (lf 103915996881045) (lf 1745043) (lf 202317522370640)) (node (node (lf 18143619768341) (lf 15033630744) (lf 18143619768341) (lf 18143619768341)) (lf 68723570810909) (lf 999920078253801626) (lf 3293453)) (node (node (lf 12819095707) (lf 136352864600136) (lf 12819095707) (lf 12819095707)) (lf 125907840344261) (lf 15101305049) (lf 3178833)) (node (lf 58827831861283) (lf 129206509461699) (lf 130307900137643) (lf 3219847)))) (node (node (node (node (lf 172037) (lf 10200743941) (lf 172037) (lf 172037)) (lf 4094009381) (lf 14832738507) (lf 8389501005)) (node (node (lf 10109040946669330530323) (lf 16912449543) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 450585) (lf 188022797295638) (lf 16980484285)) (node (node (lf 10404224882845128286226) (lf 17046683688) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8523341855) (lf 123709890928797) (lf 3211553)) (node (node (lf 2886000675) (lf 15034171482) (lf 2886000675) (lf 2886000675)) (lf 127007083520195) (lf 1603336999258325028) (lf 3277149))) (node (node (node (lf 40134926082057) (lf 14630469637) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 6375989319) (lf 1957999)) (node (node (lf 99516339626131) (lf 14227767313) (lf 99516339626131) (lf 99516339626131)) (lf 33539064487979) (lf 136904298930389) (lf 17114833145)) (node (node (lf 4093878299) (lf 116560447045686) (lf 4093878299) (lf 4093878299)) (lf 4228358193) (lf 69825364418591) (lf 3375413)) (node (node (lf 125905692565667) (lf 138553766936676) (lf 125905692565667) (lf 125905692565667)) (lf 114912455614661) (lf 13208364209366475784230) (lf 3424615))) (node (node (node (lf 1679517) (lf 139271) (lf 1679517) (lf 1679517)) (lf 3959857203) (lf 12396576851988690042896) (lf 131407411994831)) (node (node (lf 100615582834835) (lf 16912449553) (lf 100615582834835) (lf 100615582834835)) (lf 103366643761306) (lf 1558297154291458122) (lf 3350935)) (node (node (lf 2214846491) (lf 126456320278586) (lf 2214846491) (lf 2214846491)) (lf 55531042021443) (lf 140202699612319) (lf 3293509)) (node (lf 127005875298467) (lf 58829979639883) (lf 136355080077512) (lf 3424627))) (node (node (node (lf 1695903) (lf 14227767303) (lf 1695903) (lf 1695903)) (lf 103366241058964) (lf 1794243) (lf 202317387923504)) (node (node (lf 88520954929289) (lf 136349643374616) (lf 88520954929289) (lf 88520954929289)) (lf 139100906021037) (lf 51133398294557) (lf 3244303)) (node (node (lf 14966841503) (lf 119860995244116) (lf 14966841503) (lf 14966841503)) (lf 8412634141899923931268) (lf 8302034753247350751392) (lf 3375445)) (node (lf 102815948431523) (lf 1053955576194228418) (lf 1071986469458493610) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p2477714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c57a88dc8dd7232402b805b11b214b427c87db05c6231429a86a511c2016402b86950ffe1fe43f788090fda1e5c40384e10d5a0434188868711ba0c3c3758b3315d20a323edc8c5119214d402b805b11b214b447084f90fb6202c3fe87fb156a22c424a827a8fb71f6c35642c38d0e14d43f587ed0fd21ff43f788090f32203416148d995862d5446e869d0d422d4c46484f911ca233428e88c10d0e2d3c3f587ed0fd20d643fe87ef10121e6440682c30a6a231446c86ab0fb70c443ed48d9903a219432188d90bfa16c40d489de8fb70c6445c8aef05b50b0e3ed84e10d5a043418882c3162128be04a808f145d1f563eb87d496ab1b144664b5380e6015c03a805b169a237434e86bf0ce617442d586c5092614a25a8c10b11512d3e3438a9b090d2d3615a88ac95eb0ab457a88b0969714744664b498aee23325a3c3190d552d163038b3e968719241c88b41951e1aa2241c013002e120a59fc5830b391bfe37f806e967b0e442504b3b857222b259cc6090d212cde1e888bc942b28542f546e18dc21fec3484b358c32166a599c091011e131c58f4b3185d21a52597c0cd093d2bd615082b715f622d445480df018a2bd2596c27b16570b8c34a4b29944e1fe2593c677164b201c591c8090f9d2c8603a80730c0a186430488d111b2174433985fa8dd722d4472807300e20cf454888070dd61fe434a82e305ce2c4258fc0c502152c76549869496372a4c3544b198c922a843544b178122023c0738108962b19042c485b6895f024404782a1056e22d445480e7095e0422589c1b514452c4616d88b88dc71efc371880d0d512c3e0f58678961b17443394b0b896e1a2a584c1d10b7129160e886830b7229143ee4b07901a2c163f787be8fb71e5c3ed880709be1a0c35483db0bca2c0e31f85fb11b12c0602b881d01ce03ac0644aff85ca0b2257ec78d0ffa1f7257dc091011e2be615b8af7821222a257ac091011e01c4432810b01dd2bce360852895e32a2c3f44aef80e2015c576c0ab02692bae069849e95d301c443280a901dd2b9e375878b093d2b9612b867895c7190c3544ae1890204ca56fcaa514492b76552859c95b7077c2e74a4383be172a3a9cabd06ca290a374c6e90ea52b6632985b695af190c35546998d32278e4f187b495ab0e442dd4ad38ca616e2568c60f0d2518462c1861106ce166a567c0ad04f92b362c186070b351b563fb86d48de31bc40374acb81a6128255dcabb0bdd2b262f885eb081a0f8a563c65315312b1605a848a95871b044664ac18c0e2af2377c6ef00a92afe05a8488957b0d942cd4abb847a07e255cc6e10ff627aa369ca430b351b4636986d0956f0e4424e480390061b9c2444ab585de1a52559c69115472a8c3fd41f183e207dc27084df022e04741f083dd13f51abe18c86ae8ee31fd43b8430b869e10741c14309861601741844ab1834e09f2557c42706f92ab625b84c913212aae2138382940714645014aa994621fe2553c3a30b8d2a9650686868f0320dc524878115471b843f586869543203453086868edb1f5c3b64a3f947e1a1a54fc6050b552a760ef828e953729043f54a9986361aaa54bc1cb03d92a563488a9394761fe2548c31b0d592a3e515849c951b1fbc3c74a8b90121e2a544ca270f611ede544884a8dcb1edc35586e5101d2a265198846950f118c2164a858b122a0e1c885b68f471fd43d147058f561b7e03786df0e092a0617482c894ff0d341d74a7d8cb21aa2399c7ef0e6529ee51d87b094f305fc123833a94ef290c5124a758c0a1a4a519c023004228ca539c3790b5529c64f1878294df1924536c5810b6d29ae2c086490b7129a619782da94cf0e942e34a65848e020a3a0c7fd0e811ece3fe87b294c70e942564a618dc61fb2389c7f50e25297e35684430d551c563fb871494bb18645114441893a11043544a5b8c9e1aa252cc5350dd6201c3564a5785fa0b6a52ac7f10f8216e2529c2e70d2929463198062949f1a543f58a4d8ffa1fea525c6e10ff61a52524c023003e122a523c6eb100e19243554a458dc21ef23c3c6eb100e1aaa373c6e70f0d28c63758a309487122c3db87d70f0929063fe8780947f1aac51ec7e9147720244034a39944e1fa251bc7ed0fde1f4a51ac38f0b6d28ce2c0859e94631f6c341472f8fce1cba3a2c6eb0e8928be1bc83d88edf1b9c3b74a2d872a127422185b694571e3c3f7880c8ec71f9c3b14a298a660e5424e4a2790121eea512c3650b3d288e2c0859c944308d40fc4a1f8b5e16b4214837c9427114c5094a1d8cd2114c0414a1b8416180a50cc5830c0e17aa50bc5830c1e17a250ac7f90f8b20243e24a138496020a508c641135d283e30389ac941b1ecc3fe87ea83af036c06c81d68f831f5c3e04a0b815a1222504c6e50f6d281e1b28486940b07142d84a038a2e018a500c30113e11bf62fe8603045e108403146f18dfa1b5e02a86d70de127fe32085b88da31b4400249fd87f618024fdc00500aa1b443fa86ee93f300143bb87f50da127ce4f986fa93ef1e2c37587e90d0d27d63b889f38fea1dda4f8c62f0c5a018a4f7c3210d5527b630c89eb85de1a4a0ebc1d503ae27a6002806f0daa1fdc37e49e78dfa01ba4f2c69113c71b8c3ff49e1869e17ea4efc47b08fa00624eec2a113b70ad448349d984f2275e15082ad1241) (ReplayFast.packedGroup 6 0x1ea23c9c8310f391d364208798810720743cb403790361e4a016c8170059006e00d874c804b009401b4043804a010a00ec087005e0072008c0110105003e0078082801b00340414019910a00623fac88100311fbe43a80188fcf228400c47e5911a00623f1c89d00311f8645280188fbf226400c47dd90fa00623ebc87100311f3643480188f5f225400c47ad912200623d4c86d00311e7643c80188f33222400c479790ca00623c9c863003101e603c801880ef01dc00c403d807a006201dc03b003100b601680188e9b205400c407b80f6006201cc039003101563a68054800b1d34002472b8e9a1caa037c7a900dd1b6e3d486da8deb1f3437a46dd8f9a1b722c9c7e70b251b663f386d88e4f1f9c393470b8fce1c2a376c7e70dd91dce3fb879c8eb31fdc3b947378fee1cda392c7f70e491cd63fa87348e0f1fbc38347018fde1c0204fc7ef013d1d5e3fe87dc86971ff41a547558ffa1e623a3c7fd0e8d1d2e40487968df31d5437c473d8eaa1d2a0b6c7ad02d91c6e3d6879284471f5c11146838fca1a0a384c7e30d051c1e3ef86828e071f8434145938f5e164a1a5c75706951c063ac834a84471cf4111416d8e3605b204fc707013d1be6384809e80df1c0c03746f58e0201ba02ac6f900a91bce37980548dbb1bd402a40058dba001236dc6db00091b6636c8004900f160440341d78062075a58bc64115092abe01e8b5c943b174c5b1445f807a28720c3c089030d02ee00f80ba837300840dc41bb804206ea06ec03101b9076601981d8872f00d41cb439b806a0e6a1ccc03507310dae011836a86d3008c1b44041811a117a00ec01d008102e600f80b89557175c5854a7f89762c5a237c03d14fd00ae0158aae88db00ac55543b3812a11b21d8c03d07650eb601e83ac875f00f41d84381807a0eba022c02b070100de01b804488d702542374469812a11aa12cc09508d1032601380c88197009c06540938126096212dc09304b506460488190808700dc021419581220652510c2151441284e01e8a1281df00e407740f1807203c20f4c03b03d1078e01d81e281e700e4079437d80560df20e4c0290391064e048819283cf00ec0f341e5807607921c1c02b07050dfe015837e870b00ac1c241c78052071a0e2c02903892e0e0138b8291a31074468430b80560c2a5d3c68104ce06e42ce4ba582b614bc5d1c061061d2e861d585ce973f2c943554b9d87f217ea5cdc3b70ced2e661fc865f0bf52e5e1fc84568f971f5c3e54327864e1aaa3a1c7ef0e852e5629a897e8f8f1ff43e34b938c5217ec20e85aa9723080c16c46fb8df601ba5c7c3ed0bf52e36114820e8def01543d486f6971714d424e4b898c121a4a5c3c2e316e12dbe5b786768dab1b54002475f8f521d7a3aec7e70eb92e1610482d88eb71fdc3ad478f8fde1e3c24f4b83814605340654b8183560b625bfcb250cf12df606988f096f72a4c3494b79844a0b620eac1d50b1a16e25bbc6530d5127ce4f9806e96eb082c16c4b7394721a1a591c6190d251eee59187ba96e319e45b7c693149a1f425b6c3770b552dae17082d9029e1bf231bc6270bf918d631a80610c6d2da62ce85a10b0a0da23dfc7ef0f7e16e25b3c26506420b225b2c1df052518e602f805d0c712d8e1d185ca86530ca45b0c53f0d592bbe3408aef0d552d7e2de8af595ea1efa576c2d905be0cb45764b5d865a284a5adc5270a4a018a5acc5210a46018a5abc05f00c20c1a5a9c17f06752cde13e827902ae0322590c2e712c1287e50f802b0b5d1f763ee868294cb00ec5324b0384be097449d4afd86ca2ba6341859b14121f82544c4f706ae0ffa4f2c5810b06270a37dc7f50df523461a783fe900f16dc544859a8ff71a0c57e849c85870b0c470805b11ba1fec468471180de037438087cd0e211ed6197829280b70b0c02d478b8c1e1a4202dc05915d2016a2bbc2570cfd14b62cd89e50f690a1e04a808f070e0e4459b405b91c2015c02d88c10a5e14b45a988d509360254047886500ea13e42bb86c311ca0a1c45e878b11a2160430c8b030d220e1c3ff83d10fde0d643da859a8f17175c1ec83d706de0eca143cb5311aa2394324852d00b213e41c88b0311a20a1c404877f0ff2121c34883590c0a16ac2758b20850f1e2c3dd8807094216f435580cd03960a1c188829311692d4e4668b530aee1a2a5a5c61916952d5653884868f071fbc3c14b5380b213e42e885d511a222f416188e10c32233428688c116970d945a4c487166727943c146e18cee1b843e84b118fde1ed2577caef101d2c0e30c8a6f16521a423b5c7ef0ed514b629688c496032ba402c4afb8b12194c5844af58fde20343554aef8f8216da574c50d11992b0e2c08619157914b623c80588a5318fc2fe42c380b2144446640598122023c02b805b09f223245a480590a5214b436086c50d421a7447288dd0586231415b88a905422bec0858b0111692ace1ab83fc80b32d2c02c49df8722236624e85b70dd71f043c8452b94de2c1c35640598dd6232402b805b09f214ac46c88dd00b211c446248d98dd6234447087fb89f21864559405991c2234402c805b0d8618f447286190a6a1a443fc88090f2e201c26f86a915c60f6c58146eb91b2015c02d852d08e21baa3f6c31105151f6e2e885c88dd72d2402b805b11b214ac29686eb11ca)) (q (ReplayFast.packedGroup 6 0x1aac3488693046e30640a4821d0dad08de3248619047e08dc5358c438f7619e261cc6670d79306621f816b13cd30261c484a093ff16244ff4b418b4a169c216470d801e004401c42b18a7229f2043c08d010e0ef445d41f38a721aa20d2c535132503e612f8c2118720ba415488ab104621ac18c80f905620694343891b0e1a133425984c90d5a0c8c3558a5f11ce243c485853f0a6a190c05a806f03e61cec3ff87f90e861d1413a8349058d0696174825f0fd61fa45308a4d14762cc461286ad0a0a141c36b81a48563243426084bf11ce0ac448d40f990d6208c45582e904be03e443e891b0e1a1ab419186ab14be18fc32186491232245c5a087ff0ff21d0c3a282c70592059403789e70e760d2413a80b30e0e2f5c608891496830ba434986050c3224542fe85d118111c36242882311560ba412f880d10161d0c526874716621a4c61282c7059213f428285070c0a186430481ef12221b7437b891518322462251c535121d06963a4880d05920c8c52f816513cd03e6435882311560ba412f890d01f2313440583230d56297c32181a50ffe1fe43a18745058e0b240b286f500de1c3439d834904ea026409e82ab01750d260cd821703f5069643588231156312c239891081f32434435882311560ba412f86ad101a202c3a18a8d149a1d1c5988693184a0b1c16481410c3e186428486dd0dee1bcc08e870d0e521c1c0d281bb0db209d41a48c4308e203e4251890e871b193c1c68b408f0f1e1c3fc4c4d85d2097c526874716621a4c6128c4b0592187c2c9c1410a1107ce174825f16621a4c61285070a0a186430486dd0de61b5c38c89e7064620344058a8d0e0e1d1c16382c903e604840b0800109420e442c94c4b8a7614e4174825f1662309426e85010a060b2436b873d13ce204c1914c498c3219da3c7c78f1019037605980dc988f1fe43a584de988b1cf44024c43823a045c05d4c39984230e415486c512391c1637387088a831c142a04c4186a630fe22583ac987b2a3455b4b45836a2d1261dc6a915c619244e14c39855221f448d4c378eee010261acacd14f62b8a619c2bd0d5530c6046808b0cf90c8e19186510d5529463188a50985f00d401884a0985b010402a877c9857139426f811d022e13ec4fd4c2987e60962613c68d0d9530961758c238c421a4a587ca6b0c322c3c5114c21982a24b206ec0dd093d307e30d867e839b16340e685b896d30d3c20e837e8eb71d6c36b81b316d130760fd82c68b1f163c36c4c1b8b0227225fecbfd030d306638c873b13fa18041f98c13035e09d405981210e0e01ac5f2c1a517c9305e26787f6982b0aa44894c138b5a16c42eb837c84a7094c3108678982317443454809899e2022607c0e709760422606c099059d302e3fa860098131fd42d64c079396160c4de4c0588ba182c33b4c0388e611c443c4c0189c2102c2724bff8eaa139201fc03f07752ff637a872097f707842e74bf983b60a2a5fbc5c71371299e2e98a6697eb189c3514bf38c4e16c25f8c1ef0bf92fbe175869304320b1a464c651119122c6192832313cd1fbe31287ee90bf22c40068011001e1eb23cfc3e50eea015442f800482c3058404d81208a13142436e879e97db003c3cb4beb801e1f725f4c9e30d252f9e04b849e97cb178c0fd4be38136127a5f0c0b309112f7e3e08702888314f42204bdd8a7a2a3c53e4bdb8c9224c25ecc64312652f5e2c385850da92f5632189b097a706ac1064bd1862625425e7ca310f6216725e6c36509152f2e1b285a09793190c4dd4bc78396218a5e2c011001a00ea206c5eb081a17c25d8c5af0b56069c5d84bc38c5616c25e0c1b50b412efe2c283e4910b13ec4424bbd8c9226ba5ddc1a90b612ee646988930de12ede2c48756976b073c0e689e8976716bc2d58bb1845a07125d7c2a912352eb6073828c9757095c33e4ba98ee21bba5d3c1e3002e069c50f4b6394561aa24efc58913bd2d762c4865315a71d5c40586a89423114c1d648eb8ba2171a464c24f0cf9229619283230de12286066828c913b04744fd48998daa1c3c06e474d91920044006800f0e99225612f875683e31d2c3e281f10bd52206440811e91232104446c7571015222601a8439073200143b2488586ce121a440c71513cd21f615a82ad120921e64db899f0a6a26420fec1fd0bfd21d62b08563002121c61058b6a854f0a9c48382b911d50a9e15382a511cd21b61bd85b090d3091412481ac90cb07742e748638b122b4a426c84d10bb0c64356485590aa273c30789c090b319042f44855939e21144e0485193ca183c2cd484d952224ea424c7cd0f3221162c1859a90830c84356456988aa19cc014c07d0ad9009e014802704f915962b4807f0ac920f603d80770ad920e650889b0804b023c0124835906a241c14f88e6906b0acc14e88ea9063182430c89ba9037004c40d482d80be04ca414c03d0076173a412c5fb045218f2410c1ab051520762d887f583521fd240dc0c1102f09f413d822b038d205626188098baa1a2a3fec4c30fef175c34542298bf608a430147f5844a07123f7c1b314451f9e12e8ba6803320f400c47e590721fd23f1c82d0fdd1f8642c87e68fbf21143f247dd90aa1f8a3ebc85d0fc11f3642887de8f5f20d43ee47ad90521f5a3d4c8210f991e7642687ae8f3321243d64797904a) (ReplayFast.packedGroup 6 0x343e36f87ab0a853436068853f093d11065458a3b088122b623f837c915322a415988ac828b20344058783149a05142434d0b94e2327a46ac8d50fd5342623e80c904fd341e21a84430ced34163628b4d969a23725b9c20d0c052d462ef85c69693228424f4add8c0e2b7259dc27d01422cda506c687141a167a580cb73162d2be65268a5295ef183c2ce4ae78e1602e254fc5010d2114b630c852c945f18245a448d5949a232627e8690917b1f445268b3890c31ecc3c6481984ca2f7a15cc88d0011021615c8084882f194418e86b085870eb42e3428786b216aa110c10b02120284079414586b22a7c3484085810a0b0c4604085915a051445e8861010a01cc038881900ea1a1c3f587f10fd2290452687d51516127c01384a1198614fc143874d119a13e42888b4f11c20d841db86950d22088463e86d71192279a161cb01050e1a1c57387e8828b051416182870d0e1fa4545849f057322b4048808f019a0ae457b4287812a0244298857f119905160a288d5012a024404785d3145e0f5c1ec88c1070e0d64143878d1482122c0568b3b16a10a1e048808f0942033457c423f967622a20a2cb190d0e1fa45138a3b119a01c403980750a6a1d340488531012a15fc28688c10a22238427c853d0a7e218404288190d0e2d3c3f583591482293414384890d221a540a2841704421b5c4f3865b0b7a08fc3554d0388e60e0a680c2e7127533fe17e82d899fb181c2f44cfb9276259c57d896099f30a3c658828c99ef00540644cf584161802676c27d04f2055c6764cf384f233c617c82fb00c533be13e82790b5a16bc0ab842919db08bc0314ceb8d221a5430f82ed0ddd33a6240847f0fc5339e215815b00c5220627284df02c605044404ce5916a003c00680110fc5338e01180210b4133862e485c7073e077c01e40c18182031c09a4cdf9152003c008800d0f51316e145828f02f603ba1eac3d918b60f5266ec6411265336e4828cd9853a248266bc27d014a2cda62bc2550de1001e0038c568e1b001c3864a51800e294262fc00718bd2f160038bc490e3001c4384079800e01e241ec007107901de00380768073001c01c407b800e01ea01dc007007500f6003803c9053001c4144b5b800e2d6a5acc00716b12dae0038b6a966f001c59b4a03800e280a502c0071409018e00380628dfb001c37e49f1800e27c2500c00714013356214837e99a719044ef4cd18a6a1aa2641c5831905333e20e83fc999b053c0994ccb844a08320a8c1510269332632e85ce998f001c04189f1060a331c3ee82b704f6030c3d44cc78d8a1f7a662c53f063e1ac2661c4a1087e127a194c3290df527ee0d981b113f52a6e54d848a98ef198463b4cc1949a2c8a312c62505e21a4a65fc17501dd32f629a8ae2997703341494cb981a214dc24f4c8399061a1a65bc0ed052529f629e8a7c992f07941248c96996b194c35540278a6a127a005c0cd06220a32004c5350d59001e00480070016009c3d682a90f2d32ce331855d0d7932c612381e4995f1904656c25705de2dc2655ca4d0ea132a63ea8ae4994f190c5a34ca58c8219e2651c2fd04fd328627e8694993f13f42444c9d86620b6264dc0b30df1326610482e0992f09042fe4c9584960cf2649c20906620b82648c20f05bd323e3568a5f0a8131a62ea8c689847190c50c46558caa1bea17ac2f518452bc657884a0991b0c44645c10d05b532262828690990f08e437d443d887a32161a283e2990728c43f44c818c8216245224c7f89f21222208c40f0822121a63ec149028a122263dc63f0d610e3629e838c98f30b9c3494c77841217f263ac5850b0e1b42639c2ef18e3095c637c64916e131b60c18c6b8d1215fa634c21d0f39319e085810702e2064a632c5c90b9e318e2ea83ac98c30d9c1af89fa967f06dc59f4c5f8c5618a40314c5d818a09ea2ddc4a10dd616ea62dc355088e0ec262cc393072a27a262bc303060a018a62ac2db044e0b82629c2db05be090c5c64c4b8c32095c405880f149a1f54625867e98a3160c321859b189f2b94626c7b30fa11d6e020875b0ef1312e30c869305e20bcc1738691173610440368431086610dc21a85090dde2b9438987d30fa22a343aa84e5023e026c2524b9b8d261a4417982f1082230b2519c28f0516028419680ee86d30cbc16c436388120da219fc8cd001e00343ef42858b0e0984383423785ea1894349421d8c32160432483630d5608742db87bd160a29343e98693067e19e210ec64906c61aac11b83110d52160430c821d0fa61f445888b05149a288c2cd8a3314d61a4434981cb082a052410f8b9b0e0e0a1414588b2973700d4626421d8c920d8c354843f043a00d4355823702d6160430c8c310cee1bec3bb8b9b0b3628244008691082201025cdc43f161f103c02043638c92160430c880d1016203c5888b05149a1f54511859b146629ac58786910d2630c410f8199082a052437b872913d606e210ec6490b02186410e86a9101a203c58887d51736166a10ec3910c92312c324861906c619e410e8a330f62282451d88010d560cfc3494363806a19242c086190fa61f443e78b11149a28ec511859b14661a4434986ab043e0d8c0a48237189b1b5c60c4c4b9862230c3e98b11158611c445f421d806a19242c086190cee19e422e83b70b361ec45048a3b1002))) (q (q (ReplayFast.packedGroup 6 0x2be44c986931b761ffc164870717e304745eb4af98c52174447585c91af206ac30145e388e211cc4c782390d5636fc4cd82e70bc61aac52f863f1186220c41d86431b76265c5f882c68bc718fc2388d99133211dc23a801904ca25043218649132e26542fd81df102a30fc2e7423988e611c46df899b05ce263c6e08d99133211dc23a8019032e230c441883b101a202c5828a4d0e8e357c3028af90d2a178c29d85390a02140c26e86810596086436b89e7047a08e430c85b9132630444ca4af988e211cc6df899b10162be41738d99133211dc23a8019032e355c2f1825f125218644c981c10b62125c13e45e3931e140c280880b0e8e293440688c3110620ec16382c90e0e2fbc0f7811d0bc61bcc4cb86d90c0217f42c2858b089e264c4ca8ccf1b8717442d54dc188e236644cc84bf132136fe2388d9913321b144c84a118b9228442e54dbd838216c26aecd5d0ff10afe406880b0f8e1c1c15f85ea9b771d1c39e880b100a0c8c3568c250d2a14ec28085030de136e624b827e9b6f010c1e84db5840e003a6d9c0f9125136c60d58211010221a46d7c5cf0b92174c1d64dab83be1772436cdab06060c144364dab84fe36ac24a8a510d4536b616f8177026936ae063827e9b53174c55344938b620dec2498da78d46369618082ff00c521b60318a5110d9368e18d89409b43286c2fe8a01045e108431e4d9f86b212626cec58315a2183c50a4d9b8cce1af422885ce9873155461c4d9988e2365e15a890e9b2b04d4031817705fe07fc16c4a3d947a2d1a673c27d13ad015e02b8ce699db015c6764cf380ae33ca677c05719dd001e02b800694a3015c5284c5f80ae317a438c05710e1003e02b800e801b015c006401180ae00425adc05716b52abe02b8aae96b3015c5ac4b6b80ae2daa501c0571405117e02b845e8087015c0214a1380ae284a031c05700c51bf602b86fc93e3015c4f84a0180ae28020a8c2df05b205dc0a84d93935200244ea45cd80ae2f140068011001e00f42e64d9182aa31726c6c0c51b192bde2c18af697d7015c0088bea9b1f25140e889ae99e3015c6784d8d98ba09f46c5c22b1b13056c1864d8780ae17541e983cf099e010a6c2c05713e217f26c1c05706020bfc169806314060fcc27b4bed80ae00445f64d2d80ae0a3c2e58d2d0b91360612481e28a37015c28d851f00c535fe32488dd91ba29aa6bec6010bf60914106479380ae003c00680110f2535ee121820c9af3112c1a983fc8df3005c1fb820e82271b5c36a80b102261be26bbc0eb052535d600a80ee9ae719a435e4d4182ea35026b8c609126535be17389229adb174c2e44d6b82520b7a6b4c2030bf9359e49a82a1124135961738ca09ac71f5433c4d61968e357e5498c789abb28ec5a34d5b83c217226acc359145d068e0d181fa9aaf31e46aaca9310b9354e42e89229aa30d946a7c391100d353655486909a970a546a4c2a9120d351e0bd83389a8b01742974d438c3225726a0c0a7026534fe30c8ab5125d34f6493893115862492386c057001a1c3269dc5810b35337666e89309a73260427e899e9a6f111420d84689a6b2f7c58a4d3385c206ac0f24d3180ae003c008800d0fc134be30285fb106134b60bd8a129a1309245e2c057178921d602b856310ea003c0068ce5007600e41494c518c0e314259fc4711a1121462f088508c27184c59f466d80ae0534031466b8cd60204336475b811a1d6a06ec0b501b934ae30c8b7093f700844fd4c59806a316207cc26f01f12ed60198bb49773212c5dc4cfd8b0633f2444c34711112b662c48ad89583160c5604c19806a30621b1c34506c52f9610c8be497a709045e94ccb8352332a694c057001e0034008879c954f2a9c6934cbf814e32fa693c057001a0044007882894cb015c5324bc5801e2f12692c01303822cda691c4bb0d1534863fa82d89a3f0cbc1454d1d81ce0a3a68dcb371676004c67c4d1985d21a4a68bc6870fd634165268c78991706a40e34c3d85fa1a8a5cfc0ad05012d3610585fc95bb29042434a7f8026069c59b41998b0e06642ce48e58eae1e32470c58315b9237658386b0919b2c74355405780ae2332462c5d50b8d230618f86ac917316042dc48b5839206b2454c60f0b062b442ce82e3095f06bc13c423f834e071a04ac61d0ddd024618d858103a22bd42dc40858c8601d65cf8ae480e330f4406405780ae2d34472405989b617a202bc08511ba01d403880571182024402c8095097e15fc35288a9093611cc2b7408580ae230404284af1189021602b88c1047e0212454c8c500ae11c4460423f898208fa0b3c535156d023e009813280b3015c460850d00b1020e3568167093d01ce17985070d29016e2828361090d015e6828b4d0d922d3447288a9090a0254048808f00e201d402d84cd0afe015c08580bd00e60c4418d8319116a22e453f828b0ade13cc23f82e10356020a3a6caa10d5901ce04888a9099a023c5a688e500b602542bf853102120334356880d10162a34039849f118901ce3aa8a4d00e5015e048808f00ae042c08480a1019501ce048805b012a22a4266857f0a622d3468288e100e601c403a8a7f0a8e0cf43a684fd1942294c27082e3191622e262bc25118ad345631082550cf12d363618b4c9a27137c34883db0c0a17ea688c33d03560b82193c651064d) (ReplayFast.packedGroup 6 0x1841864e5387860d340224e4185de24ba55ccab91015156623985589c0b2824628c80118f122d64188c51137d15662ac80171c0a22d42d38a0d1c4a003c097817f09ee23441f9820b06fa17f42e986729c4b091c706c205035928361988333001d22d67028559002e0c441ac8383061601140308cf5078638940bf800f14ca0814198832b141a383461e88b49c1b14c470f8e0d1c9e1ab44068b110b3620c4628c6071399283610285310baa06b40d78a0d0d5a20345308687137a246c62889ca941b27044e78a0d13a5389667a83111c2613dc09782d7001e29941258331065606b443281af1c1a387c727859f1c4a1ec44e68e41138d393e48a89b91376251c725ccb5160e2bea712c21d1c49383648f89d51392273c4a8885503a21ec451389fe9c0b156472783c9079a0f2c1ac8e530b4e174c1bb85d71c96234472c800f1c0a38343664bbd977a1aaa706ce59001e05cc0bd8e4903d206b410080630d9e1a8c003815719b6040c7068a4110fa262456288fe9cb3092c12185fc9ca7156472783c3002e0d641c1830b1c9a017c72581af0026003c099824b09ee17ec2988e5308f221942b685d90d8a387c1888e550d5a20344058b11149a167c4ae89bb137e395e1738b889cab247c4ea89c11392259c4e782570c820b9c6954e53802604cc728c6b909ed393e00b804506fa169c20e8e4b9c9639360bf817709ed392e0078a65048606b2724c337066a003a723c07f01020cea722c14d0265390651d8cb495ab26744e48ad512f5156623985589c7f38fc4df4a8184be2a0271fcacd139938be4188d1912122f044ae4e2b926224a44998b17124915662ac808100fe005c1ac8e2b0b4e38bc1f583f9088a1134609837d07960f342e9833b1c7e15fc3608e4104f2391443e896305ce390a722c87d13a1390619c82e3187e05540d681910512041c0568e45130e26144868e411315391654d8e43938a246c4e589d11c83095c320860916e12a6e54d86869c7f1b3c3518e2d800e38b271ec1070212054c0654e3b8552246271cc5890b7138de4cc8e35855a24a2719c9870b122612152c9d1123a0a944a74d8f9b1e244a717c559010201fc717833a9c63261c2f189849c5f38ac2d3855900fe005c009855d1c5204cc02f814d029e052c609837d04fe0f2c1e4857f1c5b21f44d94e2b8ab2020403f801700260e0c185805f02660cec714c55d09ed385640686ac9c1f26ec4c989b912e2382e1c88ad89aff26ec32989b88ab311cc2ac46b1923e24e414b89508ab338547058017062235fc2eb85a70ba20df4707841d0a6215642a48cf50d961a8c16881ad039626bc66986490d62203458288630b7a25d41c8899699a726744bd89cf19a627226bfce151c16005c188835907060c2c0228061084633d41e185d51c3614c42a48c27136a30f435181c905a206b40e58e211afe389e4dd85e3137135fe6bf8e25922e388e62889c29c43247c15489389c3f27944dd85891371387610e892e9c3733d470cc66b08ad383e23c85a71c16005c1be8e0f083a33d427b866b05ae170c0d64e178f62282451d87f10d0e272c56b89d29c2b382c70b8e0b1c2a1b2270bc5490d99384624580ad04f528362c18a0c9c17020400b832f0aba38547088e0b0bae169c2e881e908e606b41be82d7083a13da70ace1307d6369a709c4f705a61a8a708c4731c16169c2ae832f01021adc36784791c1e0f2c1e183c90ba60ddc2bf845703d20fe40d682d103fe018c0a9827f1ace21f44a689c51396246c12e8c809c1f169c00b837d083a108c27b845705ae0ebc2e281ac9c1b1fac343894d053223fa705c55d002e1adc70584730706011421183c308ad382e239830a9c1311cc1c185d71b4e1b22703c30100c538162a681730afd380e211837c9c0308743cc4dff885617ea6b5ccf11ad537f60bd817505c137ee303858315d137e64e384fd134537de012810a9bd7003c6f54d358b1234d26fac60513820c2c2fd8607139d37ce3c68aea9be3197435e489d822e22726f7c30b07a5158e2b18561178932de19b85570d7921d63048cac89572d143038c4e875332dc2b086b90d6a21d40f08293075212ac4324cb788fa37bc35e8cb716ca11ec01d82929bdf0cd419b86b71bbe349c23d807a988b31141644dc985d22e226bbc335066e004265bc0ed1b910ea665b82931aee37241d48038996f0cdc65b43a98752173a6f6c3db09bd37ae00680110fad37a63038c4f0b39379e22a817f0496003a6f2c6610cbe1c326f1c7270de5378612b8b709bbf077c0078667174137760aa81909bb70044006800f003137663f88d638c12358a1a1c34307c9375e33186bc9bab01740e34dd38b9207845534dd1888e0eb26e7c1c104f937360f08dcb866a0a2a6e4c6670cd21c326e3c1c319da16c26e2c3a1095915ee0128107020215ec2684657865e1af232ac6570ca9277e32989de95e32bc43434dc1818609ea6dfc4fd09c536ee301822917a5357e23f84810f392e4617f8b90987f089c10846e3866a35ca11cc3190471178e32986e310c508e623884731b32266423b8475003236fc4cd82e71b8208e4355863f0bc6190c3248c3f132e2654132825f15f2250449481df18b6205462e80c519aa08bc02b8498987f18144c786ad0a761aac31f8a5f1186220c41d83230c8619244f38997132a)) (q (ReplayFast.packedGroup 6 0x11b41c18045070a0c2c729805f07962102552c4f70afe05bc0994841890211cc2ec8e2f0a6238442a5854d0a923a54731886503ba2a9431f86a9101a0a2c53086871081384645a8e109c5f22d427b813302de15fc708c9b30d0e1fac3d98a41149a38fc34989ad1c5e0b8c42289871c2224ca76dc21d128d234622788d09db30c6c49d4ed785d20b3276ac2010c0104b60ba812d052606ac03b4ed3960e2d1a722ce4504fd29ee146828b0072076c3864321864224fa420c963137a272c4e8894d0c1e210453d88449da30c844a648559382273c4ea885513c61e2a4f7c965138e27344a7865313dd3b3e18c895c9d9b0c644af4ecb86322592764c31912c13b1e28a846c9d4b3a9434a878b1641024e23f80929c47192432189c28ab3152422b40938ab2109c0498e230b4e3b22711c559084e340a049c47f012532461958c90961b2c347118983159a261a711cb0d1c462d3c56689ca9d73080c3004b3593822cd44ea409388e6024a5cbc55d0cc62e5a049c55901263ae2759ce5904063aae2fe860107f219ca725c17b0e190f0e4e989cb12362714725894c846318244a540938ab211b401585d30b4e0f0c21380930462144c03182a5840613ac300423189d633d47424093865e0cc4049842709f20d6475585130a22018c2408231054a3acc657423199e208c473dc1ff1d8d32be4e5891b138a24d4273c609195d0f0e2ac84271cf6169c23f8ec909ce0f0c73d8e590ab2109c23984eb005617ec30085d30ce639ac10080630a261b326d9cdb313393b262398c129d8f1f945a787dc9d8b258c5988934949f293c34344e78786156427586b70bf50f0e2ac84e707853b0e15789029d83144c03143c388fe0f0a75fcb4f13153af60ac815b04fd3aee4ab80d311d9339e4e6897913362c5c4e343c388e639ec2d38559084e00ac60983c30792174c6738eb98d923ade28886cc9d6b2d3c4aa4eb192aa263407c892699cf109c6098eb119cd3ace3438b4f0fe2261c4c2890d127e1f047374eb18a223aae27c835913662d3c4c04ce7884e304c367851319ce02b427c83590902032c13c82e30e9a1a543ff8783091a2624754c2b51219339e7548ce712c6272c48d89c51cce2532754c4f906b212042758ea90fc21f9451787cc9d53392435b84569d4b294c4ae4ea1929e3a7e14e891c9cf711cc35d85589c47260c5a789bc961b1ee450486e70fe21a1c243898895d30994574482d922e388c4dc474d93162d3c4e846bb88fe11b22acc4730e9a156418886bb1cf6120441685d706de3a92416ce7b02fe20b43a68e590d7615641888e930bf611540088b0d1d4139ee35d882d0e9a39642d38e7b0ab20c4423f84811d523a0403d87d707e63a4c60985d317d634a43248a3e8d7720b474f86bb09e217ea74fce7b06660cbc416874d1cb2169c2ac847f09023aa403d87e307e6304c74f49e199e209fa3a6c4731cf620b42ac8311061639342408ea913c217ec35d8455002214c4022807b0e9a175433949e18496278403c4ea989ee0b5c3004ea1801a3a92740c48100ed277e74989df06f9384e4de89d313a208744e249df80c235f2416c559105a3a0473d8e631d421a8c17f830100c610741bb83711c2614c435c89de9d4b1f5c2988ea49d4315644168e7b1cc63a0475085d109023aa4755833c9d5f1f8c3eb87cd0f2e392c3ce4ead960e32d2755ccb108fe39c2754c481065e39ac67280111a6234a45f687cd1d4f39bc621c2570c8218246214ea18ab23a8473d474d8fba1d343eb4ea58d5a2a843ee4ea19d421b224efc479090201ec74a87d700321f343d789df0f393a8e008833e9d430cbc1988e81090239ac6728e9f85422faa6e4c963139627446e489349d3b273c4bd89c91602267274dc80d1d332c147464e97939a253c4e38afb123932065c4898696073a5c58180f912c224ec4af8c8112113a5e49189211266241473389309d2b19c46934bd997b224e2749c41d069e0df2748c64912bd28e64e689c713a21a1c51c89fe9d1f258c4e980f912693a364d789b1128a39bc4894e8b92ca275407c89369b6736cc4ab4e8996760a3a743c609139d3a1623f8e8389021f7a740c07f11a2393257fc25f15fd39fe2c4888d196939ee2ac8e7b08fe12047318077067139f604083389cf7156473cc47f090239de01d8e7180720a3a416c473105939a6468834f00f5385e5888b050b36383a634c3c310930d341d6482d8ab20c2c41688491c261ae470b86c518d1385e416830b109239a42ac83591c261ae42988e4d0d9a15247388aa498d311fc23c848110792126734882d0ab221246348e169ceb12046af87e11c021f5a739c03919f131a6240847f008a1f843eb8c690f31385e424831106b2120423f87cd0f32385c5664e71802200343e68c350f3121261858e4d06b20cbc7358ce50022003469880450f9a1e6430788490f62282451387f10d0e2fac2ea8bed1a5239be0e889fe9cdb0ab414a894c9ca3273c42a899d139225ec3d88a27162d20b61858e4d0ab239a419d830b1c9a39ac4168e509cd711fc240807a905b0044006882d070539a62ac8e62954b274c55289c1159a273a722c0a31c89399e1328c809ccb029c0778e450215398e23f848100f139864da821d135d397e418869290ab21544ea4e5d926e0aa448e43858792108c1c24e5b80be) (ReplayFast.packedGroup 6 0x152c61c84f71be21af46b9812f0c7e003c5f68d310f9a083c12b8609170e0b62681ccf500f621d62fd8deb0ce515a605085690bb90cfe03b833e8ad3169c1bb8cf2854f10741858cf10b4e0b6416d89e1026219b410181ff1cd1028635a88751d8e1a8c0508b571a05028623988750d6a3b1c05086a3060a001c20e83030d8a0a9c04980450baa3afc146828b1a82072c11f84f71dfa09f42988569015a36ec70f8df5187620345828ee89beb0d644e0898d1bea1b4a014c08100513b7603c807b00ee306a718c9c7137e24744a78e018c920242581c21d12b921d62398874954b03e449749ef83c20a2a43acaa518422a9405086b5008a17541e5838300c2017c185838508da0a9c0498e011606395443a89ee9c0317ec6be860109023b747004b03851a38dc6a084f70a92120453d4aa5854e1b2c05086b5008a17541e58385054e024c236830b0706018402f8e5b04b609e40e381a9034e004c3008edd154a19ac2a4824d18351ad62398b030142175c2e885a7054e024c1ac8c1300563a4c02f80610d6a1a8c362830708f209f40568e311e0e256c7118e9b168d38c6146828b1a82072c27b853119a6388c71886a9101a3c363c1848a96bf0c6c5af48759e0e21d407c8cda90eb24244af8967124625843248874960711cc5814f0b92963c2614e89189e0f247c14e8950960702842eb85d10b4e0a9c0498c1300561ad421185d71d2600ac2d3805f1cb609e42e8866b0bae11e42408c21075e156458186891dba29ea581cb0315a90a9e0508f07054e17442ea847300893c1e35f80a09e07278c2cd4eff92ea39bc48542a788e60284153838306161b0c61086c312b6018409681c7035218044da89ad122620e41738ec584ae34aa75fc9131d7b0a744a242a78142169c609812d0d86244c36182a9125904b672d827881430a9c050812d0a22169c1ac89b3140614546ae84f9169e3ad615689269abb0c0c13c4d55921a0a7449f4b679aaa294a5aac9630a5f357452942c58c922d1a096c0a1054e04b423982c48a1b0b9c1778922858b109c27c85a706b214bc16289d11312121c3c187ff1d7a3b12162c4f91d6a1a1c75f87eb149a2cc475e892c825b028415385a706b204b4286898913a2258c27c8b5514a504b609682c493b71a54348860916410b1613c887c825b0b8c28684f906b21a1c5a787eb1496262a050c2a71e0604b416286a31dfe024c23982e30b4e3a4c1be805f16ae276c48d829d129a0a3413e828b1b5602824edcf011e0a1a1c3f48a3b09022d1c42e863f0a6220a427b810d1a822d9434387eb0e8e2d9c4ed4f05856a247a781c12d054e0b143518eff0bb93c0615a89089dff0ddc003887d1d1d27be74b8b0713dd2b564b389cf1392247c4a8826503a2162456a87029dfb2eb468d49df93be194c4d74ef98d5a3be47644efb978a1c341484ef98ca63b32768c6090cf10f0e4b18ed107853bde2408eee814f029c01c4e439c86258c17389d097a32f444b34ad58f822b5271bc17d1c6d3bd64b389d51d0e31e274ece9d13a538de0ba84f693bf2d1c4ad46b59d260df44ef85fb0c0237ac02f80131c0201fc33942c5825a1b22099c9af150625ba096c2a702661b04351809308f2120409682c5199a36c4298855d0d6a31a47708e370bb93bce4ca8aeb11f538de1bb80071c5a258c4e5891b138a24d414e858904be25343ab878d1dde033424f8e369ddf0a4c5e28eed007538b6156892c9b631af446884f6858b0a9c2d3809319660b142fd84f10d790b162408edf1ddd04b615381330d8211cc35182e30126157c6d88e2d1d26180427b81ef021a04b44d986870fd61d1c4ad82c5128938b635183771c5917e652083c9930224b456288f682670a9c2d38093026601f42af8db11be2120435e80770d9e17741e583c906ee15fc2fc8171035a0a340f442cd859a0b2411d81fa8bf317e410084f7024a018a6d8c55f00fa01fc2d3847308f2120435e80770cde174c2e1837d035a01846d8413388e604ca778c93d156e2522099c2a70b4e024c367854b09021af476f813309ee113c777cd0917da003c3868293053a33a2099c13300be052c1be83cb079215fa776c1db05253bae4c2897d156e25a2774c9b113fe26ba76fc8691cc5210648d829d12990a9e4208ec708e612041c18045070a0c2c02f83cb1dbe3b743668473054e394c0498e110bb1378e6f181b895d32a6c0a38b4e854f2104763848108e60e14185838300be01141e58edf1dba01dc366807d00c2084403f83cd07961a8c185809306b2157c27b86bd16ae05bc0ba866f0b862d940d6827702160a9c5744ee78cf23b9612b891495d3258c4de89cb129a160c3038ae89dbf2104239830b1d8e12041c1805f026613dc02283cd0796394c0498ee50aea15242ec847909023b84684828b04423b7a772c6cd108211cc1858ec709020e0c02f813309ee394c2ae86b51dc21762771c26512993b86693886510513b7e153894d053e23fa050c0a100710b161328313058921064208473090211b41c18045070a0c2c02f8061079617ec3008d7d1c021b3c76ec54d154938060998db508aa13da6f5c5fb048a180260dc00d1bd52cd64e08c1b166937ae6988d29001e38046f541fd8cca07f271fc07d0ce538be30c8d189c2337c45cc855f0d6a33242fe82411a4d2106049835908e6)))) (q (q (q (ReplayFast.packedGroup 6 0x3152153c47f1825056e00d842701260a9c031812902b60b6a153c093003639841b78e17054e11cc27c8359195e1d32730c473115b006c21388ac9c233a5c5838e109ca724340e8893e9c8b38e42de839112e9386e2c08a829c2f3ae42778c549c23271c4e68ac7129d383601e8039095938264e4891f139e254473389669b6324344c389830956249a6cdcb871359363e485829d127933364f18af6803711fc00d4c69936e39844d64c399c3e385a1e4c7ff0f060f225e0c8b5101a202c5888a4d170e2f044df4b87970e21144994bc193763c444974b87908a2f0448c4a91999a391250acef90d51234657185f88f532a444a345f99522252a2b4c2d50c01134630789b087970c6c4a54385825e0b8214dc9cb12660a6c4a5432995c6190c5bf429788a211542e742539c1a077400740a183fe06b200dc0a1054e024c239848104a60c2c00d8cf51bd61eb401d803900f601dc3cb8293052d006e129847307060a9c00d8045079a0f2c02f830b005a120423c809306b20ca41c286c50ad238dc1468e3d09a115a60658193021603bc14684d18d62388c4d78e1f1b1e16e42fc87bc852f0a5c672438586521b2c194848104a611cc00d802d1dba0e0c03082a70392017c729830b070a02840498b29061e1ea2194c01b08e6094c1c1806100be00b405082a701260d6435f86c31c3e22d418789ad05b20b6c2cd81ef09e61ec435e87c50c7e28644d8425388e6006c01684810142175c749825319ea340c36187de84a7006c23985a71826108c02f8479005a175c1d78e9309020284153809304a61afc34486c51d0626c449680cb065204bc71b84f7051a14c47838e9b15c50ca60c98df701de0a347838e23135e162474c880d0d5214c470d8e0d039627fc3e0894504ba1c0a129c01b08e6169c609842300c2017c23c802d0bae0ebc74980a1054e024c12984d10cd615a44db89b51c4626c419388d1025e0b6c17082e3065123463d482e3136a26dc711832711a213cc170832983de0ca2468ce091d321ffc5c447a985b62e042798e1b1c1915a659485591c1a0c3c5c044d18d860c3c16c82db03de13cc35e863f136a26c4496832705de0ca63048a1517110c9e2c489ae84a7120423c87ad00761ebc01c8d5f00321f34149839119d2097469a402d8ba21754022401b805a006c2ec402d88e6006c1c180611ca60c2c1c2848101420a9c04981c9005a1a8c12986cd064e33d43ee87ad00760a2c14d8ce8864f2ca424080371e2639a2129c4730706018415381c91ca60c2c24080a10126384461c87ad0f3220a43cb87cd0c7e12aa016c02d0d9100de03c807b00ee3a52016c01b054e11cc1c180610392394c18584810142024c7088b8718721f7a00dc48108f211cc050809306b223441e5837d1d26134403084050ad21ea463487dd0fca00ec01c802d003600dc3f0801910521e5c149863f0d0e33a457487f10fd21f5451d82530dde2e1c3eb8441064e0ca2634cc690ad1163e2c786fe8ad315a44684a3986362522468c48108e60a9c1ac88d10ba6009451c88d118d31ea423985d31d26169c050809319ea1b2461ccdb118722e046cd8e0c8f5311cc15384810ba60df402f80cb08f20d6463487dd0fca1eb401c8a9b016a15ec3d44c6981421a8c23985d306fa108c74985a70902024c67a8c390d9a2ca46348f138a9213dc16a81ad0b8a170c2ac4c3998720b840d684f30b861af2788c2ef171123462ee847301420ddc6d388d10d9d382627b8e1b025e3c42468c3cd09020a9c1ac88d114731f743f287ad00722a6c05a8e3d0f5123461bb85a7054e028404988d11c120282468c54b0d7a234467a84f70252018c0ff81ad039628e4657c87d195d234646884f51cf7082c1704b7999e22de44f04e4f928e0c6c7274b5f9002397a153c4730142024c1ac82a709f2109c236802b19e2169c2eb82d905b609fc0988e7b0cd920b62668b368ad30f2c2ee42a78142024c1538481187a0d642b48383008a0e14729806116be175441687df19ea3c4c1718e1f116a26b42cd8a090f6620043e88e5f123a271c4e68f158c822b92789c2d9035209e26d8c12f0abe36c2416c481187a1b0c5948edd19ea387c33585591836081416c82e31e1e096c711882d049a072c0ed85b91c621ef46faca4d1cbd2d7e0508c3d1e261b1c2b48b5f014230f41c1806101260a9c6fa4f138ad22d7c0508c3d01260a9c364838300c22e1a788c00f03b63832742c31b12992d7e2b485d8965304bc2a684f6944f398c735866e8ad3028404982a7187a169c2b485d10bae304c030842304f22ca4365835916be3a1461c81ad144e3c4261cc2d5040a36c47148c389e2307a40d5886905c213cc35e4a27851609f40e580ad1302122c3bf8a271dd12d7e2408cf50fbd2ca62408c3d0d86340c23c83af0d8619ac2ac82e309022d7c2a684f314f60b8459481cb1c1a3abe731820e96bf0b8c3618f0f08f20ebc3358559090213dc09782d514f62ca40e581ad1d5e0c6c6744b299e1e388c5af8b29153220344058b05149a2e246734b299292253c4ff8b2917112d7e4ba89c3132e252c1c88b5e9e1f275477ec9c9123e273c7438ec78c8237822b4c0a101260a9c61e85690ba60df40308df50d9131a623c85a718d239a2706ce0d001d39a67708edf1d2937d65c386ce9873157c0074b878902) (ReplayFast.packedGroup 6 0x9443268d2a87ff37647c685d9012616947c38a270d76280c1ff8e5703823b7c33743ff9bb23e342ec80930b4a289c35d8a030c7e11fc34387f10fd21f547cb805f07fe13dc0a786a30c0a3d0a35dc633037e16c22d2c47908e6376410c8f8d0d82176404986bd10fa1aec2ee8f9d14a21694318869f1f2a09fc27b8a89018634dc22584d49f3b120423f85b103823a04731803919f20ce235dca030d3a1aea7a1cf9b15ca3d0a7cdcae512113e6657289129e87245c48c85891e8624121ffc44f07fd3e563518a510b4a3e527cbca510d4616c411583069f2b053413f4f938542252a7c8c641132939f603f8e7c9f1f0cd435e4f8d9bb2176431380930b620a9c43e4f8b9e563e261f985fa9bb337647c2c2b51239395e240844f1cd613dc0e08a909bb33e146ec86870fd6293472b8e989bb3257c48489610c821a1c12b8dd89f0f01fc03e866e9f0b08647c286650d9e17642ee83c501262fb423f848100ee3e0c2d881c110f93e0e62f85f30a263e0a5f6c00d056a2fb27c2c2190bb2024c35e88510e9221f21e2c66307f23dfc70b83c4973b198c5ce4f83824a13da6dbc5891e85135626a8db6972f02041fc8f7f0c0617ec1068629002e11ac5cb8479075d3e060e0807690b3162442c4f7f87f208a27becc5f10a13dee1fc882483af0e4c0eb4f799986150a7bbc6fd044e0c327bac17302f604227b9c61918f13dc6348869505ce350a6ffc3f31bfd3dbe6a18690878b119403f84571c522b841e2814b0afd3db64b2894f04ca28c27a8c05f08562b82428ce590a1317f466585b0887b1ecc52687c70879105619a8bea8293105410f81491ea2142221ec78b10a22b443078af7004610541718149043e0b6437781ef0ee217ac21e85ee9ed726144be8e1b12d13da663c895c89a313444d64f6792b626b42688c789ecb0cc443880789ec7122c7b0c96f06ca26b2070c0e100713d7e529895a9ebb34dc23484490bf53d6e12f888d168d3d664f886a29eaf0ab4498440d86320b9412f840c843308642ec4f5589022cda7a9c3eb07de0ec27a8ca4d0d2601cc3ab82f10de6067439381b88f4301543d0850a9e9f082c0d6415382a6055413d4f4d843a262a7a5c21d13353d260e381a91e793d1e12182da9e8b006c2164ae195c213da51eca3d12b9021e45f8365010d278e4ad825f1259184e139848a846f184c4f18236973f06bc5cf4f4384be28c27a0c365169d3cfe1f98cf49e7b35ac1f986009ad735ac0314f3b8cb20e542db4f3983960a2a79bc32d06562faa79accf11e4d3cce1368c589e6300345f64f2f886616da703cf271722381a795c0070d453c9e16d82d902523a6a764cb9114053b060e7865b11713a6e10180629d2f143c2164e67863a1aaa645c225191531f62838c7d0d29321623c89968c470d9c311859a97532ea46424dc78f662934454419182de052c0c84c19836a2bda15fc80b057e399a5d7cb4704ae358c4074a1580c2371a28cc2b5056e239a10cc219123e0ad44e942a7854e2eba10cc6c90126146410c86270b62285448d86271d2e0a9c7604a1581261b2410c86270b62146450a4baf8386280c5fa4a158c4e3a5c43e82a78456189c0e0800707e635f210cc2190a32258c1538e2306322d1c40788130faa1ba45d789350d92024c2ee891b04ae19e433e860508b23a5c17180070682145c21682b303060fbc2d888ff0d9a070413b84cb020a037c3ee4219954221f436482190c62169467642198a323c6c7648a150bba21f471186c901263a5c00385170d9a119c21683db04310b065a3895484333b3434385890fd61fc43e387c10bd217c456c8863043208ec0cf8757058222dc60c81f887872d1c49142a78a320f0c28c86870fd228ec78d8319054d14663648e9b0c0a189c52886310b4a388c094851906023cac52b8c5305be0c4471281ef0d9a3cb4007854909ee0f6c79389c5139632d479485ec9e5b01fc2a68a889e4f2a847934f2b8d923a6c52883010252189c711860510fa27144e5858905be0b6c0f783110bd632d4794c7cb101d3c9e78d831105b53c964e78e870c823c82791c5070a0a1bba59ec0cd16790af652687c7057a2e22790c2e71bc13c7e06f80389d57230c4418540884f192421347498b4a18a467645298b1616da21fcd07087e1f4c5828ad885db325c17681db1d5510363a4880d058e1aac0f7852885db06ac64b42eb85d2097c16342bd85d60bb415e840d1149024e2d18092947b28f43434f1d8d5a1aa43248a389e37388c3554f198f8227fa78bc80d10162c145268ce71e2727ac7154e859d0a274a77cc9790722266a74dce9b0d92006c2d8891b1d063b0615489349d6f0cb4195800e9d371b2400d85b11d0621f274cc2b512313a5e75b86a29d2b00343ef4e83987a070c5014e6999ea082c0d683f90bfa09243394a95952a1aaa60cc7371831399e5268b8897d700345f54e6188fe3a025c2ce591709385e2878ec08173025c05c43f587ea00426a2c0611a89366e16d82df0486083a456c22b061d1aee0e185b08d6b1ffc5888d9a884f3b2c355401b88e6006c23980930ba622b200dc6bb0035024e00d842708e6024c23f83828127024c23f86b4958f0c645e842a792c2259c4af8ac71275056e4878995132e25040e88e388127169c239801b084e0a9c049801b02b632be501874d89da)) (q (ReplayFast.packedGroup 6 0x3b0e3628c208e0b1c142434325843204b43628325135d390e36289ad136e256c3248581168e390c4064eab83a226b44d889b712b62d1c4068b11160a3dac74acac112dd2b8636289b6941f39345704325864a086409686c503a2256c4db8b47101e1f544d88913141e2b92700c9b1010b181c0424c4d939e181c5728c4d14450c9610c812d08f21b141928cfb935a26dc4898e0112890c96240847f1f3e331c31689f10d3e33b413d81a70186316a096c12d04321b0c19242c5853a2522096c12d058a24c409689c901f2257a162c12d12be27244e382c518db270c71186091e42245a162c12d058a2e5e4a488b1853a245a192c12d135d0b1609689af025a271c10c8e55137218644e4895f122e3b341738d6104ae31e431f8801100a289c3ea86e90aee0d0422c8c6c825b11cc10c82c50d863afc4da8325122604b445882c508f224b40498cfb172e18fc33286b70cc60a3477d80e908fe316c01c81a70b6218146564b978432175c35e8b97066a394619b8d771c923a5267dc2190d1233ec33286b70cc638fe14680e31df533ee10c85d7004a1af45cb8335066e1c340068e3c858b11e4239812d1d1604b410c88b10bae3ac46d982c519f603e469ec2a9123d33ee1548908858b248c49c8bdb120a2494413886f115e0b9c16283191ac214bc1c8880d10162bbc310861f0a0e2a3458287070e8e1bcc25081cd0b160b2404d86d898673b0c48f4bdf97be2a0a5e3c7ff13d92b5636189b495971b0c4ad48b19162086409686c3136a26b453ec95b0c3231e43ff858113f3278c38348b1825a3a2c59a88b11c41258672889c08f2b215c46f8795137d22c610e8aa4906719244ea481980fe38fa3cac97913aa266c32483b08b7734f4497442b885618f21ffcb4b12f504b6239812c878b2c141e2815a83a3388c32089ce825b08644fc80930bae07444bc83ff08f2266c67383910f861c6c25080cd1d4233e40e085b1025a33b21ffc91d057e0ffa0e8c1d104321b0c75f81d1043227e415f86c3064b26c43048f9712b50afe04987490b62120423f82bd838239ca0e8c47903a208644fc85d7057a266c4bc89d5139a339c1c887c30e36128406686eb1d410af60e8821913f2175c04984d9057a2b5415f89750b12206215fce23057e25844848cfb0c122c143e98f9a857f388c15f85bb132e056c58383248b7722c478542bf8c123c2a15ec2bd12ce3c9448f42bd9c4616ec419887b1176254c4b589750b12182415f86ab14fa0c4415e828b0f7a2f1a2ddce230f2a16ec4ab89970b120afc192c6a90d560c8c21f83251d5516ee1c88d6112c2162469a85bb06222bba458c589162e1ef43e08a4d0f8e203c5c48c330bd51e5671186050c42182430f85b112c2213c44b88d71232261c4cb81c107220e3467c80cd09421e443ca8a8d0f8220340e68a830d561a042c5811311611bae147828d03960c4475689fe83a308644fc85d70126395423c81d10a1224744a78c5f054624046fb89b483a327e472a8ecf1e0e08642eb8e550126142462f86490c0a07446b0895283a319242eb8df71ce2255c484893b11da0e440e88acb0dd616f26fbc4cd0186063c6fb4ecf93f2395478380930a12256c3028e718c923582284c5b1038607046be83f91cc619cc2844e5581261d24240847f0b620bb40e08e709a9f26344fec36512f527e610c8f8d13f21b0c4ea891d13fa22d44e68ecb01090ec61b28e1b1a9e1ef430e861b076127f64ea8649123a109c718880f0faa2b943028f9e93f33e344fc88b51d9e2cd472a89c113fa3582767c6c3043139464c6897b06ca394272ac9f9043a39524fccf8d043227e43618fa2990f2d0c1c6853f0c922574467888f108e3b3c1738d61168e14bc57786210c3e20344058507160a1d1c37785bd190e0b1a7d1c9c10c92257448a8f21053a18147cf89469f432cd4702c619043a2634702897a8b770a3406685ba93f33e3410c86c30bb60ed44fc8b359606259a4fcc623043a3c1a311c581090211fc76e81971f3e181410e891f10b6228c4c68f2118f2192c3ff880116221c1c3ea8b350c4609b42bb835f13f201027cfc2ed051e0a2c0bd8e5906753e367c689b49f3b3924146828b14f6069c0718d1a9f1b256c7c688b51f2f244c41c8f209c0b38145614f8d92b626b47c6861918f21ffc2c08e439c861c1a7c6cf5d136e11fc240861912261f7c790863f0d7a289c19b8e4907f23dec02f8ae0959f06bc5674f5d8d4a1b2a721c265128935fe28980ca94ef0d9413d8279015a06bc53b4c45834e00ea1d8ca410762121a2ddcf390b750c86190895487630ec42454819921625d44a9893d10322bea329c9750ca625ea4fecd7f13811f764c386531319135603f805f0a1e0fac57043c5960a0f121ffc29d129d0f165418d8e8763051c3d0421987fe08646228e428433176404983ff04320f143138b9d0b620a9c2ee891b0fea0a744fe85fd0c02253433283f308f22fac1d883370d8211cc2408f5d0fba13540d380e305250f162ec809307fe08644e8847f09021f741e2863f0cc619945f5891b12c6210479083370c0a3d0e2d881a705150f161ff82190bba210436783c50829395e1358f329bff280c275862f1da937663e287ce988b0ffc10c86c11365289e2758dff10491aee13282e718f20c4c62244158d9e32dc20a86bc8b4b) (ReplayFast.packedGroup 6 0x3e4172899d1146216c47189d512f62adc0cf878d149a01ca1cac5810a9603e42a142218aea08821a5c0dd182a152c298834b12be3e5c4e4434b81ba30542a585490a9a14c41ca89570f26259c4aa84d90d8a08cc45b882f10ee2594221895307222adc3fd8bdd0f1a2a3413082631482203402d86ad16ee0c7c36f89e70eea1b541f3835b0695110e4b284c90fee2c0a1cacc150d8a037460a854b0a62097c1ca899d111a21721cac25f072a1c2451887570e361fe44058ab718f2110c7cb86190a870aac4e08c171205110e42e897a85cb097c45f8837131a262c1728b670632355c42e8419101629343a38592881b0034008800f0fc90e567cb89d4862b1f2c38140dd9dee0af413780dd0d823a3a189c80b168d037615e80dd13a20af44e289631332262444d88db10a613640cf80b70a0e200c039419f8b1a162c2c48581033e188412a8c250ffe20043fc8a8d0faa1d1418984a1093a0dac738831486d7110c21a867a862b05a42a187a50f561c5436f8161062a2bfa189c5b51a29067e172825f06261414059819f0e7e0c64523431385ca097c55a87ff0ff21e0c546874517c21b6438b8739059a05840908165093d067e172825f01661b74377873f0e861c6439a86d10e8a2a2c3ff82cd02c22f8c661831281671bbc37986d10e4e02cc13a82a90375037615e898912c6274412f89990eae1e3438187c10d061cf451887f90e0e0b944e2889b11b6214c13784d90d26294c039860508323c444f682f51b921b5c36e86ef0de61c3c38c87350eba103406e8313072a110c66185bf02c2333c0cf82cc81bb097c3ab878d156e0372189c2e50d26294c20c825f1ed6059418b8afe81bb097c3ab878d0d061cf4518877f0ff6127c1c9816106d62bfc2458317062603727b5c5430f4a1eac36b86df062a2fba7b2c61d036e288a77bc2bd136533ae6128cea975f190c5d74137802604da6cac4791ed5326e1318c9a8eb7338c3ad4b9b811a2e6a09bcd95026d2f761ca8bdc8fcf338c3f34e6582ea399260dc011183536861058da083a716340e94ed78a9a3e0a5bcc06116f13aae23f8ef699bb19947b241d18b660742667c25f1dad2b1e24d8d9893f30aec56346f981021be21a7c34f199d015e1178056878b189c2d641d38c9a074c2dc43b18c96279a15ec2bd0d8a11e415e83c513f2337426c812d0d1a390c4d783b11359390e31385ab1f5a16b266ec12d1f4e30847b58f5493f333744db42a78c4e0a9c2d643c588f227e415e86c519ba04b41e2868b099e390c7d58eab135d3eae5388cf901be3bce23f80389c873b0c15e43c5857a1b144d789f91c86305c15e8cdd0d8a0f144db4ed388fe287a721c2bd19ba390a4fcc479057a1b147698f6b12b60af43628ef313f23ecc4d749f986322ef44fc880c9de7337457082bc9da70af43628ed30d8a251274fcef3129133be0e185ac99bb1afc15e4b7d96fa25f215ec479057930ce21085aa94fb23c449f82a3121929c60e08cee8e0329c455f42bd825a0af43808a7d1d3e3eac4a74a7d8e020af409689371b6e0aac4804899926e0a544a74701857a04b43808fab1131278e49d829d1211226609682bd1b6e20d2380c2bd025a36dc38088ed0556248a380c9e3025a29f415e8db7113233742408c331262249c413886f115e24e44748649168e3584297880d0c0a187c31085070f0616ac2d686ef08fe0d643d6848b032e06a405786d10c020e4c2c583db0e0130ce6db80f9186536de266868a99bb337463680f91b6d337649c8cdd1f5e24ca636cc6d139136de77a89cf1b6e1fe27d7c6091ac1278e36182bc913324a415588f287933a4c60542bd936a26bc1e48a7d025a3afc44c848108fe0af450f489992b604b453e83c91d7e0a0c4c082e71086222c4c889e3125a25bc1c88d3513620aac23f8a1f035e3ebc1c88743151a1c1c13a8ab70942162c2c680b302d222627d9c58913613ec60e08a1e9f5f1ffc4f586050b563eb67498fa99bd6332c3004fa7899e1a2a1e4c95b14fa04b475f8fa705ce305c240847f0792311462d43c98b5e16b41ac860507921a4a7d3cc171ed539f673e86bc9eab2514769c29f11ed29f623c8a7c990f27544198ed314dd29f6643898b138e29f409684d91eaa1e547d0c4c90d153d563618a7c990f11e453e8f551f4226e44c98fa7099225c41c886c3190e27027d0ca7d1f42257c3618b349f433d5453e8fa91f4226544b9861905ce0d945a58c790a0e14143ff87f9162228ec3a28bcb0b361a0436189c9071a3b341918d57058e14fc10b8bb89f571a2c2668f6a9f433ea453e86c31f413ea653e84c91f4f04b43454fa58e0e1ffc7b94f5594fa3d364c289831e9a1b0c4c6459397de164c1644a7d936a26b453e812d0d1626044ad89af0c3231e43ff8b11158629744b781af099e3d5253ec9ad14fa26ba7d1cf4d13053e5e42e889510153e3611580629ed7120423f8c5b188a2cda051c0a3029a0322192ca0b04f508662c083650e0904b62398219025a1afc1924f25932624a448784ab132d3b3e4978607126538265728904864b086409686c5025a0864192847913bf30842eb80931ce63b3c70489af078b388c4d88589078a20344ef4ecf8c4e1422739c093090211fc73981c11a4a373c2d880c314a10ec632489811086232c4b783b113210c961928219025a))) (q (q (ReplayFast.packedGroup 6 0x38dc739c57f08363cb26b4c07f00fa19cc3d282590afe144c70b8c5f1ad139c6097832d05c2120423f882100ed0afe45a82be9cc318644e04e1d926224e470e89369caf017c02e863c9cab092430147dd8fba2612722c84f112e235c3784973908e223c46786f08ca73d1c16f409192e225cc329890b012224f2268c4d10d2538161478a65051937864e68937095624726e4c9ad13623a544c04d5386363432699cb050faa29b468acce9138531364e489c1123e273c0e884ab189a24e40d78d1a9a1b3ab456c4ce9922e33763038ae4999f270c048891899870a5414e8904992724844a584ab120d31b6351842d1b49313e2d586a306e2369207ec47901f93076195832d18352f7611581c896a7082c1768cf50bfa0a2c1fc824b0ce52cd611681c8957f08bc18748dd862223723dfc783157d1e963d287be956304a462f47bf8c520fcc73588748f4b18a479f40fd81fa264215fc9b9122a26fc76389ba81fb03f43d282bf0f7e1afc45a8e1f135e20e44a2819f122503f63d282bf0d0a00a461087bf0d7e18d41978d1f051a2cd400980170356069c5588f9d05c233cc68d855d07d613b407e86570d1611247a24b358d0a00a43df832f051a033468f81cb0f4a079412486570a6226bc24f87911e3226c2581c2690db11efe36582bf16061efc610868500520bf43d2866b057e09e40de81a9034e280c6b58cff05be0a3c61e84211d6e13cc066842508ae0e1c25087910f822cd44e48b15139d2cd671189ad14da26ba3dfc7bf0d95200e40189c8965f260c4c68987010a2432595c9ad1362021448947bf8d0a00a461082fd0f4a0afc3df8279038e08b42768c3c960733ec4d74aff9c9e27023dfcd9b05be01846458cf28f4b1a1401487a507f61abc3a147a5857e1a140148c210f4a1efc36542c5858a26123efce3113a91efe10582fd19fe0b7c09489f104f23acc7a447a58d0a00a461087a508fe39d23d2c2fd04f2071c1168eb317210afe3ef8685005230843df82bf0f4a291c0e08aef012616c43028afe94a7017c5294aff838209e41718839136a37844894aef8b5a16bc2148cf294a7017431d4a47890211fc3e68ce90fc21e5c7538d5e8fbf308434280290f7e0cbc14680cd1a3e072c15f8481111a11fc6ca8c451f3a29c460b855d0126195c2d8863f0c0a26bc72287c3160a1c6c3e984a107222b9448542bf87f611fc24082bf03d21f7c448c1c11e9d0afe15f889093bf0e445778e7e912329c4446c4811de633e2401c9d5139e254448f8e8703a21fee73787e58f762b923dfcc210d0a00a43d286ca8f6b33c4679827b0386030c03147ab8382082c734862b0c5235aa3d2c2fd0d7e1e1c3d287ab0d3a3a0c13c47ab85fa30f452886310c6604a46b58a5718a6081419e817f00fe2a223d2c78705fa39cc53882791d0629440948c528f0f189c74184ef8b62006c2d642dd89de0b723aecbc50e1a1ed4672452998aa083a1c9c3930a511d0e3848ea28e7f04a4170473d8c422dc238bcc4f16251c3e12886788e130ccc38143fb87f604c46494703825e39ec73043fb8cca082466e83fb0c051abe1fc86630d07286c735442b9a8a10aa311cd33052516fe35686a90622164e31f88708a130c6c3c343e787f6082c03b42c59f46263215ec2bd0a9614c4162895712be259c1f386490d5220345468ab70a86254a1f3c2bd0a960d2e362895f166a2592162c2bd0a9614c41f3834b0d8a14244e489c71aae181463689171f3e0b12284c593057a152c2a4853110ba20344058a8d149a150c2df8ab713360b9c63c8b890c0a14244cb45bf92f20b9c63c8b890c0a25d4284c5091d2621d22dac3951281164e15e854b0a623c1c2a18cd31caa36dc6ca454389921fda1a5c34b0a861b144e3454393720af42a589c90a6218646ab434b8d8a0af42a5834b133a110e7a5899286970af42a5853106961a042c08e1f137e27041738d5706322174302880b0e8e0b1c0f784f10c010d2e15e854b0a921534298834b088621744068a8d18360bd41238b2f051d110e15e854b13aa27041738e05076a188c787434b88860d2c274cedb129d110e4ea89c112a20b9c30c826515521a4a1f3c2bd0a9615242a68531104e22bc498892710be24e4119831907ce1a042c4858d0d8a24dc5ed82e716ce355c35786210a0a141c40586ef0e8e1cd460e43e7857a152c49c854d0a92217c1198929126214c422188af104e354c4068a8d156e249460b83e711d1110e15e854b127224c4497821d0d8a24da1f3ca8d0e0e12746868e56869709944484029805226ca0fec4e914061a740fe4029935e00a42c4858101ba0d2c49686cb135a277c15389b0805326bc4ad82bd0a620d2c0148b531d7e0f9c4ce828b10ba19240e587bf10190f9e1a582bd00522d4c298828d019a26dc3c7885c872b0a74487434b9d7e0af42af855d1d460c9619a82f597f2398a172c78d148229345958324833f2b943dd8b0881bb02cc06e819f0a96274c07c8962833f26cc059c0dd0a6230542a5834b0d02067c4af85810b161634362896512ce255445b882f10ee1924354880d10161d0c52682ef13d601cc55a82f5083202ca0cfc6c50d02152c2a4854d0a621364172819f1096234c69489c9138e08cc7668b671aae1ab42828507101629343a38bef05d61bdc39d8be4833f1364298854b072a) (ReplayFast.packedGroup 6 0xcb41958c1b06220bb21fac0fd0a8600621cec01901fa0244195832d0622305c3628c1b05da22d405989c913aa24e448f81d1195902ce45a8e23054a02ca176c3f91cd6286c5a9863f0c0a02cc15289c9138224e438b891e854b1aac0adc80b101e29343ea869305de3822059c9c7137e24dc38b891c81230a94059809102b613a4358831b05da082416c848108fe01e439f886910e10bd6232839d07ea1562152c0b3012203f436284e903d21ac418d82a505db387c45a8e231e36203440787070faa097470442a5890206445ba820b0e7e06b20c8c47f1db902ce04880fd00320bd405940ff80fa0204104847f05c204c453d40b3899202cc3628e7118361524232848101de188c1498129032207945c0830f0e9a15fa059c4c91b6e1b14145828d1ce207945e28b811042152423282e3025213b455f857f05da006c07f88b5057e3c3c1e88e23070e378434987ff1a662002048c0fd0032175c362809109020a92048c51301fa1b1400c85d701221f340f4857d0166120431d47cd890239c426480ef0c463aac0c884ed09e61eb6232857e8123144c07e86c50f4a1c0c04884811ad23c9c410873f0252317c73447ab94a62afa2bec5d709921534097848101e206042bc857d1e5a2ca41bb8f53079d024638180b30a920242289cc1700310a96152820505b20b8439f8129157e16b2152cbb306de01e2048c3f9054a144c0488e168c771eac3d687cd06de0ddc2d4863b00f51f3669085ae8f5b34842d647ab8f5616bc2d58a5311591eae1b7837700f61cfc2d6863b814218ea39fc7f50e7e22b23ceccf105a6015c21084f68f2b0b642ddcc8b04f115d65bd86ac8ae708245b542bd845a33ca14fc1bf05c1088600b8bb2837f1204102847f00f102ce672829f19bd006607e86850032024e05982bc8123080c62f8600803300642988091012603f436284d9058a1e54110844309d23c744068a8d15d606fc2844221939226744bd89c1156e218456140938122006429884d90b76334c0ad82c5116a110c3ca8c3b0ae620344058b11151a2c1452680931152383a0adc6c501f9024e4e18ab712e9024607e80190a9a14c411080930122334c7118c3b101a2a34582815b1de23a7c5a18efe8ae730ec406880b160a293478940918f4a02443d58f351cc60cf2049c22101263494446409381fa00642b986c50b7614c46698c3b101a2c14673880b149a088471589eb0c0a1a2c049847f0902316c2d881a71ced088607e80190a9a13340128221099a15342a4857502121c3419582f4812311fc24084f309e2024450d8c951cf516ee07e80190a9a1524240847f09e639fa221c4431329142647d821d11f10a9623f84811a062ac427b40918f5a0a543f14019944e03f43628019058a0a942748509116a258418d8f1b101a024457f83651871142627484d9058a1e5423f84811dba082c2848c95067a180c6d084f50ca51426240847f1cf621c45ba84f50c7e0b8c681860518aa142434942a589b203f43628019058a1e5451385bb0cd622d44b0847f09023b743ce8311054a1f323cec82109ea13b43ce482190420b823cec47f075e120471184f7025229ec2ac845908c6018c0ff82d905c6397c40087d50ced16ee26c80fd0d8a0064162879508fe120476e820b0f3a0c4460e83f91a06180c302863f18aa0a942dd4c55939226744bd8d51138116ee355880d10162c4452689eb0b751e762408edd01fa39ec5ba812909ea340c55f82a59b2a06fe2ed8db6803303f41528c5506221e7470b850f08fe1204276801903fe06fc16f80571825315607e879d0f5f1d3470b479d81fa1b141528a2709021e7418880190f5e0cf471281c10d6239743e682310c12277e14a89328f5f03f436284810622006423f83af0cd63adc3d7812909ea0b4c2ac846300c606fc13c8c130c0a1f3478789d505de24e23e6ce231e2e1aaa3d7c6c509ee3a4c22283eb0f5e01740ff81bf05be304c6798abe8f5f018c31d85ab0b6231ac0d4815505bd006623f8d5f0f9a1ebc00c87d703a2277a3cec47f075e1204152866b144e03f43628d530f3a315409484f51c220b640ff820500c6003c23185589c2311fc1718e11061e22b455f8061182538460e08ed3012616c43028f0f1c223a0c4a489c31cea2e22741ce111d0639d43494e8398e2241a62ac4f718aa0b8474982050352003c2d883eb0c75354e23f83af090203f46a9812909ea35a453d855908c6018c1be81ff037e0b6411785b09ad311fc7358d689aa7315417088211d5d1e763e687af0f3a00643eb87e30722354a152c0fd1d06144c70b8c5f05493a0e240847f1d0604a427a8c5f1a053a0e07e87a508fe0df42408a2709ee0fe412c8e7f1d060cf472c865318be05542bf84cd10693a0e73d8f3518aa0b842fb8a049cff39fc75b8e769cff39ec6b4c0391ddd289e07e86c51ce204bc26c8d69058a13a43ca8a271062387c4b08e231cea397c34882e309f212045948f2d07de01dc16d82df03520c4413c86ab101a2c44383825d0b7539d63fc8a3b1533388c54c4e73825e39cc5944a279ad201fc03e867301fa1b143818a271c6f11fc09784811c9a3a041f38da105bd30a60b9807f1c9a30a42bf44e992a213a44a447958f2a271a5ddcbbb05c135a6738883501fa13340c68d69004a3dd407e84cd031a04bc0c08c551c2e)) (q (ReplayFast.packedGroup 6 0x1b14380857d04160604196812f05be0b8c3cb863f09d60e743ce8f3f19e10e7600c818100263e840814299853224e41ce892e85330a6469e839d8d5633044054299852a251a081c17302f60c440128299099a30a46bf8102853339741ce86ab101629343498619125e251c14c88f889d700642be818102e611e400b801301fa3b5c2648cf50b5a16ac27581a70afe0efc2e54797841615f40c0812f05be05cc23c80171436171c2e48da109d60eb40d385af09921e1e1df857e8afb1c0c2be470180761b1400c87010ba211fc24088290fc21f5c3cc87970c7e186439f831100e91cfe23f848100ee1e5c3cc8e630c3232b412b885f1a560b8c3ca470188da006235acba515121ac602f8ba28b9b251414a892c81270fe4358403b8b9a00ec040807f01260c4400c833d03be18ec0cf85d10d622cac4db46b18cbe286a31dc44f08962b6a2f4c1ff05bd1736735803b80761b2a236c47f090200f20c0c3c914ca284c2e4403b81260064240803b002e3adc23c81810a2e11b42ea8025075a3b842e7812f02f605cc0d582df06020bf431d446d8126006401d81810a2e1724532812f08d9145e125867088db024c01d81811d6e0c440d582df05fa369428b80df09ee0f6c358846d1359164e3218c9289a3277c4a5446d93620ece32186070b0606562f48f290d5506066c18dff04161a8c16f812913e100ee240847f1cc600e401d8077051e0cf2078c0f1032a060201ec03b007a172a1c1c2450ce1024e23c83b3010201fc049801909a217541d18aa708920e0c735801708da361a1c1c3b30032020403f84d10baa2a9c224865f0c7e0e8c049848108fe01ec2848d87070610a42c98c3d0d95164e4d68cc3192513461d980930032134427c8593195e22d44db89b50d2226b440087cb09da0b840f7896f1696308c4c3459397323b2421544d18766024c00c859308fe01142e686b5136a18d445a879505c633c426883eb085a200422c87d507ea19da35ac09300320ecc2c9847f090201ec4db89b5135a22d400c8509128a1c045ec825d13d61ffc35a8b110e0e160c2cc89870e2f2f2c4ba4701928a26b44b78db106ca0c6c5e086aa8b9b00641d985930902024c03d80450b9a37442258c6d09ee17dc03f863903262e0c38085c5004a1a24085828b10691c060cf869f1701173604985cd0bef0bf43ca45cd876601fc240801900f6142407985cd004a1c0422784f702522e0c0c985f68e030ecc03f8481003201ec28480f30b9a00942e78b810602064c31dc0cb0bef1a2408188348b9b006424083b300f6024c022819f05ea171c5c084490d3e31b22c9c4810cbe11fc438807a87670ecc365429f8b96171c1248670806f006401b80450ab219c414f81bf1dbe04a427a82d9085a3e322bec8710cc2003a1d9ccaf076515a6321898687eb2f544db43b38126006424083f50766175423f8037070a19c40df8edf05b20bfc67f81c8870b17240ee81ab070a17321d9c01907ea120404983b308fe0eb402280370ab219c414f81bf1dbe13d46368cff166915662e78ee103560e12284c1df05150fd6703862d07e61a8c2b484f687cf18bc35143c98b9634242e3409388f2024c36542dd8ba22bbc0e0803681fb0eb407e8a1e812700642e8809300fe02040cf82dd074636a42248d8706ee39ac6d28b8085eb113c22585c685bb120423f8c451da5067e2e484530b95024e00c85d101260b743c3819e85bb174415eccaf01be04a452885ab03221a8a0cfc627078a067c35087f505ba18020cfc62717ea16ac0c8c3771b49024e00c85d1195e06443c380928323120406f812914a216b42d58c4f109203f662285ca81bf13dc544841d1865024e31383c5079216aa00cc0190d8603f200cc47901fa1a1400c80928167142448040918e021a4200cc0fd012202cc06f83110322006436280fb100613a457f8e231e36203c66787d5043a33a200cc019012202cc06f82f5032303f4362819f03220f9c15e863c87cf143c1f98b29192a0cf41218602833f1e940c8862b1c2e35ac10485f716520cf20c8ce591d663cf419e8e1709020f9c59440df8166024406f879505c60bf467884e90fbe064472f87f914762a6440141918fbe13a424081910c0a0fd44e489c1123e16040cf863f10e211fc3eb43f589d20c6c34987f908fe28ec76e85930d5506462408f3f0321037e05980910032037c17a436d8b1217aa17ac5d701fa1b1452381c115dd03ee4e389d5123a253c4e68a99160e39ba06fc7a51e6902ce04880fd003213243628e710fee02cc188832b183a152423280df0cd622d417a80ff01f627244e0891f139e0744176cae5054b371c3e840fb9e36202c5268e5f0d220b8c27c827904f612042bf8c45146603ec14740ff93aa26fc48e80851399037e07e854908fe0fe42408d951cd6340c105879d04f20b7c13d81a709da0a3c07d857e816703f400c84c90d161fdc362828b051a1e5467882f90a1e119c11f8b3b04fa037c07d8c6b0a92306c53d80ff06da0fbc31a8e96812303f4048831105da0fd415286c501661ac2152c0fd01220bb41fa83110d8a13a444c86b10ab20a943028e588ab31ac4188833d00fe19cc71b8e1704061564152c2a5052a2f6a2acc6050bf9144e2a681731ce50e764a889390532240a176c091062203f41ce86c507ea0bb40598c4c85db) (q (ReplayFast.packedGroup 6 0x24a4454c2a9121d1c066a48920864f181c57e41d79366156c4c889b110ca14c4380832703ad1c0634387e91516127c06687f10f820cd4380829283af219444c85311196251434387e91516127424f87eb148229243f887c1135e28b40eb89fe90cb26cc2ad89910d0e1fa454585310cd212741c388651cc522662398980911b27d4020486183ba398a294c9b1135a14a4496485f92fa25a458b8984907b26cc34387eb0f663722416c4891301060603e8081030237c2410c3330d791f8e19a8eec8fc3186448e47d7937e29b44e347cd9cda359a3cbcf870f2d06fe0df8c9c8f4b17643cec04307a51e664998b89126d1c263848bea8f2f05dc35e479583862f0a3a6ca550d0d1cfe52880630d4608ac2d6471786621af2102c00f040a283416c470183963ba235ac6871bea1faa34dcae512351a664de891b095624d2336cae51239006e2d1801a8b2722d452687c70b26397c5908a171ed1164e4e68cfd137d15f61a985c68ab3199c73e4529968a244a289ccbf0525143e15488e6857f390415f44f3949a37ca268c65f1ef5111e1d683c8870b01841be430f8c862d2c4ba40f18c0a16ac45a402d8cc2180a008c0190076004403f855f066604bc35e8df10d861afc31f8481005a005c16d82e108f20b8c35a81ef035206ac17d828b01e220241d6827d0b9602b42e8830f130e262c6ce8982861f22d44d68f630f0a1e0c50487d50ffe26c457288a9123900b6097833303fd004601d8019002200b4049c1df1a3d00b601d801105060064187855d1b9a1d72008c03b003200442ad855d012617540168213802e003c1d6866910c9024e01d80110aba0064016800f141a19a41c2402d842600ec008855d1cc63a8a008c2130076006401e8481002217442ea8025061e005c007802d01261afc34488b50c6a11e407984d109a613b408489ad088e2602276c1530325111e00c80930076199c59b81af034e06a40de85cf05be35ac223844b05c610b44da84f90d321c5a269c0251c7a20d2268c0250252064c084883487ff24341e5c2a9124d0c3e1098019007600f47358ea2807b0cc46b940118032004401d800f0cce067c55381a71da6084c008800f003200ec3338aa70d7a067c0d581a70d7e024c17a803d061e13dc16f84f905c609f405689ad130222d47b187850f0628243ff89b10d362b044bc430f85a609e201ec011001e006401d86670b8e0eac079819f154e00940d586bf05ea084c01e830f02522e0c0c98100861f13dc5d282de807b134c34540118076006401e8299030235cc00842998cce0e9c2e342138d8600ea0ffc07d014105fe58e86a882070c6c4a7403b806e006401d84810206005c23c84f303fe01f40bf8e7b0ce20e1463185588207040c240803708fe11e4362883c820700ec01b801908fe11e4279810303fe01f40bf82e11cf606ac3388c6483ff003c10282e10302092c2ea83ad10c9040e240847f00760064731846d10521f8403b85d10c7e1cfc73c833c814314a41704045848209142e4403b806e006414b808100fe39ac27981df1a2100de2878017003200ec01b8103010201fc36280450ba200b431a80a103fe084c6788795067a18ec27b827904f606f4336421387d62a1a0ffc019007600dc03f80810a1e028402285d50ba2040c36281ff03be18ec27b850906220b5c0d681af01fe0a645ec8d3d05322f6445a821313d61ffc588879885330a6416ecde1137d0a6645a8299127232b448f42998d5620344058b11149a397c720821315ee24ca109c8b5157107fe00c803b006e01fc040850f01421b1408180450ba218d400b802d0baa10bc19e821303fe2f740d682d509ee112c22785ce83ff0b6416d81ff025213d45438062842713640d58b8105c204a410940a19c2e13b40ff874d05be0cf411581df0141011628780170026006401d80370206020403f86c509b2067c17a81df034e06ac19e82e1170204a4276804505ba1eac2d64045885e18d47d0804504262a1c678421385c622d41ce86930ff228ec3ff8b11061e084c2688299079613ac2be8d4f170d0f2e34988010f961f543ff8b111b620f2c5b88c310a0e14147728ce317522e1a14cc6930ff228ec14c83ff09d50a6614c8db10f2e3b945a58c93063625ea268c4d1165d143e735803684a72b9448f4103812639aa01bc4790e02005c08180190b2617541d680370a1e094c03e812f0ce20b7c0d585ce8a1f069c0d4879d0b9d00de23c8701002e00642c985d5075a040c01d86c50ba222d400982e3006e094c03e86710ab22b6c1888b2f073a1a4c3ff8b1109a233c4416850f0a25134614c8bd909d613444fe8b86806f0b8c23c8701002e00642c985d5075a00ec36281030ba218d445a8013034e08ac2e78e170c7e145c01b850908b22dbc1ce479d8a2e0b622c9c019007611e4380801702060a7c7d083ac89a3134414a85928f332cbc35584eb0e2f2bdc38b47978d221fe451d88010faa1ffc588867909d62e1c1ff8b2f06ca1e5c4bd43cb853219e47728a170796273a1cec9d5073a253a3cbc64312e90ffe2be83ff131915f635388d089d72f244e0439d863603fa081c0190e02004c00b839d0baa11e41d68103001e19847704103803200ec380839d0baa1744362857d1d6e082c009812f05be0b8c6d0863f0b86040c0d6879d05f23d221cec0190076) (ReplayFast.packedGroup 6 0x152c35e40df97120b8c0df403d80521b04040854b007a19a46b98f8f048e11fc6d788b501be272c4a6896313a226f41328c790b062aa206fc8b50542253c68b893a805311cc0eb802903fe006406f865d01fa23ac11787431d7d08be239801907460a6207ec47908e607fc008802903ae006406f8df10cba280c15e833908fe03f42ea85c9064e393474083f30356069c2fe863d045e09e42e643279a8a10ac5e985fc857b37c43a1833707f22e647a884d081fb11cc0ff81d70032037c32e80111be211fc01483271a8e0ce41d681730b8e1a2401281091ea9037e23c847303fe006415e85d1005203f406f848119c2199c22f83370a1211b206fc47303fe006415e85d10022280c0eb83270cde13e44d880df021a256c4da89450c121aea337c47303fe006450182bd0ba235544da85cd0cde35644d84697853a24322c9ccab0d2d117e2e88aa708be156a07ec2bd03fe03f414cc4730032174414c819f143e120462240fd88e607fc00c82bd0ba211fc24080fc864f11cc008855900310af623c81ff08e6006419385d5057a1adc2368509064e07fc23989df00310af60ff847300320c9c2ea82bd03ae1af419b847f0902172462288d110122cda269c29512450c9e50181ff116a0af423980110032075c269863f0d6e11fc24080770a121c1427c8327021a13dc1ed85930fa23e621a9c35307591c1600889810e0a28ca269c1ff057a01fc239801903ae1af419b817b08fe12041d680250b9e171c62286891eea2cdc26942bd88f20af40ff8473003200a435b8a0f0baa2a9a507c47303fe004401482bd06721adc501801903ae11fc2408d2700f6077c31d819f0d1200941478a0f1a8a08446c481ad039209ec05684f9130212243c2878314121ffc4d88ea512de2b044df4a0f89ee283c0a58e64946725744b28b4b12a50af60ff8473003200a40eb82bd0d79280e35f81fe8e0b251413289b1135a084c2c1870483ff11e40ff446f88de16aa1d4c283075107fe0ff89b2904330947918cea83ff07fc36746838356078a0ffc1ff0d0620840148e2d07f2198c03f8f7f0c0612045018ccb144f2a4471449f5819a0a3a410c1ff03ae1a0c01489f51042289c35b84730e8604b41e286271c8616ac240836f188a0a2a513c9f510421adc0ff89f50d0e1fc43e088210c7e289c4d68f391171289e0eb80290e8626ba410c1d70052394435e47439be2197419b8d268e070a0c1978cb30e061d72341c1ff0d06198c01487428d07075c41081ff144e0fe43414a2780523a8a337c66f0b5d0a9e15389c6942f037c27b8a89003610845dd80a094270cdc41e49fb9a520adc19b883d11f527662d781c11cd51cb6097833305b519be0e0846c8abb2e6c33b41ff8d9e26cc4c881ff0aba27644d784d90506075c014866f085e210c445895b136220e434385890fd61fc43ab87c70f8209b413589ff07261b54002872d0eea2b240fa82b503b119be33786bd001b0cdc7248d77001a39da4ecc1ff0aba1a1c3f887c11dd2072c68f4961844a083a44cc2550c1a19e2230cc31149219e433b841118ad07fe0ff89b2867f181c32381f515ca376450c41ff88c221f42ae848103fe00a423f88991cd60cfa44cc1df038206b46ae821088c3157401481d7056e0ad444c8337123211cc486887d1e62245434388e10fd606bc3d98279159a2b0400386a10d3e0d6448583eb08c210b244cc6bd0cce3bec14680e311cd20f6071828c8e2f00d40188af1110507fe0eb802903fe0a0c32b832f0cce1d74097869985c202840d58d1e83ff00a40ff83330d321adc693871713ae26ca38bc2fd1cd6070413c4699936626b444c89b105fa23840d789d8857b199c751429b86ca2a6a0ffc1d70d7a199c0ff829b0ba60af214dc1d70d7a18fc0148717025e295c14d88990d3107fe240847f03ae1af4333802908e620f407e801b1d4604bc0ff82e105b606a434f85b0907b11cc41e48998d0e25843f547178cce2fb45f5455f92ee0d944de42139ec22602014c47903ae11cc01480191ae6091c23980190cd201f40408e630b921754109432792b626d44a289b1135a183c35d4029805211e44c842a7939a162419340298d9e157c38b8899093611cc01481d7025a1a1c3f887c113f60a9c71649fb893611cc0148ee90396372c4fa48998abe126c23987170052075c44c86651f1e27d244cc9b10abe1c5c24d84730052075c4d689f511c23e3c0d78ede8e2f26cc0eb8717048a18fc44c855f135e0cc467f83fb13621a1c3f887d50f821fa45458c2f0fd629045248589145a2a142c48393125a1d5c1308263122600145728bab0efa182c02048659a6e37ba2afc1d71ae60cd42aec9f51365075e2ae855f03ae3a8a2adc5d10791075e0eb8ebf08e6373400c41fd80621c420ebc55b132211cc2ad886503ae0fec014868708e614c42ad81d707f6219401481fd13ea256c3f587e9149a2a2c24f80cd0fc60cd44da8c790c0a325c14941fd90ca075c4fd81fd08e60fec2ad8e2d005127ee239855b03ae0fec01489f5854225120fec1fd066a19947c5828b090211fc0ed8cc690c30d7c4fd8af6864f1a1c7b687e883af075c1938473003219a42e888610b910c9e4d881d708e6006400888991b9a0c9c4efc8091ea90c9e6e6895b135a25142c18265064e25ba4b0c7b30a5123466618700915b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x347240dc2fd04f209ec40d8c8b018e21366d68cfe907728441aa85ca9053252c5608946878f348c25d84ed01ce0f1c25647fb92e2181c4ba45b98d02098413186d9176a1bfc32d85b88f5f01840e247a38a6a220424e834707c918b63168f888e1b1c347028ce5053a3cc23c9c0270a6a2d8a3aec53516851d3602e82031b091d0e2588a6289db303c5d6817309d91cb64758d810b951cae05680c50912263238bc8c70036238a2fcc6ad0d5221342fc83110c7e21c423a847710511c463fc8a3b10991c2600889aa8e0b077c2becd2d05150b0e2be82f505851c0e680894e8da70b7c16c817719291abe49f897d131a2df44bf802714561aaa34dcbd113f23b62307c9a11352183c4d24699993e122c337c97906ca26fa334c4fd10a9162e18d89428313038c0c480c3020115b63da88f68acf369416d40958c3602522aec0e71c7915660e180628a97069c50841eb87160e3c4f44199944619e40cc821b03d6378a26ac47b188a09e2268cd3913690f1e1e3802488bf153c6e24443815a205a21ecc5d018a1a84003841586ea1262206cacf09150fee5728b25168d0c864c68321165d0e665e98e5480031b7c3b2849f093a1c44000839887a70e7c1b783d2867f018c5288b6c8673159c00d856c864f27144ff89ca857b110c4ce42a78ba616aa14cc9c1131a03f4369410b818e131c6c8810a845b09ec67980c7045a018a0dfc5d1033e36ba096c6c312cd046602081b90e561df207ec98d13fa2702014c55f1311006e01486c30035037663c8f210ffe246448a890b007b2c44560401b8052152c239801b007a03f433186af0d82135423c8119025a037414c89348233006c01e80fd0d5e00a433186c10a96020435e807f06720af47bf891b1c2e0aa4153893481fb00f401486c101fa258c4e884730036152c0df84150232052423c863f025a2fac06e815d126a0cfc76b8326867f26644e282e711b6214c4de85810c321694628869314121f043ff8a5d0b6e1c1c0ce8f32864b055c7bb41bf807a210207ec03d00360fec384403d803600f40df80fd0d0e1fac526833f18f103f600d803d0d5e00a42a581bf064a04b434387eb149a03f449189eb067f18145ce43258d5e2e64302832485330a647bd40fd81fa0a6635780290cc60fe403f8b9d1efe276424085a91c2e289a07ec0290d82152c35784d50cc63dea01ec4790052152c00d89dd029203f414c833f087a00f434082b51e6232dc19b863f0516072c3a6403d881a1c5c014854b0292178435284d9056e0ad401e8ddb142623ca01ec2e70d0e1fac3f48a4d151601cc4558a4d184a2904524803d10411036014854b029211cc2068337056e20f4478443d8052152c0a4811913f50cfe014854b0d8203f40a48119025a271c4cd8d310d0e32dc3f887e90f822a2c21e8029196e18fc360889f11be16e419f81cf123910f62c089bf1dae0c9c1568936867f00a465b863f066e057435284d9145a16e468781cb1976127a193c47f09023e042d6429982920a0c15b8298829319947c741199be20cd43a140fd87f61c0a01ec7a30e6a1c4c3a387570b16163436882cd02c22f8c08c8f78803705244e580290d822744304801b138a190401e894d1236095c5728f2116e21f444b182e30f8e0da40f7836c807b052401489cb0036271432086c113a218243fd891a803705244e580290d8227443048473007a10bc4c488db1136152c33386bd062203f4197896305ce31e43fc88050e8a1ba400d891b04ae0aa41a0893505660c9c136833f137a29c4735433f8c1231e440087d50ffe2c442bb833f08790c9e16482c703ea057a00dc14900521b044e889cb0c1211cc2a5803d0cce1af4197896318f2201437487f90e8a20043ea87ff16220b9c188842f1312236c44d83270c8e246c12b857705520d0449a82b302be0b24136843d137a006c1538a151c2d10f6560843d0c2201040c289f282bf057c09d8bfc887b18243088861108910ae3ea81ff88b215da01ec14900521b044e889cb0c1200f44b18c7910021f542a580fd082a18fc34d40fd8292210201ec14900521b044e8803d17d6272c0ff88010f96152c199812f0d7a18fc07e89bd143207bc170432790021f5434d414988f23a640a481bf0c120c9615a8aa318f22422153c07f0052152c2ac84811cd6070431d8a2685331e4c4768a13127505260a48e9883af187c6444149837e0a640eb842f08e61364153883b118625f47c886870c121fac3f88a4d0faa1f04788847f1cd6052433b899317360ed419242a7837e075c217829905420a9c1978d1f15462e241718b811cd50a9e304894910560a9a192ce2b0382177450f42a78c822c0434387eb0fe229343ea855c853300a42a581d70cce195c4ee4149949a3c4459c8b890c121ecc2c188e1158221140a4822f973615da0ebc03d03ae0ccc0978699037e00f40eb8f93154607fe5c482e30e59075e150875c837f00a43608f8481fb00a42a587af142d00f623c83250079037e1568932807b00f401486c101fa272c4a689c513a2162430480df12c609945548c7881bf00f407e89c5139600a436089d1129a037c3ff8b051cde246a07ec03d00521b0407e82a7054224ec1188d1681fb03f401486c1007a13640df89d71cc6070476f41bf8662387c34387eb0542253c459894b087a251a07ec3310052) (ReplayFast.packedGroup 6 0xa2a0c5c20d0e1a198c30140bf98be18a40c58cf10f6a168c3a4827b017e291a2d1c18b0c521ed441a44a38a6a368a0c5c18b18be189c36580c70a3e12fc24c85a30d15062e313800f18be18143a48acd0d96150c0c5848193aa266c4e389a90eba25e20c5c6cb0a861a2c2668acd14e2062c5238cf9017e033413d82e30d261ffc54681bf09022d54251891e89030fec0138c7113290fee1598902837f244415988f483171a6c7838a7d031613f46fc891112b219241fd419f9bf226120c5ca95024b19245cb400f8c4e006c00786ca806f0c8c1278b7e801f189c00d86c90902277c007803718be049423980190ba213d4016865f1b76067a007c62b1c2e317c23984790032174460584f707f217cc16187db11d606fc26481a7001e16bc0c58786981715342a484f1005b1c346da802c837f005c0ee81be806f00dc363c473002100de01b8c5f02521b1c2a685490e1a13c45fe8e628d8f006c31386c697fb39ec6f38a1a806f006c3138473006e1b22553c70d0cbe2a9a22fc4b108bd2fb65ba8a8880e314d4038800882e3042c03140f3804a29ec2638b1f02e211dc23880f297d7031413e4be9899e039c5d68cf9065e3adc22f86ca97c711cc00c4bd5819a009a5e8c30504f52f262268a1a978b039c54e8a88978717545e0c3a51777290c5444bb5818a319a568cbe90b4111fe4e789c113aa3334568446d863624e2190cdb70d9500f600d86ca80771b142398bb5178600f423c8019003600ec23f848100ee077c147828b01c6391c1d685171dc100f600d8bb5178611cc00c803b178a00f42e8846d184100f64d683210d362f045dd8e01101a00f448c4bc580362ed45e184730076273c4b3895104ca2f144e080fd1bf52f1661080190ba211b6579846c978711cc404801897832b5c4d84bbb92e225d4042890a8c73017c31c8f2a976b11cc3628c211b2a3d52183c157045609dc1834ba9848e07a2072c0e50aa612b225dc50f004a12ea2aec50f004a12ec66d850f004a352c25dc4bb08e211f42ae4a91844a2a425d2c8f717470acc489456b8ad613825d0c50915112e766b789051d8a24ba059c0b312052e6e31082f118dd143e5cc850f11d12e6615582b312092e1e5448db51521199633186650e192e0e076828c96fb32a44004b739c920eac56d4b5396a624ba5b6cd2515110d4e31385ab078a390c74980791815090e1218bfb06a600b25b1c9950bc6265a5aac90b121e2adc48b40e99232242c705890e807303a401c4b3b932a14d44d141a5834a2682064c60715ca1f4c5308687095624d44918b3b019224aa59dc4ab010a0c7418f886f115e181c57287d10f8e286467e83df13ce1cdc59d81b3036207e2064c6a501912d4e4928ac1124d2cee2c18de8966f2d945444b358a6a2c62597c909194e2462595c43118592ca631f86fc963b034c3c94acd959a1a2a580c87115112bfe25d85d101ce34745d6874919f206ac7ba8aa914c92bce00b8fb095df006c5794633817e01da2aac63319dd0efe1df8e0288a315542284aeb899a3042566c4b30d9515662ac827888d30f4c1cf8469089223aa53cc01706ae35f22abc5d7067d11462ab870c82fb11440be870c94232dd40a78e7a8443067c2e58a11109208821e3cbad1a3a29e41e34ac9988e1a42561c4c90d952ae63258f2f0ced10de129891f086e15da558c6ab119a202c27e8a4d16462682112c07f04492aa62fe844f0c012a6632f8ba0952311ec23c84218bfa180c21083fc951f09e413d8c8b05be11c40514a8988fa11ec03b4a878656326253dc4c7018a041a531ce47051909c60d0858109f613fc0cc8c6104e2167a0cccf650c3a0662138c1a104e2378a14cc9c1139e181c14c433d85be0b640bb833c94ab1924668433186660cc43864a4794e228b467c868b094e03ba519cd0b119128b667c807d02f607941454a27876a009414e894509da0acc47b4a1784160b7a509c9d116aa274a507c9030c8623f2501c0810cbe2dca4ecc4211af227624ffc69113a927f6671884693f7197c330870c93f33dd453249f38902277e23f807693b317cc2e349d78a6a26a2440c1a703c52186004884d9456009a40dc535151e00222fccbd30c0515ae3a587f889ab334429a8a8e845b14d465e85f8844b020419e4151932e0214487407985fa01e4052827a819311cc01d407980f20bf40a880c904f209ec0518c8b05bd0566324879281930bf413d80c9187a18cc31382fd02a201e40518d251b3505460648c3d05fa0544318822c82a311cc40d40c98d7e01e417e84d502a203245ad8225092a09fa064c0c902b209ea064c0c904f5135628a803a80f30bf413d80bd04f2317400880c3109a06a403b822500c61b1435f84d5110215ac43c807900fa083c4f883f10bf618fc43086a880f730446454079826a194c19e82da80ef01ec03c80770e1915ae13d80bd18ba004425d847b00f601dc2b58e0c909b0bf442648818d8a1afc4db44d58d7e1b144db82fd04f6030c13c8c5d002202f44eb86c50d7e135443c88611102322a4ebc2fd19fe0b7c196813491030bf413d80bd0186317400882790f6a07040e18a511cee30f41b8841f0b56174467c80e3026a0b6c648831118f617ea430c80f0faa1b1417e8c5d0d7e09ec06180ad10c213e461e860513e20fd47cc4861901a1e0c41644d589aa)) (q (ReplayFast.packedGroup 6 0x256640b8cd7014a375467b485f8c123c522adc85f130d07761108959010201f40ee84470ab60d345d94959974e0882444c8890949248e4828cd90d4a3874490cbc50a1d0c8e06b86a51d162a9430c832318f102be58887830b36122c0578c748647035c07c8929120a22bc43787f9100a28ec3a286e9064614345ce831904ae17bc32783410df6279c5cc815f175e1c7439b82c90596061c02781a291db31dc0c58cf5041618ec75b870d1bfa2d92474cae511832c9466847f792160aa4492478f81520294083417595b62a22041c53f0105029e05381750025029e0538175002919664c388c9134906de3778095036e1682177c6591469071e29d88c0825b0bbc65040d7825a035c4ae85d112b636dc52340d7825a256c312895b038e25544a983650b2a035c24387830ffe3dbc3fb41c79212248c09681c70f1e213640480f28f1f071c4ad812d0d86259c49d847312b211c44ab8ebb0f1d125628d8498838f125424b812d032623a413e827b045630440e3847110ed064e40a84c7018a2fac62e8025020e08ac0858b1f01c6018c0c986c51cb5125642684c7018a125424c487783be05ea426c4d3025912560c5849504f609f435081bd1b11134e238822d90ee062a06bc12d09f2035c4aa895b097e08b450884d3109a12640c580c510ef06640bdc28b051e05ec077484d909a04b406b895512b612fc50886c50d1617442ea890906fe396c62e8a1e909b035c23a895489a7035c2388954845b24ec26980d712aa11c409680d712aa256c48486c312ce1b144b2882f116e255c43b83b50ffa2574625822d109921de4ab893b12b604b406b89550d86259c0798ebb0f1e213623989588f1f213411646f1834e071206bc12d12b6035c312c5d51f41035e06b895b0d8a259427e847912b1035e4a9812d12b6242406b8aeb143d035e484895712b620bc45b887712ba0d9436286c312ca259c28385051a860e343128a090faa21b42cd8f9b0dae1bbc32889e718ea14fc2f780d70f1d1896400880f0c4a1bc21a5c53d14b504b64ad834b0a86256c490801912b2255409688ed05c632843fb48ed93c628444a98921003225641a5895f04f207044848cf9056623b436180e712ce1d744ab412d825a1fe451d89e3124200644ac895f0c922954355895706222eb4523c8ed05662422519c5d714e5287e15988ec92430d2c4ad86c312ce257c3fe895308e625643ae892094232424491c2a912452486238895691d312fc4ad434b92b62b2c1a544ef9f5213ba473c4c70d1521b630e81b317951fde36289648f2f21b40e0818a8de317b437885ef863e2d822f6c6511ccd163e2f685ef0c8e19142c7466d90b2136c34845a3876e121a0ccc1df0315014e02981988ac7126c2d144bb8b022ae215fc68d057d04d60bc8796824f19742fd4077824e01da095c12b00ed03ae0758076817b02f403b4131826201da055c0ab00ed02960528076815302a403b4015802a04d2009c013026903be00980ee8973245c15988fa894f0acc485447d85662472222c91109fa2432065c47108fa2a2423d8445051e0a343f18c451c92158c0658cd708ee009425d86c309d911de1d084b90959032e5448445051e0a3472484a7066e11f42388477019619b40c9850f0202041425c80248cdb11f423d8c45151211c422f84ba8adf317c55444a7888a0a3423e828f15121f8c2b18e4908f6311423884a704f211dc25d83a1095a12e428744a7888a0a3c544828d1c9211f423d8c4508e2055c13e887d08ee129c25dcdab143d129e22f89b288ef2aac25d43d587aa2aa2222c445151211c40738d2501ce0adc15688e8888b129c544847101ce349422288ff055624d2222c7f70975109e723833b04962e1a1eac627016a3e144e8436183822a2219cc4fb06c22d3a0a4c08100fa0ce40a440b5816a109c23883d4884f291c313862918be29f449080b516fe003c302844508ee271c4198427164a19b223bc62918be003c53e8921016a291c2228b7f017e18142388db308ee14d428fc92b01f2256223bc50d16f61aa442e8e90888b12fc28f847508e211dc03b818f0ade15fc12c84450892286a2b7c20b11ce053c09182d90ade379c5e448e79cf62ff42268eb6831f05540a58a16816b2dfc313800f14fa02fc62f8605016a271c4d488331d1619b43e78a3b19a21aac4cd831114222a2205acb7f001e02fc30280b512562f6c482892716fa232205acb7f031e305c51980b5122e0abc47d40b5801e317c09c86050c92305c4f582ef195a1ffc3fc8b7116de22ac411886b1222239c3c18a3b09fa02d424682b10d56103c18f8c5694672dfc3028a32831f2dfc302818f14672614639890c831f00945bf89210c4e003c53e80bf18be18143658a33181623243ff87f9151a28ec0c7864918e6334425d890e831f23ec266818f181e04245ea8994946718140078b7f016a28cc605c91118e6268a5cbc0ad193d2dfe53e80bf1c41248605f88d08207040c4ea446d88da24825aac077015233e253ec6c3148f02fc61049df815a03340834787865e21c21eacc170bae130c1bc804307a9168e74f8ef1093e2adc06988ee89e713cc3484399838222444388e2503d108360e081ac831711dc23a8076817f062c05f86c31d7d062e05f862b0c521d245388a2d19f202a452380770f6a0d5c0c583350732) (ReplayFast.packedGroup 6 0x25ec18b839902fa1a342ca84730eea062c23a805f00ba082c31e86548733043c4bd891f0c321a342ca863f0732272421b8471133a1f9470d4437931a00444f14399821e25ec0be865f062e18fc0be891f0316082c12b8d2b05c60e743694317931a00441cc89aa8363082c0c5410f8a86270436289d50c32247c1da885b021e28243d988010fa210dc117410f8c4a27242a186c51a7a24e4451885b11c6247c1da89c113aa05f42f0810f0c32160452e87ef0b3606bc0d8869305c609e20d8c91f04ae275430c817d1392238c42d88a3100220143ea86e915ca19fc21b863f0c9a103c02087770ef21bec36b815d02720614179834105660a74188827d120625441458871018a02f40f28019002a2a1a087c2570c32160406b82e718f23c842d287ff10021fe43258b110faa1d1452e87ef0b3619fc0d8840f00821ddc3bc87350df61b5c0fd8317021e0b2a3bac18b10e21c243b4c17700251c260c5820b0dfa285a334c2e305f62ca469546558bfa180422783fc8ad31ac41ce417f89fa14d40bf44eb918219f2215c2d90da60cf412385c8873b0b64196832b0e190a96329870c84a70a5449b417d936e02bc4e7817d10021f5448f86c5073a27520becae113aa05f44e789c10c0e10ac05782a504a510ae57089d50856273a0bec9b70d8a05f2215cf11127105f60be898d136e12fc608817d131a1ff44bd89c913aa273c48f896508e22672068c0d1019e27a20bec9b703a2273c304868d090a13ac4ff40af82fa1b0c18780af085513ae77a84fd0e1110ae6db840d87f6247a1fac30f02fa1b0c0e8c6c513a905f648983f503a220247aa840d0d1a1b2c206868d07ea0744057863f1012010c0be832f066a0cdc3868da9074622d440a8f6710ca1ae4400842b08ad05f60e8863f015e1af431f85c71ab605f4146440d881a26d21facebf07ea1afc31f80af03a213ac1fa801b09a226d44d8896f1302244c3048b39145e095c3ff880106b2084c39987d50aee16bc2e483b9035e2a5a275c63f015e07440cc85c8881b1b1435f83f4861f0c3c057868a861f0c3c35284cd07e90c3e32189190d4a1dd214cc387171504563d98a41081a167a057c1150d7e02ba08ac0af0d8a0fd2057c115003602bc14c8654815f190c0e885d1022a006c27588b50f7627344ba8919139e194432789b108e615a4008836501ae02bc47e80e5132e0c3c28285071642355c568853f03663912057c01101ae25d400d89cf1232235c4278897015e321232ccd050ed102be1b28b4b0a0a141c32c87ff162202bc43686ee8cb3208461286fb015e229429f8e14822b07442e886690d861eec08a864305323c1a08ac6c309d622d44e68919134a273c154864f0ca224cc08a86930cb20b8c62e87758566283a08ac6c3139e25d43ff88010ff22c4454687d514761d2c2bb845d0fc2166c2d081b3022a140c0e38e44822b161446b884f112e071c72286df13ce1dd45eb83e5022a138a3f0c6c3139e25d41b283b7130e2e2c23889968cd326c461081d10ba21eec01289b5135a160c5d188f708fe1344109852c88ff131c0858bb483a30744711866883a311fc0e847bb8baa388c3dd847f139d1eee2ea8e230c8219a64e4847f8d8620e214cc1d11392174427585d513aa19a43dd82991a7a2f643f08c5d17d60b8c0d7847e8fc3273c2c1897b131a2b0453b8a0905c62d7a3ddc97b13aa273c238898d158213f450489ab1002004477a4299939e13ac2c181d113921eec710829910ee110a3ddc1d109a62722334c9cf03a227242e884eb0b06247c2ea89d50c121e2c42a87ff01fa2c44238859d183206bc5ec8beb0459195600d8f068bc720cc4e345c1815a0b8c13d456f8c8633f20f9c1c70df619540f9403d8d1a00f226dc5330a6e1bfa23dca55160e29aa222c0610c6228121cec2571da10e6627e8b4a833f087407dc2a9122d0396238855d09661b1436180e515d637dc012801901f60e64750819f016a11ec54481c104f2396c609439981ce0a3468e8e4713f103ee57580191a461b1436180fb01ce0a341968d1d181e2bfc67c8311002606ac0c182df05c60e644ea89c70dd627321cccefd1c463c6c4668813088a1ba412b834081f700641cc819f01f50e6654481c104160e64434856f0ce5067e4018e23046211140cf8257073a13f4719893f1ca6261c18d85e30c12136c0ca439d9286269476887bb15f508c61ce89071292252c11888bd1e290e7618d8e23152a182478440e58d8a1b0c3f0801114222f14072839d1052263407e8669135503965e28d2309661b0c52386610cbe1704072870c905328445e287e1143e355430c86c3002220a422284fd0b1602144d28a470c7e01d2414c6190d861a443ff880116221f5452d893d120e20a4572863f148d296e34887f914761b0c18d8a9515ae18fc7848a479512082c5488870943f245414e89469423176c69149e393aa27044e480fd13561604411c4fd0a591f8669185db0d862f1478386c3178a1a6c36280d701ea126c3f08947127a241c38188b310e6253c49f82571ee618641b28d2b0ffe1fe4402864f0ca22c443a286e90b360d04340815f05911f8614e89151216208c455886b123a24343f08f730d760d946ab8d610ffe059432786511622279c2a08bf10b35259e0a680a692cb310c58b43b18c9a0ec24afc24b1c95))) (q (q (ReplayFast.packedGroup 6 0xbc5eb46db805e1b6a002c02f00091b5601786d48db300bc36c46d1805e1b4236fc02f008e279a36ec02f008e1bfa36bc047005e1bea32dc02f008e1b7a31ac02f008e1bd2037c02f008e01ba319c0470db9189602386f680ab011c02a45c1808e1bca2c5c0470dad15a602386ee8aa7245c10e8914883f33d420f84068aa3132c3ce44d19dc6258a20cce4905150bae301844d08410b3e6e0806282c302f413d413f858e0b3c09f8160806b153c2a9870c806718a41f88fa8805f21ac01782b5113500c62a887430dc62a240768dde805f00cc449802f10f617547d0888a805f222c0178033112615a443384c71822134445186c50ad2219c0178033112621ac1da82eb110600c401a82a910de11cc079888703261e4c47680ae806b0ed40178033112600944358635055221bc23980f3021629ec0c980e3014e3794384402f85d6220c017803510fe162c20c888e8b1700cc449856910ce2bac4454569856621aa20cc36507761d9c5458c2e85d7222c0198893096621ac34585d501ca0acc43340338066226c15a886a85d31bf41058f76806715a443582e9110600cc01a86490b7a1f0440786ab05660a741888867175a21ca174c419110e00cc018803505d2226c17584a50f221f042de84d10c92228a2b4c10f09a31b0c445441988320ba444d44198b662f8a175c88b0a6a1b0c08742e993ee30ba13ac2671605090e723833b0496090a12fc6c10d7e26ca090c20b040604ac09183f100c5023603e807f073a0cf2045cd791049021e4eb899a80f701a44f6812080d334fc348406780c22f4a032ca89034e16b2025c07700c5011e455825f008e0baa024c02508fd011e04388c300f6232c0328067009201a4023804b1772022c04686c311c619242758be3118d021e0328067009201a4023804b00f62ee446586c311c608744678aab01ca0acc453407b84be232c03d82b30d161334453407b80f60ad417488da80f7232c46f825f0092012c032806700d2011c13a8973011602342ea86190cfe1f4c3e8876b149a021c03d82a9115d021e45d84bf010d01ee34982e305660a7463c88a7116622dc13c8dc10d8e01ec57642eb91be0ba636288ca855703b46f242758ba2097e15a88da83772a241aa83ad089608a45014101820204142658024829318644c14121930613f44d040bb9136214c4f440898242022452682e9017626ac650898c81770484526868d0d8602ea090c1210112293400d8e2f13810506361899e8243352c52682e90112043c34a86c30d1a006c26884751a3218143a3825f171226c423881490316006c0908aa90caa00341bd8f42824307bc0d587ed058d02ee2688b308113293455a874706322a040a089eb08320bac12f8bef01121d0417481bb003e026437b86f30dde1cec3858713055602ec6b2812100d62f943ab41bb84ea0aa4010819b0dee27b40dd408985d202240458569117e0ab446d858b11c61b0c465458b86320d043a78a3b08e2230c0048473118d15a65268b3109fa03e438b45579a3a32c45d644d398ee1c32251c687146e19fa21bc58704d628c20ddc72903750d162c186f70de61cec36c8345157633f2219c0e7166d10264f78e3e880f005c32a407380e61b2a1fdc7111ee101ce03985d507f5058e35484370d5501ce23483b5021e0064162840702c61aa4406880b101e2c1452687550faa01cc42b889f11be24744df89a9138e1f5c12b8ae5084e19f430d861d086601043bb87790df61b5c27f811109c101ce03981d70812233c4d089b9108e3b9427e8b9b0cfa2cac26f4163858a190c2f186491bf2268c42588d3112626e430c81630811109e760865b063a2bd2203c53108d20b140878019076a134c21385571bf2245c4d1884b11a6224c4dc853b0a72186420487ff10021fe43c187d50e962b942bb86510df6279c3bb804106ce101c2518dbe8aaf11a4162810f0032192410e89a1122a13f42ab829d09d1155e29780d700322a245f48a7f05160c4455884c985c62a3a213c4c908d2043c4e38e311512109c06b8be90086346c53f8c8b05160c4475b80ff08ca0e8454783d1155210a46784427937e043c15d8319190e03fc1c384ad01ce03b453f84270515134e15e81a5167614d410e89a88813087430c8df90d21058e56487f90e96138430c86910ff228ec3ff87830d521ab420b864f02c6279c3ac84a308120d7c1f244a38a5a123404c8bd6892f2a4c464446986a6175c1fd44378946162a206cb9512f90fee561868a86a73b0c2eb85550aae0c1413c85d70aaa155c02f8c17008607041a986c508d20fec3458a2d19f212dc6ba43fb8d8a305c7aa43538bae15540e08557060a18cc13d410f821e26da18bc5d106a5074675c8a0482fb32842e08c9e821f043c266840c821f388418b817d03a22704362810f07f607042d88dcf04f2125c2d8801718263a4c67a8e5a862f062c4f989ab03a227043628e2113aa263427e868b0ba210344e486c513aa043c4bd80e51e0e26741c88cf9019a128418b878c87f705f40e889c1123e2dfc57583fa873311d40c5820b0caa2aa42b44317948229343958b2c83a30c5c0e8432590ee256218bc5950d1a043c48f8619062e0e640be80fd01ae34f41738f2112722b4431f81af04f20c9413e4399897e0c5c08785951a7a3c1c49c868b0bb6064c2694317821e) (ReplayFast.packedGroup 6 0x22c69c89910a66210c0a189ad05521864117892d0d260ed411b80f31069050e610803d01160f8c69c408b807a21e402c87ff12262ad44968695046e3af202cc03d10f2244c060853100b2022c4c88537108606044d781a307620aa4496814305ce0bc4179823701ae162c4a28405054615b20a1c03d10f2244c06080590a62068c31f86bd062208a4154892d011606044c885330a6e26bc32686d70e3a0ec4421878304ae088c525875105660d0447b8143100620b2111c23d04ae162c111861f0b2508f612b804f0c42164c1114229807a21e402c808b0a62060405a81a30c7e17f40f786bd062203044c885330a6e26bc32686d70e3a0ec4421891304ae34e426e85010a06162c17882230ea21d1c16581b101ad088e1a081cf8566061a0d1c9910a6200f443c8059011606044d780b50182210c2998537160a244c12b81a31a7214042818a3312de0e442de81cf0dae15a4178873c8303174432e8df1030223ac3ed8b931af217ec114860315f235ec32b81e2834730844c8808b007a21e454687831226095c14e82b3128a23dc11b8c17100625bc4c0848316e2121c30283591b8626bc09dcb3d19f1022e4c8803d10f201642988913135a186406083090d2220043ea8ae50c7e1af4188825706d6201437487f90e8a178429b808b0446013c1798341053a04ec4a2865701ae0b2c164823d0346102e39b86de8117244c01e89ad0c320c2434888010faa2b9431f857700b22c44346840508ba103c4b78d3b135e022c4624223807a030429b89ad0c32244c184869110021f542bb825706d62b945888ce3081626045a580410eee1de436b858b047a0bc40d982228817244c4d6861906121a4440087d50aee095c1b582a9125a2c44242875b076a0acc012847f11ed0c26489803d10f226b4154892d0a6213e469c83090c7e0a74159894511ee195c0c980c511ce11fc26385db079b0f3424c4309807a34e44898879055224b412b8d2b05c608dc4a28c5d054623da02cc03d1226030405789b10c120c244d68ae50b061f4452687c700b21a42184c9b1007a02bc4898609061234e41f18cad12590f8e4018ba4861326c44898257015e2ce46b1880085ef18243e487ff0cd9093e0a780a6846f0b8c173827b01ae0cbc5348967051906fe48987e51d1904de2928b5b0a2a369409b85e882833c7c14740c18282000e0df8003018106fe4cf805b134218641274003837e000c4cf810f00b6268436289a9043a147c4d1880910a90306060800301ae267c087805b134225fc28f82f712da0d9436289a905ce2b445cf823685ef267c3628072849f1b144d440378ca200da060c91101820a744a140c185c6000c02d88330612093c060828b045608fa127c0031c8e0b8c06b805b0612396c0608c8b060e08ac40b823f002e0a3c1fe895f00b626844d489110c7a18642ff80af1e410306488827d015a0acc47a80c5046d000e001892b05522442001c05b0006268441989a91222093c30c825703620bb413d82df011a0302176c2e305f62ca45b8424f80b6000c41989a9122226840a682e305f6093c40b820b0dfa18fc762424f80b605341718833015a08de4bf805b134226a4039861912da1a4c1b28f0d0ffd053613d827919160b7c04680a3029a004c00a80bc8007000c495805b13422694419860f1352244405782ec8007269402d89a1106626a415d810f122220fc3218b45046e1ec450487b30f8a20043e88a190ade2ce45c48ed11892102c17b824f086215a439a877103f2000c1f14855832603ca427c64f0dbd17e65468b48817f02fc315862913b219743ed87b50bf1016e02d8141021d016e0df8911106626a4352883f04ae1b2c42a884f13460a741548543128624ac4b680e51006263c4bf8965173626941c68b43016a14fc02d86ab10b70c441458483192d016e1c8880d10161e0c5828a4d00b631f42de8569039e1b5a42ac8330d4a1b2c0df864915d6268a427caeb037d211e05a839890671b144cf472f8dba1cbc0ec454b8a9616b223ec47d12010cee19d8663001920a647489288d73003435b86b908ad05c64738375079a05c219dc81906750126024843d898610f2412c64911d120861888d0c8a270cbc2898a68900703146e7818a888f020403e844682a305444c947e1831611c43ebc1df1075003619a800c8f7736f40c547a38dae30da3cec4c5093116de15a8914887f1624324843f0d5220344058b050f8e16dc21c885885a702bc3ce408f82ee053c169808e8f4320c4348479d8c86272a30bc28f051a072c46e46158c2e18542b447918da215a23bac6d70ad11dae458839586360e5414e891100e2242a3b3c2a9125d09d64878911122e1d7448540bb932a268c58e88fa805f00bc13a4047808e02ea1a2c047005e0d1226dc02f008e136a068c02f008e03420dbc047036d1d3e0178047191d07ce017804703e50ec601780470761163e023802f0b1d014e023805284e300bc0238270812b011c04a41eb805e011c0f545b9808e00bc2dc4741808e00bc3d14001805e011c000472b805e011c630415f805e011c0af4717808e378a230c02f08c107f602381fc8e2300bc0238c568dff011c3d04541808e00bc2a046fb805e011c44e46f7805e31d2089c02f008e044a0f8c02f008e07c237ac02f008e30aa379c04718b11bbe0238c4a8dc7)) (q (ReplayFast.packedGroup 6 0x363c391821503722f2a045c5b5018213f401e800f0d8602fc087853507f6022c40580d300122d2c18d893c811712145268ca105c60532005c00b011600f45758834811702fc242803d0d86043c00c80c101ba03943b5893d12921d744a0400b890a00f4361810f00162bac00c80c109fa038c29a8b6701ae04244058009187616fc18880b50115038e01e80bf00162bac072848500320304084803d0d86043c2428019132a192448782570fa2202c5728ed10d56181442d89968017003c3468485007a1b0c07185d1159a0494060800b11e60acc48741259a4a27ca005c5d1007a1b0c08784fd021214d40a2878d0d5a002c01340e3890a00640608109001e1214692803d0d86043c3de880b097219243558b470622035c14581cb03ca092412080e310c62dac47e40e3890a003c6928a8901c504260078a41149a05f2071c485003202fc01e86c3021e0acc13a40dd807a1b0c08780bf090a006406080dd007a1b0c2428019018213f4007810f0462038c06b81250a5d038e05a822881bb03744ca83951281037629a856314563c72069c1a50f5101a60c680e30211003e00780bf007a1b0c08784850d1a01a4008855d064501ee418830f01b901a605f87f7018213f4034800f00f613f45a5892e80f7121403d8b4b0ffe1efc47c4069817e00f4072800f0d86043c3468069064502de5a98932801f003c06080bf007a1b0c087823d0ba2094c05b892512521d7449840b7807a1b0c129800f018213f408780d3025a1ffc3fc87831476071c2448be1016e07744544253817e157211ec03d1b6e143a0eec53514761d2c220810b09c21c5408f40898ba20772007c485002200f428680d7017e003c361810f015e0c4c242868d149a02243cc40bf807a1b0c234803d0d8602fc06b810f01f200f4242823d0d1a1b0c0398923021d08f63468485007a1b0c03980bf046f0c8c08740bf807a1b0c3468485046e01cc034c03d0d86043c2428011018213f434680690ff228ec3a588ad0a6a002466880bf09be1384188863f07b604342fd82db1cae2afa0f3c1e703d22ea41248870846f08dc2ea8b0a846f1a34242803d045e1b0c0878e1d0552154a117c6c300e508a6544820b112217f412481e88447028c50b415796ea082c09ec76905bd04ae3a584e081a32dcc544400f803200440074099813204f408f40bf815e2c6c3d04091936202bc30481be807b02fc01e8c17174900f605f84850d1a26b430c803d0baa244c00c89af18d234e404880d1128a08dc12b86911a561ffc31f8839162229740d7827902ae0bec17682e91a3e045612081e481a3121405f803d0baa00644d689af1a720452048c0bf007a17544d68091135d00f64d684850d1a00f400c89af18d234e40688945022b160430c80bf076a210c348852d1a9a1ffc400835f06ce099c134802f16222c143ea86d10ef612ec39180410aee19fc12a87e681a303042c084851a72186405f884301221a2c7d38b0b155a23dc348852d00b208dc3ff835f0e0e16945888a8d14ba28a424f819d01a1024630c892d178e24b45888b13122500f64d68619017e121401e8d390d16133c47b8115012224b208ac9ad0c32121401e8d39017e1a2c25b8aad099e04544a288770d221ffc3c184431059045647b805909e5022e64b828a801f003c0458e931b8502fe6108c270036030427e896f022a2e9409589b709fa13644b78913144e264402c8223135e174411487ff10021e0c3ea848706b2370c30280bf015e2b92114c5d116723d7c4d887b50cba2e4a111c4fd05ca2ada0a1c36104f104ae3468f5c822b2d2c4d6410392de1d744c840ff8d8a000a069c0f9021d000e069800315aa01cc72e409b82560b6a043c80b0eaa20343c184ff091204f4270400395aa034c4c58223137e275442b89790cde3a8414180ff000611f407a8e5d123a00944da84cd01ca266c043838d020621b404d84fb09fe162c2b4810b101a202c3c18a8d022a122c5f386f68217071c20b86de8137121c3bf8a3b15161d2c0e38417004e138404d81fc82071ec43dc8a8b0dce009c4ef848a81ff11e406980191d4203fc43b89f281ff2b544ea8025136a3a8406980190022088c2668ecb01fe27cc0ef828b1eea090a069c4710286042c1168ad513aa266c0858901129e040c069886108e626a20a1c47315aa08a41da81428453247456a8223137e27544e38473084e000c2c085e30216240442b8229039a11c44cd8f3b072603443c9422993aa271c21382570bc61f04582880f0fa60ac40e38ae50cfa1b5c30d8c3680ab010402a877c828711c4240410b9cba042c4e38ad50452131c11189d508e603145f58817037a069c68e828f0516266c04380cd0622364c4068a8d094a3be436581710929042e11488e7098e088c56a85d5178a0094365814308e621540628beb14f6042c58f88171916029c2bc847505c212641888eb719aa2aa407f414384462b544ea8323028623b472b8abf03161b1c1058aec845308a41118ad50fbd08a64a7884d04a5088e11185d1136a36dc23e422395aa08a4111822f00321202117c22904462b542398480845308a456a86ca8453088c072847c8447150c4da41a384821a0a0abc01b04f209f40ab8e5b1eee0c346768663044e2acc3004143815e0b72045c00f09dd016601e88790182244c02c87d30ffe) (q (ReplayFast.packedGroup 6 0x15c20f409388e601e40018311006e062c0d88a1705c633c417d87090c7e379c02d81730666043c355880b149a024c20f8cf503ba106c0698b231359034e25f857e812729d4001405b8cca325201bc0d308e600dc197809300b61e1c10586651bfa0a3201ecabf0079024e069818b006e0cbc04980e505261f8c5c08623029e04d400940e5806e038e1978d1f035604845c04093812600da02dc18b01a500de069818b006e000c07f80d301c6300c238805b0ffa039410583d502b218da072c0ff07ea043c61d880d160a26c44d789910b1204ca071c0e301a600dc001813700f203fc07283f5057d03967a78bdd07ce0722071c037000601e407f80c1021e034c0e581df0356300c23880e501de16fc0a2880b101e181450087550faa2dd450b8289021a13941ed86030c7e038c30b8ee681c7038c49840ef821e0fd461d8e2716c6203c23d87d51a29039601b80ff01a6000c23885650356069c0ef801701ca1ff4249866b075e1a7c318839d08d6100422b40e581a602d40c5820b028900de613868d021e0304069868501ca00dc0778157122a11c44c988e90c7e0b4c47681b10316395c37e813c81df034c02dc5d102be1f8201bc0d30d1a043c060803700b603bc5ed8905108e35c4238882881df034c3fe80c1021e056c057818b038209e40ee84710c0a03bc474827481df034c401818b08e205ec4ca899703561bac6fe80ee82b7034c05a81b103160514106405b81a60394346810f018226e448a815b104a016a0adc0d30c0a20c40c581b1169a2aa40acc18d0ce5055e069860511da20c2072c619021e0874072859501a612fc06084850d0a055c4ca85531676212c47482d30d16176c0c583b50dde16fa0abc6190b2a034c25f8157045a31745f580c505c60be40d78ad10a36367a0abc68d0182034c34288ad029a0b4c4768e5703162afc0ab414d82b63342072c47101a7034c16e8003001623c4159890c81a70bdc08782dd0006004417280d3001625f4206890d01ca095c0ac83210ba2260c0a6861905c60bb434982d10bf21ffa0acc00b07fd039617b82dd000600440698483001625f40608cf9019a000c005898502b2043a069c2f705ba000c00582c901a608bc072830916da0b12184c2c905ba000c259800b05ca034c11780e5121a095c10a8c1119ae260c645866881a7249c49080d285930b7416442f785ba0bdc00142e585ba000c17282f780161b0c4c042e585ba000c005890d05ca0b2417b846917860b1217bc00b05d3039415988f085cb004416e80030016043c2068987121a095c304832885bb1a3407f82cd80f230820c6c32b03190b2e1aa85c501520a4a164c00300162602163c3f501fe0afe4d6892d136212ac489413d827a0b62158c0d712c50a8e08789d284cb0f841ee879084a72e1430085fd067a113c1ce424f8c8e1c3a124c0071b821562122cbad001a039c2b0847684870cbc6e08a69014e0a3211ec2630db108c631a87a684532a241058aa8826f149c09b417996ea39ec0bc814f002505060a08d77074e173a10aca8903be082c54c839c83cb2d3454441d18fd228ec3f887c103a10776678837b0f750746324834b07222a0c2de858d0e5d0696438818a8243093c170404b8412080c090870d07da1be4025419f88a21b3a0c6c24504922a1c16c824f052505f61af8599005e28c2060c0c1134e0ad4488415f82fa1ff42e9815f0f9905f62e981990af9057e1bc818b038216ba0a2c6010bfa20642278d08825b03e448240f3906a1c040968803109a03cc21e84e90d862512096c93f001603fc4a24125949a1d54689410999ea2a2207dc5030a022954324880d1016203c5828a4d0e8e1d543ea8393039a30942b486fb0e6a1dc436884e504da2d7416683e50d1e10c433b40e3935e034e01b80fe817f0f7427d84de80f71f04582880f05ee30ea01ec20b16ea1ac420340379a9601ec361810f01f2035c01e803704de1a34239818b0732082c72b8abf15d901ee03d86c3021e00f4137821d057d01ee361810f007a067c4dc405b88e20af201ec0370d86043c137868d1a9603ec07c80d708e6016c423830f1c763c4427387f914763344238890e806f002c00c8985006e002c48686c3021e09bc03d85d71d62009432484e7195a00f44c38605099a0394241878f06a20d5c0e8407b9b6e00f6137850e806f002c3468f4c801f09545cd400b806e002c23c80c0801702fc01e803701ca002c00787ff0f0601ec47c82b3122901ee05f807b094e23ba03dc4fd140d003e27e800f017e00f401b80e5001632842648f70806f002c00780bf006e264c4b5807b0c320d9406088c909fa1ffc588878317962b3c2464037806e034c188828d019a038c03d80c081c700f4361810f004e04243c640d3807a1b0c087807b01820024084880a80f700dc005800f017e00f4361810f090a006400880d701a601ea06ec4970011034e01286c301160c9426680688117090c28489f2806f002c05f868d090a00f4361810f106a03d4045801101ae1a6c2da80d3128e20ac49e8703120e18641b28b4b071a00dc283850501b9034e242803d0d86004406b869b0b6a003c13780bf021e034c14e891481bb15d4568853f03661dd2069c61904ca0b9c7b98d571ac21aec3ff87f9100a14f429f865102be2c443a284370dd21b5c163829d0682) (ReplayFast.packedGroup 6 0x16448988f700322024012800309da0a7407940038022035c02c8049021e0c6400188f70032202400589131322016c18b85d1007629c40608861103603341c3829f14c61cb202dc96f071a0c64137898104ae210c4d68213010a26c402d80c100f61dfc3c2878914761d1421b8a090faa17bc5a385ed10da01bc31a863f0dbe1cec38c862d03f6001c53b86810b0a04fc03c811280f7030412b868d090e122c27c8147015a01ec5a3863f1f161a7c13d407b901a203c58887d510da1bfc03cc45d183d016e0048535101a021c5888783151a21b4442848b0b822f9c57340498d7e000a00cc0030d7e0164005800300920d4c4b78019018226bc489810f144e040a024c0590016260400c80c10022035c0018913135e23dc12b8843135a1afc2c0810f19f60c643248b47010a109c1e3880d101620444c88879160a1c1c3aa84eb104a14ac30b8393039a3cec13684130c3a033437d86f50de61e7c0c2816c8017000c02c88f70092016a001c05911ee000c005898100b6239c2638059002211fc0628beb004a09ec6c583cc80e73dcc4d6405b80b2016c49640698b023e9202dcc1500b303fc0058059121a0f2c02c80ff00162434346805b045e0ba202dc05901fe002c48688370022035c34686c3021e25f414e82b301e623c42668073175e00944c3806900b600644c280c1081a024202dc0ff00160164361801101ae0b9c087831915d6022c4c1840d0c3215d202cc4bf0d86043c00880d700b601e407c8059025a11cc41386c3021e004406b80ff018214d46088bdb00f624c202cc07900b60164057849b097e1a2c361810f0ba211cc13a40af90061b0c087801101ae03fc25f868b0ba211cc06085350566207c47d80918c9201ee07d852e80f3004406b86c30472043a02dc059097e1a2c2ed84710d86043c00880d700b604b442a822d1069016e00880d701fe0b9c361810f063212fc34585db08e21a3414e82b301e60c8c0c988f911e618642ba853501a5016625f80ff0d1a1b0c08780110ffa016440a8553056602cc5f58c5d018a362c1158171093101663fe80ff0d1a1b0c0088471046d015e0ed8034807b06a44b04037881607e2008c03d015e015c02c801113ca165401b80f300f6016c45a80791d9e097452280e480f71b0c07f821d021d016e02c803d015e00dc0df405780b226bc008803d00b2270c01b80f30d86043c18d8085122d0046342801105461b0c35f807b0005004600880ff00ae01644d74057806e03cc01e80110006016407f831b177a202c02b825d176e26c2008c03701e602d40088295007a35c2008c03701e60c6c048880d151a02d4008803d106202bc05d4011807a20c4005803701e60c6c352805b00b200442068eeb007a01643ee801100b600dc60b86ae816b00dc079831b0122202c526880d160a002c02c805b007a02d4074801112fe20dc4c3898512fa38cc3488693057207540ca850305e209a413240e9807a00dc02c8e4f006e03cc18d8091101600f452689eb016a2034582805900b602ec3fe8e2a817711cc582803701e6016c02c803d10061ff405d829d01d102d601e830e8123016401e8f1a80f7016401e80370121016e23880110182016401e803701e6016c36180ff021e002c4c389851c6624343ee807b1611016e23882c880b302d402d860501de01642e8803702be370c1b984710a96088422381e281df016c05a803d10620b1a072c6071231016e07785d100b202d40af847110762ec41bd8037034611d40c5854b00b6039401e81330d7e294c3d5813c826710ac6d286ca81df00f405780e5016a0afa072c05b018200dc07986c3021e00f402c80af016a03940af855d052a20a448240e580b211c401e80b50d8603fc087805b018202bc0a68f2481a711cc06040b5806e016442688348113171c06983c880b711cc02cc05b0016000c35f803701e6043c01e80af06361aac406805b0016000c03c80ff162200f401b852906a61574044403d80b203fc005803d00b700dc34b80f280b30b34001800b007a260202bc079125900f601b805b016a18fc23884730182062c5ba8e7b029e0434072803d0d7e27c40878c0319ea058c1ed8bff101500f602d818b08e600f402d818b16ea33c407284731cf6015c0a782e3016a00dc02c860518be10a4365865d01de126413b81e71e9d03be00184c7092209f434981af0ffe2c4425c8a231359016602d818b16ea0be407284710006016423980c11cf6053c009807f021a11d401b8cf503ba0f6c272879b151a03bc26184c709221a241d6827d047e172c2b1899081df016c0c58e7b08e633d45ba814f002601fc1a7805700fa02d401b849904ee1a2c7a785c303d1039602d818b1cf611cc5ba814f002605bc02b8179097e1b142bf803d19e2109420d8cf4807b39ec5ba814f0079034e22a84490afd02d602d81a48127239424f405b8316024c16b847308ea1da402f865502ee00dc02d842105d6089435f80b4812711cc049818b0416285c02b80e5080e33d45a68e591552106c6f3870d02e6034c01b85cc81cb062c50b8a010c0a0b8c238820b002e024c2398311157e03940778a0d0cc60bac05ace57030202d2077c00300b215d408740e58316285c5008093157e063c358847300ae082c00b80370d8608941fe842117fa016c06988191cae057c12c40578416))))) (q (q (q (ReplayFast.packedGroup 6 0x202c13082630eaa1f1c26f84e50be213fc11687130e6a047c03581f881d703ec059858900560a8c16980570076009c23280e90c1a019c079805d020618140758b47101a202c58287070eaa225413580d71e560ddc216839307b6069c29a86f481d703ec059858900560a8c169805701d2183403380f30076040c03fc4f9036214d405f402b80ce097c079402780ce03cc01d86c10c0a088402e8067010200ec14180f300ae01fc074848505460b4c0158027002e077c04e80eb007a08441c285b081d7083409b409d83be0a5c31d820f036205c435182d51b4a06b42318b40804f0a8c077810f0c0a009c04e819f19a2203412b878309d6168c27c8c3d04e9009e15882a31c8e2d1c4068a8d033e2284013403989fe045c095848680570a0c03f8485032a16b42d5802b1c8e00e2015c35100560df461e87ae813b13540cf407f81d203bc217807f090a03ec05985890c822c5c1c887c30f82236438d880f0a621b04151816700ca06c407a86a301ca37745a3857f0562118c6d240658c8216241c888d9162e1f0c38d84a102d21f044078d35013a17b40fe405781f600ec110805d00ce03cc02b80650a9e03ac23284b108be039c54480530086005c1e883d706ee174c36081fb1c3103ae12c810f00ba00ec02b854f044203ec03380f300ca1214302816302ea2eec2e1828f01ce03ac05d8d25055e035a0b1c0b50b563a4c1be84230d823862032c38707560e8405986c10546208407780b305462b643e1876f0c0a043c05a806501760a1c01f405781f6182c02e806701e6088401d860502c6015c15c82c90496171414542c988de043c21982be81e327bc07842b98d820a8c16980fb074a02cc1da8387021e0a8c56c8b050fa61f0440782570bda34345bb867d063e10d43d1405784420ae401d84b102c6015c076825d0e19015e14984ad00ae2a2215cc16304420174302810f057202d415980bb00cb039c0328292857308845d081638076088403380f30d8203ec02e831102ae145c15c816302ea043c05a8137046e0afa0b1c2a301f601741108a67016632d44068b0502c6072c163c10f1a3a0afa15cc605021e0ae407382bf856602ea15cc3110d820a8c1c38d0d01660ae403285c88573171414742758552035a132c3930da109765fc8a888283051c37f40bf86321acc4058755017e050212cc0171511092e1aa8380848f0dc42164243836230f2120cc3d047713e45ac85210386282c4f0423986ee001a11bca710aad00de11d8036845b18343058568825704ac3bf422785be194c01e420780fa00f404640a385fa33fc52b80a3191609fa0f0c1170ee905063aa814107c2137a0a0c7550eae138413586fa81e32e0c386400d801a097c068c6c101230ad4489405d81f6181c05740398b560d44054828c801b017403d8605045a00e435b80d101e222d419b86b7066a003400888031b52083c0a08289026602941ab83a701221ae40e1830700f2118c16740f18d6e0cdc19a807b002222d46d481e108fa181403380f10d0e1fac52689db09fa3aa4103818a81e30d540ef85c503160294078837d1cb609ea0f0c5cf033211f403386870fd629344ed84fd0d1e320201cc05d0516078401c845100f100e614581df0d7a199c2e18d0901e20d4401c828c840f08340e085b1187e36e2033c60901f50176302822d0cba17f402e8d5b066a2fec10382ca80bb181432e822700ba0cbc0258a5700f1017632e85fd024e004403c835700ba00340f480670515017632e85fd024e11346eb83ed0c7635ec795818b00ba2bba113c6050cba17f409386c1196e1144024870d0cae18ec6bd8ccb044e09e2117c6d70129074e1cb87610eca1b540e9865a845b21f406b412589fa0492112c8d50d0d08864ee813c843b1a1c3f58a410821084e33c84130cf9013e68e824717590136027804c80972d34025401389b2004a00ac4d90029083e26c848283f7136420041e989b20ff2098c4d90805030609880c0825304a4060412f825e03020f3c4f50181078e27880c083bb0fbc06041d58a9a03020e4c549018106fe2a380c08363144406041ab87f203020d3c3eb018106961f980c0833f27cc060405388f20302026c04d00a5065600b854a8193190c064419384960cea00dc01b0485063e2a883ce8047008c395402180421c5a0c6c68701d106162e983d2830318ac677417b8f02040a0bccf57016505de1a683be82e721f4087417189ee0302001c00309a1011e001804682df000c603416d8006284a0b1c003064d00a6001802882b7000c2af415980061e920abc0031e6d05360018e84828b000c586413f8006384a09ec003108104de0018e8e826b000c74e4133800615ea096c0031b5504860018b50821f000c48d41038006214a07fc0030d9903ee00189ca81f3000c4a640f380062742077c00312ed03a6001899881cb000c26b40e38006262206bc003126902ee00188fe816b000c2ee40b380062712057c0031379029e00185de8143000c2ec408b81da2a7203dc32f051a0cbc00d807b02420b6203dc07b00360cbc04582411a3d02461a885b081170284107805d014d01ee00d80e280f3000c367405b992e347a025c5fd009617ea02cc003033e1af2024c003033e37c201dc0031365006600186c88023006c060400b81862f42001c00300b22e8a001c0591842) (ReplayFast.packedGroup 6 0x20c04e82b51215027600386870fd61fa43d98a3b15822b5c0f38311011b2eb40514083800e3aa203aca8903be01d42e7863f0fda1aaa03ac3ab09520232035c2fd0285019607e800501f60a8c0748643014a01d446880fd054603bc074800701c603ec1c6864300ea035c141806b01661624542839100c901ae0d8800701fa038c07480ef00d601f40cf86a3002e065404e8da5075a043c0758257010503f603a8e2100ea1a1c3f887c1028a03f412c41458d0e1fa451d82ad049503f603a80fd01bd04d6156892481fb1a1c3f48a3b15ae0c4403a80e50a12067a072cad7055a11b205bca510d3e096a03ec19f0362294434f812905b63adc0e4863b02e101d6035807d054603a4169800500ea0296474810e80eb00140448a57062201d4087407d9e0a01ac03e8e23000e1a1c3f887c10ab61fa451d87d50fd6290417e8f1b18760c440b5831d05b602245248cd10a7225ac4cb8995121e1b7c19c889915b22eac2c584ff0b450226126824280fb1a1c035807d0fd228ec3f58a41000e0294107823b05fa30f45288c5300ee048c0a58dc11f2a0d54072808880fb0bf41218a510252089c13c406b800e01ac34387eb0fe21ecc3e080b705fa01f470f855b026a383c257859d15be1fea05bc06b0d0e1fac3d982ad016d00de5718ad70c86341c0b5803680d702bc00280fb01de0a8c0b780e901c600a456082d300d630d40a287b90f661d4c29f81470dce1f44230407d800e1a1c3f587e9148228ec03e84f916b206c40a280fd014a31fc0568b79062200240a840a5930e32f44be407d85fa001c351863904ca0a1c13d807d041e0292143c19f014e1c12132c6870fd228ec0f382650b063c2a132c6870fd228ec0f382fd0d4618143f587b3095e16720f3c9bb1382079c4a3423d84c208f2118c2310a89096e09482da800f001c12d825f8466035a12dc00710f909661568e2a849b04a4528424b925224e465e893284670aa4087422d81f62b5c40787d505a6001410fcae5021d084655481e8841b2dd40c54037806e2862067c0cf0e8107f64798009120507ee0f4860283eb16742cd81b90e521d7c1b184de811b3adc5b2407d802e314c00a807d171a02320f3c31b15ad077606281dc83570214087409186322182003c1ab000e02420eec3750f39001e00380610356088428e81dd05fa079c5f580c51006130456381af047e366424c80d305160d6420e842906ea3ea418886c1014e1f8470f85b70b3e04d452c87b083cf14640d541dd83ba06aa003c1ab000e077662e8518835708843cb81ab019a076c5f58c5d045608fc14741db81760acc08741ab8356043c15980bb17d6031462e84c50456001c5ad8414835706ac08782b3004a02ec5f580c518ba002c1158b5b03b61264260803a83b7123c3608c66835706ac0d6c47101d106ae15180d310c20c4418c85f70561065e2dd8cfe82cf16043258a3482c713f45998698826313f46a6412b8356047e67a819e81b3194442740278cbe009a060c5fb034a018a05fc59b0b42161c10f802080ff036c06c804680d7116c3278b27069501762c0864915a5015e094802b942e067a013c1ab0bf5001602e806701e60014071810f0f2e09d2002c6050076088402e806701e603ec306805701d2009c01586c1054602cc32085890c160a0c081806b02ae0ac403f80050d4501ae302803b0442017403380f301f6015c074802700561b04151866b016619042c4860b050601ac0d886a3000a0ac46d2824305fe035c05c80ef162e0e441c6806596861ef46868bdf00ca14fc520831d04c2098c562835b008d02e61bb8467085a077440e82e1025e030438681db04b60932002c0b30c8216240748103168e2034405880f160a1c1c3e388950faa2c5c136826b01ae03bc003837708ce10b443183931e760f6c00286db0be21df439881f500822eac0ec406b8c0a00ec02e806701e603ec306805701d2009c01586c1054602cc3208589020614d46688b5d101a202c5468b050eaa2adc077806b0d4602e415880bf04da09ac27f8265045902e66d28c3d06ee119c2168131002e1112035c10309f2148405f84e1056204342b3402b80ce03cc01d86c10c0a00ec110805d00ce03cc02b8027005603bc08780e900d6148405c86a304ae03ac0cf8017075a020e2d882a3071a0b4c0cb8dbd15b606a406b8b570ce2145c17082331dda04340f380cd085a116433e87d30f9e1f645468a3b19363024041804681d7212414f85a7033e077c56d8383035902e601d806701e6015c302822100ba009c015810f01de03ec305860d054603a429a82d30206095c668879309d620340438783151a17041598b8b0e160edc24582a9017101ae02e806701e6043c15980bb049209d2015c6c10ba60a9c14f85ad06ee0dbc1c3802b00d6067c36082b1054603a418c881a80d7070409b402b82ae369435182db040e06c429180130155009e02e806701e6088401d86050102009c015806b143a174c15381df0b5a0ddc1b7803d01d60ac46d280ab05bd03ae15d8605026e15540038b590d4501ae01582a305a603ec02b802700ba019c079803b016619ac075806a81eb1b643bd406b88ca03a403584f9036215c429a8cd1101a202c546875509be0f6c14c845680d70ac42c4860d020618143518c3d1b4a035c1bb8c6d07b6069c29a8cd116ba)) (q (ReplayFast.packedGroup 6 0x2bc00380e302b60a8c077810300ca03a401c8311063e0c6418e82b117222d640b580d700e202cc32485811c361ef43d98a410eae021e3098a2480e3007c29a838d0dae012c0388cd10c7e17ec05382c280e320340438b110f0622140db404b93e228045ba82db05b2048c03b85f504121c341d381208073001c00e80e301de03a4057815b0546040c3468039016619240388e1b1aa21ef430e861b1482121c0a0848a8073001c00e80e301de03a4057815b0546040c032804b056202fc00480910a6a206c406803907122c443c1848b110a025c0b380d7050a02720b3c0e901c600244068783091602b41078816817f029c11087d7033d012e081804b01ae007c004853510362034043838916221e0c5468285091622145f3809d8da206da00fc1b1003d012e17e804b001220345888783090e122c27c80ad0d46027413f404b85fa06c405f8f5903aa07240254135816a390a070c4b51d260dc42fd8deb10ea33d4070803508a612b2086cdbd1511007600e8f04819f189c05a85aa803f007c06740fd85fa0852067c74d017e03040ea81c90602012e09482a4803b007418c8f01009601940678627003a0c4407e822915120974386887101e2206207ec31b000e24fc34387eb14820904468404b80ca033c00e83190d0e1fa451d8f01000e189c1888147009633445c88b59187a38d2025c627062218fc43885fb00961d347498a57038a2fca067c01d063a0c6418f8065000e033c07e810d12aa25744a9868706ca1fac3f887e914821f5451d819500a50436188831f063a033c08680070d0e1fac3f887e914821f543e08a3b030e2e445ac816b026a2e440038b5902d61a1c3f48a3b0fe21f043ea87eb1482126c58080f11eae16dc1b28167032a1504354418789360c6c18e831f128e24f41b28195037e02fc3548a390a821604177410d800e2e445ac816b1d6903c632f80f081fb019400e80cf063a0c6418f83110bc2001c31f864f0d4e036436b87150eb203f40c3895d105e254c34383650fd61ecc3aa8053067204320c3c065003a0c44067863f1601043614d8ae9013202542728bbf157903f65808954819f0c6c18e8319063e0c4400386870fd61fc43f48a410faa1f0451d8a8b019e03f4086895d12ae20bc0c38952821b1fa451d8007021a25ac66881b1026a05ae17e80a31b823d62086c7e90fd61ecc52087f10faa05ac51d87c117222d640d4899319a2007c4dc81d115ca181461e8766803f198432f810d003d06a651d8365032a1aa429880bf0f6e061c2a08167132905ae51d81a902d625aa0d4ca3b172206a44c9816b99a205aa0d4c3650296065652488850d522ba429c86d70e22025433c418786ca110457486d7028b025423040fd800e25a44c1897d0582386c66880fd130a02fc330865f021b075438640cf8d0e1fa454587eb0eaa29043d9863f0c92193c35380d90dae1c543ac80fd019e25744ab882f028a254a067c3110bc205ac086897112d600064428001019e127a086c871067204342fd83db188213940f38099053504362f089f114020b6c0868077068613920a2c36505362ba45f38095032903f64be8955130a05ac5c58387024100760328007003a28fc313863f0bf617f47498bf303522a24313863f0bfa17ec7498bf303521a1c3f48a3b056a03f40cf401d803a28fa02ac0550cf902fe0d8816b003f198432f870d025e05c40d285f31b4d00760038ea9003a16dc34387e914760514328864f0c6a1c8436b849b056a0adc156874f12161a1c1b2833905361fac3f98ae9003e1ecc3748095030e1c4405f834083e70254052c0410e2219fa00ec00700ca3aa4324863f0d0e1fa451d80a5003a264c004816b03ce0e1c6208af11b7627d20f3c0a717ed007603280071d52029434387e91476192400e81c70bde26540cf80a70fad007634387e914761fc43b687eb14821ecc328864f0c921a3406c86dd0ee61bb43b182b5056e00744858365077a0eec33a845d13fa2af45e68add0b0a1b8c058850b00120e6a07ec009121d02962f080a501fa0a844a340fd8d0e1fa451d87eb0e8e1ecc07e82a1127903f61508941127620ac07e40a58d0e1fa451d863f014a079c4c940a58d0e1fa451d863f014a25ac0f3c00902d5029605288d0832b1b8c55e40c193e203020b5c74d0297052c0d28da500ae018a0a8c229151209743398b4c8297286c0cf41478c4e03ac08f81a51b4905160e3805280cb01940a1ce9901f503f61b28a5f0bda17bc5748a9b00de1b7c36b80950e762f2c55e83490d023034371406580ca0392075c1b10d45039678282a280d70924204828d0a4218c42318f1f07d2091a032c0650c8601ac03ac6870fd228ec15a8b2e80d700141588075168d0196032806b000a03ec15182d3054603940878ae50f9e28ec3558311175a0afa072c2a3029a2b5c03ac80f0faa087a035c06500ea03944dd806b01bd039603a80df000e01d44c38975014b1a1c3f587b31e820a6c27c80ad187a328c04ec605035e2f2a03ac09d1c42027403280071d6a04d402986870fd228ec052828300ea1a1c3f58a4114921fa451d8ae30a722b5c0b586430fe21f5460287c1113217b415681f3126215a471c8b15176e13fc0d0872f0b462eaa052c6870fd228ec072409d80ca0bf40a182fd000e02744e0898d12f6160c53b409d80ca) (ReplayFast.packedGroup 6 0x14c01682b1168e20344078b11160a1c1c3ea8a6b0396013468e82bf04da19245a3880d160a29ac537880f0faa202c3aa8b1104e2012a016c2fd011a055c22f80e71512088c13d400b803a000401b80070b6e0ad4150822110fa014c782890d0012245c2c0849b076a19240058909168e2034405880f16222c1438387550faa1edc028400b801212c4046800b155e0cac01a84ad051200b2028ca6f14d609b4138804d00970144025853b02361382028c5390872137a025c26d04d61cbc0e98251068e007c08b84e28013002402586610069012e00482ab0e8500b6258808d0016347419580a1008619cc23283d680170234005832b0069002e046832d06561c3422f84650742039c22b830b02b100261d281748003039401b801d076a001c0048001020602bc07482b100162d1c406880b101e2c143ea8137021e095c1598ae50cfa084c05d8605005a02cc2c08393039a3cec3ab804104da03d2016c10f005a083c40b80bd14f20d5c1818fa904f1002e0008009006e001c31f8649016608cc06b810f056602ec00589f11b0a17ec0168c8b06ae083c05e827c8003002400e8001147a001c0258957168e2034530818c80972a841da82c1168e17bc35486ab105e14f418e86d70d0e1ddc3f587f114821f540a2805100822eac48440018b6e00043248039856a245a000c0091b2e2a842f785b3006e178400e83b5000e00e429a885d082e255432780d90eb2000201cc2ad0bde001c00e803701b21c94328864f036205ec31f83b501061a1c3f587f10f661f5401c8139009621f201cc6d70eee02540528367043a00e42d0404b93e203040308f2a8073166c2c3804a80130174004825e803f084c02a40098012001c02e8037010a203c3ea806b0c0a087a004c05d04be007401b805d01d218fc32480b3003e1d345ac8009101e1f544058755101a2a343c18535000e038c057810305760ed417e8f59027200e465c800b017500e6328864f01b21b5c38a803906ce13ec6008099091900260038009062205ac12f405d810e0174043807500ca00dc34387eb0fe21fa43ea87c11c6a28ec00e83b5000e05ec668801f0115023e0d2842c811728ec6628a4108821aac2f6831b00de1b5c36e87310eee05140288ae900820d7c33b8bab0b2e1d5c045823d14d624c2045c1a103b1021e0328037000e2a84042c6ab06222e445ac816a80eb001c03a8eb480cb00dc00e8065010a017434387e9147619240bc86510c9e192415d85e1076a007c0e380d90eb238d4000c1c70d0e002429a87eb0fd20c6c520875515160002042c0071d69019601b806500d6001c4f88aa105fa0adc13d80c303fa0c440514075806e0194003897d00d61a745508009062205aa032c2fd0362090c0328f590bea04a416f4065848618bc0a54037806e01c415182d302de0ac40328f5b01ad0196003801d006e01c415182b102de02bc16980e301f600141da826f06322d1c1d98085101a202c4078b110f8e1f5430880650b3901c603a8f0480cb286433b88990862066c08c404b894615dc12a81b8806f012c01b8005055a3b3a01bc2bb006e03ec15180af0192043a01bce21006e0176156892e806f017434387eb0fe21fa43e387d5147619e412a80df11c2320c0ce803680bb0ab45ec404b85fa012c15180af00ba06ac07d404b85fa012c4e789c1095e2382025c2fd00960176188819680971a1c3f48a3b15ae3a6201cc77703e5007600380650072012c09a801d000e019415180390096017407480b30c92189c03580d7010e01c440686ab062205440a640878c4e2d6435080f080e31e0c071862717ea3694067835901c22b1405d406b85fa03f202ec0b301de1d740a381348097019401c8007003a012c02e8137021e189c0358e93013a37ac2fd865f0e1a0c0c14e8d7d011603e2035c62702190176003807100d63a4c02e406b8c4e042202ec62717e61fd455480d7052a2a2407c8eb71741012e03280390c4e0074151800700960c440a683190562051c1078b9116b22fd461e8da5088a3a4c1b885fb01520a4c2e186f10789012e07180ef01d2189c151804b026e043c12b802d0012206c430880d101e204c06687830faa1ba402e8487091613e40568bf505c60d0407b81330175017608782570c4e0d641db8dbd0cfa0acc31f80bb10a201ac110402d8362009c0758f2b060a0c0c0d28d7d005a075414e817101f235040478b648097189c0a38009101a1e0c120825e8073001c00e80e3054603bc081806502b602bc01c80970622053418f8319063a0ac45c88b5900a605ac06b804b0166192405f8649010e017410c853909fe08ba043c58104c2098c0f58a6d0f7a1ecc5208086817f16044038afd071e0e2c1308263008d025e01c801d015e001c071815b054603bc0818097016602fc06b80530b021924355880d101e2c443c18b050e0e1f5451288b904c609cc0da8271091902fe00e80af012e02cc2c082a30c9200e400380e302b603bc03280bf0d5620345888b05144a22e40d781cb0e0e000c68e8e88817f0bf405f80fd987a2d64078c20304a502fe32486050dca34ea04ec0530d462d642908a89002e3b541008210812f00e400e82211512077c163409195121a8c5ac8523037a2cfa025c091009603c40f2409182ae197c1d5817480e30bf407e8a471512082c3694039803a))) (q (q (ReplayFast.packedGroup 6 0x14403487ff10021fe42d2826d04d62c443ea874b14461fbc2bb81af081e03b400380e28087000401e810f009a028402f8011016602bc2c08619048a12c4021847101c613f4348852d10020d643ea81ff07b1017662f851b018a126202dc03d009e1414283858a80a300f47818c78809f0004081403d8002014201bc065002100ce02d86290192144c08a836880470264064401b81920b6c16c81291d35005e0298a890452005c01b802319e900060008518801b0cbc1064001807a02440278001044a3aa2000c9dd0c0a006c019800d01ee00047438e61007203ca000c033003603dc3048605000203cc74c803998ee27ec5c7870c800300cc00d80f7009e1864048800100ba05244c989fb0d0e14d4043401b809e3aa404880390449005603d832f051a20f4332878700b23c7c543801b029e0052027c0a300c500e64ee804f0c0a00040198091007201ec032cd1f041e325a01ccf050002365c59a8038809f028c302803300ba013c4ee8d1f065e20f43328b4d192d018e026803300c601d2027c04f002202fc730404f800201ac73085350c322c644dc400180022f144ee4035816a03ac54440018066013400089dd00e60292000c9dd012211c402684b5006601cc68e8bad01ce013c03e8025065e29940838035015a12b41d5845308960194697800081ef0cb441e4097812e07d201bcdbd006d03d63dd803681e71ed401b400d812e003200dc01b006d03c63ca803681db2fac01b40bd817a00da075caf3006d03960c480368043025c01040e1912200da06fc153006d0186030803681b3285401b40d78e9200da068c27d006d033e13c8036819b373c01b40c999e200da063cced006d031606380368187025c0dc40c184f600da04ec1c1006d01d601b8033018a13045f58c5d191608ac1718cf10a3612645b484290c021ad2039cd1d175a039c03e809c80c700dc5f58c5d04560bec03140338a3200dc060801900e6004401e8ea909fa293c112807505c618240e181c1059e05840198b208183028c0394075806e006400884fd149e1a1c17187eb050229045cb40738032004401e80731d5213f45518f7080e700dc4ee803d003203145f58c5d102e06f411f80750096372c20c815300e6130402a84510f5901ce5518072817f00f415a8552807b0ad401e401d803a00da05cc1270cba17f423881a31882332205bc2c31b7502a601b80110ba619740c08b931ada171c5e983a3073e07ea031c0370a36077403140a5806e02d411b4055806e13040628c5d093201541a8837e80e701cc4ad40a3900600da04ec45f14c9026601b837b0c521eea04bc26f006d023e32e808e812b1a9400c409180220062047c57300b102362f68cc506961b7a045c3a71e3d02260748cb90175002e314800a810f04943f5408589fa15ac34840838c7e1fe42fd874b1bd901f6076832d051901e630a8a9f0ad101de0b284de800300040b1405980020162024c001009101d60008d8a80e300040b6406b80020af2032c001058901860008d8c80bf000409f405d800222d202ac0011cb50066000801880a30004079404d800201e2025c001061900f6000891c804f009c269402d823a011a011c41d03d1004e18a85ea800b001465280fa80030004009803a80030344000401d8cba049c2fe81a3199235b4749810d1881004e36080008017069408f400994821d54244809909c1000600080fe800f0d7c01186d90df613fc26d84e0800300740008007007a0a8c0258009009a189c01681370016206454482291d6e004a026c00901661924081800501f6162402680d700a6043c12b8ae5087e0ca43e987d10a762c1438387c70b720f8442c404d81f60014324810f15ca1f443e787c714760db43558b4703de0c4467f82b0809700f409e402d801200b45448091047236f201ec87d000e088400e800100121464016c2490aae18c41bb8dbc8027051c5f68da506020ddc22280131cf500262e98bc0800f000400e80070442002401e802d00960a8c15880b306321924355880f10261f5437481370c4e043c1598257017619f4124845900be14841bb8f5917e636f421682e304ee0fc41a08f1f03060402025c007003a00041108009007a00b40268e21055a2f6c025404d800e00b431385190492017c290846706ee36f42168c9707e23c7c14881931ef900f6038803c80972a841e1400980020024313806b006f05cc43e827480130884000801d000e00dc15180e905a60024059825f000a0bf413c810f044e209404440378442000400e804b0cd601340bc82ad12521a1c3f48a3b1c422c6429a8036809b0bf413d82790a32030c11381c1040e058400a80888097174c382887d0a32012c23387b4807b0a8c15883190459002600280e90ba60024668820f101e1f5408782570cf611640258bb306ee0dbc6d280ab05be194c01e8b8d0b59012e2e982fd0aaa366c19f80771b82010c0c2402d805a189c2e982a7078a0ddc1b78fa905ea07a2016c1b10c4e00b407585d3054e0f1439f8fa902aa067c0f18a43078205dc2bf4037801206c478d8311016e30f407582ff1b4a119c1bb80b9034e10b2004c07d001100b62338377011d002e313874d0bfa2d6440e819117e900260758191054d000600e83b5000e00dc000849b0016040c15180e3015e08841418009016619242c0823301ae) (ReplayFast.packedGroup 6 0x640048001012200f40058011009e1404281807b01f209a413382bb000e02bc57282570fa61f446958b110f8e0bc41a28844802b002c01e8001000e0ac4790810e801f0004048800902de018c005803d0022002400c8001009e0244003816f015e11c407184fd0f421b8429687ff1002103c1af8b110faa1f2c57b8ed1143233f411a821b001e066c1ef82bb00f607e407c873b0e7200bc03786250db6035408880b1013d003e004803d0122002c0088095003200140278001015e11c407184fd0f421ffc5888af7000e20043ea8ed104361f2c50c823502de14b41af86e1081e20143fc83b509360ac40f88d0703ee00ec02082310ef205a401880030225001e008800b007a002400c80010122013c00780af002a038c0b784fd0a5a0d7c3d087ff16222bdc3088ac10ff21d2c54686470c8a04c40ce801b01d2001c03d80f902fa09a403f86dd09b622240064007809e0244000819d056209b400b80068037024401e80110012013c00c80010016005407184fd0f421ffc58880af15ee05bc098852d0c222b0407788010faa1fe4322801b00f603e40be877b008215dc087401b803200040028003006200ea00ac03d001600440048019009e000404886470c8a05bc057801501de11c4074801b0ffe2c44546870715ee21140d7819d06ba007403d80f9005e01fc26d849e803b004400080910c8e1914158826d01da0224023401b802200f4004801900020244027801508e203a407786470c8a05bc0578f730f16397c15885030a020bc403d85690b8203e436b853701b6006c3d88a8b146212941c4802e80370024000800b0022013c07480ef02de02bc422835d005e024a00bc1b3021d00560008011007a02bc00a87ff16222bdc0d780ed03b500560008009009e00f404880110032001432386450c7e02bc7b9878b1cbe0ac428182e305e201ec0c580790dae057410280810746173c44080ce802300240a1400b801200f4000806680130884002800900220cbc04740098442000401e801b01d2002c15185350022005c00a80e30012181431480dd010a03246464009800200f4002804f002a002c07184fd0022006c10780e9054614d415d801d01de0e3401182f105e6009c20280390b1618cc0ae810b0e32002440540278002004400b810f01e60afa011c001007a002c07184fd003603a415185351942020c0bf401d800a004463b80170ba60a9c553837706de0cb4064809a802b0014008801702be00540c5812d01c1002e0088017001618a462f80c900ad002e00280170022009c097800b019200aa00dc0050022005c54480e103be0882008c0050036007400b8019015219740088023041e06ec06b85c68047000400b801f821e028c15f401b800a007400b80190152197409385fd003631042e7819917a63a4c078401d800a00641d482208037001400b8019015202e400e40178032006c00b832f0441006e0028019011e005e0008005003219740878017014e172414e80f9075202da00bc03d00020ac400c80af0c32043c0268f7305ce200440287d50dd215dc14e845901f20afc00080050cba32dc08782570996373402484510e1a0c441d1845707ee0d046648adb03060a2405e8104802b1f84002400f8b66001600080050279003601e84fd00ee36fa002c029000a0064008801700f60054006800f003600ca006c0290032005c03d80230019005e01e800105620064008801701c635943ff8a8d01660014077801b01d2083c09d401b800a00d40144017800200f415880b3000a03bc014818b08e20274074810f014602d41c880bb0b5a16bc30283590cb200fa007c09d01d604b47a74005800200f40078011000a038c27e80170d2220043ea80b3003603ec42f810e80370004026800f00220014014810f0196083c00d82bf007a00040148629000a003c008801701c613f434888010faa043c065820f0aee116406b8cf9018e3c7c2d48355031d006e01e8001002e003c008800501c613f434888010faa043c572863f0bf60d5c5aa4017807a0004002800f00521814033801b0562005c01b401b807a0004027802900ce043c12b80b3001e187c31086090c0a004400280e3076a35943ff88010ff22c143ea874b003619f406580e90726007c0e686fa803f00f427e8dbf09c210ec44683e4803700f402784fd0c7e192c32685fb07b636fc26f816503c1001601e8001001e00a40598379021e095c021804d097a006c00287d1149a01ec028401b81e2017407a400f800202cc151864900aa038c00d810f04ae2b943e887cf149a28ec01e804f000202cc32481d71192003c63782f30b16023402980e88037000401e804f00aa038c05982a30c920ed4014860500ce1884087825700be03a402d801b09fa14d4668817f09d6202c40782f30eaa1f5426f8431003d006e000800b0256055c00d405b800200f4027825705460ac403882e706322d1c283805b101e204c38f87d50dd2007c1a0806d039d017e01e800100ce1814029801709fa01c202ac00101660a8c01480d3021e015441281ac80ab0de4021c60501e900a600080b3015e017c2c0801100860134014810f057e004400a806100a9018e2388029800200f405780e30052208a028cc790561010e000810f057e00f4027800100be004402180e9021e02cc05785810c3200541588f7305ce)) (q (ReplayFast.packedGroup 4 0x2c01e80031a990036008803d0002024432386450b221794006802d1b7d004e000801f000d003e01e80110122002c0008005000e057c07184fd167220043ea821f01220064002800702be174c31f8a670b8e0e8c1cf800f0662083c0558059008a0b82007c005000200f4005804f00220244003815f01c613f459c87f90e9620043e582b1001e000c6a685910bca179c0068dbf023a163a007c091000a0004008803d0016001c2e9863f0c8e19140af80e309fa2ce440087d5076a374c087815d0cb61df45178b0f0aed001e00c8009000200f4027801100160244057816f000e003c074801b01de005403d80f900261e84370852d1a9a1ffc40083b706ba2a343ea849d005e093c26d401380120004048803d00160044003816f015e140c280801700261c1c5e782170fa6007200dc091007a004400480190002013c003816f015e006c07184fd0f4214b43ff88010ff22c443ea87cb15ee3b4450c819b002a0aec03d8a2101f205f439c401b801200040058091007a0044003816f015e006c00987071a9a2f3c10b87d30a06140400ec19b19ba008200dc0190002002401e801100160244007801500f603e424283b501d2001c0b780af04ce005c3d087ff10021fe458887d50e962bdc66e8899049e025c061872709b5005e0008015021e) (q (ReplayFast.packedGroup 2 0xc158810f00163c8401e4003802200f4005800101220ac400780ef0c7e004c07184fd167228bc3ff88010ff20d641ad87830e661f543a58c9f021e02b400680030aee0ee415f800100320014003810f001e00ec12b802501a2373406680c101b206bc02581ed01ca037c0e5870d0202022c2e740038002) (ReplayFast.packedGroup 0 0x48019000201ec11040018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477714 : (runProg 6 (evenMask 217) (s2477714,get4 s2477714 0) p2477714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h48 h52 h56 h58 h59 h61 h84 h105 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477714 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,(R Z1903 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z313 71),Z3958,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1321 u92 92) u122 122),(R u121 (R u105 Z2109 105) 121),(R u57 Z2927 57)⟩,⟨⟨(R Z574 u92 92),Z4030,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1517,Z2337,Z3386⟩,⟨⟨Z735,(R Z4115 u48 48),Z735,Z735⟩,Z1743,(R u57 Z2490 57),Z3708⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3904,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1077 6),(R u70 Z1941 70),(R u56 Z2768 56)⟩,⟨⟨(R u65 Z396 65),Z3976,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 (R u28 Z1382 28) 32),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u128 Z3200 128)⟩,⟨⟨(R Z602 u5 5),Z4048,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1547,Z2369,Z3472⟩,⟨⟨(R u1 Z806 1),Z4133,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1777,(R (R Z2567 u52 52) u58 58),Z3749⟩⟩,⟨⟨⟨Z162,Z3922,Z162,Z162⟩,(R u71 Z1148 71),(R u7 Z1977 7),(R u56 Z2807 56)⟩,⟨⟨Z457,Z3994,Z457,Z457⟩,Z1439,Z2262,(R u128 Z3293 128)⟩,⟨⟨(R u6 Z642 6),Z4067,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u32 Z1611 32) u64 64),(R Z2404 u48 48),Z3564⟩,⟨⟨Z880,Z4152,Z880,Z880⟩,Z1827,Z2626,Z3789⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3940,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1225 57),Z2038,Z2845⟩,⟨⟨Z504,Z4012,Z504,Z504⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2299 u41 41) u61 61),Z3331⟩,⟨⟨(R u7 Z697 7),Z4085,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1704,Z2425,Z3644⟩,⟨Z942,Z1869,Z2700,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1045,(R u6 Z1912 6),(R u56 Z2755 56)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3962,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1365,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u128 Z3095 128)⟩,⟨⟨(R Z578 u92 92),(R Z4034 u84 84),(R Z578 u92 92),(R Z578 u92 92)⟩,(R Z1529 u96 96),(R Z2351 u48 48),Z3410⟩,⟨⟨Z766,Z4120,Z766,Z766⟩,Z1748,(R u57 Z2499 57),Z3715⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3908,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),(R u70 Z1950 70),Z2785⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3980,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u32 (R u28 Z1386 28) 32),(R u105 Z2211 105),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z616,Z4053,Z616,Z616⟩,Z1553,Z2377,Z3495⟩,⟨⟨(R u65 Z824 65),Z4138,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1786,Z2586,Z3756⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3926,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1155 71),(R u71 Z1994 71),(R u56 Z2811 56)⟩,⟨⟨Z469,Z3998,Z469,Z469⟩,(R Z1451 u61 61),Z2266,(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩,⟨⟨(R u6 Z653 6),Z4071,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u1 Z1656 1),Z2410,Z3593⟩,⟨⟨(R Z897 u84 84),Z4157,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1837,(R (R Z2642 u113 113) u123 123),Z3805⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3944,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1232 57),(R Z2060 u120 120),Z2850⟩,⟨⟨Z512,Z4016,Z512,Z512⟩,Z1488,Z2304,Z3339⟩,⟨⟨(R u7 Z704 7),Z4102,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1715,Z2431,Z3653⟩,⟨(R Z949 u84 84),Z1879,(R Z2721 u61 61),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1054 u69 69),(R u6 Z1920 6),Z2759⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3966,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1373 u92 92) u123 123),(R u105 Z2147 105),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z584,(R Z4039 u84 84),Z584,Z584⟩,Z1534,Z2358,Z3427⟩,⟨⟨(R Z786 u96 96),(R Z4124 u48 48),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1754,(R u57 Z2506 57),Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1105,(R u7 Z1962 7),Z2796⟩,⟨⟨Z428,Z3984,Z428,Z428⟩,(R u28 Z1391 28),Z2254,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z625,Z4057,Z625,Z625⟩,Z1575,Z2382,Z3505⟩,⟨⟨Z849,(R Z4142 u48 48),Z849,Z849⟩,Z1796,(R (R Z2592 u113 113) u122 122),Z3775⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3930,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u56 (R u32 Z1172 32) 56),(R u71 Z2002 71),(R u56 Z2815 56)⟩,⟨⟨Z481,Z4002,Z481,Z481⟩,Z1456,Z2270,Z3317⟩,⟨⟨(R u70 Z668 70),Z4076,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u105 (R u65 Z1675 65) 105),Z2414,Z3615⟩,⟨⟨Z907,Z4165,Z907,Z907⟩,Z1847,Z2675,Z3827⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3948,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u28 Z1271 28),(R u121 (R u105 Z2093 105) 121),(R Z2856 u120 120)⟩,⟨⟨Z524,Z4021,Z524,Z524⟩,(R u32 Z1496 32),(R u105 Z2313 105),Z3373⟩,⟨⟨(R u71 Z717 71),Z4106,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1725,(R u128 Z2464 128),Z3661⟩,⟨Z1013,Z1884,(R Z2726 u61 61),Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1067 6),(R u6 Z1925 6),(R u56 Z2764 56)⟩,⟨⟨(R u1 Z373 1),Z3970,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u28 Z1378 28),(R Z2169 u122 122),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z592,(R Z4043 u84 84),Z592,Z592⟩,(R u32 Z1538 32),Z2365,Z3446⟩,⟨⟨(R u1 Z795 1),Z4129,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1769,Z2551,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3918,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1122 7),(R u7 Z1971 7),(R Z2802 u120 120)⟩,⟨⟨Z442,Z3988,Z442,Z442⟩,(R u28 Z1395 28),Z2258,(R u128 Z3247 128)⟩,⟨⟨Z633,Z4062,Z633,Z633⟩,(R Z1581 u96 96),Z2396,Z3521⟩,⟨⟨Z866,Z4147,Z866,Z866⟩,Z1812,(R (R Z2616 u52 52) u59 59),Z3782⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3936,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R (R Z1214 u84 84) u96 96) u120 120),Z2011,Z2823⟩,⟨⟨Z490,Z4006,Z490,Z490⟩,(R (R Z1476 u89 89) u125 125),Z2276,Z3321⟩,⟨⟨(R u70 Z677 70),Z4081,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1693,Z2419,Z3625⟩,⟨Z919,Z1851,(R (R Z2695 u84 84) u120 120),Z3832⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3952,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u121 (R u105 Z2102 105) 121),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u28 Z530 28),Z4025,(R u28 Z530 28),(R u28 Z530 28)⟩,Z1512,Z2329,Z3380⟩,⟨⟨(R u71 Z727 71),Z4111,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1733,(R u128 Z2477 128),Z3690⟩,⟨(R Z1025 u5 5),Z1892,Z2742,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1039,(R Z1904 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3959,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1322,(R u105 Z2112 105),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z575,Z4031,Z575,Z575⟩,Z1525,Z2339,Z3388⟩,⟨⟨Z739,Z4116,Z739,Z739⟩,Z1744,(R u57 Z2493 57),Z3710⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3905 u84 84),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1079,(R u70 Z1944 70),Z2770⟩,⟨⟨(R u65 Z399 65),Z3977,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u28 Z1383 28),(R (R Z2195 u44 44) u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z609,Z4049,Z609,Z609⟩,Z1549,Z2371,Z3488⟩,⟨⟨(R u1 Z809 1),Z4134,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1778,Z2579,Z3750⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3923 u48 48),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u71 Z1150 71),(R u7 Z1978 7),(R u56 Z2808 56)⟩,⟨⟨Z459,Z3995,Z459,Z459⟩,Z1440,Z2263,(R u128 Z3296 128)⟩,⟨⟨(R u6 Z644 6),Z4068,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1640,(R Z2406 u48 48),Z3566⟩,⟨⟨Z889,Z4153,Z889,Z889⟩,Z1828,Z2627,Z3791⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3941,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1226 57),Z2039,Z2846⟩,⟨⟨Z506,Z4013,Z506,Z506⟩,Z1481,(R (R Z2301 u41 41) u61 61),Z3333⟩,⟨⟨(R u7 Z700 7),Z4087,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1705,Z2427,Z3645⟩,⟨(R Z945 u84 84),(R Z1874 u5 5),Z2707,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1048,(R u6 Z1914 6),(R u56 Z2756 56)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3963 u48 48),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z579 u92 92),(R Z4036 u84 84),(R Z579 u92 92),(R Z579 u92 92)⟩,(R Z1530 u96 96),(R Z2353 u48 48),Z3415⟩,⟨⟨Z769,Z4121,Z769,Z769⟩,Z1749,(R u57 Z2502 57),Z3716⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3909,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1100 70),(R u70 Z1951 70),Z2786⟩,⟨⟨(R u105 (R u65 Z412 65) 105),(R Z3981 u84 84),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u32 (R u28 Z1387 28) 32),Z2214,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z618,Z4054,Z618,Z618⟩,Z1571,Z2379,Z3496⟩,⟨⟨(R u65 Z830 65),Z4139,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1789,(R (R Z2588 u113 113) u122 122),Z3757⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3927,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1156 71),(R u71 Z1997 71),(R u56 Z2812 56)⟩,⟨⟨Z472,(R Z3999 u48 48),Z472,Z472⟩,(R Z1452 u61 61),Z2267,(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩,⟨⟨(R u70 Z661 70),Z4072,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1661 u41 41),Z2411,Z3596⟩,⟨⟨Z898,Z4159,Z898,Z898⟩,Z1839,(R (R Z2644 u113 113) u123 123),Z3806⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3945 u84 84),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1234 57),(R Z2061 u120 120),(R Z2853 u120 120)⟩,⟨⟨Z516,Z4017,Z516,Z516⟩,Z1490,(R u105 Z2307 105),Z3341⟩,⟨⟨(R u7 Z706 7),Z4103,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1716,Z2432,Z3654⟩,⟨Z952,Z1880,(R Z2722 u61 61),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,(R u6 Z1921 6),Z2760⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3967,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1374 u89 89) u123 123),(R u105 Z2148 105),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z586,(R (R Z4040 u48 48) u84 84),Z586,Z586⟩,(R u32 Z1535 32),Z2359,Z3441⟩,⟨⟨(R Z789 u96 96),Z4125,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1760,Z2511,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3915,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1110,(R u7 Z1965 7),Z2797⟩,⟨⟨Z431,Z3985,Z431,Z431⟩,(R u32 (R u28 Z1392 28) 32),Z2255,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z627 u69 69),Z4058,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1576,Z2393,Z3510⟩,⟨⟨Z858,(R Z4144 u48 48),Z858,Z858⟩,Z1798,Z2594,Z3776⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3933,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u56 Z1176 56),(R u71 Z2003 71),Z2817⟩,⟨⟨Z484,Z4003,Z484,Z484⟩,Z1457,Z2271,Z3318⟩,⟨⟨(R u70 Z670 70),Z4078,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u65 Z1679 65),Z2415,Z3619⟩,⟨⟨Z911,Z4166,Z911,Z911⟩,Z1848,Z2676,Z3828⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3949,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1277,(R u121 (R u105 Z2096 105) 121),(R Z2857 u120 120)⟩,⟨⟨Z526,Z4022,Z526,Z526⟩,(R u32 Z1497 32),(R u105 Z2315 105),Z3375⟩,⟨⟨(R u71 Z720 71),Z4107,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1727,(R u128 Z2467 128),Z3663⟩,⟨Z1015,Z1886,Z2729,Z3864⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,(R u6 Z1069 6),(R u70 Z1935 70),(R u56 Z2765 56)⟩,⟨⟨(R u1 Z379 1),Z3973,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u28 Z1379 28),Z2170,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z596,(R Z4045 u84 84),Z596,Z596⟩,(R u32 Z1541 32),Z2366,Z3465⟩,⟨⟨(R u1 Z798 1),Z4130,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1772,(R (R Z2562 u52 52) u58 58),Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1124 7),(R u7 Z1973 7),(R Z2803 u120 120)⟩,⟨⟨Z443,Z3991,Z443,Z443⟩,Z1428,Z2259,Z3257⟩,⟨⟨(R u6 Z635 6),Z4063,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1584 u96 96),Z2398,Z3524⟩,⟨⟨Z868,Z4148,Z868,Z868⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2618 u52 52) u59 59),Z3784⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3937,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R (R Z1215 u84 84) u96 96) u120 120),(R u56 Z2017 56),Z2824⟩,⟨⟨Z493,Z4009,Z493,Z493⟩,(R (R Z1477 u89 89) u125 125),Z2278,Z3325⟩,⟨⟨(R u70 Z679 70),(R Z4082 u48 48),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1695,Z2420,Z3633⟩,⟨Z935,Z1852,(R (R Z2696 u84 84) u120 120),Z3833⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3955,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R u121 (R u105 Z2104 105) 121),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z554,Z4026,Z554,Z554⟩,Z1513,Z2334,Z3382⟩,⟨⟨(R u71 Z729 71),Z4112,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1736,(R u128 Z2480 128),Z3691⟩,⟨(R Z1027 u5 5),Z1895,(R (R Z2747 u113 113) u125 125),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3879,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1041,Z1905,Z2753⟩,⟨⟨Z315,Z3960,Z315,Z315⟩,Z1333,Z2117,Z3052⟩,⟨⟨(R Z576 u92 92),(R Z4032 u84 84),(R Z576 u92 92),(R Z576 u92 92)⟩,Z1526,Z2346,Z3390⟩,⟨⟨(R u32 Z742 32),Z4117,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1745,(R u57 Z2496 57),Z3712⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3906 u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),(R u70 Z1947 70),Z2771⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3978,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u28 Z1384 28),(R (R Z2196 u41 41) u59 59),Z3211⟩,⟨⟨Z610,Z4051,Z610,Z610⟩,Z1550,Z2372,Z3489⟩,⟨⟨(R u1 Z811 1),Z4135,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1780,Z2580,Z3752⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3924 u48 48),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u71 Z1152 71),(R u71 Z1988 71),(R u56 Z2809 56)⟩,⟨⟨Z463,Z3996,Z463,Z463⟩,Z1449,Z2264,(R u128 Z3302 128)⟩,⟨⟨(R u6 Z650 6),(R Z4069 u48 48),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u1 Z1647 1),(R Z2407 u48 48),Z3589⟩,⟨⟨(R Z892 u84 84),Z4155,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1833,Z2630,Z3801⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3942,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1229 57),Z2042,Z2847⟩,⟨⟨Z507,Z4014,Z507,Z507⟩,(R u32 Z1482 32),(R (R Z2302 u41 41) u61 61),Z3335⟩,⟨⟨(R u7 Z701 7),Z4088,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1707,Z2429,Z3651⟩,⟨(R Z947 u84 84),(R Z1875 u5 5),Z2712,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1051 u69 69),(R u6 Z1915 6),(R u56 Z2757 56)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3964 u48 48),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R Z2142 u41 41) u58 58),Z3158⟩,⟨⟨Z580,(R Z4037 u84 84),Z580,Z580⟩,(R Z1531 u96 96),Z2356,Z3417⟩,⟨⟨Z772,Z4122,Z772,Z772⟩,Z1751,(R u57 Z2503 57),Z3718⟩⟩,⟨⟨⟨Z88,Z3910,Z88,Z88⟩,(R u70 Z1102 70),Z1952,Z2787⟩,⟨⟨Z421,(R Z3982 u84 84),Z421,Z421⟩,(R u32 (R u28 Z1388 28) 32),(R Z2221 u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z619,(R Z4055 u48 48),Z619,Z619⟩,Z1572,Z2380,Z3500⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4140 u48 48),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1794,(R (R Z2589 u113 113) u122 122),Z3763⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3928,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1158,(R u71 Z1999 71),(R u56 Z2813 56)⟩,⟨⟨Z474,(R Z4000 u48 48),Z474,Z474⟩,(R Z1453 u61 61),Z2268,(R u128 (R (R Z3315 u96 96) u120 120) 128)⟩,⟨⟨(R u70 Z664 70),Z4074,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u65 Z1670 65),Z2412,Z3613⟩,⟨⟨Z902,Z4160,Z902,Z902⟩,Z1841,(R Z2645 u123 123),Z3823⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3946 u84 84),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1235 57),(R Z2062 u120 120),(R Z2854 u120 120)⟩,⟨⟨Z519,Z4018,Z519,Z519⟩,Z1491,(R u105 Z2309 105),Z3353⟩,⟨⟨Z709,Z4104,Z709,Z709⟩,Z1720,Z2433,Z3656⟩,⟨(R Z974 u52 52),Z1881,(R Z2724 u61 61),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1060 6),(R u6 Z1923 6),Z2761⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3968,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 (R u28 Z1376 28) 32),(R u105 Z2150 105),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z587,(R Z4041 u84 84),Z587,Z587⟩,(R u32 Z1536 32),Z2361,Z3443⟩,⟨⟨(R Z791 u96 96),Z4126,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1763,Z2541,Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3916,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1113 7),(R u7 Z1967 7),(R Z2800 u120 120)⟩,⟨⟨Z437,Z3986,Z437,Z437⟩,(R u32 (R u28 Z1393 28) 32),Z2256,(R u128 Z3245 128)⟩,⟨⟨(R Z628 u69 69),Z4060,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1578,Z2394,Z3517⟩,⟨⟨Z860,(R Z4145 u48 48),Z860,Z860⟩,Z1799,Z2606,Z3778⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3934,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u56 (R u32 Z1178 32) 56),(R u71 Z2004 71),Z2820⟩,⟨⟨Z486,Z4004,Z486,Z486⟩,Z1462,Z2272,Z3319⟩,⟨⟨(R u70 Z673 70),Z4079,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u105 (R u65 Z1681 65) 105),Z2416,Z3620⟩,⟨⟨Z913,Z4167,Z913,Z913⟩,Z1849,Z2681,Z3829⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3950,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1294 u58 58),(R u121 (R u105 Z2098 105) 121),(R u56 Z2862 56)⟩,⟨⟨Z527,Z4023,Z527,Z527⟩,Z1499,(R u105 Z2320 105),Z3376⟩,⟨⟨(R u71 Z723 71),Z4108,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1730,(R u128 Z2471 128),Z3670⟩,⟨Z1019,Z1889,Z2730,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3902,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1071 6),(R u70 Z1938 70),(R u56 Z2766 56)⟩,⟨⟨(R u1 Z382 1),Z3974,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u32 (R u28 Z1380 28) 32),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u128 Z3198 128)⟩,⟨⟨Z599,(R Z4046 u84 84),Z599,Z599⟩,(R u32 Z1543 32),Z2367,Z3469⟩,⟨⟨(R u1 Z800 1),Z4131,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1773,(R (R Z2563 u52 52) u58 58),Z3743⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3920,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1126 7),(R u7 Z1974 7),(R Z2805 u120 120)⟩,⟨⟨Z450,Z3992,Z450,Z450⟩,Z1430,Z2260,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u6 Z638 6),Z4065,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1585 u96 96),Z2399,Z3531⟩,⟨⟨Z876,Z4150,Z876,Z876⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2619 u52 52) u59 59),Z3786⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3938,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1220 57),(R u56 Z2023 56),Z2843⟩,⟨⟨Z495,Z4010,Z495,Z495⟩,(R Z1478 u125 125),Z2280,Z3327⟩,⟨⟨Z686,Z4083,Z686,Z686⟩,Z1696,Z2422,Z3635⟩,⟨Z937,Z1860,(R (R Z2698 u84 84) u120 120),Z3835⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3956,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R u121 (R u105 Z2106 105) 121),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z557,Z4027,Z557,Z557⟩,Z1514,Z2335,Z3384⟩,⟨⟨(R u71 Z730 71),Z4113,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1741,(R u128 Z2481 128),Z3696⟩,⟨Z1034,(R Z1900 u69 69),(R (R Z2748 u113 113) u125 125),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1043,(R u6 Z1909 6),(R u56 Z2754 56)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3961,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1339,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z577 u92 92),(R Z4033 u84 84),(R Z577 u92 92),(R Z577 u92 92)⟩,(R Z1528 u96 96),Z2348,Z3405⟩,⟨⟨(R Z761 u48 48),Z4118,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1746,(R u57 Z2497 57),Z3713⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3907,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),(R u70 Z1949 70),Z2784⟩,⟨⟨(R u65 Z405 65),Z3979,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u28 Z1385 28),(R u105 Z2200 105),Z3231⟩,⟨⟨Z612,Z4052,Z612,Z612⟩,Z1552,Z2374,Z3491⟩,⟨⟨(R u65 Z821 65),Z4137,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1784,Z2583,Z3754⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3925,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1153 71),(R u71 Z1991 71),(R u56 Z2810 56)⟩,⟨⟨Z466,Z3997,Z466,Z466⟩,(R Z1450 u61 61),Z2265,(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨(R u6 Z651 6),Z4070,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u1 Z1653 1),Z2409,Z3591⟩,⟨⟨(R Z894 u84 84),Z4156,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1835,(R (R Z2641 u113 113) u123 123),Z3803⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3943,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1231 57),Z2048,Z2849⟩,⟨⟨Z510,(R Z4015 u84 84),Z510,Z510⟩,(R u32 Z1485 32),(R u105 Z2303 105),Z3337⟩,⟨⟨(R u7 Z703 7),Z4089,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1710,Z2430,Z3652⟩,⟨(R Z948 u84 84),(R Z1876 u5 5),Z2713,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1053 u69 69),(R u6 Z1918 6),Z2758⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3965,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R u105 Z2145 105),Z3178⟩,⟨⟨Z583,(R Z4038 u84 84),Z583,Z583⟩,(R Z1533 u96 96),Z2357,Z3424⟩,⟨⟨Z778,Z4123,Z778,Z778⟩,Z1752,(R u57 Z2505 57),Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3911,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1103 70),Z1958,Z2788⟩,⟨⟨Z425,Z3983,Z425,Z425⟩,(R u28 Z1389 28),Z2253,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z622,Z4056,Z622,Z622⟩,Z1573,Z2381,Z3501⟩,⟨⟨Z845,(R Z4141 u48 48),Z845,Z845⟩,Z1795,(R (R Z2591 u113 113) u122 122),Z3769⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3929,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u56 Z1170 56),(R u71 Z2000 71),(R u56 Z2814 56)⟩,⟨⟨Z478,Z4001,Z478,Z478⟩,(R Z1454 u61 61),Z2269,(R u128 (R (R Z3316 u96 96) u120 120) 128)⟩,⟨⟨(R u70 Z667 70),Z4075,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u65 Z1673 65),Z2413,Z3614⟩,⟨⟨Z905,Z4161,Z905,Z905⟩,Z1846,(R (R Z2646 u113 113) u123 123),Z3826⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3947,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1269,(R Z2063 u120 120),(R Z2855 u120 120)⟩,⟨⟨Z522,Z4020,Z522,Z522⟩,(R u32 Z1494 32),Z2311,Z3372⟩,⟨⟨(R u71 Z714 71),(R Z4105 u48 48),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1722,Z2434,Z3658⟩,⟨Z1004,Z1883,(R Z2725 u61 61),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3897,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),(R u6 Z1924 6),Z2762⟩,⟨⟨(R u1 Z370 1),Z3969,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u28 Z1377 28),(R u105 Z2152 105),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z590,(R Z4042 u84 84),Z590,Z590⟩,(R u32 Z1537 32),Z2363,Z3445⟩,⟨⟨Z792,Z4127,Z792,Z792⟩,Z1768,Z2547,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3917,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1118 7),(R u7 Z1968 7),(R Z2801 u120 120)⟩,⟨⟨Z440,Z3987,Z440,Z440⟩,(R u32 (R u28 Z1394 28) 32),Z2257,(R u128 Z3246 128)⟩,⟨⟨(R Z631 u69 69),Z4061,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1579,Z2395,Z3519⟩,⟨⟨Z863,(R Z4146 u48 48),Z863,Z863⟩,Z1800,(R (R Z2615 u52 52) u59 59),Z3780⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3935,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u56 (R u32 Z1181 32) 56),Z2005,Z2821⟩,⟨⟨Z487,Z4005,Z487,Z487⟩,Z1468,Z2273,Z3320⟩,⟨⟨(R u70 Z676 70),Z4080,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u105 (R u65 Z1684 65) 105),Z2418,Z3623⟩,⟨Z916,Z1850,Z2687,Z3830⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3951,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1312,(R u121 (R u105 Z2100 105) 121),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z528,(R Z4024 u48 48),Z528,Z528⟩,Z1500,(R Z2326 u125 125),Z3378⟩,⟨⟨(R u71 Z726 71),Z4110,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1731,(R u128 Z2473 128),Z3689⟩,⟨Z1022,Z1890,Z2736,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3903,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1074 6),(R u70 Z1940 70),(R u56 Z2767 56)⟩,⟨⟨(R Z391 u41 41),Z3975,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u32 (R u28 Z1381 28) 32),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u128 Z3199 128)⟩,⟨⟨(R Z601 u5 5),(R Z4047 u84 84),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1544 32),Z2368,Z3470⟩,⟨⟨(R u1 Z804 1),(R Z4132 u48 48),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1775,(R (R Z2565 u52 52) u58 58),Z3746⟩⟩,⟨⟨⟨Z161,Z3921,Z161,Z161⟩,(R u7 Z1127 7),(R u7 Z1976 7),Z2806⟩,⟨⟨Z453,Z3993,Z453,Z453⟩,Z1433,Z2261,(R u128 Z3291 128)⟩,⟨⟨(R u6 Z641 6),Z4066,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1589 32),Z2401,Z3563⟩,⟨⟨Z878,Z4151,Z878,Z878⟩,Z1826,(R Z2620 u59 59),Z3787⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3939,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1223 57),(R Z2033 u48 48),Z2844⟩,⟨⟨Z503,Z4011,Z503,Z503⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2297 u41 41) u61 61),Z3328⟩,⟨⟨(R u7 Z688 7),Z4084,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1701,Z2424,Z3639⟩,⟨Z939,Z1866,(R (R Z2699 u84 84) u120 120),Z3837⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3957,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2107 105) 121),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z558,Z4029,Z558,Z558⟩,Z1516,Z2336,Z3385⟩,⟨⟨(R u71 Z732 71),Z4114,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1742,Z2483,Z3707⟩,⟨Z1035,(R Z1901 u69 69),(R Z2750 u125 125),Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477714 ok2477714)
