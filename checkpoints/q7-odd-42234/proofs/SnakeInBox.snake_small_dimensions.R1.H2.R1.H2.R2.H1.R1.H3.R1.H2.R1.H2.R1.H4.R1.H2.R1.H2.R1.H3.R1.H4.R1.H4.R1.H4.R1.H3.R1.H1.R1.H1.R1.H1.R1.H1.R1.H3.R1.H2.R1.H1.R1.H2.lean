import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2458733 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195149) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 15301640209) (lf 29139809902627) (lf 29139809902627)) (lf 106115691421873) (lf 9298167940976811278492)) (node (node (lf 9961593105864873607174) (lf 3391803) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 139650460008506) (lf 129204361732267) (lf 129204361732267)) (lf 1035941177349128326) (lf 8302034753247350751392)) (node (node (lf 2080563219) (lf 3391851) (lf 2080563219) (lf 2080563219)) (node (lf 3557187619) (lf 138555109113976) (lf 3557187619) (lf 3557187619)) (lf 14966972619) (lf 130857655943338)) (node (node (lf 10805813403) (lf 15704342533) (lf 10805813403) (lf 10805813403)) (lf 105016045559979) (lf 123709622493337) (lf 16711884985))) (node (node (node (lf 1597603) (lf 3277077) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 116558433779736) (lf 125906229469349) (lf 125906229469349)) (lf 9445602264933595545760) (lf 69825364418639)) (node (node (lf 1187977) (lf 3408201) (lf 1187977) (lf 1187977)) (node (lf 368683) (lf 15301640264) (lf 368683) (lf 368683)) (lf 1663051) (lf 55531981545509)) (node (node (lf 18143619751945) (lf 3375481) (lf 18143619751945) (lf 18143619751945)) (lf 103916265447589) (lf 6107603027) (lf 16040943823)) (node (node (lf 2080595991) (lf 12080021511) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 12765570287405265141786) (lf 210015244632158))) (node (node (node (lf 1122439) (lf 3391779) (lf 1122439) (lf 1122439)) (node (lf 1035920284480454790) (lf 119858042454056) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 13624729795) (lf 140202699612319)) (node (node (lf 10403111059) (lf 3424597) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 123159664394326) (lf 4228243499) (lf 4228243499)) (lf 1053955576194228418) (lf 1071984270166769830)) (node (node (lf 7969822190145161560200) (lf 3383707) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825639449) (lf 12544200348022960848916) (lf 16040730801)) (node (node (lf 8191210140627843104918) (lf 15301640199) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472861) (lf 68725718605909) (lf 17249067201))) (node (node (node (lf 1286289) (lf 3178801) (lf 1286289) (lf 1286289)) (node (lf 128105521160329) (lf 15436513332) (lf 128105521160329) (lf 128105521160329)) (lf 125908377182403) (lf 123710025212121)) (node (node (lf 99516339626131) (lf 3244383) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 128657893703776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 990906280989769924) (lf 1117020816129425576)) (node (node (lf 120409073901723) (lf 12483338298) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184553) (lf 1540282755446358086) (lf 2040023)) (node (node (lf 8264866511433774596240) (lf 12080021521) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8523341855) (lf 123709890977949) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 3326221) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 15704342545) (lf 55528357437477) (lf 55528357437477)) (lf 106115691389089) (lf 53332690034775)) (node (node (lf 1302663) (lf 3277119) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 14631305306) (lf 102816082649251) (lf 102816082649251)) (lf 57729259987013) (lf 9445746396616225063072)) (node (node (lf 87421443301523) (lf 3162479) (lf 87421443301523) (lf 87421443301523)) (lf 417811) (lf 16040845519) (lf 8389484621)) (node (node (lf 10805813397) (lf 16912449541) (lf 10805813397) (lf 10805813397)) (lf 104466222637226) (lf 1008925627905638552) (lf 1153058409375531192))) (node (node (node (lf 172037) (lf 3408153) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 125354526933016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1597507) (lf 123710025195727)) (node (node (lf 1204243) (lf 3162443) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 16912449608) (lf 11879686315) (lf 11879686315)) (lf 12175256455500821782594) (lf 6778560549)) (node (node (lf 10330428900450345598984) (lf 3473785) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103366442524820) (lf 5839151171) (lf 16040911023)) (node (node (lf 6375596055) (lf 1572871) (lf 6375596055) (lf 6375596055)) (lf 106115557187757) (lf 122610245001371) (lf 17249067231))) (node (node (node (lf 1122313) (lf 3309861) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 128654135607336) (lf 22542605918217) (lf 22542605918217)) (lf 55530236715075) (lf 9371954918371161129118)) (node (node (lf 46730922074131) (lf 3359063) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 136353804124246) (lf 7449600047) (lf 7449600047)) (lf 630859) (lf 57731139051561)) (node (node (lf 50031738740763) (lf 1105925) (lf 50031738740763) (lf 50031738740763)) (lf 8120639513) (lf 119311307415701) (lf 140753462165712)) (node (node (lf 10625473221738958618640) (lf 15704342535) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9298023808194401697964) (lf 53332555767885) (lf 141304224751809))) (node (node (node (lf 1679517) (lf 3391797) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 139650057355316) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1026937276495052932) (lf 141302345490649)) (node (node (lf 117108525703317) (lf 3408225) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 15436906596) (lf 106114751783085) (lf 106114751783085)) (lf 6376005711) (lf 7449960491)) (node (node (lf 981886983818403986) (lf 14227767301) (lf 981886983818403986) (lf 981886983818403986)) (lf 1116998273120764056) (lf 122610110881991) (lf 139654621610198)) (node (node (lf 1335331) (lf 1572881) (lf 1335331) (lf 1335331)) (lf 140200686117051) (lf 139103053766861) (lf 3326211)))) (node (node (node (node (lf 1204357) (lf 3260687) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 16912449553) (lf 95119098552483) (lf 95119098552483)) (lf 106115557171361) (lf 53332690001951)) (node (node (lf 1695903) (lf 3195205) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 15705047146) (lf 837765199746654370) (lf 837765199746654370)) (lf 57729259986953) (lf 7181459523)) (node (node (lf 963853893275631750) (lf 3342703) (lf 963853893275631750) (lf 963853893275631750)) (lf 33538661834773) (lf 53331750395977) (lf 1639368545190641708)) (node (node (lf 14832345237) (lf 139271) (lf 14832345237) (lf 14832345237)) (lf 104466155389082) (lf 1117015867454554264) (lf 141304224522429))) (node (node (node (lf 1220741) (lf 3162395) (lf 1220741) (lf 1220741)) (node (lf 2751782947) (lf 138548666662936) (lf 2751782947) (lf 2751782947)) (lf 6644342851) (lf 140202833862871)) (node (node (lf 5570207763) (lf 3342667) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 123159530176596) (lf 12685025453) (lf 12685025453)) (lf 120410282221763) (lf 15571132580)) (node (node (lf 119307817394325) (lf 3219847) (lf 119307817394325) (lf 119307817394325)) (lf 4228325399) (lf 102157552558725185994768402) (lf 131407411994831)) (node (node (lf 12819112095) (lf 14227767303) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 120960977551514) (lf 17114718399))) (node (node (node (lf 684626317392527492) (lf 3457321) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89464347826474012186542088) (lf 102266661453876) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55530505183301) (lf 53332690051153)) (node (node (lf 46732801155093) (lf 3539287) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 125358956118106) (lf 12819243183) (lf 12819243183)) (lf 630853) (lf 128108608659625)) (node (node (lf 87421711769747) (lf 1187973) (lf 87421711769747) (lf 87421711769747)) (lf 66524279021593) (lf 120960776315028) (lf 1153052362061512880)) (node (node (lf 106113677910169) (lf 16912449543) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808193998979228) (lf 68725987057693) (lf 17249018081))) (node (node (node (lf 385041) (lf 3522869) (lf 385041) (lf 385041)) (node (lf 58827026571307) (lf 117660227125306) (lf 58827026571307) (lf 58827026571307)) (lf 47833655337027) (lf 141302345490593)) (node (node (lf 7822122132367603810436) (lf 3228003) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460911) (lf 139653278580836) (lf 12953460911) (lf 12953460911)) (lf 6375989319) (lf 61030076801099)) (node (node (lf 4093878299) (lf 14630469637) (lf 4093878299) (lf 4093878299)) (lf 34638710399003) (lf 14967038103) (lf 25233924152)) (node (node (lf 2886000675) (lf 14227767313) (lf 2886000675) (lf 2886000675)) (lf 140200551866527) (lf 123709890928797) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3522835) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 92369177608216) (lf 125905692565667) (lf 125905692565667)) (lf 141300197728417) (lf 69825364451415)) (node (node (lf 139273) (lf 3211591) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 14227767368) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12101424440460528091144) (lf 7047258211)) (node (node (lf 18143619768341) (lf 3424627) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608782356) (lf 15101206735) (lf 69826438324271)) (node (node (lf 2214846491) (lf 10200743943) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 12765570287955625001034) (lf 16980345020))) (node (node (node (lf 73735) (lf 3178785) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 12886278184) (lf 127004935774371) (lf 127004935774371)) (lf 5570650179) (lf 122610245099727)) (node (node (lf 5570256915) (lf 3227987) (lf 5570256915) (lf 5570256915)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (lf 129206509461699) (lf 16040927463)) (node (node (lf 7969714099905612644488) (lf 3441021) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396146674166186006) (lf 51132995510293) (lf 9372022478413690945710)) (node (node (lf 14966579355) (lf 14630469639) (lf 14966579355) (lf 14966579355)) (lf 106115557138605) (lf 53332555817037) (lf 17249067261))) (node (node (node (lf 630801) (lf 3244331) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 117659824472116) (lf 128104447402149) (lf 128104447402149)) (lf 97926681079912863791333380) (lf 1585320401457348640)) (node (node (lf 83418980840616371454885892) (lf 3490139) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040452267) (lf 138553095848026) (lf 16040452267) (lf 16040452267)) (lf 14832738507) (lf 16712016101)) (node (node (lf 120407060603027) (lf 11275378728) (lf 120407060603027) (lf 120407060603027)) (lf 101716973658265) (lf 1761367) (lf 679987)) (node (node (lf 123705863938201) (lf 10200743953) (lf 123705863938201) (lf 123705863938201)) (lf 8523341883) (lf 105181121531399715726917660) (lf 9482770506747171569856))) (node (node (node (lf 647175) (lf 3473719) (lf 647175) (lf 647175)) (node (lf 58827831861283) (lf 15436562490) (lf 58827831861283) (lf 58827831861283)) (lf 118211393151171) (lf 141302345474257)) (node (node (lf 47830433718291) (lf 3424613) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953460905) (lf 17047535742) (lf 12953460905) (lf 12953460905)) (lf 14027448519) (lf 15973834954)) (node (node (lf 6241394717) (lf 15301640197) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051482) (lf 119311441764505) (lf 17249018073)) (node (node (lf 11476967587) (lf 14630469649) (lf 11476967587) (lf 11476967587)) (lf 9371810785588751483038) (lf 139103053717661) (lf 3178761))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 155655) (lf 155655)) (node (lf 55528088969251) (lf 15302008932) (lf 55528088969251) (lf 55528088969251)) (lf 106115691421857) (lf 9298154428528259072156)) (node (node (lf 1302673) (lf 3440955) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 1572936) (lf 102815948431523) (lf 102815948431523)) (lf 1035945575395639430) (lf 9445746397716005191840)) (node (node (lf 5838659603) (lf 3178861) (lf 5838659603) (lf 5838659603)) (node (lf 3557187603) (lf 139654620758136) (lf 3557187603) (lf 3557187603)) (lf 16040714443) (lf 8389484645)) (node (node (lf 10537361557) (lf 15704563818) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 136903762026649) (lf 141303956185305))) (node (node (node (lf 873787397950718084) (lf 3211543) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 117657945423896) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595480224) (lf 69825364418591)) (node (node (lf 1319057) (lf 3424585) (lf 1319057) (lf 1319057)) (node (lf 401453) (lf 1884232) (lf 401453) (lf 401453)) (lf 58829979623499) (lf 7047258181)) (node (node (lf 10330320810210796666888) (lf 3408249) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103916265447573) (lf 5704933443) (lf 16040943791)) (node (node (lf 4228112411) (lf 12080701492) (lf 4228112411) (lf 4228112411)) (lf 11658617006051033448476) (lf 122610379350219) (lf 210015244632126))) (node (node (node (lf 1237127) (lf 3457315) (lf 1237127) (lf 1237127)) (node (lf 1035923583082487942) (lf 123156577386536) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 111063963566275) (lf 9371954918371161194702)) (node (node (lf 84672462880915) (lf 3473749) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468971) (lf 125358687682646) (lf 7449468971) (lf 7449468971)) (lf 1679437) (lf 1908841)) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (lf 8120639541) (lf 1531274456545656852) (lf 17248886993)) (node (node (lf 1318945) (lf 15301927012) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 51133398294557) (lf 141304358772929))) (node (node (node (lf 1417361) (lf 3211569) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 128654940913716) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377247941) (lf 123710025212113)) (node (node (lf 117108525670547) (lf 3318163) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 136354475212896) (lf 1450033) (lf 1450033)) (lf 1695823) (lf 1925227)) (node (node (lf 120409073868947) (lf 1572869) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184537) (lf 1540282755446358038) (lf 2089191)) (node (node (lf 8265006124671624773776) (lf 12080783412) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11732696719070832476190) (lf 121510733455565) (lf 3227907)))) (node (node (node (node (lf 548883) (lf 3162383) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 15704662122) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744825) (lf 69825498701915)) (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 15033958496) (lf 129204361715875) (lf 129204361715875)) (lf 40136939708425) (lf 7181475939)) (node (node (lf 118207768879251) (lf 3211631) (lf 118207768879251) (lf 118207768879251)) (lf 3959840803) (lf 8781650092566125297862) (lf 8389484589)) (node (node (lf 12684894365) (lf 16912523388) (lf 12684894365) (lf 12684894365)) (lf 104466222637210) (lf 9150593986187843240088) (lf 2072701))) (node (node (node (lf 303109) (lf 3424537) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 15436283928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4765294659) (lf 140202833862875)) (node (node (lf 1543675923) (lf 3195211) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 17046683720) (lf 11611234469) (lf 11611234469)) (lf 12175328513094859710530) (lf 13134550210374361710628)) (node (node (lf 10330428900450345582600) (lf 3506553) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101167217803412) (lf 5839151123) (lf 17114718415)) (node (node (lf 6375858207) (lf 1572999) (lf 6375858207) (lf 6375858207)) (lf 106115557187741) (lf 122060556427466) (lf 17249067199))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 136350717116456) (lf 57727112241189) (lf 57727112241189)) (lf 46734412128323) (lf 9371954918370892693662)) (node (node (lf 46732801122323) (lf 3408215) (lf 46732801122323) (lf 46732801122323)) (node (lf 91277957943850287122169894) (lf 138552827412566) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5436448837) (lf 66527500509225)) (node (node (lf 50031738707987) (lf 1089543) (lf 50031738707987) (lf 50031738707987)) (lf 31339638497305) (lf 121510330671253) (lf 140753462165680)) (node (node (lf 10625756950164884652048) (lf 15704580202) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 9298023808194401697948) (lf 68725987057749) (lf 17249050849))) (node (node (node (lf 1679533) (lf 3424565) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 12886425658) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412670172895966150788) (lf 123710025179297)) (node (node (lf 117110136316053) (lf 3440993) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702701) (lf 128658162139236) (lf 11879702701) (lf 11879702701)) (lf 7449747535) (lf 7181459531)) (node (node (lf 1286173) (lf 14228168788) (lf 1286173) (lf 1286173)) (lf 1116994424494424216) (lf 14967054551) (lf 2039929)) (node (node (lf 2617548835) (lf 1573009) (lf 2617548835) (lf 2617548835)) (lf 140200686117039) (lf 139103053766813) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 16912621692) (lf 99517145063587) (lf 99517145063587)) (lf 141300197728441) (lf 69825498701903)) (node (node (lf 1695919) (lf 3227973) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 16644571256) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 57729796874309) (lf 7181459491)) (node (node (lf 963857191877664902) (lf 3482023) (lf 963857191877664902) (lf 963857191877664902)) (lf 29140480991253) (lf 12396576851988690042896) (lf 1639378441197944876)) (node (node (lf 14832607389) (lf 1187847) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 1794139) (lf 17181941980))) (node (node (node (lf 1351813) (lf 3195163) (lf 1351813) (lf 1351813)) (node (lf 3154452519) (lf 139648178307096) (lf 3154452519) (lf 3154452519)) (lf 5033746499) (lf 123710025162911)) (node (node (lf 1812127763) (lf 3178833) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 125358553464916) (lf 12684992677) (lf 12684992677)) (lf 129206375243971) (lf 127558718357668)) (node (node (lf 119307280490633) (lf 3375485) (lf 119307280490633) (lf 119307280490633)) (lf 4228276247) (lf 1744981) (lf 131407411994799)) (node (node (lf 14966595743) (lf 14228185172) (lf 14966595743) (lf 14966595743)) (lf 139100906021045) (lf 122060489179290) (lf 17114587327))) (node (node (node (lf 756683911430455428) (lf 3522857) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 89464347826477860678582280) (lf 12886376500) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55531042054213) (lf 53332690051105)) (node (node (lf 46732801187861) (lf 3359067) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 15436824666) (lf 16040468655) (lf 16040468655)) (lf 761933) (lf 16712016103)) (node (node (lf 102815008792731) (lf 10200743941) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703145) (lf 118761551593620) (lf 140753059315888)) (node (node (lf 123705863954585) (lf 16912539772) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 68725718556749) (lf 17249018049))) (node (node (node (lf 647185) (lf 3359031) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 119859250413626) (lf 58827831877675) (lf 58827831877675)) (lf 47834058006599) (lf 123709890961617)) (node (node (lf 7822230220957683957892) (lf 3260771) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766697) (lf 15705358442) (lf 106114751766697) (lf 106114751766697)) (lf 7449731143) (lf 61030076801067)) (node (node (lf 6241361947) (lf 14630821978) (lf 6241361947) (lf 6241361947)) (lf 33539064487963) (lf 999917878962077846) (lf 206716307046456)) (node (node (lf 6644129827) (lf 14228267092) (lf 6644129827) (lf 6644129827)) (lf 864796144299262110) (lf 139103322218701) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 98966247473176) (lf 125906229436579) (lf 125906229436579)) (lf 141300197695665) (lf 52232909938719)) (node (node (lf 270353) (lf 3227975) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 14362001480) (lf 1417261) (lf 1417261)) (lf 12101532526851584983048) (lf 57731139264549)) (node (node (lf 13745439023113) (lf 3506547) (lf 13745439023113) (lf 13745439023113)) (lf 11363446580124630417428) (lf 15101206733) (lf 1648378493627121710)) (node (node (lf 2214846487) (lf 10201653272) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 12765570287955625000986) (lf 140754468700348))) (node (node (node (lf 188423) (lf 3211553) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 11274879016) (lf 127005338443943) (lf 127005338443943)) (lf 6644392003) (lf 140202699612375)) (node (node (lf 82814444134824463330082835) (lf 3277139) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228259887) (lf 138552693194836) (lf 4228259887) (lf 4228259887)) (lf 129207314800843) (lf 15638257831)) (node (node (lf 7969822190145161576596) (lf 3506557) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396149972701069334) (lf 1531274456545771588) (lf 17248936169)) (node (node (lf 12819095703) (lf 14630838362) (lf 12819095703) (lf 12819095703)) (lf 106115557138589) (lf 68725987057755) (lf 141304359002337))) (node (node (node (lf 368669) (lf 3260715) (lf 368669) (lf 368669)) (node (lf 128105521160357) (lf 119858847760436) (lf 128105521160357) (lf 128105521160357)) (lf 97926681115943859833552900) (lf 12986944728738600452128)) (node (node (lf 86321931657363) (lf 3178845) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 139652607492186) (lf 12819226791) (lf 12819226791)) (lf 14027432133) (lf 15638241449)) (node (node (lf 120409073885339) (lf 12080021509) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 52232641470487) (lf 203416228479026)) (node (node (lf 123708011454621) (lf 10201735192) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705583) (lf 123709890978005) (lf 3162371))) (node (node (node (lf 385055) (lf 3506487) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 128655343566906) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007486173379) (lf 123709890896033)) (node (node (lf 2080579607) (lf 3457381) (lf 2080579607) (lf 2080579607)) (node (lf 7084346957107568115856) (lf 136355146301546) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14966989007) (lf 15973834922)) (node (node (lf 4093878293) (lf 15301910628) (lf 4093878293) (lf 4093878293)) (lf 11584834534455803985946) (lf 136904298930391) (lf 17249018041)) (node (node (lf 11476983971) (lf 14630920282) (lf 11476983971) (lf 11476983971)) (lf 1144019871287591070) (lf 9298167940976811344076) (lf 3211529))))) (node (node (node (node (node (lf 286727) (lf 3260685) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 1884177) (lf 55528894275619) (lf 55528894275619)) (lf 141300197744829) (lf 9298167940976408625308)) (node (node (lf 1433745) (lf 3522875) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 14228652116) (lf 129204227498147) (lf 129204227498147)) (lf 1035945575865442438) (lf 9445746397716005126304)) (node (node (lf 5838725143) (lf 3309933) (lf 5838725143) (lf 5838725143)) (node (lf 483379) (lf 139654889193596) (lf 483379) (lf 483379)) (lf 14966972615) (lf 7181475917)) (node (node (lf 12684861595) (lf 16643981317) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 136904298930329) (lf 141303956185273))) (node (node (node (lf 1089541) (lf 3227927) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 119856968712216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933327044768) (lf 105784551419033653416149022)) (node (node (lf 1450129) (lf 3457353) (lf 1450129) (lf 1450129)) (node (lf 368677) (lf 15704342600) (lf 368677) (lf 368677)) (lf 58829979639883) (lf 7047258149)) (node (node (lf 10330428900450345598996) (lf 3424633) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103915996881045) (lf 5704933395) (lf 17114718439)) (node (node (lf 6375596059) (lf 12482723847) (lf 6375596059) (lf 6375596059)) (lf 11658900734477227884572) (lf 122610379350171) (lf 210015244501054))) (node (node (node (lf 1368199) (lf 3195173) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 125355600674856) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1613893) (lf 8265145767599913156766)) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 15436791894) (lf 4228243495) (lf 4228243495)) (lf 5436448843) (lf 66527500738633)) (node (node (lf 32437673631771) (lf 3441023) (lf 32437673631771) (lf 32437673631771)) (lf 3825541145) (lf 121510599237829) (lf 17248886961)) (node (node (lf 53328528793625) (lf 1884167) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971869) (lf 68725718605901) (lf 17249050873))) (node (node (node (lf 1679505) (lf 3309873) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 136351522422836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 954875284410613892) (lf 141302345490653)) (node (node (lf 117110136283283) (lf 3342687) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369121227842879504) (lf 138553498501216) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 5436465227) (lf 7449960547)) (node (node (lf 837756402579759250) (lf 1572997) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 1540278906820018198) (lf 2089175)) (node (node (lf 8265006124671624741008) (lf 12482723857) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691405487) (lf 139103053766869) (lf 3260675)))) (node (node (node (node (lf 548899) (lf 3211535) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 16643981329) (lf 55528894341157) (lf 55528894341157)) (lf 106115691323553) (lf 53332690034719)) (node (node (lf 1695879) (lf 3547567) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 15302393956) (lf 129205167055019) (lf 129205167055019)) (lf 57729796874311) (lf 6778806339)) (node (node (lf 118208171548823) (lf 3285391) (lf 118208171548823) (lf 118208171548823)) (lf 3959840787) (lf 1712209) (lf 8389435469)) (node (node (lf 14832378013) (lf 17046683653) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 1117012018962530456) (lf 8389369917))) (node (node (node (lf 565253) (lf 3490073) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 128653061865496) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5033730115) (lf 123710025195679)) (node (node (lf 1812111379) (lf 3244363) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 117661971955796) (lf 12684992683) (lf 12684992683)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 101715094462613) (lf 3539321) (lf 101715094462613) (lf 101715094462613)) (lf 103366241058964) (lf 6107586627) (lf 17114718383)) (node (node (lf 10805829787) (lf 589831) (lf 10805829787) (lf 10805829787)) (lf 139101174472891) (lf 122060556427418) (lf 141304358756543))) (node (node (node (lf 79790579942186610048679940) (lf 3227943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89462576903014139050622984) (lf 138549740404776) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042021443) (lf 9371950412022486253726)) (node (node (lf 29139004497941) (lf 3424599) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 139652339056726) (lf 11879702699) (lf 11879702699)) (lf 663629) (lf 15638257893)) (node (node (lf 10404224882845128286226) (lf 1187845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119913) (lf 120960776315076) (lf 130857454665904)) (node (node (lf 106113677910173) (lf 16643981319) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808194401632412) (lf 53332555767837) (lf 17249050817))) (node (node (node (lf 918828892453732484) (lf 3473717) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 12482838586) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1026937276964839556) (lf 141302345490641)) (node (node (lf 117110136348821) (lf 3490145) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 136354743648356) (lf 106114751783081) (lf 106114751783081)) (lf 5302214727) (lf 7181459499)) (node (node (lf 2214830107) (lf 14362001413) (lf 2214830107) (lf 2214830107)) (lf 1116998273120665752) (lf 14564384919) (lf 25233924200)) (node (node (lf 2885984291) (lf 589841) (lf 2885984291) (lf 2885984291)) (lf 140200686117023) (lf 123709890928845) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 17046683665) (lf 125905424130211) (lf 125905424130211)) (lf 106115557105825) (lf 69825498701855)) (node (node (lf 927837191354318982) (lf 3342661) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 16913006716) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 44535120437257) (lf 13060772240729089523746)) (node (node (lf 963857191810515078) (lf 3359091) (lf 963857191810515078) (lf 963857191810515078)) (lf 33538661720085) (lf 12396644407632502292496) (lf 1957999)) (node (node (lf 8117414157133615939732) (lf 1105937) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 52233044189211) (lf 17181941948))) (node (node (node (lf 1613957) (lf 3244315) (lf 1613957) (lf 1613957)) (node (lf 10846892702916925472774) (lf 98967321215016) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5570617411) (lf 140202833862863)) (node (node (lf 3422740499) (lf 3211601) (lf 3422740499) (lf 3422740499)) (node (lf 846773498580123812) (lf 15436775508) (lf 846773498580123812) (lf 846773498580123812)) (lf 129207314784459) (lf 15369535652)) (node (node (lf 119309428007061) (lf 3391869) (lf 119309428007061) (lf 119309428007061)) (lf 1396149973103820838) (lf 51132995624981) (lf 140203773485263)) (node (node (lf 10671579287) (lf 14362001415) (lf 10671579287) (lf 10671579287)) (lf 139100906021037) (lf 1810525) (lf 140203773386943))) (node (node (node (lf 237585) (lf 3162411) (lf 237585) (lf 237585)) (node (lf 89464347826477860678565896) (lf 12080185396) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042086981) (lf 53332555735073)) (node (node (lf 83417800140907063963435012) (lf 3391835) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 128657491050586) (lf 11745452199) (lf 11745452199)) (lf 14027432139) (lf 15638257833)) (node (node (lf 120407194837147) (lf 10201636888) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 120960574849172) (lf 811091)) (node (node (lf 123708011454623) (lf 17046683655) (lf 123708011454623) (lf 123708011454623)) (lf 4228341807) (lf 68725718556701) (lf 141303956119745))) (node (node (node (lf 253959) (lf 3408183) (lf 253959) (lf 253959)) (node (lf 58827026554915) (lf 123157785346106) (lf 58827026554915) (lf 58827026554915)) (lf 12027628456416746422278) (lf 141302345474265)) (node (node (lf 1237015) (lf 3309923) (lf 1237015) (lf 1237015)) (node (lf 11879686313) (lf 16644882552) (lf 11879686313) (lf 11879686313)) (lf 7449862223) (lf 13355938164155175485482)) (node (node (lf 2214830101) (lf 15033171973) (lf 2214830101) (lf 2214830101)) (lf 34638576115739) (lf 123709622509781) (lf 206716307046456)) (node (node (lf 87650737709102135901454371) (lf 14362001425) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1144019871287689390) (lf 139103322218653) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3195157) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 102264782405656) (lf 99517413531813) (lf 99517413531813)) (lf 7121298999747529801888) (lf 69825364451407)) (node (node (lf 401425) (lf 3342663) (lf 401425) (lf 401425)) (node (lf 3020251173) (lf 14630469704) (lf 3020251173) (lf 3020251173)) (lf 12101532530700077023240) (lf 6778806341)) (node (node (lf 18143619768329) (lf 3539315) (lf 18143619768329) (lf 18143619768329)) (lf 11363464594523139899412) (lf 1008921229322190992) (lf 16040943847)) (node (node (lf 4228128799) (lf 11274616839) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 12765570287955624935450) (lf 2089087))) (node (node (node (lf 319495) (lf 3277089) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 116559507521576) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 122610245099679)) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 139652204838996) (lf 7449485359) (lf 7449485359)) (lf 129207314768067) (lf 16040911015)) (node (node (lf 7969822186296669536392) (lf 3539325) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 1531274456545771540) (lf 16040927441)) (node (node (lf 14966579351) (lf 15033171975) (lf 14966579351) (lf 14966579351)) (lf 139101174472885) (lf 53332555816989) (lf 141304359002305))) (node (node (node (lf 630813) (lf 3309867) (lf 630813) (lf 630813)) (node (lf 128104447385737) (lf 123157382692916) (lf 128104447385737) (lf 128104447385737)) (lf 117111747289283) (lf 1585320401457250336)) (node (node (lf 99516071190675) (lf 3277149) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 125359358771296) (lf 16040452263) (lf 16040452263)) (lf 14832771277) (lf 136904835899561)) (node (node (lf 102815008776339) (lf 12080685108) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280857) (lf 47834326425623) (lf 2089209)) (node (node (lf 123708011454617) (lf 11274616849) (lf 123708011454617) (lf 123708011454617)) (lf 69823216705567) (lf 123709890977997) (lf 3187075))) (node (node (node (lf 647199) (lf 3522871) (lf 647199) (lf 647199)) (node (lf 96218878664867) (lf 136351925076026) (lf 96218878664867) (lf 96218878664867)) (lf 127008023109831) (lf 123709622460577)) (node (node (lf 47830836387863) (lf 3506533) (lf 47830836387863) (lf 47830836387863)) (node (lf 434227) (lf 138554169589866) (lf 434227) (lf 434227)) (lf 16040730831) (lf 130857655943338)) (node (node (lf 6241361941) (lf 1884165) (lf 6241361941) (lf 6241361941)) (lf 11584825526706189451290) (lf 123709622509721) (lf 16712016089)) (node (node (lf 93469629776035) (lf 15033171985) (lf 93469629776035) (lf 93469629776035)) (lf 1144019321196232862) (lf 8265136760400524181660) (lf 3227913))))) (node (node (node (node (node (lf 548871) (lf 3293453) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 1884305) (lf 29140078370853) (lf 29140078370853)) (lf 106115691389105) (lf 1826911)) (node (node (lf 1695889) (lf 3277117) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 14362869846) (lf 129205167038635) (lf 129205167038635)) (lf 44535120453701) (lf 9445746397715736690848)) (node (node (lf 84023517438318590189256710) (lf 3342701) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 417827) (lf 16040714439) (lf 7181475885)) (node (node (lf 14832345243) (lf 16644087928) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 1117015867454570708) (lf 136904835801273))) (node (node (node (lf 73733) (lf 3375385) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 123155503644696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9445602263833815416992) (lf 123710025195735)) (node (node (lf 1712273) (lf 3490121) (lf 1712273) (lf 1712273)) (node (lf 499757) (lf 16643981384) (lf 499757) (lf 499757)) (lf 58829979607107) (lf 57731139018789)) (node (node (lf 10330428896601853558792) (lf 3449251) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103366442524836) (lf 6107619411) (lf 16040911055)) (node (node (lf 4228112407) (lf 12483354682) (lf 4228112407) (lf 4228112407)) (lf 106115557187765) (lf 121510733373595) (lf 1720444884026638398))) (node (node (node (lf 1630343) (lf 3227941) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 15436415016) (lf 1384489) (lf 1384489)) (lf 46734143692867) (lf 9371954918371161194654)) (node (node (lf 29138736029715) (lf 3539285) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 128657222615126) (lf 7449468967) (lf 7449468967)) (lf 5167996997) (lf 66527500738601)) (node (node (lf 50031738724379) (lf 3506559) (lf 50031738724379) (lf 50031738724379)) (lf 8120639529) (lf 121510599237781) (lf 15638077617)) (node (node (lf 53328528777241) (lf 1884295) (lf 53328528777241) (lf 53328528777241)) (lf 7084401006900703232156) (lf 68725718605853) (lf 141304224751841))) (node (node (node (lf 1417373) (lf 3375413) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 138550545711156) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1026932878448541828) (lf 123710025179345)) (node (node (lf 99516339658901) (lf 3375457) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526761) (lf 139653010145376) (lf 97318524526761) (lf 97318524526761)) (lf 5436465223) (lf 7449960523)) (node (node (lf 981871590655615122) (lf 1089608) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116998273120764072) (lf 1540282755446259734) (lf 1892567)) (node (node (lf 8265006124671490523280) (lf 12483436602) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691405471) (lf 121510733455517) (lf 3293443)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 16644186232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197744817) (lf 69825498701911)) (node (node (lf 1433759) (lf 3178821) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 1884352) (lf 129205167022243) (lf 129205167022243)) (lf 44535120453641) (lf 6778806307)) (node (node (lf 711652314142883974) (lf 3309935) (lf 711652314142883974) (lf 711652314142883974)) (lf 1482805) (lf 53331750412361) (lf 8389435437)) (node (node (lf 12684861589) (lf 17046741118) (lf 12684861589) (lf 12684861589)) (lf 103366643761306) (lf 1117015867454570648) (lf 208915598639164))) (node (node (node (lf 1122437) (lf 3522841) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (lf 5570601027) (lf 123710025162959)) (node (node (lf 3422724115) (lf 3260747) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 119860995244116) (lf 11879686309) (lf 11879686309)) (lf 129206509478091) (lf 15571132612)) (node (node (lf 101715631349909) (lf 3187075) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163456660) (lf 6107586579) (lf 140203773485287)) (node (node (lf 10805829783) (lf 1105992) (lf 10805829783) (lf 10805829783)) (lf 103916399665325) (lf 999920078253801626) (lf 17114718431))) (node (node (node (lf 79791760533807327459983364) (lf 3408169) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582308) (lf 139649252048936) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 46734412161093) (lf 1843297)) (node (node (lf 46731190542357) (lf 3490135) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 123159932829786) (lf 11879702695) (lf 11879702695)) (lf 6241755205) (lf 136904835916005)) (node (node (lf 10404368998033204142098) (lf 1089553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119897) (lf 990910679573102740) (lf 140753461969072)) (node (node (lf 123705863954589) (lf 16644104312) (lf 123705863954589) (lf 123705863954589)) (lf 9298010295745849426076) (lf 68725987057741) (lf 141304224555201))) (node (node (node (lf 253969) (lf 3506485) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 116560715481146) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 123710025113761)) (node (node (lf 6641530511650192507012) (lf 3514795) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702697) (lf 138553766936676) (lf 11879702697) (lf 11879702697)) (lf 7449731147) (lf 7181262891)) (node (node (lf 1946378261) (lf 14362386518) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 14967038151) (lf 206716307046456)) (node (node (lf 6644080675) (lf 1187912) (lf 6644080675) (lf 6644080675)) (lf 140200551866543) (lf 139103322218709) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 3358995) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 17046839422) (lf 99517413499043) (lf 99517413499043)) (lf 141300197728433) (lf 52232909938767)) (node (node (lf 1187857) (lf 3162439) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204834) (lf 17047224446) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101532530700077023300) (lf 1876069)) (node (node (lf 1253401) (lf 3391859) (lf 1253401) (lf 1253401)) (lf 11363464596172608782372) (lf 14027448525) (lf 69826438324303)) (node (node (lf 1302559) (lf 1187975) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 51133398278171) (lf 140754468700348))) (node (node (node (lf 1105927) (lf 3277083) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 102265856147496) (lf 96218610196643) (lf 96218610196643)) (lf 6644359235) (lf 140202833862815)) (node (node (lf 5570224147) (lf 3342673) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 128657088397396) (lf 1433647) (lf 1433647)) (lf 120410416439491) (lf 127558718357668)) (node (node (lf 6789122479188201341064) (lf 3416479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396149973103820822) (lf 46734814781461) (lf 140203773485231)) (node (node (lf 12819095707) (lf 14362402902) (lf 12819095707) (lf 12819095707)) (lf 139100906021021) (lf 53332555817045) (lf 1153061708313116862))) (node (node (node (lf 368657) (lf 3195179) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 116560312827956) (lf 92919941079177) (lf 92919941079177)) (lf 97926090784102505085681668) (lf 1585320401457348688)) (node (node (lf 83418980732527781374738436) (lf 3440987) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 136354072559706) (lf 12819226795) (lf 12819226795)) (lf 13758980293) (lf 136904835915945)) (node (node (lf 102814874558611) (lf 11274616837) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184565) (lf 990910679573102740) (lf 811059)) (node (node (lf 106113677893785) (lf 17046757502) (lf 106113677893785) (lf 106113677893785)) (lf 4228341791) (lf 105180088500219139439820828) (lf 17248821441))) (node (node (node (lf 385031) (lf 3424567) (lf 385031) (lf 385031)) (node (lf 58827831894059) (lf 125356808634426) (lf 58827831894059) (lf 58827831894059)) (lf 12027664488512300269574) (lf 123709890961569)) (node (node (lf 1677910035) (lf 3391845) (lf 1677910035) (lf 1677910035)) (node (lf 12953460909) (lf 16913318012) (lf 12953460909) (lf 12953460909)) (lf 14027448523) (lf 131407411765419)) (node (node (lf 4093911069) (lf 15033475168) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051498) (lf 136903762043093) (lf 17249018089)) (node (node (lf 11208532131) (lf 14362484822) (lf 11208532131) (lf 11208532131)) (lf 1144019871287689374) (lf 139103053717709) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 3227925) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 12886147096) (lf 125905692598437) (lf 125905692598437)) (lf 9445602264933595545776) (lf 69825364451359)) (node (node (lf 663569) (lf 3375433) (lf 663569) (lf 663569)) (node (lf 4094009387) (lf 15033172040) (lf 4094009387) (lf 4094009387)) (lf 12101532530700077006856) (lf 6778806309)) (node (node (lf 31338296188951) (lf 3252619) (lf 31338296188951) (lf 31338296188951)) (lf 11363464596172608667668) (lf 5839167571) (lf 17114718443)) (node (node (lf 6375612447) (lf 11275395112) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 12765561280206010400794) (lf 69826438225983))) (node (node (node (lf 581639) (lf 3359011) (lf 581639) (lf 581639)) (node (lf 783718705347707014) (lf 117659019165736) (lf 783718705347707014) (lf 783718705347707014)) (lf 13624713411) (lf 140202699612367)) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 119861129461846) (lf 3154468903) (lf 3154468903)) (lf 981897982156300482) (lf 15503777959)) (node (node (lf 7969822190145161576584) (lf 3359103) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825639465) (lf 1531270608053633044) (lf 16040927409)) (node (node (lf 14966841503) (lf 15033491552) (lf 14966841503) (lf 14966841503)) (lf 139101174472877) (lf 51133398294605) (lf 17249067233))) (node (node (node (lf 9887797121271134814212) (lf 3457327) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521225897) (lf 125356405981236) (lf 128105521225897) (lf 128105521225897)) (lf 125907840311491) (lf 1585320401323032608)) (node (node (lf 117108257235091) (lf 3342685) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 15436873824) (lf 16040583343) (lf 16040583343)) (lf 14832738501) (lf 16712016041)) (node (node (lf 120407194820755) (lf 12482723845) (lf 120407194820755) (lf 120407194820755)) (lf 106115288604825) (lf 52232641372183) (lf 2040039)) (node (node (lf 7084274890716363292816) (lf 11275477032) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8523341871) (lf 139103322218715) (lf 3195139))) (node (node (node (lf 647215) (lf 3359035) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (lf 963883583311200390) (lf 9445746397716005191888)) (node (node (lf 5838675991) (lf 3539301) (lf 5838675991) (lf 5838675991)) (node (lf 3959857203) (lf 139653681234026) (lf 3959857203) (lf 3959857203)) (lf 13893198023) (lf 15772237994)) (node (node (lf 6241624093) (lf 1884293) (lf 6241624093) (lf 6241624093)) (lf 11584834533905444192282) (lf 136904298930389) (lf 16712016057)) (node (node (lf 1351717) (lf 15033573472) (lf 1351717) (lf 1351717)) (lf 106115691421881) (lf 9298167940976811344028) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p2458733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45405e814119bb0d8c4f54cd981460284041899719b23374507811306ba050266ec0f513ee147c05180a10106265c2b188c90fee24840898141067a0d6466e4cdf86a2334a66ec77313be336e36589ee99b303d44fb80c519af147c5a04cd5983e2482669c6cb0ee5334606280d10652278a667c42513d5333628f8cb899970bf418c47f38fe6233a664c0d11962331e45e8cc581fe1fdc4648562997732ec18c4cc38e3e1d3a660cc870f4132fe1c98316997b147c29d4cbb983e219a657ccaf0ea532e607f856298ff1b4c63f4cb78e06284c3e28c7a987b1b1461e8b5c996b1e8438a8cad0e9d32ce1c987989963147c29e41c5838a1972657c6d3140d2c463ad8b110ee5151e03280610a8e17f2656c7cd13d532ae26085b299531ee43c94ca7814a028436186c704da277a652c60f0f41328e3fb89151915328607f89da993f0c1419b4c9d867a1dc264dc6c70ed932662948b32992f181c2d54c8f991e278a64ac7b50e9d324e3e6879a9923148c2928b2c991f0ef44f54827825221cc4a08826991b1f143c94c8b860a1d6a644c5e50f25321e38a874c8917159424581268fbf24c43ef4b35966a020237ac2fd066d12a637a84c909513216066831890a303444284b69814e02943dc8b689907281c392874e99031ffc02f4c7f8e721d3a63ec6070d0931ee05380a50ea531e65de877098d731ac5054c778a3e31d6068853c98e70d3c3b84b338fba2cca638c76d01a231be4958b990a7931b6068831898d71c0c5014c6981021c6c40988e3121d319e13982790b3616640a3814b094e128c59648a9925e22a21e5c43f09ae11aa1e4c3cb00ce0f22632c7cd178b1e545e283c098c71e3c4998c618fee24fc58e4c5f86360c7419e8393084d2e7628d875287830f045ce4c5d89b61aba62dcc5b0be61e4a62dc7930f2a17d45ce4c5989be119262bc4df08d5315605180a713ee27fc2bd868698a7271c04a4c518d8600cc01a89670d921acc4bd4c4f8f261e541df8b38989b0d2c625c04b0255312655186c9148d311e3058ad6988b06bc0dd8422967317ac59c4c438a0613dc3a84c418c5e19fa5acc72916b130fe17c841e987b2d4c3b64c3b842a1ac261cc945186f2fc43b64c3592262292619cc2d17b530c61ec8c04985f2d1c4914c2d918a1fce3b787f3125530ae159806c98532e244994c2198422612613c3930f2930963fb893f1809308e49388cc98431d7c4be4c1f928223225c7c0ff171d2ea61108ba8983b0f0c3ca4ba5805600a417e8ba497f713a45fd4b8f971e25b260dc35317852ebe1a98bae983317bc3cd4bc7805a00a45e34c17874e0c9a472c35305f2107240ac8e50fd702043f58814982b0e641bc4c13917e24dc4744c118eb214fa607c43d0901303617e831a90a70ecc3cc47f5925a09443fa88529817219c18d4c0991f62d72603c06d08c61ad2589cb1310d5301630787a498072e244734c0185b602525ffc7ef11d52cee59d893e97fb184c32e8bfb89d61e825fcc93710d12fde49b88f697eb24ac416c8ef10592fce21e854c97e31fbc4924831925e20c25f7c6d312f92fb60df83fa97d71e9427a87a297d302040a7880d106724c44194be78c1e2f963b88be397161e925f0c56109e61e825efc7f7127e1e925eec3250d692f6e016802910a12f663958bd78a321d3a5eac7cb0f252f4e231806c90a3147c29f47f18fe221425e8c7250e952f3e31c84bb0b652f361d68794979711742a64bc98f7a1e525e3c5cb0a852f162fb879297870be42124bc18ee62efe3c78bbd92462eee49b893496df00b40148b6e97730fa458f4bb78c161e925b6cb6d04a12e065c08850976b0ecc3ca4bb396fa21ca5d8c2210d612ebe17c8426975b1f243ca4bab8bb616b2438c7f510e12ea636d86b0974f0d845c84ba1974222fa5d2c31b174721a45d0c7ed173f248c3b84b9d877e01b25cdc773124624dc434831a97331fcc46248fb8a7e230e47d891311852e5e18d8b95918a2e4e477886e97230be41354b47926e22fa436cb4710d92e3e3b3897c971b0d4c1108264971724845c4c941127d2e1e17c8264970b16ec3c74b83914a2e06489892896ff24fc5bec7f716f724843b8484d923e21325bcc37710ff1fdc43f4b778f7a1e4a5bac2ff16e700ac014831a96db2db442848a78fe6229a5b8c8cd124e251244dc91f11352dbe290853e96db1fc4494877296d71fdc490877296d31c943a84b678ee62d465a8886896cb020440587dd10c20b925b1c3bd084d2d863de83bd0f29216e486885a96bf0bfc1cc831696bb114c3554b5b89b21e4a5acc72701292d5e29d846f088a110a5aac7b90f292d4e47b8b51926e248a5a7c0c50a792d360c9838a9697058c2d64b4987ce0e2a5a3c7f111f52d1607f83369687114c29d4b418ac614f459d88c8967f1fb44348318967b032c29e4b3b8fee22f2595c00f041a2caa59cc5e900d92cde38f86fa966b20343f0c05f0fc22002599c7db001d2cc625e86fe965f034c596c00f1657017c3ed892f0ffd2ca64908b27928221ca592c3b50f312c8e25d8b218c7e16aa58fc3a707152c761ec87a2963712dc2214b19801e2c5e04087df1262203258ac80d01012c4e3f78938962324544a08920961f10fc37c4b0d83fe1ad2585c4610d692c265838b09068e088451c4b09867a0c9c583c34314a5) (q (ReplayFast.packedGroup 6 0x323a2c5c1e9014e151c051806100ca162c3008c8f8d0e31ee3eb89ea98ab128437c4b938d0e2da63e789ea96c71db45abcc2f0a75162e05380a5140e1b34673454793f607a403080650a8e193c33a858b13ee31542ba8a0f0c0619d42da857513e615f45ab89da918b23145c9831896af14841a480a7014a1d4c3ca86c316ae323a58bc9230ee524fe66d83368b17162c507806500c2151c2bf86030b0a276c4f989fb0a4e19d42da8b17142e186466489e3127e27aa58bc58b18f524fe05280a306ae2d8a407c6d10d5d1fb640780808b1727ec3f68619142e151c33a858a91932ef43b647ed8a8e19d467b8a1711921fb2466c6cd0d5d232667b8a170a8e19d44fd85b5119217bc4f989ef067a149c05280a3119a249c4a28ccf0f49233646088cd124a14ec2b084890ed9232619e85470cea16d449f8a128cc30d0c33089e28adb003c1198b168a8f27ec05180a100c201944ff85fd0c02151c2b688c9026e0cf45b48cf7142d2da62c18a0f0af227dc3048cad0fd9232605380a51192283c3e28cae919333fc50b89db13fe2da4464876513ed23264908941119233ce293860919712da63b5858f16d233cc3ba4cff93b627fc30589ef196a249c4928c7313c6029405189eb0f9a0ef42138baf067a334c4ef4cb5814e02944a28cb499fb1f343a7456d8106265c07a8cf7142e33f42b6811299fb182c4c980970b6a045c2bc89f70a4e158c46588c9119e24dc4a088ef11aa239c4a3859b0cb2195c60287a102da06645fd82c919f70204408890d107a0722601cc030cb133e61ec83050f4a327419b4b6b96d621ca5b4c6c316d2281a667c3d3199d33de3b18a0691db23bc4764cf5803e058c6554cef81ea0cda661c20b13bd32562938cb88c630e643c741e98c6207a463fc7c113d5104e07a80c283d316d431881e913d6029c0528c9514260294051842508460e4c3c7841318f71d7450747f79986282a209c33d18f107a620981e9010e020c2f285ef0c8918c620981e9010e020c32585db0c99104e3fb84130c6231fc5098a170c0e16d449fccef13d51fde2098631142e181c19e8761141e1fb605380a518f61b0c3b789210fee24fc3d086498e2a1d3a209c413141e1f4c4f544138c62021c04186650c92169463f8a1703d2181c3b587d919e61fb420584130ee224843fb893f0f4a0f641c589e68fdb07a4679863118fe284c50b86070b6a1dc405280a31242248c3fb87ed127e24d43d2878f07a60e4c20e4cf38146028419e83430692278c4ed857919e303ac0a04cef814a028c212842707a60e4c3d28ced98521e3a674c6c513dd32de61c87a099072eec4744c7f83d2021c04185e50bde192247bc2fd062d1f6e06287da917f039419647dd86ce03ac1b647db888a154a318c0650c76018431886010f72162e05380a5190507a6032806103d2162c318863b0bf9162e2c589f30c0e1f6c4ff87dd014e0294656874f0fdf1c7450347dd9416285c2da8993129a025c63f87a10f4a1c541648717140e32dc5078ce9124624943f687ef117e23dc4758659033a020440587dd0ffe33ac36186cd140627bc345870508a62d742a182a502ea017a675c0a7014a1d3265bc0a7014a1f14369875098ff029c052893f0fee24846748a0f0f8a31fc50186d90ea531fe37180a7014a021c0428c7f196d33a63b686c3014e0294673ccad0ea5339638a87a099c7034418d47db83d21f6c3b08a0e99c31fdc48a82fd0eb532764a28877924e21da637c20b062e21b45ae4b41928e2e6429d47db942e1f6c4f1834305fa07a431389fb13e616d45a04ba181a22df65d0853c96af03446378772968314843038b7d11a6245449f85990eb61e8425086f10e2a1be450547db8cca162c50b86610c0e02940518b7b0fee24fc3d289eb07a60ef42114661814a028c19e8b6313d5162e0f4806500c21814313860283d3021c04181e90cc2192a0f4c9f313ee147c30385b5010e020c4cb89510cc227fc3228b410b4616943ae87a90f66283c2c58ce1193a24844918b570fee1fb446488bf0ac632c407a80c50fb6030c0f48022993b02940518c9d199d1f6e18781170a3e264c4a68921124624943fb87ed0fde232445f88eb0ac6158429d8cb1015610ac00787db0fba206c06a81750cb1338608b8a0f0a3e181c2da899712a2278c1a187711242248c5ab87f70fda232445f8563196203d406280c3004607a46704b578a3e248449187f70fda232445f8b570ac133864f1851f1326253404b8921124624943fb87ed0fde232445f88eb0ac6158429d8cb10156041421580d3001e1f6c3ee88390392196266dc8cf11de21ea66cc8cb126e245a330c6611681334609f89da998b0d243b84b4193e627dc6688a0f1682147c30385b513d633644ed83490ee233144904cd98146028409f813906be0cf406289df196222fc3f6892319b61dca5ffcbff124933464f980a11682028c66c813f13b627dc28f86070b6a021c041875d0c96193465c85df1192284c3fb88bd126632c46688cdd87261e3a66cc9f713e6181c2da8cd919ba276a66cccd919ae278a66cc35713d5335e28f8cc8968303d44f989f70a3e181c2da80a3014233644f18b41141e158c66b88c9018a03443fb89db124232740a04b4193e616d43038cd913c603d44fb851f19c2276c0688b4099c3028c0508083132e) (ReplayFast.packedGroup 6 0x34de13f82e08fff1be426b86ae8cab06e41c544118a4e2ab208dc6551aae35b417c8d7b15722a6408d835f14420d4c52b8c73124a249c4a28923126e24d419e8d370caa27cc4b587a10c0e1ffc5588d9507260eac20883a90f1e01b42da8d978a361a126caca991af62ae469b811b067a0d7c510835314ae0be43ff8ab10caa26cc4f9896b0846076c0ea8d95136627cc5ac8ab49b2b1d3c3a5851b0a32096c036809504fe0ad26b6c71505f2195455a86d50e9522461438388823719546bd8ab9136627cc4b5811b15620be420f8425074e077452b805105fa0d0c3b78923126e21a44488d6c9b0b05f43c7411b9af62ae469b8655153227c44b489b113e625ac3b68923124a24dc493893510d223ac4a282f9083e10941c983a7075a0eac1d481c314ae2aec03682fd0686046c18b84c3054a36246c787a317fa3612689cd130101364625786f89ab70eb45aa4d37957a22963b18ab491231b5455a484589be1ad2405c2fd136627cc4b5841f084a0e4c0ee8317144201440ff80ff1ab6098a32acd7b15722a6417c87c10f9a1f5c55e8abb1562195419e835f06a6288452b87ff8eda248c49b89351b1e0bf44928927128a3624490894110e623ac4948913114a21a412389f112d226c43ff87a30f420f7c3098081101a24c440088451b22202c3c7839f00be1334268865f093e04740908339063607ac10747ff85fa1db44928927128a3624490894110e623ac4948913114a248c49b8869126a046c3ff861309d613cc32b849d0f1a048418c47ff85fa362c6c789f112d226c4040880d102624c44718801121e202c3c7839f00be1c2438d46559af62ae43e08abd0fae2ac43e68abb0eda249449389451b1223ac491893710d224d417c89f112d226c432a87a30f420f7c3098081101a24c440087ff14ae0bf41a18d8f10161e3c1cf805f0726133420e81c30cbd202e2e7878d00be0a9418b47ff936627cc1d388e51a9634dc58f838915660b640d68703012a1c8455b46559af62ae43e08abd0fae2ac43e68abb15321db44928927128a3624490894110e624a448988a5124624dc434893505f227c44b489b10e2a34dc52b82fd0686362c6c7811b038610741c9878f06320c5c2e78655054a017c3ff8805125e2434405883d0102072427981210939046e3b68923126e24d46c78921128221cc17e83431b161c544928927128a3624475892912262294434824713e225a44d88bfd010220344058931125e200444887f91b222acc36d874d0a1a197432f879f0b9e1e346c983370632046c0264d93893a127c215845a9b231c34387805e9b1f17446c6c3a10f1d362e16482c7066936261f08d518c2a1e9269bc2f9136627cc4b583a711ca352c5598703156e0e246a88287051e0a340e880951a6e1be26c3c0cd07420c626c2c3df166935366a686b69b0705f418c4d8183f20e22403c05f11c6201a6bfc6190a4e15826bec5bb155d35ee3af8ab49af319f43a94d779a96295a6bac7d30dbe34fa3efc7df001d224e48f88929ae70aec15c83349ae30a341c44d6f8726031418c4d6d883e353c1364d6b916a24c44484d678e2a1e7c6b34d69817e060c0794d678ace11bc3604d6583f208aa6b1c1fb0711358614983889abf03fc5104d5d85560e226adc22f067135663818ab69aaf2f3455d4d558c1632da6a9c28f071135461c58d470839353e1c98d4d83fe0c5a6a5c221182d35261d384209a8f06b40c081e09a8b1f5c3a54d43838619726a0c1d502c2070269fc2f90e9534f625c84429a77149c5574d39928a1e8269bc4af097201b401183ab02ae0e2a69ac33d0686295c1d3841c912f24bc44b43f7860a0f641bc43f587ee023c1fa4cc3927223ac2e88cc30f1d34ce1f086230f49141e23f84f90a0e1d32698c2d9052534be5a883169a5b17e42fb806c8beb17cc2fa806c9a5701a403583c6922f245c3ad4d2988a62a72600c0451801349e5378a6d14e634962908b429187082c22988c29a471b6435b4d2185620f1a68fc2d10e9534761f98d1b85a21d3a68cc5770aa1345e26e87929a2b273c04a4cd98d162bca645cc8b19b232e2689c92f1015344621f84c09a1f1d6c66c85609a1b00c401a85549a13281c6848763142d34265038d0b1426333c5078a0319de07a42da8d0f13fe176c4f9851f1a1a3422687cd0b1426333c5078a07140633bc04b894d0b6a183c687876d1246249449b8927126a23ac4a2878f0cae19646528c0502ee0a9c381870d17f60b2402f871b0ffe242649789089a1f284c686c6c3195d342e6678a0f140633a46678a0f03d233bc2f289f30a3e16d4684cb6308a627ba683c2ff062d19863de8660918714ec46186aa9a0b0a3c37f4d03814e0294680c71d0e99230649388c091f3249c47c482b924e20aa67fc7590a79228e49388a299df33bc4fb4cf78e761be2635c0a7014a1d3c3a9871d0d9a31aa677c767140d33461e98cee998705dc32c4cb5924a249c4a287a290fb223443e4b9386be10722c5c7031415151e19e834919a107a60f480a70146018403285470b1617f45c98602991f330c18d458b8b16280c6678a0f191e17bc4ff89fb140e1d8c50b860b19d21db449289271969339e5c587a0999f1d7c5034cc9940e32be05380a50e061d3438e8a0a991f07a42a3806100ca323c3004cad87262efa647c0a70146))) (q (ReplayFast.packedGroup 6 0x36be07f85669b5b0d241a38a189b57152c21f85b09b530d4402582549b4f2b9c2dd8ada9acb2bc43638a4e98b706cc0f049d785b20b740fe49d394fa26cc58149cf95da1c0c57d49cb851e1bea4e3c5010df1270e0de8112937f26cc53549bb837205924dbcaff0e062bc24d9c3d90f49191e01980310655190e32380910c8526be04680890c95014e050805283eb07d443c49ab95ba16ec56849a781fe28924d1c99f0c0215324cfc553032215324cdc2a90df5254600e8950932f01a40b2455d8aba0ce24cac6fb13171ad449bc1f9126d260e1058b5e92a303944a4c32b06520acc1134941897a110a49bc2ab044924c63e78c5a804725bc011492f92d624ba493c965124d247e4c5891e923b25dc48e491b930e246a48cc98f1231245e4c18916922b259c48a491392ba244a486c955121923d64bf88f491e725ec47948f192b223c2477c96111dd238e4b988e291b3254446c48d5929e2352020c02f008100de4a5803691170094445409580663592029c02f00a501460178050809f0264027404d81320132027c039009d013601c804c8037006c04a40198032025200bc0170129008e4db8022925f26cc01149279356008a48fc9d3004524764df80229237273c011491993ae008a48bc9cb004524564d780229227268c011490d9336008a47ac9c7004523ce4e1802291e3267c01148ef934e008a471c9bb004523664cb802291ab2654011408b8116008a044c0890045011e0238022808b011401140418082008a01bc0370045222e4a48022811b023401140438086008a02fc88b00bd003e445800e8103238c04047e791c61f9a34ac90d0d29201648688048fd324343f447e5921a1f92457c90d115d20fe48f883e902f247c40b47e3923e1f8a423c91f108d209648f8824903f247c40f47fd923e1ff2455c9311155215e4988856903b24c440e4855925e2152421c9271085234e49b8916902724dc40948cf926e2352440c937110121064a0884090232504408480992822022446c94111a502ee44680ba910b2234442482f911a20ba45dc8ef11b122e647788ce8597244c16541f5922607d23adc91d0eb5217e48d875a908724643ad4841922a1d6a34ac8f30d2920fe4788694903323d434a4531917614c240bc8b90a610b2e42f82ca83eb210c0fa4813908207d2408c83f03e902ee40c80ba9013205c05d408190260202402c8110101017e404805e9007200c02f47e9900a017a007c7e9001d1f9e3f3800e8fcb1f9400747e38fc6003a637c6c918dd36963b88ae28a0f011c2834da38f9a313a5d2c3431749041e01d810685cb027417241c9813607220e5c09b0395035e01480d681b300a406c420f8056083a11ac03d046911de01f847688eb00fc23a4459805a116222bc02d08ad116e016845a809f009c027404d804e013228ac09f0a29144e04f851281ab00a406a4d65855635926d0c7c9179936661ab8c169a970d4c6a54d038d9a340a607c047181d316601a8c5898af00d462b447f808e11fa241c0470905121602384848903011c2404469806a11a2029c04100a51476053851c81df00c407740f1806203c2079c03101e50bee05282fa83bf028c0ef41e5814607920f3c0a303cd0146020805083c3028c0f0410f8086043a089c04302250446021811084870114121423f808a08fa08ac0430229119601a8464845b00cc11641e38146078a120c04504810916022824488d700d42354467806a119a236c03508d908ae019822a844f00cc1134229806608a2112c0330449351e0518d469ad300c46b44d1189ae34421e5c03507953536109821d05252d660c98605124b01ac1e848738f9a2f3208dc2f9023626cc4f983e7156a2d6436a874b156a1d9c556811b07d22af44398ab907a61f5c5588c05128a249c49287710eda35345598d991531367e25d85aa9b3b12ec37f4873823626cc4f983e507ce025417c87d310e5366e342867f03ba163261bc4bb0df121ce36f88698e9613f43a9480d8d8a30da405c4bb0e621be220cc3411689046e17c8a99156a203420c811b0d8626cc4f987630ebe1d9c35e8abd15722ab43628ab30e4e1c745ac8d4d171a295c3b88923124a248449b8927128221a44a288730f42181c307861915622abc3eb8b9d03aa202c0b08cf506be04440e04d998d8a1f4c55c4d9587be1e8a6bbcbf10ee135b63618d3e9aaf2dfc652480d85f2355c406811a9aaf106408d87d315722a643628ab3156a1f043eb8abd156235343b88925124e251465287671559353619e83431aed21ae493886a9a6b087c3584901926e240220cc2f9083124d60c084208833046c20c8715101b1b0c3a544198e2a046c36189f312d60be43e98ab9101a0e4c1d383ab08320ea452b8d3500da0bf454c86c515661dc4491874d126e136c4348d4c901b1f0455e87cd15761f4c55c87d715620be438a811b0d8627c44b489b113e635b419e83530ee2295c491892512420bf449b8927128224d44a288731b12362c4008d95156d20066c787170102203449888011aad365637c874d09ee135428e4d6d82361f4c55c8a990d8a2acc3eb8ab10f822af43e68abb05f227c44b489b1083a352c0e18a5705fa0d0c3b88923124a248449b8927128224d4475894510e6363c6c48bfd1b16020440688131262238c400890f0e36355e385870900bd) (q (ReplayFast.packedGroup 6 0x11d432b44c7914a131c5648a3f12da27d44da8abf14b22b041a6820b0a42223a263c51f1bda13b451a8a6514b61b1c3b68923124224ac5a38c1f11da1584263856289db147c27688ad92e226e44fc8a4115ae225e105834d111f1dc46f8892289db16dc3b1851f15ea378c5234475886e139c29d8487099611d20b6cdbb02da13b46ed87a5128a250c4a388c118462fc4476888f115a37346fb85270ac2158c2638a3d112e2ae2263c8cf16de16dc29e85990a76195c32c8175015610cc2638453013e349a6fbcac9112e28fa6e6caed112e2912693c03f1c1122be17f88d2915b290456b88979b9a1dc2447ca4315c637346d2416d9b7605b2276cdbb09da2af4559896913622abc5568a5715761e9429382ff128a250c6118843119e1a34347868b0f2616d42cd859902961f8c4568df50ac113b66dd84ed15862b3455f8ac10f4a14842db8df7128513b628f84ed15b62b3c5688971137227e45208a5b0f4a082c4a1833f1be113b628f84ed15ba297c57885b705fe1e944a28943128e23046118843119e23b429d8561086e166432b84c7090e223a276c51f09da29a452e895b134227843d285b7128a250c4a388c11846233c476853b196215842b185990cb2114c22a844d02ea02ac70444ed8ed613b43d28ae7115e293a276c2ff0a3e25144a188c11846210c4678b6f0ac2225c2db859909da37ea44bce0115c91cbe397875d1b76225c0b6ca7514de2a0453b8a7314e216dc0b68b471a4d373e6e7814c9c1715842b18dfd0342234c0a683010fc620d20b6ca6f14ea29cc29085b713ca269446588e9128615842b186570cb21e943d084e703360b24402883702da166c46b88c11a4d05b60cd80b302da053244bcdbb112e29a452b8a5d14be256c4d089e114b629642db85211be62d1c467853b0b3616642298455089a05240a3814b1c12158445c89470f4a1e841ed837509de2c54469868f0fbd38262768dfd11a60c2c3f188ad10061c1c2554dfd8d1e37f244bc2ff1b76225c55e8ab3155a2aec5578527136227c44b48df3119e234c346868f0d161e4c2da859b0b3205240a587df0fc622b46fa85611172251c3d287a107b613bc58a4df589da1324255489785fe36ec6fa89c114022b745788ac315a216dc2938df3168e233c469853b1962166c2cc843101a205242638e0b0ac23824447c4ed08eb1164447889708e9382e45c8c1f128e239c3d28dd387b6374a704c561090e195c4738e07971226ca6fcc8250fd937d66dd8df50a4237e45218a4f0b6e37cc5a3853b08a628ea702c9b31c07234c4a14df98a4236ec3b58df9115e2b9c5728df31c032d1c54f84530a7637662da8792915f14842db88af119623a42b085630cae1964610819b067e027c273803f04161484700868d0d1e37ec45e88c7111a21c42cd85991a0e051c0a584c51bb137ee347868d007e14ec6588453019637ea700c09f0416148417f884310be1d6c46b8b9910e2166c2cc8cb11a0e051c26280d1072a37fe0e487e9107922be2db852105fe2d1c46788d316de14ec658859b0b321a34347868b08a6115406980d1019605246fe8561183e239c32b865909ca072425588af107937f601f84ed1bf711d4007889c9bf314845668ac10b6e37cc6fbcb470a76114c54d4df59b762b6c5678a41157e0cfc28f820b13f226e44b88df11be7250c4d94df185fe2d1c5fc88d30636341c346868f01a6032c1ca8b33190237be2e489d388aa14ea397c9d30e5e37863b18af48e5f274c3978de10ec629e26f0c8a51bc2379e3b18a609bc337446f08de71bdb1d8c56f4de78a4216dc6f3876315d137ae2558de98fc622b26f3cde31bcb1d8c5234de385fe0d34363820b0ee230cc5b18923124224ac22a844d168e2fe44698c1f11da32c418b868f0ac2195c06980cb072a00fc04f8b2c9bc31d8c562472f93a6375c3978a7514e61824538472f8e5e377e52e8ddd94b6182452c472f85fe1cbc4918dc09baf2ac4557860915591cbe3db8dd10a42234c3978add0c122b0a397c68b1bae182456f872f15c1375e563872f158937463b18ad293a736ec6e88ab9130a2b8c4e68aed15ae29f45648a650b6e148417f89d3128a250c4a388c11086233c4768dd7196137466ed8dbb1bba29d453789a513ca28dc53b8a5114e629c436385b70a421db46aa8923124224ac5a388cf183e2e244768cb10b3616642b187a50cae034c0658dd09bbb376c6dd8dc49bb736ec5818af115ce26344ea8a15149e2a045668d65157a2b6c534820b0a4e1db42db834d05fe248c5b18b4717f2233c4698455089a14f418b859b0d1e02b40b78dd9872a2cb26ebc68d0d1e166c32c80ad02de034459981491bab20e40e44dd38a4216dc32b865917f6201441e81c902da05d42cd853d1182235a6e8c1a1029a13941648dcf90662c526e6c34d14ae297452f8a5b0d8e16dc290876d1aaa248c490892b168e233c60f8b8911da166c3d2814907b6295c52e89a113c2296c52c85b70a42158429e86590b36158c2798175015a046458a881d01a9372e29385629b9319645fe85c91669371e51c834d14a537164d989451b872fc46e0c7711b7f0d1c1a18a349b7736ec6de8acf0c322b026dec60b0c1e2afa6ddcae7159a182456d4db9860a0cd26dbc2810df936d657185bb15ad36ce4798703122d36c607683bb0651) (ReplayFast.packedGroup 6 0x2c1455e8adb0a4216dc3b08b03069a1dc44918b4717f214ec6eb8af1184e37c62228b0c9baf082c6f845fd9b8a05b471b85fd069a375c30586150c262abc4b889b913f22b643b88923124224ac5a38bf9171223b47208b150fda344c41c8e451c8e392463a853b0a7a034c3f084cb1c5139262e685c90fc1391e1a688a985fe22a2722caaf13f226e44b8834d05fe148c29287e304020c6c68380d301a214d41ca81c90fc2197c2888a9c9c870c6c29bc7550a6e1aaa6ebcdd71c6d17f62fe8761160117f62fe89b30c161d8456b4e4187b61e8c38a87191c1e2b5271fc201040e32421b8c5b70a420bfc1a580d118ea22f4463888d10e2166c1b88318972f0d2c0688b9718e917f64a388ed1286233c4a288c105fe0dbc3b08ab9130a273456b85210b6e182c4218c750b3616640a3814b0292128471f8aed0dd62bec70787950f261bfc0c982ad05b217f414884df03f21ad271fc43b0d161a3c3ef800f107622c40e4865b098a139425546b38d9e1aca71ec5230a4a2cca71dc5c91c3d2d0e29085b7168538e64a2886b184f309c6834e378ece291a71acdd30e9138ce29787e28e271c4c02f89069c6337ec5804e2d940a271459a4e278d962a823edcbf717f21aac3ed831a9b8b05b47138dc502da38b43058e2e98c331844904e2f8ece2b4a716c16d0ece2be2715c6910a5a234a714c1c90cbd37166e28b05142e263c6328a969c4f1d9c56f4e2599ce1dba711cbf11c431dbc3658a9e9b8b1cbc0b68dc514ce38765268b01069a26cc4a28bf10ede1b2c5544dc59c3a29944d9894517e21dc46e28dc68b7316e470fc5110cad38764d9894517e21d9c57a89fb148d384622286ae9ba7317428e48a9872a081c18b472f8ec205b223ac4ab115232020b6cdbb02da1a5c397847515762b645728a6715962c142db82ff111f26cc276c51f128a251c4608c2309da210a23ac6971b76384423a8b0315ce293c5668abd15b6223c53444759c2236ec23a8aad159228fc4fa89b5157e296456085210b6e0d343b88923124224ac5a388cf171223b429e859b0f4a03440a48dd288eb38446dd84751bd328d453289b3128a2fc41a3877088eb36ec7088de908ea290c571834d12e636926f4cde9148111d617f86971366149c4a289471182308c5f8884311da158470e8771069a11d451e4e1d88ea2ae270dc7710a1a24ac476865688eb16dc23a4e0f8df21e4c3ca8b5b1c1d38663af8af898cf220c46b8c6706ed385e37585989c231b647084e1587b236e2709c75f15a538463c987950d5e137c707c1930bf937365b887a08e5f1cbc6e68dfa9c1b0d8c3c44e0b829e035c40f88349c0b0f6419b4dcd8ebe3732700c1ff1a4d37364bf8a07178a2a3a693c6d90d611cbe299816d0d2e36ec6938ad915ca299c5808acb149a2c1429382ff069a1dc4491892117f2233c4698b890e5d349e6938e009b8b278c4ae8bc49a4f37346dd8d271b8a292a693cdbb136625145f889fb1a4e2a4a6edc461088520fe28e87528e5f0d345ba87a507b60f743d087550ee224844958c1f11da15842b188ad007e10dc2798ddb0fda0804397883e9bd32b5c6ebc34d197f1dc44b9ce071241131e27c851c82db190c1b7816d098e2bbc546897b14062f12397c7e30de2375a263c64306de05b42998dbb0e5e131c56c8ae514ce2c044c48acb149a2c1429389fb04163832263c4c712de382a263ce011b76131c65f89729bbf0f741ed8b34997f0bfc2938841124232fc58189fb149d32fe17f85271c0927ee1a68770898f131c6dd8dcd197e25ce4b989fb1bbd32fe65f8de8984b30944904cbf8eaa14cc1058cbf1526258c1a687711c1b248c490892b17f2233c60f8b8911da15842b18ddb0f4932fe693834d0ee22e2c65f4d27930e283c5e24cbf8f4a0f4c105875505fe14cc6938bf9119e38345e280a3014a283c211834d197d38363d28025130e0d343b889211c1a24aa693c7a507ba1e843458755119623a42b088ad09e6349a706cc1f11da15846ed85628e5f36ec397896f1596382e4fb8bc5150d1cbe397897313f62b646efcbc515111cbe3978ddf1c02299a704c945060a210a700c9e312ba2f145294df582962cb26f4c95913be2f1451c4ddf85fe149c3b58ddf1c0237d45828c05128a37a44214df585fe149c70488d3128637d2704c76b1bd237d63d28dcc9bd31a2c347868d0a4e25144a18c23119e15842cd8599007e30840a58de91be938062da87931bf71d7c57b4df7903e200a6edc1a7115a00fc1ed87a109e620146898821107a37dc2cd8659028e376a6fbc2ff0b7a16e46408395063a341c055834b01ad377e6ef83d91609378e2698c809bbf0f646e64ddb86e207241a58d069baf02cc2d04dcd931e285c5e28a969a4f00fc1ed8c690f4122b604f809b0cb91cbe57284c792ee27fc5e28a8a82db1cbc1e9816d098e29d4537895f134a28dc53b8a5114e629c42db85210c121d7453e834d0d8e1dc45b189231242114c2268b47183e14f406980cb119e166c7058598912f0bf446944c7898e375c693875d1bbe225c5678abf0a3e22b244bc5211bda18245648a3f12da27d44da88969a4f2b74561860915a122964fd801b002e006447144c78eba131c5598aed148a2b7452f8ac315a2223e1a682ff0a3e16dc3b88923124224ac5a388d3183e13b6476856108eb)))) (q (q (ReplayFast.packedGroup 6 0x391c6838e1d0632134c10080cb0a6a320440187e3108220c442a8691029e09ec1be42c7858e353e3098e54858f344c72f8b148297052c1638d4e9cdf114c24d4d4f94ce353c5294e6b9a262c547248e6b1cce2df2735c0cf0192397e640844b0fbd38e64558b149baf1a3c34687de9a9f278c4ae8c4e972f183c72942c782960b1c5728a8b13fe25dc62742c78296353c1638a4d160a375c5188e39160203441a589891422274417f8e5f0632219c437887f17122e645cb8201040e26cc30a86131cd62c541ed837705861e8a735ce4918ea399e29185250fbd2e5e06882ff0696164c71c8b011cbe0c64437882d10ce2e2443f8a1113a20f641bc83770f4a1e8c0d282c30c262c544198b97189a2aa25cbc1a5038e194c0a78525172d397e72f820b1c022bba72fc34b01a20bfc18d886f1732219c5c48b27072a0e5c4c48a1113a20f643d287a30c2a184c19b83351b1603dc1188d13162a1fb43f18c811c92112a71cc0d1069628444e882ff0b2631cc4918bf906360f647344e0783f60a426ebca4d067e164c5268e31131228444e88117104a0f6402748258ee2248c5fc88a91c3a24ac4768921171208047348e6707ba0f6c3cf824c858f353c0a582c71049372628f8acc984f23146584825942e263c6278a96858f20941638c271496375c6e34c27858e20941a68e6b15252186229853e858f20947038dd71cde39ac3b8892317f2309a126ce5f03923722027c2ff0ee2248c5fc831b01a2032c4548e1d16e624ac4768921171224a43f888810f461e9430a8613058e38e46898b150ff220e44308c81106639240e4814f0cbe0dfc28881f1009e0b9412642c7857a0b0c163824d06fe093c0a786cb106a1ff40274e758132027412a4e73857a0b1c1274e7185862cd2737c2ff0b2600ac1058201040e39ac3b88923124224ac5a38bf9171223b470e8e6f1ce2399c734879f07ba0f6c6e48e5f0392034471c8bfb0e2e195c2e48e3f100e2066469853f0862206271cc77112462d1c71c4e719296264c6274e698ee224845c487a50c2618543d1892317f238744408b47040200ac17f8e6911022d1c1038201041600ac17f85c91c9238fc4038b1511a61c64161881908620ddc18a853e9cdf253c04b8c4e9cd3399473485230a7639b621888d29cd31f943f188370fda053c7344e6b930e283c6274e6985860dfa733c77112462fe470e892117122d1c3d087a30c2a184c1ed8e399a261fb458a8c811c92112c73287e29c0f20942c98a391c0e38e430a8613152627a44d48b1d0f3e1dc44918bf91c3a220417f87950f260e4c2da837906ee3714732c52501962df2225c523089614ea731cbf1110537e619b8d8b1bf2041a730c4450d6938e670382ff0f4a0f741ed8a9313d226a44b18771124624ac5fc88ed1c3a22a46e48e5f1c72072272fc8391076344c7248e5597f6195a71cc963135227a4068831b040238e2703c94517e21dc454948259caa0cfc72a88251cc2398c703860f1cbd381e3ca83931a0e381c4334e639caa20947308e630c0e1e7c1b7871505fe1e543c983931a5617ac68383c710ce0ac443f837902861d3c28e84f70b65398e72a8e6106de1e541c98d0710ce2e244df4e6183fe082c73087950f260efc6678b39006a348c4bd4e6184161c541b787950f2617ac1e382b1151a1b643a54e398f2a1e4c1c985b501a20c644378b9911da31d42a186590cae38f40e384cb190120964128e39163939463458ac6904b2c7472a8e510c1e184c30a88251cbf1e543c983bf199e2ce442bc76112dd20964a2886b1c3a250c4408207040200ac17f8593104a0f6c4f489a90fda2c543ca83930632032c42b8e590fc520964a2886b1c3a250c440887705fe164c3ca839306320de406580d1029e20d44128107066d394672a87a1128a21ac4548e5107ba1e844a18881128a21dc17f879507260de472ec1a1066d39461ec85931caa1e844a28943110221ac70e82ff16e61e541c98d0706320de406580d1029e20dc4188839039239741df8ccf1ca2082c0ff80350d6a25ea72ec94711da27a43f485c90cb1396e4568dff0cb1396629186911085395e14286fa9cab375c51c4e538a3e158a728cb390f25387617f839701a60c626ebc95913be313a6a7c14b1bae353c70e8b049c9f06cc2114e4d8036005c0224e1d9c3a183c7224e4b863205bc1bc4e4595961d9c57b4e419b1631a242bc83310ae09ec1be80ad029d38de025849e9c1f1b343584e0b877e1e526f5c20b0d8e2d9e5b38d069baf052c6fd8d4f9912353a6e2c2c317d1353e4b589f3189e2a121bac0ad1c1505b62808d10829737140b68a6914ce052c5328dc114ae297452d85b70a42182c4918921119e2e242cd85990f4a1e841ba871511a6383c3788a628297295c52e8a5b0b6e14840a58a5f1a9e297452d860b1365353e4a288c10a761cbe22284e58db21aba0a5c3050c1626844ad89b30b6e14844a28943128e230442188cf11da14ec346868f0d16166c2cc865708aa052c2728dea82db37140b68ae514861cbc571834d174637645678ab11486375c56e834d0a420bfc3b88923168e14ec22287951a9e1ad26ebc34d0a4227f44ba89bd05fe082c363876f12462d1c5fc88d31c8e0c6c346868f01a6032c5998c810b7e274a2fec4450a7d05b66e2816d0bfa26344ea8a15149e) (q (ReplayFast.packedGroup 6 0x12c24d8437086a234a5f4c0ad01620df446982c11d2d001e6e085930296001c52183d9067e23764fe8975137a0bfc1cc88dd15c636ac49c893310d621fc5c4831906f21e8c3d28beb02de02b474481a517d136ae17f83990c62134c74185d702e605f41bc831910d6220a46ec9fd12ea0bfc1cc869511ba24cc43f8b8906f206943d248dd85fe0e6431884d31d0635dc2eb888302e60de22ebc5d70fd2237234acc79073237ac4fe897505fe18c46bb88830d2a05f446dcba306311a5626982ff0732175c46d88df11ba20c402f88a905421c2c433837d029e002400580b90d2a2102003cdc10b260bfc0a5839907b2001c51e89dd12ae3abc75687a5128a250c4358bf1177622043188d8f06f20ddc2da85cf028609bc1508803103e211c7588a4b1b563aae1a08a189b57160c2a8854d0ebe1d846d580c501be16b42d888f11d560c72758c34f1d621db2759c01911e13ac61508eb301ae0c740f68eb09d670024056831d1d631a941074ead8c1e28fc6df8eac9d5f255c4ee82ff0732392c75787a5128a250c4358bbb1102341c18c863106f20ddc14e81ed015a173c40188070fd2211c42e8837041e053c381807b04f53abe725899d13ba0bfc1cc86150c263abc49c893310d621fc5c4831906f20ddc3d180ad1b893abe3078a3f0c261854725899d12ae27741cc86310b9e39c43b88ead8ec2292a738c2ff124624845fc88811712341c1bb87a3054a39c2003c33f000d3aae28081ff0c9607f40478242902f006448d40078b260bfc1cc8e4b1d263a9449c893310d621fc5c48b731a0e22a418c837906ee30143d187a5040202b41618615029e20d441b881f10b6035c13d86f31086205c0038eab1d4d3a9672582ff073218c42e78e831d4a1e944a28943128e20ac435888111da2dcc18c8379015a22b43f08ead10053a963b5860f18423a94755c76113e93a9630a83991d0618c42e78e4b05fe3a943f48003007620dc19b814f10ea22041bc4e4b85fe0e647254e938b260bfc1cc8e93127224cc4358bf110fe2e245b98d0711520c641bc8377180a1e8c3d28201015a0b0c30a814f106a20dc40f885b01ae09ec3798843102e001c7538c7314193a4e2c982ff073218c42da85cf1d063a4c7558eae9d5b14c445a881f1d593aae7558ba513093abe3d289451286251c415886b110223b45b9831906f21f843f480ad0a6222d44108ead80fa06840cc80d70cba04a402585129d573a8475287711399392e6c78939126621ac43f8e4a9d53363c5898d869d4f184c30a82ff07323a9449c893310d621fc5c4831906f20ddc3d180c71b893a96309861505fe0e6431885cf1d061f844038b15120a3a943d18945128621ac440853106f13a9617f83990e320b0c1bb8711110621ac4c14e8385fe3a0a6fbcdf701ad3a8e4f889690b262ae41a687711d430bfc1cc892312422eec5fc8881171218c46c783790f4a173c30a85309c3f173c70f4e9f815614ac2b14e998fc23a6458a4e9d90762c540e48e9b8a1e197274cc6131a9e2fec2e78dff0cb93a5e376827a971f00a40138b8f024d3a5625a851c9d270bfc1cc8a0d13e2026404f8771124624a45fc8c35063203142aa844513da1b2c24f4e9190de20b40934e8f928a220c31885cf1b1e0f6c1ee82ff0732341c454853104021f84403837d162a2174309827b10021e82746cd0711523a2e1008b2c9d0f11842a6453185fe22a418c87e9015a20dc0a7400d801200342984e7b9746391a6e0c14b1b822b9c527833f1cf53a160ce86589cf7172c318893917e221ac4608a1513aa263417f83990ee2341c70e88a906322c0c10080cb0ec22b3428f8cbd108610c45998c81089e2aaa6e0c2ff02960e641ec8dc112ea27f473f8e7b00f61d84560851f0c463a1c3d24e7b9cfe290c2c98e85067e27f44ba82ff07323a2473d87a29d130bfc1cc82c315be0ddc369888310d6341c4c181ff0d622b72742ca430b263a12743c9451286210c5dd88810c620ddc2e985d50dda07cc150880710ba09ea742c9bd12ea27f419f8e8480b70bfc49c893310d6210c43f837906ee07cc379827b00b6081c0a780cb06393a1617f83991d022fac73dc945128621ac5dd88811c3a22a431883790ba639ec4188c809d030bfc1cc88051a2620dc74086310ba617546408e8391520a845bccb7910cd3a0617f8939126621ac43f8e7b06f139fe52182ff07322b8c1a68da5124624844408b8906ee1e8c374826f0e2a1bec5704dc185fe0e642e58631126621fc5c4837906ee1e8c3d282c31b820b1a73ec6f304f537062e5863112662e243d286130c2a1e8c1cc82ff10fe0ddc1618379127623b449c886b1182164c5e38b3d1b8227744ce8805162a20dc0a780d3063a14f40f68e669b830cfc6e04e5f81a60c726e0c8c1167a1e9430a87a3058630144358d071c3a22a410087611cbd0b1e30986150b9618c449c8bf1058e370452542c78b260b1a73dc2ff1c3a0c64065814e858f172c318893910d6230417f8399178e0b1c1a689cd141a2c544198b3d029e034c18e853d0402399a59ec52516790b1e2e58631127223045e3893b11da24cc5c48bf110d60bfc1cc87711a0e38744548319139a283410080cb058d2f863108be09cf313cc2b04e778e1e1c345964e5f936a27d41634e55869a0bfc1cc892312422eec5fc88810c62) (ReplayFast.packedGroup 6 0xbfc1ed83d91572092c2e58631126621fc5c4837906ee1e8c16387a487b728344e6898515c6292c1cc82ff1c7e2b5c6da860b0a6218c41ee83db127224cc49d886b111a2e244768b5f063222a410084c518511a560278991137a25d44fe8a43069a23742c986951562369473f83dd07b6395246ec90517d11a56299834d0b2623741ee8694858f0b0c16349919b7e2dfc0278991133a255c4ee83d90f4a2fac30a87711c960e644918bbb0c62173c7384991809e39144c883d90a623a8c5574e458b963aba4c8c04f1366182c71f89910ee225c44fc8ea09c7f0f64725853307b23a4a711c6b51aef24dc37f437183360cda126cafb0d162bb2027c04f128a2fc41268a4d13f62c02126c007009e39a41b88945069a35da027c007009e0934572404f809e26ca710c1b90b613716365804b1c45370e0c180bf01dd20967108770809f001c75d8825009d194e17f8652904b182c00388250c1e391430385e50b5a050c6df87711246220465983f6809f013c572824d000d206617f831906f20ddc06581a51b8909363e68a8a809f001c0278dc3049a29341b8c7cd147109361268ebf0f4a0dc475b8ad70b9a172440c424d9d7e3aec4fd824d1c4324ac47688ac9b87182c412cad90f9a2a22027c007104a013c4d94c758e2a2ffa40cc0d106961e941ed83dd0f420bfc6398e21124624ac5a38bf911da2dd418d88ad04160804735880700f21c5c71f88188ca70e5c6c1404f8b6a0bfc303804f149628f42d68143133a255c4ee86130c2a0f643d180771b86220a03bc37f06f20a7c1618e491629013e0278ebf0696194c0688077013228340958bf513f501de2c98076809f3afc2c9804f14221f344f44825800e26cc17f86150c26183c41289dd12ae26745258a3d1b7e1dc41ec8b1d1cca248c4908b4717f22c9c6fc8db91b16034463a8b15063607ac7334825904a3afc1a5859301a239ec03bcebb0c26185473583db00ed20964128ebf95761f345424825904a164c027cebb05fe27ec4908b2707b2013c75ec03b007a0cea027c34d13f6248c5fc8b75009d3ade3d283db07ba3adc75dce6916013ae6100831a9d6f0d2c0688e7b18e639ac49588ed1a9d321617f8397190939a63e68a9280ef03441a586130c2a0bfc6398e6b124601dc5fc8e69063539ee04f809b0132197c095882b11d539ae068834b05fe31cc710892312562d1c5fc882d16ea0c6c1008e6b007600e40934bff84de1bea126c7a507b60f741a68e211cf627ec491892b17f223b45ba824d13a21f344d44825813e026c506865f17fe27ea027c34d104a013a73dc34d0ee22d4470e4e21869a39ea003c0071d02388275ac39b05420dda758c3dd07b62c52747c50f08e61272740c75f14c1388e5fd84f3093938161828e049c43001c711894517e2299451a8e210ed9388e0038e2314d138a63d283db07ba1e3c32b8d4f0736133459a4e2394ba26cc49ec60f127938863658a549bd71be46eac4d50a3937064f18017003600644894da7907a066c0e4493d94b216563b38a608297353c6898e991072133471440078296001c2ca8a4f067e369c318893917e21dc47414595800e052c49e833f0b2935f62e58d7c8b2b001c0a58595127b290c520865187b214c22cac00705fe052c1cc8651159e0f646e0886710e221fc5c4893d06f21e942ca86309b830f645f483991a0e260c0ff8add0d621b3c56f4be9959e2b8c5f4839905fe18c43b88c47924624844408b8906f216543d2490595c62414438892d1c412416571890517d3388c49c49058732341c10081ff05fe0c644548ae31bd62b7456789fd12ea26f431884d30b8e201c42e8905188e2fa47468e2b0e21311e49186b30edd2fa64408be88ca3001c0a583d90a6225c44fc8ea10ee22b5c3288531188e24cc5c48c050ec22afa623c5310a663a92614c8ad1a9e196468981751ba9131675480c70c16353c32b8b150fc21f7c262852d0b31264656b8c7913f226e44b88ba31aee3a3a359c6c30d61194617f839907b214c44b889b913f22abc2e58631126621fc5c483770f461e945f582c30c2a3a02298c5bb0c1618c461487a48497172c318893912662fc45c48771188e1e92007c4ab1162017c4c8800e800f001c527833f1b82001c5278a15131a2b9c2c982ff02960e643598e4b0496219c4388b2710fe24f41bc83770c620a842e787e9106e0cdc0d0c1a10166053a125cabd1d5a2c0c7258a15131a0bfc1cc8d070632260c5788651127224cc49d8877114621fc47683791d62092c72e85309d6302b406b881b10620cdc0d0814e8ca30e6417f8319018a392c50a89d5131a18c42da85cf1a3215442aa8acd0b0611145198aab018e012c746852908e21944454880710ba341c10082ff06f20ddc298807b034a3a5c6874ead97463ab4757cc790c613ab61cc82ff063222a47258a15131a173c6bb88031106207c1bc8771155614c4056892b0342066406b882d1d13012c09446b39b82001c5738e890295092e2e781ff1556012c288865f02321acc222849f04960ce2359c6b315f13a2652784351d0738645814dab834e067409446519106228c61184990ca2158221acc790c62363c2da85cf17460e6455e82ff1aee220c50a89d5131a341c45483190402200c40380c5103e21742aa84450ee22aac49189290d9630d45f480d71d1a))) (q (q (ReplayFast.packedGroup 6 0xc400a801300223d444898c7312422e244d9860b1e7920663af897e8c8f0d8c77842bf92c23d5415f881912ba191c7a689868c8f3d5440c895d131e191c1ec8305129e252c3b8892312422fc44408b89164e1e8c4d98beb066e0cd46c581a90102217418283d91d6a00c400a8013002200cc195832d06a60e4c478837704623b2c13d48198c9e263c00a801300223d6c790891b07320f64182894f129600943b8892312422eec5fc8881171218c475a87a313662fac623865309a620642eb4f219eb60e644c783d9060a005400980111e4215ec2bf858512de25ac48680ff01a23c3a790c7d5131e0f647b08015002600441b08363121a3c8400a8013002223c47ad8305006a1d844b780ff0d5e0cdc4bd887517f2260a7b0cf210f113bc6018802f1de13d6e018802f067a0d041a18955130e215e2c28ef0857f3d544c7896107b20054009801112ee0afc4898f3f0c6224cc5c48c051eb6215c4c34f5b8c8e3d6a15fcf55131e25841ec8305129e252c01880150026009400880331e9a0cac196891b067a0e4c3b8892312422eec4408b89164e1e3c74b8eb506ee36245f583350b9e320415f8d1287ff0cac1ff832c9c8b0d0c722493f81fe24fc65c4f3d9e7a238a781c5211e053d6e3278c791eb53d7e3088e849ebb04142b14f5b92ee005400980111c8a18c449785b51a190e8e3f4888707453d664ac82f904cd3d5e32085aa9e0703447814f4d806200cc7a64f55802a004c008876311e93d4e42089209ea300c40198f4f877a0cb2323c33d0686191c4ae4f4d86ae0caa7a5c3a7071135461ee8d509e931f3c3ca4f4782fe05ec65842ed84760bb417047978f9e1e5a7a2c7e1162a3d0e1ef8d8b0f453cd64a7894b004a1e7c1648cc31e6a196279bc0150026004479b4f41851a1bea79fc015002600442da85cb1a1a24ba79ec5e50aa93cee19e894f12960054009802500220d4c1af8913121a1c3c0688c810636081471e88410d4214fa79cc53906351a765a388d30d3a14ea79bc71d11e93cd60ce8b349e6707742124f318daa23d2793c02f00663c9a797c1bb026d3cb6346868f16653abe2298b5d06361d547574f2b81221202794c70f0d1a1a3c5964f2785f209b2766cecd024d3a46748831a9977147c0688cbb19713c960a0813d035e078a791c09307e53c8600a801300223c7e36988f49e3b11542268b2c9e3721044994f198386196278bc5010b613c560d981e29e2715d42a84f1181d60ca21e2c3c3078a01b2615c7950f261ac40c98c2a918b147c06888c50a7d3c3e19b8b3f967e21d2786c38b055a0e42785c757062d3c260d981de9e0f27fc00c8017123911d646788d30b36167c21d86eb0c3a132423a4b2b840a2caa782c68f0602234a77fc03f0fc23bfa781c3990b822e5618c8b950a793c061aa8c16821f06d40874eff89e206ac58a4efd866e0b1419c4efb8a5211c42b24ef9818e0c0c18c4bd38aa2154c0c98bd29def1ab42704ef58d8e1dba779c0190036010a778c1dd02813bbe376837c8aaf00c401a8556988314646204eed855e1ac2775c46311993ba604f8099093e27b2773c61915853b9628d86889dc70bdc2114ee18a42166a76fc0bd01dd3b7617b874e98331f2c60c4edb81a231cc5a8cb5106313b660f6829d04f53b5e0f7820e9dab147c2b18ed399aa1dc2768c0d1024d3b2e44189451d953b3e0948ecd905e2342765c3770dd21e8a764cb9910bd3b1e0ee86829d8b147c51e4ec3887a119a760cebd16293afe2ed855090c303444304815902a189275ecdd710813aee22084ff08fd3ade34987e29d5f2e5429f4c4d81a23132756ce7504162802754cdd711a53a9e018803512d617bc2ab4ea58bbe1e4a751c03f0076159212ac2550573094415c82e49cbf0bfc1cb8e5e9d430754211493d97f613c424e4007800e10d449e87d314a53a5e2e88e93873a1e3a22dc45b1126200a6f4c8eb1986387c640493d886a29a452e893d1bd101de18283371bf2149405580b300ee2df273fc435000e294c3e68a669cf710fc738c4d708cd39ae6e185549c4316d46594435800e013c7108a4f086a2a5a734c6910e2110d621a87d3160510d61a68eaf15ce0d3472285bb086a3ab2422c8450d6a1ac439d8b0f08c939562228e4b8a4214ea71fc6910fc538860278b05000e320e3e68a9698db11c46d246958af21542298c5e50aa10dd61eb8b14809f001c027805b0fa62a2a0f9c1f31d2d016e02d804f000e1f4c51c405b8d2a0e6402782ff000e0dd41ec85310fa62a142e58631127224cc43b887f17120de43d28beb0f46069475e89e905fe24cc43f837705860de449c886b190602044028b1510ba20dc02d85251cce053c1008e5e97d3119435a4b13962618c2482c34b18d90dd634a8399009e0bfc299890517d2182c30a83d91c420cfc7258ea5127224cc435887f06320dd41bc4e218c1614cc1a58ea505fe0d2c754860b073224e44358c8313d226a47534be98a660f6429887a512862eec5f44da58a521582641c02900560c72614c6311906195a5f4c33f1d49264628f856088ef012c71b849d088e11da482c04f0fa6001a454c34b190a22a43f048dd8c1626fa34ac04f000e1a543e98a948d2b013c3e28006898b26ec2d843db89fe1302125ce210b55013e027869514960cfc12542c79c1e2bd2125cae30732) (ReplayFast.packedGroup 6 0x1e827a8c4d7097d3d360c281649e8b17bc5ea4f3f85560a4279ec45316c53cee1de86a69a5f0d0c17e8d2f0edd24c600889309e6f0dfc0f882349657183c32b445588aa11345954b2d8e3a1b02278c56509e2158a104c20904062cb279ac20506020c6a092c0ff02493cc6617853e9e4f147c790c0d111f53bc636f878896272c4c5af4eaf8e663d02753c8b51d17012c71b8961093523ee364845311f6257273bc5270c1215826f1c61f0f49348e0ea84249a1b17045b14cc788421d1420e4c518a4e31424aec20b12ba1d5c5ae444988921a343554c518c32158a61fc5190e91263e30c87a4930f149c304856292ff172c65e497b8a3e15924bbc5ab12df142437c419f833a067c3d2496b81a223124b3c6e906ed2596184852511a52586273851489d3197c274851292b3111c596495583720e424a7c04b10ea21e443d8b47186a20b445c8cbd1c6e04a472985b50a1a070c63e494b87660cb247fc5c10f1d231629085c10a79004600889648177032c05d482b8af2154a3fdcbeb1bf11b5e423820e8c8f0a34380457785be0fea245c28d07de0e42103c7c71d49052e1038e8a80b718842398560806b1a343f1402f835e0452012c7a517d6205200ac0d10a3e231418c886710de307c416848a80271f1c3c94011802a004c008805b005e261c0128da1123d00ce2908c770c32331a012c0130022005402d802f130e3d544c7814b125e009468640319196308c5dd88cf128a1e3c1c982be804b004c00880150066366448986470062160c486834112ee15dc4b7860f12ce0bf42da87fb11e2314401288eb1272251470f8d4f0f1e3014652839f1e690096025860f01fe253c4a58025105621dc4518c23024e335419c8efd1d1e158c77d80b104622c62018c0350062154a323c035006215fc2a9414b805e261c0a5897b006a00cc691414b8026004400a803300b600bc4c38d9912260bf40a588fd11fe2e6443887fb11e20cfc105831b01a225544b384530c8e25dc2e58cbd0ec2008a0a5c01300220054019805b005e261c6cc89130dae25541b1896712c2052c4ac46478b0a191a4b0c2fd129e252c012833f04161b245ae895d0d1e1a3406980cb1ced1b5e0098011002a00cc02d802f130e366448982fd068203444bf86d711e224544aec20b0d923aba36bc3610dae3c9a3fdc36102971b7c793402f80b600c4019802f12ba0e9c196402f9eaa263c02d80150026004401788f102961fea2abc7171a25052e00a80130022052c48f83ad0022004c00a86a7123d052e10586c706860bf41b7894f004a1dbc4918929124224b45fb8bf90fe22e24593870f06360c5c1d0870d0fc2320440188631062224c2a7814b01a2031c0a685570eaa1aac21784571b5235cc172454f87c20cdc0d487a482970d0c10582fd0d8e1dbc4918bf9062e0e8418d836f106225840a58475815a05320a5c3430ede248c387802505fa2fe418b83a1129e1c34401881f12422e2418d892b11da2c9c4a5847512ee153c06b80ab1dfa052a2a7cbf70a9d11d65fb84750a9f14dc34e447592aa253c01a8031002a004c0128011125e035c2c080b108ea238c2ed854e92c30d0c10582fd0d8e1dbc4918bf910331e3418b402f903225840178f3f12ed155e17e894b004a234c782868d166603dc06380ba805f3d544c7881912c2155c01787fb92f600d401986b4805f0d0c3b88921164e2e244948c3512462fe45a38bf712ce091c17e894f129600c401780250d8a1c3c61f896b0ba617542298f3b0fc2378c3fd8955009a07742be849f026e25bc5fd80f51a663bf458a4c3f86861dc44908b2705fa00bc00a8013002200cc2ba858112de243407f8339045e0be479882668aaf00540098011187e155c4864de3929e252c01285d301a23abc2298c81040a38f429f455785fa0d0c2da855712d61e3476d4cd587c203ec19b4c3f86be3bc2612c77119aa15924b0c8191eaa263c17c896112ee1f5c612496186860bf44a7894b004a1dc4491892112562eec5c48b2711da1e3c6c78d891a9e0e7c4b0897b0e1a3d12612cc2512c225ea612c0150026004438189171e6e3cc43a54961806a00cc443c6db0d6d206602d801500260044439891e8d4f1f343ca43a590be1d6c4698b9910e2248c29f831b0d4e1dca15fc60b0f4a166c1e98143071507ae1d287e9110d01de3e68c3e80b73d544b082bf103207ac4aa898f002a004c008891b123e3d44489834300b601dc4bb8bb303ba1f3c0098011002a3d44489834307b20c144a7894b006200bc0128337066a03d409b813906be259c2be88f112de314411882330a3e0414081877312422e2460f8c250f4e1584279847188e22c62612c0150026004430c8ea511c501de1ec894f129600943b88923124222045c48b27180a35443d18beb00ed016e0098011002a3d444898343131e0f641828031005e24bc6f1897700b60d7c5d9833701ea04f42bc8771184a25ba6f1c011002a004c49785811d4d07ae00a80130022246c48f81eb125e3c844bb85ef1a1907ae4c780110026005448f891b06923d4448983d9060a00cc0688bb3066a07ac4bd8e0f11e907ae0178033045e07ac18d8bf912461dcc36186c71eb107ae117894f129600bc012803303d60834105895905f2099c361877312ce248c2298b4717f214fc2a18e1d1c7a378a790c98f006a)) (q (ReplayFast.packedGroup 6 0x2866678a0f010e0214041858b1b820d0c4f582fd00c62484593892317f2029405180a111b207fc10589df04c608bc19a833907a603d420e8d6f026d27de4f980631242307c5c481e913fe183c7298c050666147c0f489ff0c1e018c4908c1f1712248c4c98097180a1e84469868b1ee91fbe04380850106162c6e08ccf141e0d0c3f7806312422c9c4918bf9010e0214041858b1b82333c50789eb014a028c05082fd11b207fc10589df04c608bc19a833907a603d420e813707263e8246cc2fd014a028c0508d2f06360e4c062841d19a204da3f7c1e913fe1fbc2bc89f70c1e333c50780631242307c4f78c6d0a66045c49588ed164e248c5fc8087010a020c2c58dc113d6264c04b894d06be277c10582fd1a5e0c6c0bd8e9f01ae206c40e8b3304620cd41ef83e11d391fbe6678a0f040633ba031c087010a020c2c58dc1199e283c63989db0eda162c6678a0f13d61a5c03186c30d8e277c1af8fa5194d162e6678a0f0b16248c7d8458b9f5e284c2c58faf142633243f78ccf141e27ac3b6892117123ebc5098f730b6a233c37c86fb11b23eac3d289b307a62c7c4f34f73919e2eec4f58faf142607a44ff878f0e061c34387839314163ecc490892b1f2a2e2459388ed1a9e3ed419e840b1f6e3dcc4f34fb783d227fc6c48993012e253474b8b1d060a32046c58d129f6b27ac0f489ff014a028c20e83d3180a33ba7d9cccf141e1db4664c6c319913dce1c48b1f11b21fbc37c48d9828607a44ff80850106021c2508f7311b22292656ccad0ed93ec67cb89ee9f5f27ac1de8d0b8d2e342c3cc441985fa10627d6c01f01dd33b667687a29f5707a44ff80850106021c303860b114a23642d64fa989a6133432f4e9b8c263a6a7d2cfa50455236625e88d89f4f1df42a64fa5814a028413681f704d52366041806111b20074147816491b3021403188d902c60a427d1c44109013e86062831901d6278a7cfca07014e0294381874d0d9a280a7cec01d02c93e6e3d28f99834e158a7cbc0a50142021404180870eda1dc436186c50d960cf450189df04da08841a18dc09f2b029c05280a3124624845dd8b890f1e0e4c3a784230e2a0f4c3d14f938a3e2d8a7c8c5d50f1d3e3e2e9844f0a75315662a859898f71a7422c41e998f607a45098c6b98d6281a7c6c0fd0c46158a73cc4f51cf12f8660f8b8917c13e2e10d832c9f0f25144608f8896d303c419641e996d207a27c1c4bd0b5507a63c985df03d13af63e6879298230d3c76d80d118212d4e3b68b530d553ae62f281e89c07058c1c74c2f985e1db26c2cbf917760e846c2831e9a13248c49088cf1712166437387a099d7037c2c74ce78a422d8a660c1630b611fde05380a50e061fda650cd0b0f25323e469887516892fce2938e03131d151e1808eb88407281c2a386cd0a8e1b0c10180f5014602840428083010e280c6848f8b0eda248c4908bf917121e945f98759066203fc4ed89eb027e04e41aa835f018a323c6e04bf38a8e1b0c501876d12422e246848f8b13de080c60f87a50f420b240d38993012e016c58a8993129a040c1998ebc8a8f27bc503820301ea151c3b889211712248c5a38559010e33045018d091f1632844f987a10e2a339c5f9847e99cf03d405180a1010a0194360854d08ce03fc01089db13d608fc1af813e994303d405180a10a3e114c6504cc1840603d42a3877112422e246608f8b0f421c546754cc1840603d42a3877112422e2405380a51982080c07a85470ee224840f48c1f0c1e157c4ff85db13e638447c14ca18a7e031409c8ca08a8f028c05085468407339c4f982030ab2028c05080831f1a3e1c3b84f8d8a3e248c4908b47183e158c7c585b51a123e26708853a99cf080c05380a51f1207a42ed89ff0c1e3e3c6438ce69f13080c50385591f163e342b185671f1e24846738b89164e1e947c48d679ace08bc2ae4f8f8ab23e243b84f8d814e029461189451981080e50386cd0d8627bc5038d091f161db467389211712307c77d85670ac6394c3aa852b13e61e9416482030daa277a101c76d12422e24684892317ee15344f784731406264c04b894d088a1aac10187df1a662c527c5c0a70146181c307868113fd3e2605180a101063e1e19e834913b63e1609f8141017a04527c1c51f014e028c05085610aca181c30780f513fe1a042da853b168e248c2a387709f0303ac2a84f7f8d561d5c18d4f7d87660e222aec7590ab939c65878e709ef7064462c801f01e13de61938f77875e0ec40364f758592183c5cb851f034e15842798c689ee716ec305859c9ee30a3439b86fa9edf0e2c1c88193055a01b2719c52d1c653db6393862f0a15373e3c985f5076a1e522d0c5a10b32068c0b98dce9ed71484588450f9c3e195c32c850f02ee2cd27b4c7cd1ecf0be43a94f658bb63c4a7b1c05f120e1c427b0c69f1e153c5e78b85ac9eb7276c00c801b002e24326d2c18f01dd10ae562833701fe28aa1e2c42b1b49004600883c49de700447794bc580222f12615c01118552f4e0088bd29c9b00447264c078022301a045c011011526be00889ae8113004404440438022010a046c011011901160088044808f00440234d2d802234b22fac0110be931960088c64989f004462743c180220f026d1c0111b452ce60088b3880db00440364f598326061c1c64f558c32) (ReplayFast.packedGroup 6 0x118c2a64ffd8e062a925fac35100961dd45fa812696db0d440258b6c9ff713e423f4ff98b023ebc2a84ff784461ad27bac62d1ee93fd61af81dd0275155e38c85569fe71b547b44ff181ce0ca22cfc5c10b3d3fbe3a282b49fdb0eec1dc806c9fd714842db8b7c9fd316b42d5815b1fcf12d40364891876a22427f2c349143d3c263448f090cfd3f8e3ca87930bee00427f0c213064d3f7e4918bbb07320bfc62386309fbb1c0c5614fdb8e560062145c28b00313f663a186829faf0e3c0db81669fab0eac1d4806c9fa70edc7e8c3b500d93f3e3818aca8fbb0c9c3ee832c9b9f1f2c6e74fcd8f462fac6344fcb82ce01b40db83b505060e227e4c33d065636fa7e3c7210e46005a7e2c6f90dfe0b643908eb29f872ba43638a469edf2bbc3638a4c806b00d47b74f79806a3de26e7c0351b9d004601a8010978b00d45e24c2b806a30aa5e9c03517a5301e01a8c06803300d400c4017806a005a00dc035003534b601a8d2c8beb00d42fa4c65806a3192627c035189d24c601a8930878300d41e04da3806a368a59cc0351671014601a805080db00d40364fc1854e0e8a7dfc51f1f7b3d4c3b84fbb806a179c2f1806c9f73062c788422b856608aa40bc0350036205a68ac0350c7e190468a4fb796fe263a7bbc0351eed3ed6073835506513ece3b68921183e2e5c49588ed1712248c5dd8b4717e2183c28f85cb194a2d8c29e865919861e943c784d102320b241538e989d6700d400d8eb28cab06fc32a4fb188ce15527d7c0350bda17c40364fab8bc616c27d2c6ff0df20b641484fa3806a006400b801b11dd3e863d886f89f3f0b5c1484f97806a17a400887949f2b064419447c9806a1f246274ef186c21f4c77844b9804212e41494f75806a12d403685e11ee705542d64ca1836a32827b6c47d0a323db224bc6c508a6125a79fc2870df53cde3eb8d3e9e070774343485590aa320223ac59f0b32069423a4ef38d162c4276dc3ed07d6370275cc2f7084d3a7601a8edd0be939fe01a874b0e920bdc28d85f507821e6a726c1bb018538b63a48e1189ee3752703c3d9060a0cea6fec109011136a60038a509adf0aa417d4d0b8cde1d3a681c8d319f7250c3d34cef85660e22446cb89111a1e943d08599059213bc6344ce98e06298a668c30514a1333e26c84c0999329dc1058a36997706ec1f94caf8b6616ac0c38164994f019c3024ca18182059263fc035002e3bca635cd7d156217045674b2f8a4608145974c5389be1812600c18f07a12cfe16b86fa942f2cfc5a24a13806a006400d8017123d283e16e80a7806a029a505c34f1db5013e187804e94070bf450145ff806a060c03645fb8bf601a42ff495d8d922572104c02b041111560158454809f1e740274a0785fe3c0a501c341197527fe04d8cfa93df25f4716443b887637f24e3c509138d27ae3658da893c71d7470c41f3854207ca4efc2d51c0d1fbe27f8fa28cc307e479f410f8182043a2c5c03518a5080e01a8019002e006c49341e9806a3002053c0191c9902962e58bc0810f2aec5828b971595021641788c681071a447464035806a27ba032c5cb1c2232f2030c0c50a8500d64f58061006a280c05380a50db21f4c3a9406180c2162c509406180c21984507406193be278c79d8a17141e07a44ff87ef010a020c0438a131f2e24845c48a071416344403080650f42181c30585ab1149019638a8f9e80c307a4030806519de18142a28202940f00d45018d03140d27de3c78659054e27ce0cf850e93cf182c2dd865693bf283c187858b142619845098035140607a405380a50f9a1d4c36d8e7f179a279a330c7ef088a19845bb85b519de3ae43b889f312462d1c65e458b8b161f0463549db86860c624c9c0c70635162e0f489ff141e285c7cb89211712264c01a8a03014e02942c5874c93271c546528cee929b34442d547f7926e0e223f7c7ef006a1abc50147ef806a280c2c5c6cd140d10d6068834106310ae607580fb86b20caa051c7d31c1902860fc8226806b028401a8c7f142d028605080a2819b03ac19640a3942600d43fb8a1681431a5c650409785fa0ce2031c0fb025100d66678a0f19d2018c49487f112462fe404380850106162c6e08ccf141e025c4a680a113b60d3c3f789df041600d43aa875916a60c5c18d8ce3054e134421780cd00be201c44a886508ae012c15c8da8806b021c04280830b1637043f789df041607a44ff806312462eec5fb8993012e25340518a131b1e1c3c3868f05100600d418187e3089227ba01ac94d012e333c5078087010a020c2c58dc103d227fc05089db069e018c4918bbb0146284c3878d8f0fde277c38688031e0a082c5fc89930636234c0638034814727ac04380850106162c6e081e90f3a1fbc21a80a313cd23661d687988fdf07a44ff8ccf141e018c4908b890fde236405089db12462fe404380850106162c6e0834f190a354417f8247164e22044c9809707b226cc58e83371b72182c6c58b150fda20cc42681a11e6d23660f489ff0c2626ca3f7c9e70fde284c50386d5195d1fbe4f580a3875a342a050c9eb010e0214041858b1b821fbc4fb82fd13e6045c031892b11da24845938b8912462fe45fb8ccf141e07a44ff8993012e25341a18d8901420d7c4ef820b0636034c065853711a6375c411883b020e072477e8bfd1629))))) (q (q (q (ReplayFast.packedGroup 6 0x433c23590b70f060ff416f82d1129a403c8714783a1ae433c23590b707fa024c16f82db05a243942a48782a0fb07fc83e50e5a16e438e2a890e1a18e40b286fc6c3211d43763458a7aa1b7401c579494d8126253286cc43d08fd1e0e1e984450d8643243a7908b0f061014194909f0daa420c3b68921171226dc3d2907d03fe098c028857920c1435e1fa90cf9e2e40b40db90930c7e1ed43d6862b2192346c86750d386b20ca2864c4db0a39424e73d85aa88d711ac1e5909320961e4c3d690c9214a1f341fd506b95e22bfc345906aa1273c5c23590c921ae434c1e590a521660f4c22286c30dbe1b4c234846d003601ac2d58509044e181c3bb874f21260bea86bd0d307a61b0c84a83cb0b5543566d9891ea1a70f2c8528b21219d432623583cb07a60b7c1f782d10b6216ac1c18799219143465838a92a19342cc361874f0eee4252862c9b70f4a25145f8876f210511ae1e590a51e2e431486883fd07964294590846b219216ba868c3cb214a0ff41e58b2108d64264867c01b002e43366d98a12932f1c0c479446b8036005c4cb846aa1973d343cc50c98f5a1e4a862c3cb218a16c2863c0bf20bd431604790c0a13f26dc003909f14a1430e3d683f4a18311a4236801f132d42ce26d846ca163136c3a7506980d201ac1e64f179e2e42dc00c90b321622cfc83450b18d5a42c2834cf17216e006416882df20d200843bb90bca17f085c15a50bd8e9e136c2335069a16640b41c187991e2e34442d590b700320fbc1f283d30d862a543039068a17725145f8908ca173273c5f1c9b717c642aa859cf17216e006485986ad03d2006416b81fc8ad315a423f50b7837e06dc2d650b583b601b2836c70315e523e666c906d0f4a23e44a2507fa0fe2bea859cb3f011e008400e902d02ca01a423350b185b642be14481fca15b0fbc1f88018a1573f943b750a9800e423453e4b3f85be2cfa853c7d70e9d42960df81b70b5d428e04890a181260ff284fc04f14fe41e653b870314f5417e0c181649e2f024483c809307fa41e40498091003a18fc59185ab1e2e12b40b28067052a417a60ac2ff1829417e010905f08cd3cc6798876ca13b147c5608ac91c8a296284dca710a3e29ba828d0511565426631f85aea12b181c847507981263c5c1c3907920bf1ab436d86cd20bd41e678b83830f3200841e984450d8641e4369846700d6135c26d8d05164216ac303909503fe425e4db909719b223e647c86ab15d142562d586d30a12181c68286df1e2e0e0c3cc83d30d864254849cd992125425e4a287a4a12323e48488ae8a12b1b4c36f809307a61b0c17d874f0f0a0c9c849c9b70f4a251447c8ae915ee424666c907b8d561c0c531820b149141e678b83830f320f4c361907b20f2181c2808d05211f26dc82b9082a11b36fc3b7508b8816101c3a7508986aa3c4283cc02120f216aa843cae9210b1c0c548508395f64206576907f8e062c0283eccd915d22d4c57a507b80422c8483cc4ad08cd41de3df867ea0eb371c3ba507396062c1455e905b15cd41c63b68af4a0d741ac534506f8126417a4dbc9b7160941b65a98af0a0d72c0c5278af104162d4a834c9b70f4a25145f8876d139d419e17d90658fb21d3a831cb051596183c5725053a0a62b0a830cadf0c1e2b1266cccd915d1417e12181fca0bb2b34573897f1579416e2e58b62a0b32b243078ae2a0af30e43d250558d7607f2829c60f15b941462e58adca09f0c9c196835901e141363458b52a09716bc1c18798a09321d4491876d145e1064564504789b6119281fc15b031e0e3a81dc191032616d400b801b207640fc4778771060a248c4908bbb164e18c4493891306520d547ad904307b2411680687630b15410e00b801b168a410a81dc01b002e06440c9903f0ee2061c0348035207640341f48202a077019c0c98187071e0a4c034803507a624845c4801700361e8c3d287150c0e1be425f903b0bc2247281dc06702d601a400d801711aa222c1b7815b0b5a2ce42f38035142624bc1e9903b0c1e410e47a90418ece400281fc33d06860ca4489503b8f4a25144a1894717e22eec476903aa07b056c3b0836f0b5a181c313863d0ae215ac00b8f07102e40fc1c58799207a284a81fc01700820e4c7bb818b031e37042a8813905fa24bc5058f5aa07b403400b88d5111605ac1e987a5128a250c4a38bf1177623b481d892f0aa203a40768f5b18e6370281dc5cb0ee21e3c32b8343099a3f0281cc06d206f12d437c40c1836a030408a503595ee1704569503380d201ac1e74f038fae3c0a1bac3d506e940c61108353065d403600c900c9dcb1f5c772502f85f21b541354b2f88a62fdc5a3870516ba2cf42a18b2f0a7540b678b8d110b61236e2aa80c511b540ae3a78749059a0aa436d82fa9ce339c437c5029997a14ec2908abea04f01b47f8cfed1fe1409614286fe861b0c34420502384421b4435850218af23e0280fc579105603ac2a884df1a5a004480ec21d065d406e0868c7e905703ac4154df5828e37d280cc7b91fc53f767ee8ac6a02f20c40a6501588c21aba077c553133e03ba809cabb1ab33564559501187261a9a807c6690cce1d3a806c01700362462805c50d0ea140264238802a00f1c0c57450058e4a1f043db5003897a3e92800c01b002e006401149618936258424f4fff80da) (q (ReplayFast.packedGroup 6 0x6ec63f446ba076284a1fcc40509be11ac35683f9167e1ed44e38d9d0d9e1b745f485db0a9644524e3c791138e06fc00d4d9d880a44442ed8d9ca153151462c4d9d8f6a11ac356840507a61b0c62c854b07ea0ffc36d8007215229d454089211712301453c876714e11ed61fc846b080a1ed436c8d9c8f6b168c3da86f89b3b0fe420287911b3a433e2ed8c589b3b10141fc87910eca2cfc2da86c32222152c2a285e51f76433c88c8cbb07da36747d084bb1db63e8c00b8a130732246c824cbbf0ed932ee1e986c307e632ec82481b10272098409d511987f22cfc20285b507a61b0c029871f0df21bec25d82a921921d3c3e0904906ce32ec09e50cf880a0fe43c891111f76152c23583f90d5a1c7c37d90b7855a0cb23c8c01f097a42da1fcd119219e10141fc8790a23718a433286631a36006a3c8c1bf07ea428c1fe864b05be0b4433190a687f311ac1fc90cf037e101435686390c4e006c86482d705a2446c59c82b50f22346a88dd0cf0c4e446488d846b223e1b6c889511f880a11ac1fc846109be433c3138605032606440df863900360b7c86491190d5a0cbc84583f4a23b1784036511987f2433c0df862b0f5a18fc00d90a1a192346a1fcd0cf037e101488885db22320fe43b090a087f3446420291110bb6433c0df90a12232446c20291110bb617942a5846b219e1ab431c90c9037e1b6c1fc83ff2225446e366846aa23310148888fbb0bb6433c31f90c90f6a1eb40df8edd1a360fca880cabb0a3e2b2a867c4052202433a875c8c117e243aa88bc19103260cb2867d0cf080a44442a5846b0bb61ab436d86cd222b444c1ff83f4a227001c53c50f594e203fc50e50cf880a11ac88890f30bca3eec2a585e70bb61ab42da86c30db61b3436c90f521921d1c04984f707e616cc0b283ff003a0a6415a839315ea36fc8678af6a1eb3eec88983eb21f643d2889d0f307e60b7c16887ab0e9d444662c8404989f2fc483a8a928813102420586868f7b1ef46275103985a32f2867c78f21be24e2235c405219e440c0df85a308d643fc587910f8a12006a6cec2851b3a0062824ca9514d644343c790f717764124532510d8732294a882cdc71525437e5f8876f15e9433e20290ef0bb6441486781bf21be4282885cfed0651437e3b090cf0c0e441420290ef0bca0f4c86f43f987f21f6468dc2df1a35433e88290cf21e60ff2867c4050126344486790fea2131f4c76e51078ae632842d95105880a43bc2f285db220618fc864863f0f6a1eb40df8d1b1b67284c00d8019002e36ca881c40521fe440600f843f216d43fe20290fd89be119a87dc7c10e563b7287cd08321ef1db44918bbb0f1e2a5287ad0f31a22005c85b50f3812206dc68885b2a1df1014876c4df08d94286850864aa1d71db455c8cbd1591433e00f90b79e2e16ca7cfcabb15963e4c5804f17830e06dc0b2440587a61b0c78b84051f3e43bc3568b3f219e118485b90ed21e6416c04690eaa1e73fa42d6828707061bec39f82b4a1db1ecc7f482870f621bea867d0cf037e10148778b3f21da3c5c1e986c321861be4284801b21d71b6487550ed8f6643b2878cf77065943be7cf84051cf616c41c386fea1db3c5c2028f9f16963e0c1f489269f3f42dc2028b3f1f3e0ff2875c01721cd3e7e85b8405167e3c5c7cf89c70f5a1ed431586fb21920a44154874e9f3f2cfc2d68d9f02ca019c7cf86fb0e3e0ff26cfcd9f002d34568618d1508c9412e1a48a289e4734745768a650d562fdc8244d1d96a62a3268ac06b1f4911ae16f86f8880b3c5c20286ad1e4611ac68e8d150f261e641da83b7075a01b426b904b0f5a0fea68acf17080a11ac1e986c31a2a118481690e902c61ecc36c90e79232181c8754d15880a1b6478b84050d5a11ac68e8f2307a61b0c68a90e721d2181c82d878321da117c2d883870706056c03682f7056943b648d9057123143ae3d28c39123543a65a587830b55439e3618d151e460fea68ac3e91a29347604982d705a2344466085b101160e0c0ad845f1a39416e00b850119813456791844507de439c31f862b0c76345400d801714264004783892f0a3e416a873c3ef1e462d2c3c18b210405435e53c82ff07323b2a235c4050db2435c79183fd0126344423584050d5a0f4c2d585b1218e0ffc30386c30db61b3485dcaf915ea42ec3d250e5865e431c2d850d788d6101478b90d708c640b43d887b30f5616ac68884f70f060564871cedd00d9435e3d990cf8b56430e26b843f08c942e67f6832c88d711ac1fa50a594fa299417f83789a3b0ad40364953971e254a235c46b0f6a3c8c31f862b21921eb468e5097a13629c465c8a1c9e47024468890a496eb001c54048f996ea257a235c5ad0b5606dc7918d10880b3c5c1e986c308d642dc202902d02c60e0c0ad87990f0616ac47c83e507d22f8c84a90c31993192c4d7850909f6117403687771db92f8e31c8cc891f311ac2028f17205a058c3c185ab0c0e0e0c3cc815b070e42dc1e98445219e0fec2bb809305a2022c22e806d056a435c32588f90ebe07fc361909691f307fc30386c311f2181c361900f0daa2f8a47cc8f921052f8e1148f8117c642e458050d78c4e43243b09064a19f0fbc5908cc8a18718a4664c01b21991e0e688843f011910163c187990f26101473d90c30b5525366648a508f07) (ReplayFast.packedGroup 6 0x3fe41b65169897618a42d55167958a0b0665c8a2a852b3d5c14a427b86fa0de4160827a9eaf19040488f570b5a135c688871f1ca10a5612e82950c563bbc2d5515b802e05648a4806c9ddf18ac3df915d16331c7c3db493596e6256a14ad15b052a2c8c86485310d5a1c7c89b86fb126a16b43d4874f20560bdc1788290926b1c7c37d913722ca459c60347af830a24d214ac53122b61b6c02986cd205a431c2a886ad04ba0a5431d863f0b1e43243d487af01821d3c7778b1905e2162a777cc0705d6428258cc18503020cb41ebc367026d0a5636d86cd205a050c35684450d8616ac688915d0eca024c27187c104860a546038165003a02a414c8fef07262a4c3b689231252220461a8ee91dde1d645438529152229e41bc837d07aa0f5c13c896313522c62777ca7911020c145488eef11a5459e8a490a0a2cb019c0ac808b0521458e45689fca2c32b042e58aac852b3444049806702b20a540fe8782a2bf107c211835f1a8d4576688913f0c7e1eda8adc5310d9a430c23285ab0b6201a426d863f21421cb43d4874f05e22a3a8accf3102fa2d8a7a9cf530ed92d465a8876ea2af2b3455e8ccd146502f605e8042a2ab0db44a451538b962b7a8a8c3530655453e8a684b5226e1bec140912ea29b1be416c86fea2972c7453b4db78e6e36da428cacb1576299c4288a30a2931cdc8a3c2810df545160af8088a287087419351418652096c196513f8a06344289ac00714d543f686f89448a6343f429850bf81da03947f6806d217e0222298c531226a43cc034806b09ae443c2d889bb003a3e9289ec9b314f144ee1cc837ca16b3b7485a51398aa244b425d9137225e0a042c5513785161bea728c15502be39440365135a22a14c2899cdc71c4944c654b8a87194a2a2a897c06d0522038c045512d8b5625442d851159cf61b84849c71d0df1394672b80889a5703944934cd1a18e0cb262bc2fd19a125460dc90c68a63445462b90930c0e39443618e7b08ce11a42d880690f3231940a189bb072634ac05f853112a21b542b5876892a3254419e8a97137e25144a18bf111021dd41fb8a7ca2571ca417890a6a253420c86291290b0236b2894d0c51b5a3e046df51159ca244548875127868e2922892ca91151a1c0c57b512395d2447e8368af6a22b1b0c4db8607222a423a862d0c5222b445488dc3d914fd44561ec9078805f05044a8802f0279273e4db89cf165329fc5808acb14620c141ec876d1b5a2ca45a249cf939e1db46d68923125224844958881186a2e24593882d1dd2254c83c830507b20fdc58e8e050a9e3ad45f5839d1b1600ec59a510f9cf6119c26f85aaa1ff082c5334c578bca315a877c2f10e9d36ce31f86411b65428600b8164a10b0fe454a4e639cc61db2791caed15662b0c8288f929ca31d8c73d846708d21b8403484db09be3eac5908f570b56059400b872d05de33263d4874e880b082c82643f9a10a2a3212ec25d0db20fe412e8f23080a43bc7dd854b0bb62f8c72880210dbe1d7485083fb07523324114907d86ae0ca2664c40521de3eec1fc825d1e462f8c728843f087a1d742ed90a107f61d842f38021003e332483e50a18eee428285dc6290a153c8e12e840509be271e36c846684bb271c1fc8be31ca2097435684051e462ce41da90bb1b462d541fd50bb85ae0b4415a4f2384ba1ab41fc89c717c6394421e843f080a137c79185e100da446c83ec5b3070e0e0c15a874722293c8e12e86cd080a137c1fc89c7087e10f45f18e5108c23c8c36d86ad07a61b0c302815b032216cc878860721753c8e1f790ff003613ec28c85b3030e18125f1c43f0dfe2cfc58783870b6606fc887425d938e10fc1fc840521de3eec88c89c721de10147dd85450a96179c2ed843d087e008400f83f9088a1b0c728825d223e1b8417a8f230ed23eec1d483e50bca2f8c2d9838720fa0ad2890c34314bd3c8e20290ef1f76271c22283f9087e10f42ed85e70a9615142f28e5104ba3c8a88fc40521de179422283f9138e10fc21e85db0bce152c2a28fbb1ca2097401083d30d861b5479183e507520bdc00d87270ece26dc84a908f0b66142c1c3850d056a07fc114908321121db44948c35223e4134829511f94922a9471b8a2c9e471f6485083fa84bb007c1e986c307de0fa43b290ff0036078c08a874709f61d8c2d986e119b20e1c1c182b503fe097410e81391e45446614386fea22b3fbc15a8d1b0e7e4446285801aa1ff0fbc1f8801b0c7e1cac28549c7880a137c4e390f38db6119a728c1bf21e536767288ac2938f101488885e50bb6271c7dd829b0a960fe426f85b507a61b0c87f86ad0d9a43c46ce83a905ee0ad41438af915ea43de846892312422eec5c48af70f461e945f5878f14c20e8457990f70c2a2b7a87bc7091e571c644f74d9d880a44442f290ff0d9a176c4e390a90fb242843b48d9d1e560fea850c0932141410e4798b531235043e08785729b3b0fec0dd81bf0ae5271e87f86db07f21014854911107e243fc02985db07d2179c0f1854b09be1ab48788367028244142f28fbb138e2a4a5f4cacb14ce106451849c78d860fe48468921164e0fbc36682430d5a0fa420285b521ee0e4c5f487b321921d1c27b89c705692fa61f883e907de0f4c3d587b1205607f41c78163011a244c17e90431219271e1c385b28f6b))) (q (ReplayFast.packedGroup 6 0xc8c7c0825d0aa2443c73d875d01da316c233806b0496192c04985090dbe1ddc3bf90bd1a920bea191c3cb004615fc75f80ed04ba463c14a825f1cf6119c887824b00d6136c31483230dbe1f441138d991e110c8e00c828907120e9c3e88f0884bf1ab4231877f1ef1008e14a8853079611140118549064639ec233910f198201ac26d890d04be410c86a824b10a646743b1858f0d72192c049906520ce084c07d5065874e4222821c24b10161d8c8ce864a84bf1b0c370908719b2097c0ff82132085097e37086070d860cac8a880fb067a097c2c7863b20ca26dc38a8e252105421e68288f4921b0f2c01182950a920c8c887846709b601ac73d824b10a61114361918f121a1b5488a9087044e252419683a706d9421e3148019233244ac0ff908307f22bbc8268afc921b0f2c14a80230a920c8c2ba8e7b232e1da2191c6ad08c643c2011c29510a60f2c2a88f81018a008c36686d5222a1b543618767046f420c11b8a4d15962aa48d08a30846f08dc3818a29154229148d08ac2846f2a945638a2d23422922011c3cb0aa2039447a8295079609744298f810aa203b407280230646243426b85ab1f56351c02886e10496136c10982371a0a2c84284908711ca0c9c12f9064a10f2bdc1d39086921b3ddc036838905060a1c86a43238d5a118c6038f7707120a0c47a40238796154407280ed018a3e0414a825d0d86467c19186d51cf6119c887824b2306136c8c9891b122a24344788023234303fc5fa51938c52464c00c874505e23c22191c551233e03947c08e7b0dc20144887824b0c5223d411bc21300320a2411b82ef07120c8c131519f81ca03b42318f7700da0e2414186cd11e90f2e62c83caa33b15ac2d5519b865a04d419351998c5219a416751978c5616aa1e5c3cb08d146562e58ab6a327006411e82890d720b828c4c3a721090b3e00c90af13ae0b3c3a74f239e462bba1e5c6ad1c1e0f2a857d0af00310f2e14a825d07961ab4232806919822a3c5b4c3a71e022da283bc62b20ed459638f90388797135c1e58f770d5a0e241c590f102c617fc14382830f050a5614a916522c2271c73d84df0efa44b68968550a30f1dfc8c382b30651461e3bf832aa2f344b48168d1122db0244863516588d2458636c8294a2a738dc55a5069a2c22b2a71bd15315ed14c6196832706ba03c214ac2950a62179462c45318a621b3471b829509be14c435686c30db631642a585db20d229f400390b9152541a62da85db20d242e4889510d9ebe143a86bcf33152938de57a825d052a14c471b8c591f76152c26f85b50d5a1b0c36d876d20d2248c5dd90d7221a337457b510d85ee1f04211841f056a42e486790e183a20daa86bc7c11dba1edc27d90c8a19f1cb438f872b00320a62834ca950eda248c5dd8cdd065a3cce3c78f2ba21a29aa71bd0cf052934565428f93150d0a5629886cd052a325e6d18a8e8a23181c4d94295852a14c43618d1522ca1b3436d8c9715ea111479990e115f2444c8108dad14f22bdc5798aa3148e2b7c515876d07b20c14491892912422eec4408c3517122c9c74b8eb51c6e2c742a78beb0a223caa799caf920d23ccc57a506995ea2be4834918f211a2fc453c8af715e629841ec90d6a0d32be46d6876d12422c9c53c8ac51456334607f8e04992f14c436d86cd052a1ab43618cd115ea41a48618c9721fb291c89e834721f941a622290c323062c0c8bc8b7499a314c436684450d8633448c64f338eda24845c4916c99a31b0c29886cd052a2bd423284db22ca0974668903323122a3a668c6c3052a14c436686db15f2119426d916504ba33443eb8d9b0c0e18a48c382f1214e1c54712833d1e6636b2668c46521861ab4361906919a145e65828abd15ce172c3b68923168e2eec2a191790f1d46463a38424a31f16047c0518da0e2248c5a38af7158a2ad44bf8adea3172bf45638ae112fe2ada052caf7156a029456f51898fae366c303862915f22bd43eb918705e2429c20f8715067a38928c3c019002e23d28c2c92319a52e0e3b68b831c6d43868708f64a307189c2d550e5963a29aa668d0e5067a1dbc4908b89137e181c66885aea2f30e4c8bac0c50659459668a9164a2db418489e516581223444125514f8eda248489ccb89227944be53f8a750b9629ba839cdc920e5416682c8b02a12f24845c48c1f1366425a6e4cdc91579345614a85310d5a09743668d1508c625dc8b6914f22ea1bec89b91650b5a44bc4bb864b22ea1bec2b59138a25f1f5c89751758e46162a8a7d16d0a6234544bb82950d5a453c8649178a2db14c468a897708c60a5436686db0d5a09748b990c922ea45b472885ad230318f43b4516da2e6023c121824b0d861c5439f873b0dee46042d686070366108c2128fed067a001c8b68a7ca2eb1b6c366808f048645cc12586c30fb245dc38a86f7230216b431e9174a303057c0fe8088a2f345e48bfc7d922ed44be8978edd055a0bdc8bec66f084544be148912f05e2403c2a8514f92ee45e437d913722ca16b48bd8551229e080a8bdc6690cce45da8b2d165180e0a0485051798e46080a8bbd02b0df545d6898894517e241c28b9c62d0b5a39440d6873b0e7a1a1268ad0c31a2a1be437f872104960a2a4bbc4bb12ed45c614082e985d20ad24b7c4bb12dd45be53a860f14e145b67128af8a2d7) (q (ReplayFast.packedGroup 6 0x6c173c2e7152e43f454942e78db61b3417884230e76423a11bc2371952029421f85b102b608dc173890d10a608b412584450d861aec36a87991b9e2c94664c09321792c960ad83ad1e2a0e4c029801f01e6006c31c858701823c2409c9105164a2bb45538ab914962b245328f27145d2c963b68923168e2a3482689d714a6082c6088a1893af295c1058a3c921b1e6422e8fd08d7708dc4868799046d0b9e22f8b24846f029421f85b102b608b411b863b0c56092c31f801b21921d8c17342e981fe025a173c2e9088a1b0c1738af720da3c8a173c2e90e5a1174370806d05ce3322174c45f00da1cb41758cc8859f09fc1744237814a10fc116824b0b62097416789d70d9a08dc8c4843f0b620e4c36a86cd0e8a1cec0ad8607088a1b0c35d806b07a241ac3eb8f092102425235dc43f0b620e141258fd50fb218a435d801a846f275c36a86cd0e8a056c010801f04ba1b0c83f8389046e01ac22e822716d2421211bc06d08da0aac13f801b21e218e406280eb046d41fe858806b08ba41fc049908300a6181c8468921183e42f43eb86270cd219c41b38f85150e2a146668a1ea17b1d9c32550b1804208a4303844500da0a6c15a827f0036138c31c8629212a26dc841876d125224845f88c3517123ba43d082c9216243544c08afd154a2b8438d89091bd142c63b6892117121e844918bbb15d62b0c69990bc93af056c12e89d7070a448c3a2873b0042111436184610db635a400d908f84820b824ebc9d7224533a652f8ce914cd32de13f82590569275e22286c30d5a118422f8d6900da006c13f8fee859f029421f822d0b62056c125825d059e275c8c48cb6a10f0d1c51c4f1f80360bec6604cb7871232dc2b8c2cd0ae132de0108cb70525275e4eb86d5014a10fc2d8824b045a0b3c0ad825d0d863c7c843801b0e52423c03584db21de0f42847c9d7014a10fc12586c30b62056c11682cf0daa097478f908700361ca41c2806d05621aee35d82e0a10f0e4c30384450c5226dc84790811e113c7e01082291e3e01b426d907f0e521d3c1668388a0ff00846b04f1f996e0bac2b882b4996f006c66082a90711275e4eb80a5087e16c4125822d059e056c30386c30dc226dc8418f1f003643241778cb70e9d40f638190509e3f11146b48cc108ba0bd40364cc189f614243a749d7814a10fc2d8824b059e181c314801b014a10fc11685b102b6097436186e105de15c41c49083136e2a3c83f84db1fa915c613f82d9216201b2167c15b0c0e007c22286c30d5a118436686db08be014c0368d69003609fc17582b507263ddc1d480f3232643243258f150e9e15ac2b881390e2a0b3c8998a92935f44cc57a422d849625dc8a6801a814b0294646822d014a1b643699122923733a452f422d814a08b42d584d7138d08b612e8295207a029436c82951cf6330478f40a584ba0a5405289d7207a181c01186c3045a26bc87984d7198216c448d8913070a0d0c37e87150e3e389448c503d9a0a16a4191422d814a08b414a825d1aa626bc87984d7210d3f168b2903919ca40324d7c22d0dc21b6c35689d7014a08b414a802304ba1b0c4d78fc5051e358c0fe4fc592ee40f43038fc50b520e2a7e2ccc104961be47e2891b1226246438a823ca07b1c7c32090af226e23d24d7c9d7014a0a5412e910d22ee135c2d490c3064645dc2d48391135e0a1c0de808900da063c06149afa2ee16a44bb8391050e0a3437b806d20b60eac81e818f135e45ec2a851778b620e1437f510d92ee0a5438f862b0df6432414390390f520eac8bb50af8c82058c245905a93af029414a8fe9050e16b40b085ab097608b412e838916960acc47a89cb13ae0062234c2fb0e9d029611680a5215e11a46328a8ea1ff33643b68929124224ac61a8b8911da3ba457487a116a61c0c164870f0f1a00ac4e48ac7154a443457050af814a08b4891507fa14e32de38a8cb6a0df2a3483f907512462fdc66c8a8d20f6410c3554fc9951a2bdc3818f089eaf1cb43e090ee814b08b464b80a4859f466458140a5845a1ab487f86db1eae0a54011825d0d8641bc0b685b104960294141838907521da48c1863921921f6416740a582b605b42228c071ad242bc6b180a515e935a631c8629231902966b483930ed23f248c180a4a33329a455e8a3305fa282a7abc2951eae41bc31f862b0f52465e86482cea0df16ac88a8d11050641ba8c9c6270ed144562d585ad09ae056c03650ff845a0a54874816d210f330447a4b25964a01b2116c22d0d9a415636a9114847b0d34712422d852a008c36186cd0daa39ec233902d198201ac1169087047a1e641c29054847b1b3414a910f1cf6092c36180230daa33043b1908708ce01ac116823d0c52138c30384c3088a26dc847908114c628244e4898115fa3c241f083df07420e7c59a5081a1021db46df8923125238945dd8c351dd243541f090bca1ab41343819042a17b1c644bc89c114be2b744008aee9e132bec5758a631e122922843c445080908f6857823d0031419e14181fc880b246c48988f311e2101448b425984b20b8247ec8fd17321c0c8c55043a1fe2932784c20b1a5d30ce61989689abb1f5c6cd490d875a2a3a1e5c0c51e610c8e147839080470a5412e83cb0046137c2a58fbb04bf3ddc6ae90f08047008c3be80230ec2008c14a83cb04be) (ReplayFast.packedGroup 6 0x97411b8a8e8533313c49c42378fae0bdc7ea8423083e07741b5402380461d7401181b3014a137c36c89c7003e39ec2ed85e51f76179c12e85b3046e0a640b28091011e432439c910922490a6689287d305ee3f54211841f06c6351a11bc0230db239ec0d985b3014a137c4e38fbb04ba2c3c598914d0e421cfc156801b035a08dc54740238046029433285e51f76152c2f381b30b6a0974361896f003e008421f85b30dc232dc0b2808f035a36cc14c8d1d043a4544196839321f1347666c86e105ea11143618d390792420c15a81ff1a3934e637082f50d861f0469c84229e2b3d3456e4db38e3e2c3a65bc25d0366008c05284df0cca3b0c4b7843f18b63eec37082f50b6617942da86c32232058400d872d196e34e61c9906c98b71cac3db87430a1525be05284df0cca119a202c72b0b15008e05285db0bca3eec2f385450366137c12e840512de3b0c011843f0b66441c88c86e102c2421417a8fd522be0e243a1873b182709fc8884023880a06cc052854509be25bc2f28fbb04ba1b0c14a802321e600d40b185a718264464141838907263f547e4496f880a02942ed85e51f7615140d984df04ba1ab436d8461052a25bc2d9816302c2304c14181fd0f0a090c3ec8093232d304e02380430ae525be2d38034880b02942f286650bb63eec2a585b50d8610144b786e1224a10fc5878b3122321c5415682ab18b60cbc19e83591ffa416460990aa98b73f6482c876d182724845c4913092df101405285e50cca137c12e84450d860a5401190f320de3eec143896e880b02942f286650bb63eec0d985b504ba11143618405087e16cc3708c13136e2bdc841876d12422e24574870315c22b1c307906b1809304e17b8b3119ee0ab48af44058cca02947dd84df04ba11143618295004643cc7ea8c1307160e240b182830809304e7ea82871aa608a43c24665814a17947dd84df0b6a097436186ad0db6118414a80230cca1e1457b838907261e3c49c8bf120ea2bd24b7cfbb0dfe169c786478585ee3f5415a466588c23eec26f8283006a058c47a45718db211b2173cfd507190a5e6098cbc846f108c3c2841c836708dc3ae8761014a08dc36c84df08da176c2f28fbb0a961b7c2d2825d036600d48c3909e8367029411b86d909be11b42ed8fbb138e1b4c2d1825d161e2cc44b78cf70e7e0ab432581b308462a3a11bc0a5046e316c26f846d0d9a325a11bc0a509be316c23685710cca413431d82371e46029426f8c5b0c0a064c0c6806700421694303825d0d861b6c366838b052e0b9a332c0a509be316c2b88664935f2324799466588da111436186cd231915c662d80a509be11b411b8d39014a199433184df0bc201b4175874f0e5218ac3618f15014a137c2f0806d046e34e417586650cc61d3c16c86ad056a1b6c39487150c56181c3618571075e26bc57c4c5ba09a02942f29073046e11842ed85e709be097462d863f1b6643247ab908498b711843039123210a1b5484f8fed164a422462d507384ba02942d284df006941b68418bbf8eda2efc57b506b936e2bdc84190ff2091413611b8021014a168c26f84450d862c3c598896f229a1c5469c8f23003641348358fa500ce0ab43028cf70f2941ae32086070b6a0a1c59c90730f4243ac4a2504d846e02942d1914d12de006c32085e516623eec15582a9055a0a1c2a581b3161e1c5430385b504ba1b0c67b871d08463f64197833d1ffb2a5c7128af49fb32a54799893912662fc45c4876d0f422c0a11bc0a50b4a137c12e803505290296052843f046e16aa7e8d0531e9b1c0c5704f278afe1a02791c6390c7a006a69cc6290c5a006a4ddcffd154123f68ca8ae08f0f0e9c1ab8389059a107a35dcaa514922b1c5318ab71e4e28b22b8c6ad08be3f54167806c898b0bc42114237814a10fc2b882370da6007c12e8a8f0db21f4c35d846d00d213123bfc70314ed1aee89687870b621ebc4dd4571846e323411b86d9014a10fc11686d3224a15c411b86d30db2029421f822d0d761b7c010846d00d6089c22286c31b321d8457b8cd915d223f483d46bb814a10fc2d8815b08ba08dc116825d0d761b4c36c91248d7701b43e98fd505ee1dfc20f4571846e1f443c980a5046e15c421f862d0db21aec86085b08d7715fc8964571814a18b4314801b046e1f4421f85b102b615c412e875d229a1b4c36c8cd90c4e1b7c3038021088a1b0c35d866f1a7211b403582271e46077c7a6835d129203144db8a85150e147c29f88bd1712307c42087a50666394a7a6c3d107113c8e3e882f103ba36643a78715136e1e844a288c12122214269cc7d1088a117403682eb04fe1d3c38a8f1f03be463c57b89b7212234e278fcfd507111aee21f85b102b618b4314801b0fa21b6435d90b30efa1a2235dc7d10da61b7c010857f08ba1a2403682410e8e1cf469b4237814a10fc11b85aa8d033f643404237814a10fc00f82370d7616c412590ca9e2b181c57a914f15f135a61ec8a788d771aec315863f2192029421f824b003608b47ab908519931b3454746bb84ba029411b843f049608b42d8801f1e9a26ec0c086bb1ad2019c03486c308da449436a89b71e2a1f646648f1e9e2b181c8944d698c0e2c9666386c3067a43144db46bb88c2008400f843f0b6226ec03382970302092c7a68607088a1b0c36686db1ad2)))) (q (q (ReplayFast.packedGroup 6 0xdbc4fb86290c5a28144e28af715462bcc55a8ac520e2162c28f892312420adc5f08b4717762e2460f8f8f0f421e9472981a70aae206c62d81170b223286658878f02f602ac06a4c5b958a147c8b34c13881208dc36d8af5014a1b0c3038c1315ee1db44918921125628144e2897d148e2a8c5798a61158a2eec5c488ed0f421e9416483d318b62b7c400846d032e15342aa864b151e163c09a84fb0a0204c42708fd5198d316e2ed854d0aaa1604627c0c5234228aa609caf50eda248c4908b4717762e2460f87a10f4a2bcc57b8aa3156a298456282c90e2e147c7298f8f034e304c2c8c5d50b21304e658878f01a60e7c4f74409846e181c36d80a50d86189c31c863d0812304c57a882b0c4e181c3b68923124224ac5f88bbb171220b447687a10f4a0b24627871715ee291c5518adf1456330c70f8351009636ac2c84c4f8c4e181c8b189c913022bf45528ae108da15ac2a64c138d86029436d82370c0e189c31c863d08120c3c1b78af513ef1db4491892b17e22eec476916312fa2bdc5518ab515be330c71b8e3b13e73f043c7440995ea102450289c512fa2bdc5238aa315e6298456f858b069a0adc3b98e25124624844958bbb171223b440087a508da069c2a685550af203145fa8a2a892b0e7c3c7446d8f4a1e8416485b51f761e3c32c829b13e5102657a876d124624844958bbb171223b43d087a522c60b245308409138a25f457b8ab515be200471b8e8488131e943d082c922c627244c08afd154a2adc57085cb13ed08de57c8495046e1b6c052840908da25264a488458a9a1554075858e88db2bd43618af70eda248c490892b17762e2460f88ed140a27144be8a4715e629848308ac515be0d345ef87a107a61c6440081a71ebe158c2da8a8f0eb215342aa88db0b1e04d41c98131198d102611b80a5108a102400e81631696039423685e3044643c2204c9490b5a16ac2aa86b50446086c20485fe92933fdc7dd484595ea08dc24a86db014a1b0c4a485ad108a304a4a4d08d12422e2456f8d8915ee248c5dd8a611b1e2bcc49588ed0b6a3eec6a7829b0e12252487b48458af215342da884498271b0c8468af712462eec052836b1b86351c2aa85b51f761e3c14d8393151e43dc1e98cc6964b16b41c6856d85663eea24ac237014a176c2a685750ed108de54782370db61b0c5928af915ea1db449588ed105a24845c489290fe2248c5dd8b47061e0dbc57b8a05138a25f45238aa315e62ad456f8e37068e36243c78d4f0e123f040bd81770a7a150c32f85230a4a12540958a2b1e0207fc12882310ad92c9657c8af50d8608dc36d80a516492ca625b808c964b454c42249cf896e006a4e3c06b194d25261ef89ee908b1ad4846893712462eec57b878f07260a9c1c483d321ed19d6698902a88db16cc26c8f77052b0e2c1c782d7052508de14a8b4b0db61b0c547846d1aba146c2d6815b00da08dc1118b6888db2a3c14a8b4b0db6029436191830b5a056c23686b515ea2be42d6816102b6460c3eb908d12422e2433a83d307ca1e8c38a858b0a3212b48714675926e07fc1c483931a5e29822c8c70b13dd15c65f089ee88db1ad4111821b00da102625888f4859f0acc1e842958bba178403686db0d862a3c14a823704463de47808b690b1a058c67a8f0d0533146420442378fae08dc1e983e507ce2bd457c8dbf0ede24845c487a30e2a3b7428c858a852b1b6c05285dd1faa178403686b50432088c49b8237071e0f940b185a711ea110c23c81b284bb0acc1c6422986ae2522052c0230da6008c3b180a48367006c0b085b2814b02940d985e509be0a6423641b3804606cc052825d053208a414a905509be10fc2d981871942007c0b28767035a050c22286c308da15142a585db136e1b54029909f210a04e47f68b2520a6273c3868b2884530a6473d8571036616cc0b08023014a137c14c8ec30bb609747dd854b04be16d422286c320aa1b548878021045216447ea82f7059e006c393850b0a1a1d0c21181c321061db449588ed0cbe2b7486a8ae08b232a4c54690d5152115c614c90ed01490a663668022825b2ad47c98ac481e71cb43db4023814a137c011846d014a137c011857101e602942da802305321d943de867481e71da405284df0d5a04b48b0843f0532007c2f581b30b6605946d181ad1942177c21e8023220e164442280f30db60f5a4b7c3d9152d0f5e02983d6908b00448cd4675888a1b0c4b74299825a458421f81b305321d942d9801f014a061c0b281ad0046137c30285b504ba111436187bf0f6e1cfc4b78425067a2bd4562910315690a660969161087e06cc2d9801f014a061c0b281ad0046137c302806d087a1ab42da825d088a1b0c36d8675108a2c3c598873d0e7e0ab4343842312de137c0c386050b6a15f47bd8299152919d62d9818702ca023c04887390cea1da24b7cd15152519d626f81870c0a01b465085b50ae619d4339857d1dba1d3c7bd8a9505620a6619682991e65199633d8422825b008c0d980a509be097436c86db025a430c2328021087a00d462d8241030e058400d806d0e5a0bac69b412d8d5a008c0d980a509be430c232801f087a16cc0c3816100da04b433283b50f2a1d0c39d8c131fdd04b635690f11ef203c409a812d0ae61da2332c023014a137c86181b30b66061c302806d0db6) (q (ReplayFast.packedGroup 6 0x2eec65685b5169616b42d5907b11e5341611b831515de417c3039071014a1b0c3b68923177641b4828878f072632b47f48d05051e0a34479903b02c6181425a85b29a0b41cc701860511e612d46824cad80d60a1c656506d92462eec5778f93164a41c41438cad0b6a2d2c2d6916911e605848364cad8f1e2a341c987851c06084447943158c0e41c482f86c3062a41ac1438af70eda248c5dd8cad0b6a2d2c2d685ab11ea41ee0b084bb20d932b6035878f151e0e4c3c28e03042223d218ac6c3195a1db44918bf7168e2eec5518ab515ee38dc229878f0a76150c1c980c50a6e07fc18a832d14c141d649785cb123940ee0c8815b0b6612ec726891f011240ea726ccc71c9a005a839c15b03260e3a838c4bd08da316c0d9506f9f2a01b2656c0a50c0e417c3618b25156a2a8c57b84531f260a1c17a8b31195a2d2c47a82110f0a2a3a656c28716621db44918b470b6a14ec3aa8caca0db316c00c4cad995a0ad470181ff042230f448a4f938a363e4a5e7c3af05ea0a1c10e82b4916f058c6638bcf072218f41468016838b017c3f088b7162a144c0e2506b9f763fa282fc2370dc1416e2da8fbb0f1e0a1c1c983889ae316b47c18d710aaa394482f4eb3802e3aca82ac0110f31413674b8dde9ffb22cc2894fdb817e0cb27eccf77058b0e2c1c4815b1f890aee73987a305760b141274fc9814a3e4a7e2c28700d93e4e25a8f918bba13827accb391fd13d3625a84e09e070e847c84ec3855602824f9c5cb198638a44f94e858baa3d1c3c741df835a06040ef4ddb8a3601b26b8c0e50aa931d61a48a1a846f325c11b4b0d97f22c324cacbf1073231d22d2c34314a9104e1a18a56846f2be457a8023132a169435a8223046e086c36d86c30ed23e9425e84b500da29e420988f1060a0f640ac80e10eda030c49080f502162c9c6d6833688270d1c7d284b500da12f453c876f12422c9c47a8e0502b203842094d1d81da34726b1c1590b59265611b85a50db61b0c4ca8b0114ca29f417f839907b2358c63a4b0d961a2d7a6b1ca4b067e437a63ac883128a0ddc63a87a2932b08dc2d286db00461b0c4ca4bbf87320bfc1bb4b29869a0d4450d4995a11a24845c48a79163a1c544ca45a595f22bdc11b86db0d862bd42d2876c8ceb0d1c51b45a597e229e4579830507b23b2c4908b89060a291c1a38b27124622041ec8eb5073a28144e2897d15e61c24182854f163a155c64044059f7616b21c1c405046e029435a8383043619d41f783e907e2169482d8b4a8b4b16941014675814a1ad41c1821b0446101411b8b291eee0e9c33a874309c22efc3d485ac977f3ddc25683a70436058c0b08385177d19d611b8d63072219d426a85b09ac7058c0b083850b4a2efe36d824104061cb404582e109621d1c77b4b29852a0e240b1815b05261694036808b0962110c3b284848707029435a84050db608dc49b8b29044a2efc1c18b218f822a3a1c1c225126e358c1f783e907062c8417d90990e5613dc3a74d6383ee0e440ad8161059e358c00c863f08d1358e39682f105c12efe6b18d7096531b6c49b82370566086470185a507122c861f783f10b1516965948b20880b08dc05286c30d6a10143e085a50446086c6ed83930b6a2efc5494ddb852a058c2d387650f560e2414980930116121422145a58f821efc36d89370b4a3eec5ac8d638f560e222d2c6db05661eac3fb44f98e561d3a234c72b0f6d101605286b50db608dc27c8223043611a47bb83a709ba19d42d283ef07e20bec202874e8b4b0e442d281610f6e1cb42024469852a056c2d2806d09ba358c1f783e90f6211a26b1c3890f6e1cb414944f98db608dc49b8d6309f208947dd8d7103262d6403683e909ba0e447ab85a502c23f6c3db4d71871e0e240ad83ef07d242b403682fb0e56145c3a744f98db624dc11b82af056608644e38e030fee0fbc1f888f500361cac25b874f09f2376a6b1c6db126e304c15782b307120fbc1f88bd90b1534e604883fa97bf41845ef4237992e08da69bcf77071534767dd855499df16b42d5815b096201b2663c16316963c341c585b31f76304c0c9840989b2181211ec3a91ac6419a11bcaf9046e316c2368409047a460440b425d926e0974112423d881208dc36d80a50d8608f435a8223043646043038c5b08da006c00b90e707a61db44908b891f8a056c1d8838a92070d54813423d98b611b44c58b310df61bfc38a85a9047a06fc1c8423d8c0e006400b8dc1047a23c2204c40915e9205e00b8816881308dc05286c308121ad4111821b0eda248c490892b17762e24476890315ed102611b8c5b08da1b6c05286c30eda102435a4cb78df6329e1438b2598263fa2204c9370df61bfc38a8cb507a612d449b858b02c210242d68b251eb2181262dc7231e81240e7f48c130b6a11b434b878f054e0e4c627890302c216cc1c5838f096a0f9c37b851d22fd313e59f8d709207304c7dd85b50dc6006c00b8f072076235401b8d4f1b12181481c84c30e2a1c443d1890307be344a609c5dd223927de2be8f028b2333bc112446d89761c8437c440982c209747ba423795f208dc36d80a50d861024609846d15e913161f284c488db181c2c88a05138a25f457b8a4715462b143b68923124224ac5dd8b8911da27dc56f846d108927de2ed918f189e15522c8c30f0c0e) (ReplayFast.packedGroup 6 0x248c5dd90d6a0071c7c37d82ad16a9042e00d810a89d703ec130c71f1e7d011607d80450e3e02943708d1d04c21f041c3916506a634740358bcf043a0ee42758baf065e03ac0f04d1d80ce3472130c0fb04c23f6e035916484c301b438f82611a570ab437d4261843a395c37c832d097a34aa085c017124d011613080fb0e3e042c54787c10dc20be43a7804500d22c8c28e4045808a45921c3c3ed0c821eda022c71f1cae087417a846d0df61be48a482ad097a01147ed80170c8216b212dc7b3070e16b2085c0fb02161ee446f410b84c203ec3708d630326096a021c10b0085358e4e3916484c303ec38f862b0f7e26543db846d167e1bec80183e91fda1984370832704c2358a801c7bf0e3e18ac3b287b71f422cfc37d84bd070e16b48018a84870f39441c383f2a00716d460982ad05560c9c196833d018a2df428f8a8688ab032c22a4fe78f9e3a927e4c2d503f609127cbcb1d14e1237e7cb87928bb3017c46f85d88deb0d0c37a4fc7851e07f27d8c0b101ad37563a78dd50df93e4e1a48a32861b320471e830d166503ee07d8af89ee719cc8068919051a380a791c2cd0e9d393e0df8e4e9e0f0b5c1c54e9385fe2102721c3a91faa304c6cb4e3b85e21c8c6854d6385f226546b18481195a07a40ed88f500d9369625684e09b3f006c7834d719faa0f942114c9797ee2fe472188d291eb0d4c10e8262916f2ce42d1911881f7325c07d4647814a17942d685ab0f323e0c3c98555096a1cec2ff8e51076a431a18ac1ad214108de04f809b0cbd03ee07d8237224503ee57a86c318720c5407d913c89d7176c2a6855501da01b46b882f5201d0c563618c3915ee13ac18a80fb20be1b0c3d087a50e2a0f4c3b689231776416c0118647151e0be46cf854d0b1e0d7c7ea841d02621552323c7a10e2a1e941e98bbb20b6272c45b88f5097a3e0c3238f229b3f12d47d584e10dfa0e143a1915e89d70c5407d905f0d8630e42ed8023132a1e843d2871507a615342758a8e92133f5416244eb85f21f5c7ea84230cfa42d218acaf50dc603ec11b86c3062a28144be8aa315d22ad457b8a610eda248c4948921177630d45c4870f1e061e843d282c90e1a3204484871b09e613ac24b49f3862614fa18acaf7062a03ec11b905f0d8627cc50289c512fa2a8c55a8a790eda248c490892b17762e24476870f0f421e941e982c9151e0f746b18e3715be143c3c749f3861e1b0c4bc8a0113822a84559876d124624844958bf117762e2447687a507a62a346b18add1c7627ca6b1c99519213456387904c9a0b17547494c9185f20d4c3eb8fed083d265628d8fc8862b417c5e780fb0d861db44908b890f421e9438a83d31fb201a481c421182362a1207dc0fb15e9073e2a1853b01a6324207dc23715d2447c10880a50c0e073c07d8af6839f3eec20285ab096a17fc2aa40fb8d861db418a80fb039d244e2e58ab4839f29e453082ff07b2265207dc211062a181c82f80fb1226073c2d685ab02b23f9a0e7cd050c0e2b7c0e785cb20ea19cc2d685ab150a06dc0d684b51fda23920e7c923177634143c7839311ea073c7b9867388da19cc00c4913a0be0c5410889231776341430385b512261e3c1c98d15096a01b412dc19104b6445a68ac5b3017e450212dc25b0651341601090029227248c5dd85b50f1e417c1c988f50426445c0e7c213209d03ee05286071f26304c0368d630c0e304c7c180a51f2601b448988f501f61cec39e867f0d0a07642c640fb88da084c89b81cf0d02163407380fa988b345454184531509244e6098f83230645a42d68f75030a060424088c9924e080c339c723226d12063eb8bae84232bdc30383150902029482f86730b5a232410880bf0aa908462d68f8305ea019c03580a502ca23d472881b7035a084439d83c9084a0d7c6d28554919316ac25d85ad1f060bd4033806b1ae21c8c37b8555214242fc54746738c0e0c54240905f0d8616d4339876d12462eec53c863114c11e4653a863114b919ce2da86c3043a1db44918bbb19ba22fc2da823711920bd466e8673097a1e4467b85b322be2a3a464c06b0bb62eac7c19173218e3ec2240c3150c0e120457b86c320be1db44908b8912462eec4e38f83119223d42d6815f1f8e451c6cf48c985ea395c108871507261e3c58e912e8ce7087466e821101160112240c481062a417c33980670c0e244c2d6916902be232485049138c0e3e0c17a89130fae23d472b846d0e7a1c8c34281d50031244e1e48211124d23267e391468423084414282b48ce7181c547821d05ea019c03583530fae3fb4656903b22e20cbc6cf80f089030c5482f86c30b6a341457b88c90b6a0bd430386c31e661e3c3eb83930eda248c4908b89090212f43c8846d229a108c0ea801a890316d479982f50902075433d906d214e244c3908723003112065a382f50b6a3ccc3eb878f072640ec3038423084e0f4c12d87a322e20ff48518715188a120485386730ae62b14839cab514c231dc515506d83aa19ec7e390a6a0770d7c0ee8426922723bc31889129a0b1b0c464905f15ee087417a8cdd20760ad4140846d1a0a006a81dc21d05ea181c66e82b5050a0a040228fdb0b6612ec00b8d05951e32b63eb81d5175d0116044808d00820114131835304050c56303823720be1b0c838831515de3414835876d1246))) (q (q (ReplayFast.packedGroup 6 0x454c1ff430d95ee18ac31d86410c7e181c3b6892312562eec476830d0f5a21143a28fbb0bc60bdc1dc851d056a433c3a747ad862a0ffc2da85550a9a163c09a813101d20f3e212842105ee0f3a1ffc78f20be20742868f56862b0fac2c5430d8c5618ec4a4876d12462eec6e38f3318ae16d43c688db14a504b6022802301f604b46548b5516720acc35a412d808a1b6c01180fb0d8604b43b28b210f6e1cf4396873f0e3e1cac35a830d15ee1edc395871f0e5a0c543c88c13151e0ffc1598ea08f2316b43428409835a0604850431583fe1db44918bbb151e1e44204839307760c843c784250b6a0c542d644098846107c1aa8d470b5a16cc0c684088f231db44918bf91776315c6df8adf0f221e3c18b85cb14ad1e461c98c5f10390c365ec8af70d6a1d143b6892317761e443d685ad0aaa15348638dc3035a0c323d6c5b50bce178c66e87ad18bf108c870841e97b3176c5d585550d0a26be0d690c68f231db44918bf9177607fc3a28c571b7e3ccc2da8555018a0c6c530474584463eec422412d95ee03ec0228023164213ac3c88765025a2a3c1f683eb07fe366c2d5851b0a321d121ffcc130bc2177417b8bd90f5904b63c880fb16421d941e980450db61b0c2c389af151e0fb41f58c5f0b5a16ac86389cf07fe088c10d812d20ea056400b84ad00d904b6187876d12462eec3c7812d07260cf41944c5f861e1db44918bbb0b6a271c3c78393025a0cf46d68329204e431c619c4d90b6504b63b6892317761e3c1538921164e2b145028b4718662ad40968a791e8e13441828337168a200c40f8ca0935f1b0c3b286db00461db44918ca3135e36fc62f912f161a298262fc76d158a0fac1f6892317762d1c029878f103a1cac62f85aa935f2eec6e389af1e65328e3b6892317762d1c02985b5138e1e3c79983ed07d62b1440e872b0d6a089400e8f170b66317e27b874f211610347c29072903b37041cc8fa28f232c8401185330e86176c2f38fbb0bc62bdc07d804500461d9436d86c30eda248c4958bbb17f223b45028ff70b6a1e3c1c984eb05361e4479982f707da0fac62b8dbf158a1eb449a90fb0a1a13dc35a905f0cbe16cc0ff8611038605dc78b842701520dac08b81c9107620743f080d70e12317c53144eb8e3e13aa590cb2101f526be8978b0d14ae172c52e47438b5a15540db90c689d72cfc37d844d8cc21ad2186c1350849011657a8ae9194603ec2758765008a0c346d18af30c561f0436189af0b6a357439e851b0a320e1c3db85ab07d61d12186c4eb1b4613ac07d830d19461d940228af30dc21b0c08d8e37135d0c362758da319461b0c07d876d124624843b2804519b20c347e7870314fe1d0c55d430d97762d1c50489c913022adc5638afd15c22cbc8c58a7b0e1a147c2268e970d3a1c3c185830c9947328c5744cab87a61eda651c0fb09d61f046448af70e0601145794c45869a260a323c019003623ca275c64709d603ec5accca916720ed45aa4b2f91fa2bf24d7c70315762aa42298f9e91931cb42c5464781f6191c3b284eb19121b0c0228cd9195216d459c829b183a2c1c62b8ae90eda248c5fc8935156a3efc4fa89b5158e29645978a9a8f670244049872b07e61eda3d6d0a1003632aa3a2c9cf09811d0e28f8ca28c8f03ec3dc84eb808a4212235c1db0d090f261af842484b3272c0454045808a416c07d871f008a1f041c3846b014a32ec12c825b0c5603ec3e0871f0dc2311417c874e84b71ecc2d6425981f61f0465d871f0bb6179c62290e2808b13ac07d8259008a1904315863f19761c7c370851d0e9e0bbc101404581f6096465d871f08d6011436186470f6e2cfc7d086fb160e12f412d876f0b6a413212cc46b014a011407d871f0f721d0c27583c90dc2232431f86410f5a19cc4d7822d1e9a080c045825900da038c2aa42598e8a2d641408258935f190431f8fbb0b4636dc08548c989d61d0c23580a501f61c7c4d78f830b5a3d3446449af81f61ee454a86c3008a13ac2da89ae96b30a047f748c99ca21ece863855484c3098483544eb88d603ec2758fbb1fd242bc1168b230c822322235c04501f61c7c36186e108d61ecc3e082f90e9e32ec6228ea51cc62d62622cc450c7e147265dc0691fb5311638f87b71f4211b474a4b598e3e1f041c3862b17b21edc62b83d307d63b6c37d8fa314260e6413783768f6703ec3d988b7a006413a3d9c0fb0e3e1ecc23586e1008a1b0c3b68923177622dc5ac863f0c822bdc3398f330b6a08b4493801705de1d3c6ea851d050201a48b24b598e3e1d942c387b71f421bec59f84b5097a096c2da8d63032232ea45bc6c301f61c7c3d987650c5626543db8fa10df62cfc25e825b0b6a311454647b388d6011407d86c30f721efc3b6892317762bdc7998e37150908b625e822c88d71b8407d871f08d61f0417c83e90e9e1edc31f862b1d2a1be2235c0fb0e3e11ac3dc87b30f6e22dc65447b3a0061ecc7ac446b808a03ec38f8b5908d6272c3db863f0c82316c085446b87de0fc433982610f6611b48b2846b1fd12d6638f87bf04c21eac4e58b590df60a347f4863f0c8242bc00d892696b31c7c4e58b5907120a3483d863f0c82042a83dc71f139641c46638926a0db0fbc1f88202a0bf195c3c8505b81f61c7c1f484eb0df2459425a83ab0589413e59c8ca8a09b) (ReplayFast.packedGroup 6 0x2b1428f875d15f229e4704913ca09f1b643e9874899bb2d1c5dd88d319ba08a281bce0913653f2e3eb82f10e461d2a614c1dd0b0a3e12501cfcb185218b43038a8f206e2ad45628a79073232345018a2a991b02840ee83630b0a1b7c0298f848af70d842bd8ef098533f2c6468f9f158a2ad456f8a790eaa181c71b8af7185218c449c8aa31182308c4bf84870ac1413635886610df532365478ac5156a29e456f8c8d206f1f2457b4c7798ee28ca646c51f1919407e65c8a32a007005c00d9002922b005c00d80191229400e00c892e9f97005457a4fb580a209b27bdc0d30b9a14f27a8c0d30a79200638c880082d300740b44a1785fa285a5b6c6cb16d93c6e327804e9db70eec7da4c1d86b2407a2cfc5210b3d02ee18180ba8f971f2c60e85f50f2538a64568e28838b22b40e2450f915a143a2bdc7d70af539360b18e4c82d33f2c0b44e9d9db60282721c7d71c852d9604e8b6497eb1b2c5fa4d0b8fae3a72338c6711a1538ee3388e3a8f0f0f943c3478580d61e1212fc06b04bd3a962a591789cff1f5c73f40bb8a4a02ea12cc73704b123d617988f49abf0bfc89d4547869a151a18ac7c1062915a618790d08a0b14142b444b9812612e264cc54b1ef510fe21f8f50991b0bfc2e58f1b0c6106660cc814e967302b413d4015802a1f1475280150f8a081c64685e916721e541588c378ea621a428e488f9062053a098cd5f155900563b08015040e2a3c44783570262028461b8fed0bba400a61bc3270652088c0788c368c0b14ac64c453184361ac2098c207002a2a3c44783570eba04c42988605204f137c357488f951e081c2c98c57111e193c050902714fe26245088abb1596299c518834101fe1d74582911b1c0a285c43a8395072e2d1c63b8851099e1762813cac514f2081c050875d15f2315c55a8a6114560e641ec8a1781a20d0450b488f98ae005434b875d14f22ad48a98adf158a2be4307888ea0073e842d54fef9a221aba1b2c58506c93f6e2c2835d0f1135de35786b1218635da1b2c3650f113f3e0ff832e9f471abc35890c30446086c7d24fa1a1861aba7cac6b10d5e430c706d14d0cc21bfa0f2c1950362079200ac01515ed02863ea85851c190056050833d156a2a3c1ab836106c61d8462b8f2114ee2b0c52f8a29154203fc1cc80149e432b145308a47145635e455140a1814229e26bcc51f129f0d2c79040a181422a3a2bdc2f904d609b40fb822b1af2109a050c0a1040e1f443c4857b0eba161402882db148e2ad45748aa315f21b241ec8453129d0b6e17c826b04da07dc12282dd05b61d4433e842499430d0450f40a18eba02845474b4f856601b22c4c5cb1509028656f80a10ec2081c3e9813114f22ad457c8ae922a629848898ac505fe147c17c869d0e96250c38a8ca482631f4c10383570ec21e242d685ab0b1204c47f684b509aa12b43a4875305a61ce2078c0bf030603c2098c3290262431c0db8420814302843e98a8e84531d645a7832881432a3c050835706c2444a050c20701420be465040a1a226081c05085310c0a136426e85b30e921d4c16987390122431c0b2801d0451028610380a105f20d84650cca1032606342134ca18c0a26be26e87528143444c103835701421e22298c3bb1f2902863b08357138e16d42c4902700d2136481b8fa50dfe1c5400e80a10a620e4c53c8af718c62be2103c0230eba081a46fc01f194216ca103c023135e081c01186df0046237c4d787c922693b26764853a9f3f1f2454748df804626bc3e288de87ff0ffc5184f71a2962bc27acc5db0afe15327a6c21b0d693c9e2298aaa9e2f0abc158832c9e1f12d42ee85aa8c8f005c32349af80461b6436f80530eba29e45238af91e1e26bc3b09061000e00bc89e83d9060a28ac4a2834510ee10aa787c0230db22ba45518ab508a61d7457c86df148e29e43618f0f0fa21d841ec894f1db62a3a4a7ca79060a2b14515834501fe253c2154f0f95ee008c3b08ab500462a8c56f875d15f21b64574845320c22b144bf9139117900be075835d0b0600ba42fc8b910bd3b6e3e886df00a60d8c0ee8585027e1a1c7c281bb23213b160ee8585027e3e140dd84209813114c1948327018a07fc6044ea19d8a28fa74acc31147d398e2ed857f014a15324d7c5db175615fc79389af0aa139461ec8a6e9bab0abc1598422985b30b465847438e861eda6dbc51b0bba366a6b1c51b1fd932ee19f8a6488ab034c22a4ca98206032c7874ca387d60fb440b4ca18a0613025eecbdd0f31317e537909b0a7912de048801f096e05942d947438bb61d0a61bcc130b592f666098f750b552d6689b915b01152c861f6858a8e6b1cd461b43cd8df60ab41e64949836206ec09f48c9820a1bd23d6c35322151d161dc91428c7712d472843ff95762b2c63b8a6687071ee4644402380462bd218ac72d07d61eda022c7c11525008e02280fb00462d6418a863f0c820e0c62d858a862b03ec022802307061c7c7b890710df611b4147858b061b0fc4663808883c30fa4836412d8df60a1c835402381f604b431f86410c56008c3dc8ca916aa2ce42f482b10a3a23243a7402381f604b431580450c8218fc30386db00461b0c590830d15ee1db44918bbb151e0ffc18a858b22a60bc43c783930846107c7ab83550a3a01a40f043ff8eda24ac47689231776)) (q (ReplayFast.packedGroup 6 0x2eac0b085db0b561efc0ef851b0a3213044e783ef01e5077e3df8bab0bb641dc342858103bd211617a821d04d920fe2868c868d77211435d87630f52081c2f18fbb151e1f0417b8c368d771d7442285e31f761ea43b186bb07d2008c3e082f70f6e1cac41f46bb908a24943ae85e50bc63eec3d48763004642142308f21124e058c35d88df0b6613dc3a682a90562380a492c8450bca1d8c3ae80230d5e4212422c7650ec61d7401189250f5216b42d58b4b1f461f0406088451d4a34448ae8c430aa2101c17c840d0b1e40f60298136908b1ea42d6875d108a0e0c0db825a87071f041c185ad0f6e1cac204825b0aaa15340aa8dc3026a0f3a7d1c763151d2d2e3b1875d00460e0c49287a90b5a16ac5a58161139e40f47d187c107d21edc63bc6af18ed40f673d90e91e4244527d1c7630eba008c3578fa298ef1cac63b500780da1e6415986b0924b1ea418a87650ec61d7401183830f5216ac0498d11011e16b4422825b0e5a024c1f7815b05120e241e889251b31400e075832e8f531d8c3ae80230c8218fc3d48fe99fb2162a3d4c7630eba008c7d186af08c6190431f858b0c5618fc28e872d0f521d227ecc72d0f823ada7d1c763070644927b9ca6107322bda790c2190d61057e0af87869e3f3f943b84f199b8e2d423ddc7bb191111ee23d801a99d733ac2a64ec585ea1d325c9c1d11725369636286c714753666175851d0e9935de11d86c09a7343c41d782ab071d06367c281e3031206342a84cf581be154a646ce7b0df931de00c90cc98671ccc38044b78b6616ac0c384b68917122c1c84b1b959a29a420c8a3294072af463b8acc8d77058c35d8b4a924b01a449249958e3a272a484c283071d1b760498d388d7730cc67a457b8ebe042223dc47b16350d9617e8a5e82131d7408441118222242216dc7d10dbe0d92088c06b0bba3fa2084c761002b04243b5811114062a3c5308015132904460848a8f022236641d38357065215ec35d805101e20e3c76186df05b51aee0508ec50dbe014a2bdc7d106ae15ec1f38d990dba088c0788c130b62430c272457b874e2c7c21081dd01e10446547810902220f9c1f28c8d0af6014c80186ba991b04243e886d90b1618a46d281b38a3218a43a882f7081a304c342411182122a3c088808f191a06cc2bd86bb8d762ad2624cc4915d11aee7908ae883670bc408487d10db23dcc5ce82d91e3d04460848dcf151e1f440888d770af6014c57b90031f4606cc78c85190a061c847ec873f014a3e447ea841f067a401c35d4fd98212373c0888a8f1aee1f442bd805320063e8c0d98da51e311aee35d8aea9aef04243e886d90142014416d8d770e7218a46d2c50310d20bdc60985aa822304246e78a8f1ee615ec0298fd920063e8c66381111a823c6428c87d122120294609868503b6369403650039d3a18b46144fd982123dcc2bd8dcf0fa202847d18cc70222350461f8f189f4718a43168f188af71f4436f857b06ca01427b9c1090fa21b64050805105b61d2428d8fd50fef1fdc69342db8fa20d8416d8ef09af32b2c55d8aef1552299c5268d7914613c667ad8eb30c8e400448a90031af237020d9c09103661ce2783c0350b5933be17e8a6085132d2c144827f19de022a36ec0a106c607742c28f850dba014a614c36318513b163ea83631d8910d617e8434836706cc0b08cc7064602220d9c08f012206ca75bc2f10e9539363818e41930227245048b349a9b25e44e08a01166904263b08108999f0d046714589977616247994b979e0e0e3a59dc7530e920b4c17d4b2f8f1e40f4597491d85de09aa48cca2d0e0628a23e4c18f0f311e1e2d98ccf0b590426562875d02122a3c1ab876b0e5e0e9c19480c51b461f4c55a8adf15f22bdc8a9906119622cec5a383d311d23c6421046559a9a3b0a084c75d02122a3c6d1912302122a3c6d186e3138a281455a8adf14c22ba457c91530a3e0bf434e8875119623a44a18b971a9e32946c48c0506623902084ca8f0ed61cbc3e48e4d1b320e9c1ab821b04461b643e9875d0f0e042414a8fa302c63174357874908be023439c41098db2088c10d846d09ca111432a90470e921c5475b8919123a32944a288c112fe24bc0849002923b24740848d9e923324640848f729d6f247c0848a129677172c30787a5167632c2726c75d151e1f247268ab515be147c34b8af70b9625f44e28a0514c22be4579906105fa13b46528d330e2e1c6440087ed127223044218e59167a3ada726c6d908da35dc3e986d905f22f8e6e987528cab117c5f18fd887030414729410982c602440848e4d064a380c32a83809c9b058c06189c31c99042606e810901850e060b18fe9198e16cc1c084b520dd413e11186b09f473ddc036815b052938de7bb8f790652088c073806c9c131ad405286b089173c34149430d87e20c3212cc25902c6122a186c1610646023c320830d036712f40d942598e6e0a3412c84bd0e0119ae3d087151395115622a8316802b005431483570faa18ac36c87891f4619ac3338e0905e2109416f87509c131ce482749958f920054316862906ae1f542c5912305e21c8c71d84271fda26543a5472f8e5e2bd2032cb4700c91cbe00a8607151e38243aa87570f922b7c55a8ac51c6e2bdc3ae8af920b62d1c34e897f0e5e2ba282dc9432279382600a8607156a) (ReplayFast.packedGroup 6 0x2afa32acfed203a01b2320c24505ba1d2a31fc34f0606264a27ec4fd0a121a1a315c3571b6111a6076835d0b063ee40a042d388b6024c1698e3488b721a45f14455877a2eb21f9c22f0d810e1e6e4861115990dc60ce837086cb3314515430d84b6116a103c3e1119104b655e8f2715e1020e45b8ab8808b1d740228735008a11541b2862b0ec6020c096871f070e162a041c04508aa0d9431587630106081c38f87b704c22f6459f83f284c3266c3a540838f7a020a12cc14f04f5020e12c830c808b378402283650c5611540418763040e098439581b30f6d098602283650c5611543d980838eca020c3b18af281071d8c56280450ec618fc22a8673151e19541b2846903aa0fb4041833d068e109417c8a4681071e2c23483ed06ca29e4182851f0c56081c3b88fbf1246248466c8bbb17f219045238083209e304c3d44083938a28144be878b14c209843848f030105190617c8641079229841308435145511a61b2862b003600640b240458eca11543c3863f06ca18ac022891715220fa42344465874e2da45918388808b11543b18b2108aa0d94315863f0f0e080c33980450ec6006c01187030c8e1abc6db846496430d940118b20971b1c243858802922f006c00b8019122d28e651c8351143d020e17f8e930632032c04146738f7a19ca590c5190e561d223c3c3650c560fc40b08f070bba16b222ac7bf06c90f260e883c886cb1d741b24165802e1e1c657801702ca13021b2c76506c910265a38bf908aa14ea1b2c3650e6a102258cc14f03da0df23e1c3ed0e5d102631f8763151e2c841b28763151e1024397c7c1163107ee0fd823e86cb01141b287c30ec61cba3e1c3651f4618fc20483e90f821edc3958c43102d0d963b18ac50ec610241b282070f7a3e8c31f865515ee448c57987c3171a1dc25d5c1f704892e3656f8a791c8a0d1c5308641148d1f0e491892112562d1c5dd8adf183e23b45ed85cb046e252c3c785cb0a3e29e41308bab0c821f0a32ac0451569190617c8b8d0a6209121b2cfa30c7e10241f483650f821edc3958c4320010d9602284090f7a3e8c3b18ab507d2331c31f8c7518ee008c3e087b70e56190435783e9008a0d941d38b1f0712056c32a8b688c83011468885b30b56056c62943658b96147c66c864112462d1c6588bbb11a60d943c7831114c50d96469870306c931de1f4863f08121f043db872b1886367a63ac3e90c7e10243e087b70e56284c621c1611e0e1e1c25885b297570c143b88fbf12462484348869317762c9c60f878f1d2e18441cd8709124925ee1a1897a924b200c64087e3124a040c77e4b5996661f8c640883504e60e540a7837c96971b1455447bd8f7a3e8a591c2ab0525273e1108359064d25ee17e8fbe929700fc01d897b1369249e0628e610a8524966898b33020613c246fc0c5129522fe2298f30916f2a9c2298aec8f870d1c52347bb8eca2a1a3d4cfef0b551e46358821f00d918463088f5c89cf172c28f8923124224ac5f88b47183e23b46618cb11322394c75186570cb2139c3c8463f808a18fc3b181088c7f1d8c31f8fa28f23066c08c89fe8e872a8c3628ae88e6f322c517412f884604bc20f46bb9f861dba320c7710c770d0c53044cf93c23ab44ee426984ce09a4179836885d32b2c5188a67069e0ba225bc34318e911b610f826482cb01a4258808902c909867b98a7884b7133c265865682172bf43458aee81e7248c5fc8ccb14a5011602280f30e3e042c204875d0bb62eac7878b231f0618ec5ac8816808b03cc38f876308120984103804508da374c37d81df8d621d341668660808b1d7408580f308121c7c1308763040e077c048863b0bc61474022874883bf1d7408580f308121c7c1308763040e077c7dd85e308da366440b41df8eba042c079840916463e0c3b281df102d04b61f587370f6d042e20480f30ec61d7408585db17562c8c7c185ab096a1c7c011863b025a096c5ac904c8217102407987630eba1c7c01182610c8212dc085846d0d5e413c3ff86b10df636cc2028b590cc112de048863b1f76178c72b851d0e9a0aa415882af166222fc044410b8c820984079871f0812096c7dd810b1cae024c25d84b7011a1bf40728661216d19063b280f30e3e1d8c3ae802304c21e443a186bb08122a8c5308a7915d21b143b68923177619023c8c46d1ba61ac437d874d0cc20bbc49b410b84c21d8c3ae802301e6102438f825b1f76178c72b87910a3a042c3e087488f234524079425b9f06443c12d47438d761d74079840904c21d8c5518a6114f22ba4362876d12462eec31885b516463e0c2c581dfa21e077a35dc0f3116e19ce3b18af684c303cc20482608c8318c42da863b8df23e0c31d85ac861b0c34101463f80463f62204cfa30eba1d8c320863f00463fa21c1ce7b08ce1bf426d838283bf19cc0ef808a87070b343a641df99d61552079c6bb01e61f0c3d485db0b561eec5d587630eba008c18a81df0e861cac89f84090f22096c28d874102aa0fb4036842307720e0a3a1c7c30bb616ac3a187b7036634421f7c5811d8d077e18a87c307d2058c0b08eef0f6e273c63b40f38f521aec2ed85ab0f761d8c079820707de077c28d85191a223474036904f22450fbe07987a90d76176c2d58bab0f7e077c28c8d110e861cb420486830b0239aa079c7a90d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38d440b8f3b142624b44908b891229010671a88171156367c72b900d002e006c00c8269125a24845c483530082029c1ec8c31176e4004471876701f62e42134ce35102e37041a18dc11156367c71a88171cae403400d8019002e235444580370ee2248c4908bbb17f22e245938e6911c60bf41628cd50ff623bc13483a9075a3f541c98a1309860c5c21a8d8f125e0a94640881d122e20043d187a107be184c689481d9f7612d483585b10c0e0e143d087150df909a600d8017003222ac6cf8e57201a370473487fb11de238c02380a7103a09a448b8b2d1c6a205c72b900d0ee224845c4892317f21e8c72b900d0f420f4c72b8e3501f6006c00c80170c0e0e2414382f920d6391449742699b820b1440e801b002e00644558d9f1cae40347348e35102e1dc44908b890ff623bc47181170082029c37187a30f420f4c30790010ece0e2407d8293055609a240ec0190036005c02380a70e2a39842c547fb9c6a205c3b88921171230c46db42c59b8238d440b877105fa005c00c801b12462fe40208c7f014e3d6c162835f07260c5c18c81ff018a098c20a8136858b006400d8017058a247c6e080170032006c7348da311c50b164558d9f1c6a205c72b900d0ee224845c482c507a630146db42c59cae40344558d9f1c6a205c3b88921164e2e24491888117f2370400d8019002e235401b82fd0a9e0b14477881d19ca2c741ec8c31063202b43fd42c59eb60d7c00d8019002e01040538389058a0a4c17982ab04c5339600d8019002e23bc40e83f6858b006400d80171b8239a44718e57201a22ac1c482c5098612d41438d9f1c6a205c3b889211712006c00c80171d4641ac3038ce50df13a8e17e877112422e24593854f12462eec6c7892b11da2354445803720ea1e3c1cf86f91d321c546ca4e699156367c71a88171cae40343b88921164e2e2400d8019002e00dc3058bb70f420f4c16482fd0a9e26cc4778e691eb60d7c751891f075a01da751c60b125623b44908b8912462eec2dd8d8f1d3b353c735c9ff0cb139a671a88170ee2248460f8cf31b6d395e2c58bd185f21f0436a8bd09157162c45590409b3317d43cd48ab91561b542c548ab9156403405380190036005c023858b0e4a1b02455c5591c6a205c00c801b002e011c053858b1156238c72b892117123f9c5098e690c0e366436886c10e2a2ec43d18b1d1b820f4c47781110175366600c801b002e011c05388f31b322cb636a8b2c9cd32e2400b80190036011c05387a10e2a398636a86c09caf38d44968816915718642938e35102e006400d8017008e23544458037014e24b449189211712307c5f0898f0f4231440d3871505921b0458a86d1115623ca722c01b0032005c02080a704d6099c19e835306be07fc6e08f5b05fa338a6e6cc510c3237325d3c6df174d38d63af858a9c0703a40ec81389bd317bc2a84d998e06245a496c7710406162c19e801b0032005c02080a7068e3662455c10306663aa2404c76b0f3a367c00b801b0032011c05387690d820d0c3b889211712080c36a86c30036006400b8eb3041624546979011123d191e00d801700321e743b587690e2a011c05386c10d9a191a05dd00112422e2405d86210f4102ee8008921164e081c5c4891705fa248c6e48343002e006400d88d5111600dc05d8339066a040c1ef8b150fbe1a4c469855b0f4102ee8008921164e081c5c4891705fa248c6e4892d0686005c00c801b11aa222c01b88ab0eaa1a4c6f48b150fbe040c37a8e0507a623bc2458143101202ec06280c7125e3d6c3d086190c1e238c6cf85811d7d37a65c48d9491573724469852711562c541ef8efd0ab61e9a6e4c5290d22234a455c8ab1202234c254852b03e21f7a478d001194a1c543078d890f3a005c00c801b11aa222c01b8047014e1dac3b486c10d861db47d98921125e2c9c60f90891eb632e407f83491b5e1d64294852b067213cc58a87df046223c448a86d10c8d36de80087670b1524562c58767002e006c00c8047014e400465287150d821b5448a8eb3194a3014164860f1b6e24ac4768929186a2fc400b80190036235444580371b121c3c70f8cc31bd23a646e28d129b6f1db436289149b3340bc4784bab975609b26a4c1930c0534ee26d84df0d0933d62c08e8698f72af42e58b048f7b0f4c6a447118eb20d3c18c459f8ec23a72223c9f9008a2852057cbbb168e148447f853b054e05ec2688c810fd2017c4108895120e111c05780d5062233d43de88d2815f002c0578c7a888f2d1c290853b09a2233c22984470e2233d406a80af015a234c375859e99eb2d1c29d84d1167a1ecc5994ceb8c161e82665c1bd027d331e2bf8ebe998b09dc1bb4caf95822b2c2dd8abe99172a542dd8a88990f1f145da4c779582147c5584c758c1e30145b88990975b372402286728aef0e3c1c481b70aed19ce5d68673155931ae4b78a6a98a72b4456c870315a9310e4d38abe9803231429f8be39552114c5774bd98436383a5d6c6731a752da654a85c115092c8604982fa83c73c34600838a8317062c0d681e293371e3c26481711f81264e8a1806c91eb160c67a48c998d62b6457285b7157522de1a182fd0d8a3daa3decf2d1cd11ece78283010e221ea634988d28f0f06f4322464b957a372429f46458c8a0114325473591ea01b2339c5210a3e) (q (ReplayFast.packedGroup 6 0x330c69980bb1cd51f161f484208adb0d6c2c180eb1f02434c2b6832a8f070d04513415f8b1a1b02077c15f0b661e0c077415f803e02440af46d3831e0acc19283c68cef233c62a44719942294a204cc891262102222ac8611431102622a875d08121b4c3e28c870ec236ec238445588aa32221dfc677077d33be2f983c088e311c45304bef8c322a1a3e2c7c508121b4c6438a0595a6148455a47c598ca3222238cc8918ca322449887c51bb210243698cef0eba32246d08a0517de1b7c2384a059ad22be24a5ce51157911c655a82fd0d3a0bf44658a0515be291c4a5833f158a0cd419b897d15462be4308805b0ac208cc118810308e12fbe6448da119de102443a8bef10f622e45fc8b470da6322436f87c512621e4c3538ab515be16d41c98a0514f2291c59e894b1ef637bc29d88af067e10c47464cef88121b4c6fb8ae8991310243698a8e990f10243698f9e984f3224084455b8ab62962061c0c301110fce23783f2964b0fb4211443b8ebe33ba204c75f0eba1f143c987951c8a01ac4d785f30bd217dc26e874908122be43ae8455190e31ac38a87c50f2617dc3b085e90ce617cc6dd875f0b6a37dc3d389451286230461188cf12fa2ad45628ae914f22b4c4c88563020634942cc843b206d10263e287490e2a1d84339875d1b761d7c1c985b51bee2c946d082f915f2315c3b0875f14c22ad45628ae9140a27145238a79067e309c1ec840919f52c960c98b25078d39163af87c50f2a0f045474e35958a18645694e239dce2b426fbc6d90f8a011a17dc45b05f61ac26f4c1dd0fae109a6eec66f1ead375e17883eb0849105e3a684170e912926524870314890efe2fa83bf1d7137360a383789b8329646ee860f008a29a266dc0ff068a32e466d8e049b6f03fc6e64d9f88be01b26b0c1bf0c890bee16982af05f50386070808899cb317459d4cb78c6a32da671c5090c89333e26f8e22996f18dc00b40d9825204ac05580d8996b1c843918016994f3dd41254c8381fe0afa63fc6fb0a061bfa5e1c1bf002d269e2b085650c12269a5d5c0e90326154209ec58306ba03ac09e40a38b06028a5c8c38f071206dc1fd4b25964a2e1e3af8a8e96e3182c5454b258af636842fd4a138afe253c2a88e8701c7038c04449979faa0e2a4c9c2fd199d256629088c50a763e3c06780c912b12576147838e88d71f5c235494f9f5e3ffa497c6b10d5e088c231806c925b03b42f88550923f0f9c1c447338e621ccc00b491587ce005a478d04b0ee1022e36a8b868113022404548d59072072a046c3531b623fb44c9408b811a022c00b488b9116320c46a88f10fb123ce096905c91e3235417c871d0daa23be3a68e110df1238e38e874d09ab135437c48d591161f5c54b48ab8a361d22445c88b05f22a5a445c6d50e3a1d2a436c71d103b1b5469f48179faa0f9c211480981a2082c19f82fd19c621b44ae47fb8dbe160c0288bab04d5191e55c85c115ad16363948727002d162e2c686828ab7288c51f8a9b155a253c56144c18c16362405d850e89172e2459389b30ab63812232c1f7047d0b1607585811bd10afe4c78b7118a1081e45c8c50840708140048f35062e05ec6fb4165952e011454441118d8a1db207dc03b007a025a05dc7a105921e92053c35f1785019e7ed918f01d6461c7d740478f261abc26f8c2a806f149c2cd401b87663f5c7be4019919e2e2415f4017a08a38d440b892d00ce005c01b858b1c6a205c3b380ba802f38d440b892d12422e2401b87a10c0e03ec1e981650406162c00d8019002e1d9c8008ca51eaa367c08888e2806f162c0208eb31c6a205c033834d058a284c4968921183e2c9c4918bf90032006c00b804711aa222c01b80a70e2a1b043b386c32002081c17e8d8b08ca122c386870f0416361418d87e11902200c74f8b15103e3cb42798c971b5e035a245c58b1c6a205c3b3864688cb38d440b892d12422c9c0208eb3069a0bf46c59001040e248c00d8019002e235444580370f3e13d437a8b150206156c4698dd70c8d019e0b28e35102e24b44908b890b16006400d801700ce1e8c3d287150c0e1d9c800860f131e367c4718465196e245a232ce35102e0b14509892d12422e24033858b0f461c5400c801b002e011c05384650d81019e10181651b820e9c00d8e35102e0b14509892d12422e242c58019002e0f4c1ef80670e2a1e84303876711e21ae41c490011b3e3d544718ca7122e0a4c827899688cb1b344cb40678b16006400d8017008e029c3608dc107a60f7c1018165074e38d440b82c5142624b44908c1f17121d9c4788b1f071240046cf848b00ce0a4c0ad806b0552029423284c10bb6153480785aa8917005c6e08287091622940b38c5100d203fc4818f5a89170a1c59285a90df1059600d8019002e23bc1ec801b002e00644778e35102e24b44908b271712162c0208eb311aa00dc3d187a50c0e1d9c80086190c46238c0b286e3068e0c146c58fcc83d70c6c18b817b054e07aa162c2c500823acc71a881704063cec6e089fb12422e242c587a11262367c3079040858b1c5471a881704063cec6e0858b0ece24c4404864684b7096c29d4269840a38cc46940678032005c6e0848b02ce019c1d88d608083010410140fb9c6a205c65a892c8083006c00c801704d201044778d4b11e622ac6cf8e57201a) (ReplayFast.packedGroup 6 0x1e341ce81f1020206a42ce859b0872003a377c78b20f20c141e98d931d3626dc02283ed18a6005c271876f1246248475b8881119e2c9c0a4833706f20dfc0d4878d0dde167275bc703140225e44e0870b060a248c49088811c562c9c6dc823304623d746fa839d06f13a6e18283d30f3a1dbc1fe892117e2065c5c48b271d962fac7a1839d1eb904763c586d502121b0c6c982b7023a0f4c1f283eb136e1dbc4908bf117122c9c5f59079060a153c7b98055073a3b2c6d3477f97d61e946c986151ee6015474b877f1b4d04763c58763136e0474744c7671fb9369e4e48fcc823b1e2c36a81090d861dbc4908b8905e20adc4dd8a491b260474699912b0a36369c7b986210fae1dbc4908b89125230d417889b31c4a371438b891914f607746b84da7823a1f5c3b7892b105a248c5fc816b1b0601b448d83b91e72108c1aa81c3123203fc7444d938e1a1c245754cad9896246264ec0bb1ee50c362c681e90d8107263658a450ee244841fc81c905f232b43eb830c89f31f0427c4c3f8c7a18e400b47398e9621a439c490199a2327461848f18b8202ba458c0071d51224e17b8fae901b1d9c3c585610ebe420c4dd851b0a1a1f5c5758709140225e469f874b0212292402982f70d9601b43b9816b12522e3461a8893101a35646c985f1009624642c08e03037a0fba406caeb0e1205ac7ee89bb0f16042452486cb0ee6248460f8b271712014c28d81d5032e1f5c28f880d1232228c48d8763136e016c17e8f431ee5228e1aa8fed01ce3cbc21045618fae163461f8560901b0d247ee878b0ec626dc28f8aeb0e121c2c500897913821dc4735892119022e2460f859f18123dcc2ab8d948ffb0fb480247a98fae18bc31985618b1a3adc00b44a9860e1ea2246c4dd0a390c366b1875283932bac384870b140225e44e08f151eb6047c0ce85d10f4232046998556833b3c544a28bf1022225e408f85d11eb6251c476916315d62e343fe870b184631b42e5830d0f161db457489c10d86250c48088a310ee16ec269811d0212091c54682f911e2045c02681c9032e16343a6850d0cba12640ce819b08de158c360875904eb08bc19d41c98e161fa441e805f1162320463685570392197474d848d1ee615843aa860504ea12a208fc11d1eb63c5440689451286251c6118bf1177623b43b681110f1e458c70f86570cb212344bc82a708d2159c3f4811f1b4d20363c5811d02123d6c78a87a501761e8438a880d1eea387c32b8f5f0a1a3dcc6618bf10eda04443618a8d05f21d327bacf151eb61e8440687a501761e2c08e810911d623a44608bf1177604443c78aeb151a3dd474b8d8f1e8e29dc48d811b20ca23c27bac7091ee9203638b8d4f15d62034475411d9eb63c543b8892112562fc45c488ed1986387c08e8d4f1ef904767ad877109a624ac476916312422e243d08c1f125230d42e88f7d0e2e2ff4239898115d6159c38786c50fd23a3c41e811d1cad3df63b88921171202ec3d28f7587c23dce7ae8aeb0e1e39027aec70b0e063532624c7d70a3242ec3148edd095a31227adc5590c1e3f426fdc7d71f223b74624c06d182611aa084cdfb149204241a390829813188c7cd41099eba37ec8428f5b067a1d7c3b089bb19b2312409e8d590212314c2e0875f021219cc7b983051d520e9c6048ae89ee719cc764845315d13d766fd8a49067e246a6fdca4d068e37ec8414f5b9eb629341a28a309eb729241a289189e731f5c7f68421083e076c79ac2f700d93c9e65b87b69e330c141a383c49e1f182c65f4b2583aa2c92783c4530d8a1d545a9820b041a081471e87f91902134c2668543093e03440264ef3833e072a777c6d100452ef63b68bbd1e053b9e1a182fd0a9d360e17e83430742360c5e04ec78daa0be469f874d0fae384275fc1dd0fae029a75cc7d71ecd3ace3508f389d5b1ac449782230436284a754c75f14f1021607c80c90a7e02140934ea58afe3bc402981ae9d47081464b8f049ad71c7c3c985f51a561e52289cb891b11116622c8d6b0a253a7e5ce83c11c1e1e6c10f85f49cd71754734c0cf16f939862e984d10321395e0cf81c89ca318540cf8658815f2d1c05788c49c8b0a9c7b04c978eaa1d6464b4df7834a06ac8524cc583aa1a121bac3050fc61f7c3f68375198937be2c085511d0e037a6a0c4870a7532a61878f1887071c8c1c1416785fa32a2072c62d1a810056022801481130394044415782ae02220a8c151011105760ae808881b7036c04440df81be022206ec0dd0111058e0b18088817f02fc04440a98152022200fc01f02cd007600e8166822b007408a4dd99442289447f8a309b4328c45268bf5155135a65b48a888703186c1c04cfb8b8200ca665ca890a422a12170c28d05c1284e2f88a12994f086c0fe4c2fa06a2ad2614cc7b15cd2d5e88d8be8969f304c65348f592d230bc5ed415982b2022242bc53101c20ca22cfc51f17c1064628f8b570ee1006e0c88d2d0bca0394155801a878b1b1c779414b863614fc1e2814a89cf24842738b89017511a60bb817f0cb10d760298856835f1d841b181dd1852332c2cf413d81d60d740298469027a1d8401784631e222d3c195413d827a0d742c18cf1035e23d441581149943052459a4c89811e2e42643c0f518a1315603d807d0e35218630788bd168e23045c48be111d2))) (q (ReplayFast.packedGroup 6 0x405a0e4c5c71b19003e00790da833b16d45e041099dba3eba072c527162101f639686e10e9501e628c84f8801f1e2c007875f2105003e1fc81091e2a1e2c03e8725136e1c5403c80e5001e26ea072c1971b261e2c491892101ca2eec5c48c53163a1e843d190790c260f4c1ef84391ee6363c48d400f8f1601f439289b700f2003c088876d03923a22084c78b00fa1c944db8079001e1f5c0ea819d02120be43a9851b0ee20cf41a184271fda246a084c78b001e01e403e8725136e06740848770833b07543eb8715032e364c3c5892312422d1c5dd8b89163a1e843d190790c0e0f7c08e86850ea616d417b878f1f5e304c6ac8c53118a18740bd8f72823b07543eb87410a36205a03ec079032e003c3c5811d1e2a1f5c69f87490e962924084880d0a360bdc4dd87030d8a01b44e48a090ede24a449087f117122c9c08f89b700fa3f341e983d920f23f540a9838a823f18dc3fe411d80f2003c3c5811d136e01143e087fd18a634fc3a486070b76042470d411d8c9e01e43c5879d023e314c0ce85b5023a26ec0f88ec70495047604783e702c210e42d6891b187e04747ee419d8f16047c629864f00f208f43b8892312422eec5c4878f033a0e4c1f38161071508f603c8091001e1e2c08482f90e9a384428e84dd0495047e32780790122003c3c585bb01ca1dc4084834906860be448c891b0e9a143428e89bb13ce136c08f811111d23f744e08979140220ac0578d5881cb182c2dd892112562fc45c488ed1986353c3774079801e1e2c2b08f1500f2314c2dd8763136e1d9c7ee811f137501e60078561008a01e483c80e51d11067683c830507b23c543b8892312422eec0ce41f18f1641e418283d91e2a29240848cd3124624845dd8b89033b2c9c7a1877e81cb1e2c4db8f15186206744dd4079808a003c2b0807907ca005c271876701ca3f7203cc045001e158403c891b1d1204763c58343136e3c546c98f5b1aae2e943b88923124224ac5f88bbb17122c9c60f851311da330c05d80fb115a3dcc40084f315d636bc3878e9880f3011400785610b1a0e9c58f838902b61d9c7ee807909c603964dd878b136e3d6c78a811f033a17443774079802e1914178827f05121d3426e806c801f1e2c08e8079008a02944db823d0c0e003c2c6801703e23d6c744400f81ca2bac3878981141208f43c586c30daa292408489bb0ede24a43f8892117122c9c03c8045136e01f40078c3512462fe43b58d93032e369c1ec90790872246c78482fd0742082c7b98eff0636184c3108bfb092e031478a8fdd1eca3562072c23d0c0e1e2c36186d5149204243b789290fe224845c48b2700f201144db807d001e248c5fc8bf10ed6364c38182bd032e11ec7b986130c421c5c78a8fdd1ee21f5c0ea80e51c8610e4210810d06d511ee3c58045136e360c48d843920f20f64182839d1d9510e60b08b1e857b08f4303878b023a01e402289b7014a163415e8016847b1e2c36186d51492042408e876f12521fc44908b89164e01e402289b700fa0294007892317f22fc46c98e250f4a26cc1f0907908721c2c38187171a9a05ac6c1891b074e2c7c1c481611d86005c23d8163047a01b428b84ad1f22330c78a44398f1601e402289b70d861b545248109023a1dbc4908b890f4a0f8471289290fe22c9c03e89c9141210e400b84e318d110e603c878b008a26dc36186d502121dbc4908b89136641e4007876b02c22c7c7848393071501e63c58c49193a047423e8017032e1e2c62986c30daa292408489bb0ede24845c48929186a248c4678bf90ed6364c05d8e25136641e421c8f7300e601e45fd84f31b8a1c5c48c898115d61c3c24b88031ab2419448d8f0905fa080c3c68e33111910e602a85c7178205c42ce859b087213bc37384ab139238e264ec11d08fa005c0cb878b18a6003c36186d5149204244dd876f125620b44908b27171224a43f8892317f2364c3039005136e182c30e8f150fae075403e8f731b06171c48d8bc1072605dc0bd842106aa32b203ecf4307be0c143d190790e3201f223ec78b18a6003c23e8f15193a181c3059005136d327623e8f150f161b0c36a81090ede138c4908b8917e2330c3778c498ec626da377cd931b12327223ec72709c61e2c629800f0d861b54084811d0ede24845c48923119e364c3eb8f27136e11f405d87a507c23dcc2e38bc102e216742cd84a10a4e3db47ee447d8f16314c30c8e8887971484080c4531a19003e36186d50f1604243b7892117120f4c3b189b70f4a0404381800f0ece388a007c6c30daa1e2c084811d0ede003c3b189b707ce005c0808921171216341e987a50e06181c05282bd83e21d9c82941f18a32312427f8dfa82031b0c36a8a490f16042408e876f12422e240078763136e0f9c2c6801707a61e9408087a3164e24a43f88a0900fa369a080c78b1a66187c6c48fdd18a63c5423e8c4880fb2bac4dd8f4304660aec15e875905fa094c0ff86a91236012c1d3891906aa419419783cb1ab1003e1e986c30daa29243c58109023a1dbc4908b271712248c4409079060a1bbc4e48a09001e36e4119807d1f9a26da03ecaeb0e1e0f4c6c9878b008a0fb4629801709c639041ce8dcc801f2bac387898120f20f4c3c58d93032e0ff40228c530ede052403e83051246248444088cf164e0de41bf8db9066e) (q (ReplayFast.packedGroup 6 0xaf248bc71f0f7e1cbc7938e3b1bad1cf613487bf00d22fe41cc830f0e7a07fc683898506862bea39ec2690f7e1cf41f683eb002e32dc03c85190e560bdc20686850d0e3ebc35a90a9218610f4285473d84d21efc3c589ab062a1cbc3db872b122e1ad435887bf03aa34ec022873f0e7a2c9434286870a8a35224d5ce0f04d218d465b872d0d6a011421f86f915e5261638f86fb126e22a636d8d3e904f01a44c289cd0bfa22045df8c1504ee051c65044378a0210fc35a426984d201140348bf917760e643c789ab1b6a10dc1a18b5f0f0707fc7078ad2886f01140348bbb07321e3c6da826913561e2c464834307322eec5c28975137a1e3c2e3853309a617f44408bf905fe2d7c18c81ff054a201c401885d103e11c4469828903de2c3435884450d862a7c3b78929186a0e0c33f827b009610dc6fa4383910238ac376838288e3165c71981ed1abd10de21b8da684d301145dd83990f1609a4567878f08e21f046454471808a1a5c5dd806904d22b5c567800f0e3e0e643c78d7d0b6a220417f86f908e218c61e98bff177d160e2b488da88e301143db8501087e0d0c46d43839bea0df2134c0450d2e01a42fe8bf917760e6417f878f0e1e2e1400784d31b6a171c4ba871f188a200c5218a8b0f8225d44de8bf91a7e1b0c1a18d2f1ec209a2144c2a5201222a2050c463186d01a64f1875f151e01a4050875f0afe2fe47788ea503322d7c0ff8a471306349c5744199861e0a24755406981422fe41cc80691516066456e83831a0e0cfc52186df01461e0a1c1c1ff0416386c521419980d22a2c4ba89bd014222045fc83990db2028c3b08a9f144e2b041fb83d901fe0d045df841916be321477c81ed10f607fc41688b91c36314477d8a430fc6012c41a8199025101a60348e0100d22eec1cc878f0b6a02845fc82ff1a0e0c74062830f0aaa1544231858308e21b643e98c3705f2013a034cbbb07321e3c2698d8f0bfa220417f800f0dc601a44bc8f6307b23ad2034cbbb001e1b8c1cc878f09a6363c5c280a10bfa1c3c03489711512201c3f4885d10420e0c0ff820b1c3629021c1c53311022fe41cc82ff1a0e18c418e40699776003c1cc878f0b6a02845fc82ff06de08b4413831d018a155468c80a508ce39ec1c1910f00d201ac6248fab049614247ce82911919209e5dd83990f1e16d438786e309a6363c5c285fd11020bfc01582050d3e201c3f4885d106e09ec0a185ad0c0e0f6481b8bbf0172209a42ac34119f1209e76c87fd80f6053a318c3410cfd15ee1a080d6814315ec3af8bf91776209c42a8aaf15a22a2431880a10ffa2892050c6d9014118c63c588c90c61215655a8bbb073223fa413c97d156a27145698a050e061c3438785fd11022fe41cc82ff115e3c14346869f1bea09ec72f88548bfb27a42fe89f113b6283404c809b17f237345af81ff1c3627741058a010db21d8405189f513b237ec07f882719a1386e77886df06c20be42c18fb49bf71d7450a4dcd8eba28546fd804f1de2160c6e64dfb9d4a37361a089d893b72fe41cc82ff1b9a03144ed4dcd80b20154038807300ae01bc6e68d4d0bfa27c45fc8bbb07321e3c2da8555088a0d0c5af87710d4a216a6e6c34317f22d7c58681ff088a1ac4361876f10b724a461a8ee88bfb2eec31885330b8227e42fe857b141917f65fc839905fe17f429a89da8bfb216c4ee82ff073217043b589f917f22d1c469885901960c740ff869f14023bbc2fe86b690b30bfc469807100de01544408dcd106a21640a781f31abd373617f88d300ae2fe41cc884711520d0c68348a98d3e3b5a42dc5c1088e01c4037805511022fe41cc82ff069a0f6418c8bbf182a032c29a814f11a620dc42d81f286970d2c1cc8ef9190a091c18788a91d1a20ec6e68dfb19be26b26fdc07500760d2c495882d039604a26e6c64f000e2e146e2c0451371369e365849a885f10bc7364bc58f9e2f126c9c2f10fae077468d84248adb1b7c2b68051108936363658aaa9b0735c400b4d5982c60e3a686c347149d33fe3668022987f0c4467f469d93f6248c5a3834d1cca1b1c105870f192e30fc34e4cad8daa008a64ec043018531a65dd8f0297472e8c7044c49849619142d5430b8d1e0c2c42048499092083a61fc75906023c7429d4c138fd2200c41b87e3085a11d25eec17702f604aa5e9c2b3031e01b25d1c215043e01b40ac840496731984049843e95d714ec5424a49843201b2504c0eb0ddd26ee0ff8e0f15f126de0ea88168a071bec37f8503097d256604990d89237149c5434919917a307c62848ad8c32336a406cecf18a11ff61cc84348f6b1c7437d40e181c2030a3c4c88b15f11dfe1cf82a51e15078e6e181e28ddf0cac1118bd306510596304860f02c91b9e2938f528cff035c0048b388c37185c30d87ec89e713cc256cd2d078612b2279c67f09e62f7233fc55509e7118c82a44ad9a5a088c1968d2d0446152c35a44ab97460c7a24bc5bb092911f62e3880288f701b47d7867f09b61532234c2df0f6910e60ea8016857b29845698ab5140e28aa144c33f068a286a13fc5c112b108f649c89451b1220020f8c7d10afe1e2207ec5270c3603f42b1419b8ba22f0209ec0a30dbe04f205ac6090b76248c490892b1776307c476878f054e233c293856308d2196411b88d30b36066c05a8c8106e6) (ReplayFast.packedGroup 6 0x3204058888105fe0c3c32787d703ba0a84144834b11a636fc05383d3177e30540f680b90b2e175c0a780751c7902c65dd8399058e0c740278247016211ac5c289bd08f911ae5dd83990f161e3c4648533009e091c26981f3054a00ac2fe888117f20bfc5128acf069e361c77c8c730fd2200c2358921106e211c381852c81630b1c034804f03e607fc65686b1016114b65c4820f1aa22c62058c593063a2eec1cc82c70f1e07cc5a3800f0dc602c482886a90a5a172c6088a268a5b2fe41cc8a21069e3be423540b197760b1c00786e30b260c74027824707321e3c26981f3054a00ac2fe888117f20bfc29983430632194c3f488070512208442e88d30cfe02c4235cbbb07321e3c26981f3054a00ac2fe888117f20bfc1a78d870fd2201c2eb8f63106e2174639820504f624840a78b891aa10c765dd8069058e0e643c784d303e600ac03e85fd05fe28bc6da8ae30b26363c18e828911a607cc0158bbb07321e3c26982a50bfa1fa441b806911020c3c1b783f70172053c0d08df710a90c761878247000d0b1e0f980690a6a0c7410582c715d90c760348535145e0d0429a8069145e2fe41cc82ff1df2361c235831d03e617f444083f707b22efc0f6829d14960be44e687d703fe34fc0288267141e065c296870d0d622bb2296c02b0fd2200c14488370fc6234c296814e8a6b193c5fc8bbb07321e3c15083430a13194c1a5c2ff0bfa07cc0158bbb07321e3c269828911a60a94403885d0c9e22045fc83190a6a175c23e8597000a26c41a5827a854307cc5dd82a507321e3c269802b0bfa22045fc82ff188a0f641a68c150632194c7b1873d0a6a0a82235c64f03e600ac2fe8bf917760e6417f86c308d61e3c26982a50a1231141ec834d0ca61dbc7b18bf11d95142603485091332286423e8cad144911f60f98bbb054a0e643c784d3005617f41c1847c8a130e6417f8a0b0af511ae034846b14961b5457a446b80d207cc1058aed0d9a2bd218ec7d70a320c74327850900d22734271809103e600ac2fe8bbb07321e3c26982a508d62b5c2e38ddf104e2bec7b18cb504161d3c17c8a4a8a131b0c27181f3005601a42fe8bbb07321e3c26982a508d61424299857b1332289413485c71ec6200c10583828af707cc5dd82a507321e3c26986c3005617f45fc82ff069e361c3b785d707b2311a284c1f317760a941cc878f09a600ac2fe8bf90f160bfc6ec834f1416361c3b789b1155e377c623446b99fe008c405800e863b14643eb864f03e607fc18e87490e421424007846b1c1207cc5dd82a507321e3c269802b0bfa2fe43c582ff1bb20d3c5058c7307b2361c7ef85d6863b14643eb806917f20e6417f8a2f063a2ae4482857a863b01a418e81f28af73d9c525431d8a321f5c0ff857b1496082c576831d08d714643eb88690d6e0bdc2318faf08d601b22bdc5191d710c7628487488543165c2eb41f397f20bfc1cc831d0052341c2fe888117761e3c269817d03e61a5c150857b0fd23d8c41b88210c8e0d3c46986ed06ee0df40d180ad0c62053a323c5fd17760e643c784d317f20bfc18e802903e61a5c0be857b1ec60a8403e80691102191c581473d91020bfc323c8d307b21bb45df457b97f20e64683834300d20bfc4408eb500fa0f6458142a197f20bfc1cc831d17761e3c0be8d070bfa220429a80b10c8e0a8475a837d0346165c0a78835103e15ea323c0b10a6a05f426980290fd220842bd41f397f20bfc1cc831d17761e3c0be80291a0e07cc29a80b10af62eec1cc878f09a601f42fe888105fe206c41088310fd21c3c1508eb515e20df41ee8597029d07ce5fc82ff07320c745dd878f02fa134c0148d0700d217f446981f3069e031c4e68f2915d907ce17f800f0dc62fe41cc831d1a0e01a418781f322422bb2318c8ff01ad07ce5dd83990f1e05f426980290bfa220417f870f1e0a1fa440388371042217433f827b0b8207ca238c64f0bad07ce5dd8f0307321e3c44082ff0a6a032c469814f03462efc60a87fd03e50e0e5dd83990f1e171c26985fd11020bfc23883828b073b645df43838512234a134c5fd17760e643c785c707062e3203ec269008a17f45fc8bbb07320bfc3c784d30b0601f4371870b001e18c43238b7316be0c643298b8d00be241c39e87b30f7626e447f89b08f770bfc1c18aaf0a6a032c71f88d28f671c2c26980050f660e0c29a8aae8e7b09a42c1807d0dc6003c318834b0c8f1efc187833d1b7e0be436d80790e961cb400b83ed1a450d2e5dd85330e160e64381878f0b6a134c32785fd17f20bfc5b98b5f0632194c2eb80c5171a38ac2a888470b020e0c002803913320d2c107438389a617f4440839905fe0e0c23888d28c632eec2c1807d0dc6003c1cc878f0b6a09a4022806917f2191c31887bf067a0d0451781dd07de375c65b463196be0b1e0ff82c68b0718c45dd83990f1e134c13487bf008a17f444082ff12c626a454488d30e7a0e0c54886fb04de160c65583768b070bfc1cc8269177618c40348a930e7a17f43c784d312c626a40228a8911a60e0c54886f90f1635a42da8635087e160a1c1c6930e160e0a39ec725151d18c60228a890a4e1eea03ec73d00fa003a08fc11f0ac101f613487bf008a01a4440830f0e3e1be431887630e5e3c9c48b86351eae0bc419e843f0cc6199c03e854d06be)))) (q (q (ReplayFast.packedGroup 6 0x1c7437c87cd16b60f0204ec7930f2a011c1e086db09b2333a04cc40915e901ce59e8103123101a67548b1d128a250c43b806916ad01c6135826d047208aa037ce2d0df101062e989d2804f008c01380391669008e0208023069501661e08c1880af17b477240238046010202ac005173d0106037807100ae01cc02a805913dd008e01189e513da0104490825280831d8c50a876713ea09ec4a28c3113fa0f644c7804113d21e9404e89dd0132027c593848b1c0a040c2af8253124624a461a849d0d861b145008bb11262278442c8a108047008c1e989e907d228541f283e7002e1dac04e89dd029e27d43b4827b128a263c4fc81b3046e27f20d9c6d50b1a1f5c0d9414f80e601c4037805900aa015c0a742a581ea1bd213dcbf104a508de039807100de016402a805707ba0a944fa814f8ece27ba011c023105a053a011c023029f24ac129412b82ae01b2011c07300e201bc02c805500ae008c50a876313dd026e2e08cbc804723b43b5809b013e27a409589fd0cba08dc30382a50c1616d44fa89f90ece008c2d585ad02c202744ee814f14023824357821f2229053e039807100de016402a80571b46053c7268a10825727a4453804100e601c4037805900aa015c3b8892317f204ac1c983a713c20bf418b81ff04f6353435286a91dd104ae4f487d70255111e2c08ff901d2253a095c38b13d2111c020809d13ba026404d82f91d7e107c4ec8353025204ac4f08dc301fe03444fa8f1313e1111e4f48931142202744ee82f90846068c33d800f0db61d4a1eec04110490f3e3eb8868854b1824307844684a701043b840778d8a1dca020c9e900820d0c4f04041879e27f4020879d088e27b45b08a1108d616ec129876c808301041a489d8808328541e789fd054a279404e89dd13da0cf41ec84711fda0104508846b07b9010617c87cd00ee109c85181d10a3a0102238ca15079e27f415289e507b202744ee89ed05f20cf423583dd14220ef43e6841f084e324c85181d109ba010668d804088d702744ee86c30d8a2ec450043dd8136027c3b68929124224ac61a8b8911da3ba4602865f088a27d42e5882b13e10a9604e89dd13da01cc038806f00b2015402b8d4b20ca353415289f0879f0cf404e89dd06860d244f089d913d2077417c87d71d7e05cc1e983931fda0ef41d3851b14220c7450a83830d0a06fc68d83fc870716d43248cec863b146c3eb8dd707da13e400b42c78fae0be44908b890f460f4c60d8f3903aa32d400782b98db62e72152c6c50eda114c42d42a181d60ae410e8ff884a724ac4768236813b01bc038805700e6015402c89ef069627b4365809d03fe1db449487f1068e39d204ec2a5069602741298a111c1e003a129c31d04a6031402b807300b201c402a806f0132026c1638d4d193624ac416812b13b20a84193835513d10c7619e82a1064d0b1e3b88929186a09ee35a86b1088a1b0c774425384a628447a789e884a7027402b807300b201c402a806f1c821c0c163409d813a026413d831d0ebe28341a3876f12521fc461a871d04a608bc360846f0132027c24e89ec86fb0d1c129431d863a0d2e3af8a0c863b1b2c4f642a5854a0b1e7078a00854b278412386970ebe2834363834d054a2e0426742a5869a3bd2144c6b1209e1abc70684d7218634b482a427b84f61b0c3af86b90ece28344fa828913d90a861de89e885130d1c02b805900de01c403980551a9a091c04c809f0ee624a449587f1186a20b42678e75093e07fc222845313e20a241968555222e1be437d84d9055a01b2144c09b018a03ac09289d884f71b3c4f686c304f6283404c809f0ee624a43f88c351cea37c424f427b8d9e0d1c50642698f461e840d5826904f62c544fc8f5513e909ee4dc8f55136909a6310861d157d09668a2862d0b59083e002834d162d07b627486588347075433d8cb5214d05ce1aa8de8829f12ec62d801681730a1c1c740b186a6305a053cce1124101f635786b108c6085410f8a1300d900165fc807d000600140348b03149e311457889bb03e5001603e800300d207cc00286d515f100160ff80050d622bc2002c6970f12003a001c005014e2eec1cc80030f1e2fe41878f1b1b8e013c1508508800b2eec1cc806900061e3c5fc8247000a15a432940059776000c1cc878f09a607cc152802b0bfa220417f87e9051220dc46980b107ba26a423e800500122c62058cbbb07321e3c0f98881177e30540f685970009029e0348003152501d62ed83ee800701a400189cd016207cc01585fd11022eec1cc878f054a134c03a83d9177e07b4053824704163d8c37681f300562eec1cc878f09a60a942fe8c8100fa0bfc187826911a6001c71e8470814f2eec1cc878f09a607cc152802b0bfa200c03489cd05fe0a241c1800511a501d6034888117f20e643c582ff061e0dbc0b585d102e6194c5718379067a1f5c0ee83d3079d000e5fc8bbb07321e3c00183430ca5000e5dd83990f1e134c0f982a5005617f444082ff0fd2200c4038837108e2174053804f048e0a24469800308fa001400481ed06ee0df41ee814e800b07cc5dd82a507321e3c26985fd0056201c42e8803108e1fa441b888105fe083c381827b0172053c03d81a30b05000e0018075000a26f41078b850e060962053c1f300562eec1cc878f09a60a942fe87e9106e) (q (ReplayFast.packedGroup 6 0xe43f1421f80722cca10cc03900462c5210bc03900461fb210ac0230072344a0fec03900461faa0d9c039004620120c6c0230fd1060e011880680bf008c02f41658046200a077c0230fc101f60118c80805f008c01c8800802b1d843af8015005e3d64238807d205a15fc66382371cc6448c0c18e87129e3c8405f407d805e1d843af80150afe3d6423880ef1cc63a1c2318d2700fa3ab449b825881df1d843af80151eb211c473d824b014b32d437c40a39d861bea034ca8b02ca2a1a017c02f09ca06cc0fe802f1c12087c0298219055e088c03580690ec21d7c00a80a508c215142a58215018630dc3bd80a3138603bc08940a38ec237f4051818c842b1d843af8015005e11840fe8e09043e0864111875d02c622c20d9c1fd005e382410c82af00d21d843af8015036602948168461017e15443bc845a83fb01a401787610ebe00543ae8fbb1c1206cc052902d08c6118403685ff02b2056c0aa8551042a1de43c082d305f60ff43d741b39f4e1aba034c02f0ec21d7c00a8e0900d23eec1168977189212d403681fd01da086c0d981590f0e10120fec7610ebe005401780691f7625dc62484b5045a382424d806d0eba0894458906b02b635841914069805e38243ae821f04460aac10c82b316623564458402f8ec21d7c00a875d099e13a4390848500d201ac28e81fd1892446437f90251d5238347e482ad0552085c0298007005e0cb464c89410111085e36f87530ef609920fec4cf09d232d438a84090eba38643af86f703fa05841c8838f07a606fc1c985ad0b6a33b457b41fd899e13a437b8e7b097a1c84034806b0a3a1c8c38a84090ec21d7c00a875d1c323aa458e894317760ac42a685530b6a07f4003836121ad07f63b0875f002a022410b81fd04860d6c2b642b18eba1de43be87810ea60bd415782b1064e001a034c4cf09d232d438a84090ec21d7c00a875d1c323eec12584b51cf61bdc24f806d1a3a03a481f806914c113a626786f9099e13a481c87610ebe00547088e7b133e1de43be874889d31be437d8e1105521d3c3bb874c899f10243af912286c335d4778836105f21c8c3fd449f9cf6155224dcba3043e08543c385a900da038c06142598ec21d7c28186fb08e232d412c8f21169d11f636c892e88e3176c00a441b874e247a1eecda51c4e29121bec70315de2aec0858be30d550d2e29388ac86670c1453e429fa27a2be2128c9bf152d02ce3e08dd68103008c01c8881060a2c744d983d91c0a3d0c2a784f51bf2020405b80b310ba234c1fb837f053e39f20e6c7c1008a0d541d38bb907d207343d781d1003e00740f9c0dd065107361d387c483431d643078c050666158a091c0390176330c74e403f80462f6c01f40fb983e2c9c7028c5114e501d61bb837f02e2068201fcf471f8100f63178633002d00ee0eb841c807326a44d680fb007a26f43eb834b139a27043628251007200ec01f81cd136a1db44948921125630d460f882d093a126c2b285670a1a111429386071372176c2aa80750d0a03144cc81c3024507363b389c4807b27041a589cd04a204444908c1f07ba26d43628039007e24a461a849d0a1a126c22287f1007a07cc0e68471133a1aa45b684e9133220ac4d041f3893e27444e2871d0e0627220e6c9a90696273401e80390e9a0b8c17c837d133903ee4d689c5007200fc3668e0f0d5e111423e89bd01f6163429681cd0a1a12643b3889f136a307c1ee41cd84a2271436686af08c2383c77589a903e61d243a6850905f2106c0368857044903ee4d6847d01f609444e286cd0d5e11847078eeb135202446e981f30a5a133c4d081cd125d133e0ff89a904a214b4274899d043e01b40e6c1cd02a107ce4e286cd04a2383c0ff8eeb093e27444d4834b139a3fb47ea84171342269439281f3000e248c267877088fb271436680fb04a21abc2308e0f03fe3bac4d6849f13a226a41a589cd0ac2075423e806d0a5a038c0a88ff91fda3f544cc89a1134a31cc0f989228a5b07fc10a821b133a13a44d0415181c605440ca44e9869613a44e6447d935207543eb89c50d9a09441a582f70566413c10f84271c9e0fbc1b540fb84a2271436686af0a96151423e8e0f03fe03ec4d6447d84a20d2c4e6833d0dde26841a684cf133903ee1a589cd0ee211f4490899d164e2ec407d4509869627340ff89c50d9a413c10f89a1133a13a61a6847c893f26a4632825088fb0d2c4e6803d00721b2c3fa8cd288d70be436a8e9e84a313a44d489b1125230d449089ad08d62704593825088d70d2c4e68039007e11aa128c03b08fa275401e8e07134a09444ce849f1a9603ea274c251133a0d2c4e689ad0ee21db436289c1099f271436a834b139a0d0c5d889a0893f09444ce847d13aa0d2c4e6803d0076381c1a189a51a962682128c2510696273436589ac84a30d2c4e6834704a1094e61c8bb684a30d2c4e6876f007200f449487f104a224ac4168921164e11f44ea803b1c0e025c4d081ff134a26a41d3803900760cb4780825288fb1d8c4e244718daa2712235c6c51cdd0f7601d803f0ace261c3078dc513a90d2e3af89c484f71c546b64253818a049c4cc40fb81f6268211bc7c7184d08ae0118c1f1ca6040c5c4859f0f4a02ec1998ec083670564061414f9b82297204fc28f050e05740a984b300d9026604c87cd0f2a) (ReplayFast.packedGroup 6 0x1dde4908b271712248c70a823101011dae3eb88a883c7078c2a8855309be18043b0c18716991d7e0fe89110e3518be37d8d6f0e9d0b7600b85190c5e27da121c20b13250906120824305ba272a39ec02d00521502389cc1f22cd1bde46988cb05811bd636488c28de31c74007416f815a05bc0a6438d926e0e32377c83304311b7e06885fe83cf182c60189b2831306240f3445588aa28ea0aec15d07151b6655d88c91a491b4e296807c85ab2fec10a8ffc83f70b540fd46cf8196034c0f843c987da0f2235bc35520051aa623c8d3c82d317dc69685e51fa605a4484469d869a1a72352c2451f921c8c37d469d8d8e082c5cd41b5835a06d409f41918b6a064207dcaaf1c262b5c54e845314820d1c363869d12422e244918b4703ba0d544b88abf0ce640a46998f310b6a00e40628607207a366c07a85190a3603ec7f68f39098a245234ece130eda2b5a328cf411e4d193638e8ad28c8b429c28c851b136e005a2c8c9370b211906049808f0c89074e0e98dfd027118ae2cd88cf1195175e0938585825208540ba88d48aff0f043cb44c1944a1824513447d86b24072218c0890aa10cae075835904420caa20acb3b186e2c8428e44099dda1d321f0c81f02c90d8e110888686bb03b47fb806c86b71b4c35a435781d20652058c21301610cc67bb8b9685b72bec1a18a62845713b43d241af8e161c2403e407395c62b2482c8609008a2b5a033cdbf1976292a019c21b1e0100c6447807c80272e1c3b085d708121d7c0098af6802b0a14036401380ce1a74293875d002a1d840098dbb1c321d7c56f85bb0ca23aa40198031197100ce3ae8e1900261d7c56f869d12fa00cc2998067002a1d846dd8aa30b7601cc4658c23177623ac4a2878f092e1302039c2fd0b7606bc2938c6d00b6261c30880731286251c5dd88ed1b1e125c2dc8e5a80e7040c17e8c050176048c198821710d6207c11681ef1e160c6c1d080d68067019c34e852705fa1d7400a84090ec2004c6dd8e190ebe23244be8adf156a2a8c0d7803300e617f47bd8d25197a3e3c2768431180a34cc05d812310d6308c02d8987042e27bc198822d073e07bc18b412391d6048a0d7c52717e6234c42183e1119623a44a18cf30245019e00a8e1300ce3a0209ec22d042d019e009875f00ce2b7a057c4b30df1019e3e983570a4e1d7400a84090ec2004c6dd8e190ebe2bdc2dd80af00ce23a44a18659180a0a7c0e187bc80cf1c543af840915ee16ec1ab875d002a1d840098dbb119e019c2cc8af30de21c0c66e8ae9156a18ac23e40af92fa08ac3d08117027a250c0578ab480cf16ec3ae80150ec2004c6dd867680272e1c03387d50026382c2fa40138026019e0d7875d002a2e1c0338e190ec21d7c5628ad3156a30bc530803314560d6c16d8a4686b7091c5698e19156a2b146178033145607741b1858506b622f460f8c5101ea014c09f435b848e0d8c57b8ab515a62314062835c835f2e1c3b0801500ce19cc3ae8e190ebe0d6c20a8053035e15fc32082c111962d1c5698af7148e28ac4628cdb018a3aa41d3907c8c831d842ebc75f158915fe3ae80150ec238643af8e34835f06bc5c3443b91ae24e44a2859b0b3226cc2eb4415970e3bc45c3875f0efa161402883570faa0be45d3826d03ee19021adc0671af506be2c281ae83e3087c03e4199842a01f2033c19900ce1b640f8833d0eba00542bf8e190ec21d7c5628ad31c6a2a8c293843b151e3a947788a2b148e03fc0258c51101a336c46881c31d5221f402b8fd5168a0f4c3fb419980ce15fc496847c80cf1d7c547875f03320d6c52387d100ce28ac1a28761158a03fc00a8ad30eba386420a907d154603140258ecd18a110562bf892d0fa200543ae87611fda0ee402b847b03aa1054660864c86b71b7c1ad81f083331d7c35281990bda3ebc3ae80150fa215fc70c87610ebe2b145748ad31c6a10ec5308a2b0a4e03fc1a08a8f1de20bdc523820b1546012c6288cdb101a3a444658ea90386031446988170aa6336465a8e7083331d843af8ac50ebe0664352cea5151d06663af8a8f0afe15446e1875f018a1a747788a610eba38643af8199145603fc35288d118a11a9617e875d1c3221c443e8319066e38141c983d307163aa234ec0151c2519fe6278b908cbf031c116422b958a2b4c6db8a2a807300e4115402380463d8a324c03900461a72323c0231bfd18c601c80231825186e01c80231e0d181601c80230c3517fe01c802311e1009601c8023004908f601c802304790dd601c802306e917f601c8860815f00e401180ae829700e4011814a8407008c10144c18072130213fc039004609fa2ecc03900463c722ebc023133507ae01181ea8b53008c01c8b588b4300e401189248b2f00e4302458380461c4a2bdc023007234522b6c0230bb10e8e01183a28ad300e45b241c5807207122afc023007220520e7c0230072073a2abc02300723f3229ac0391e5914b601c80230aad143e0118fc08a1300e4011888c89eb00e401185a089d300e471944e58072143a104c03900460822267c0231dfd127e01c8e66893700e471e448580463922238c02300723a3222dc03900463ac2202c0230bad0d8601c80231d310bee01c89fe85a700e471442b18072008c6fc426580721f9a12cc0390fc9092e01c87de846f008c01c8c66845b))) (q (q (ReplayFast.packedGroup 6 0x2b5c0128a5b04d21b0c3658a4115a60be4235858d0ea62b6408e82bc84d309a43ae42b985f20ae2134c31515aa1f5c0a987151c262b5c0128a5b0c9e25c418e8ad30e4a1b342b08adb032e0754712876f0c0e248c490892b177600145c48b27105a1c2c539811d0d0a1a1c3a985b505f20bdc3c78a411f5e1c241d08aaf01de20ec0e58c4d144a15f4134838d85fa3d0a18ac64d02a72b4c1df8315080e1dac520893115b21f5c0128a5b1c262b5c36685610e921d2c28d82f7153a01b4365820f14e6054c1c68e0e880f24c456c800f004a296c4988ad9077e2b4420384af1246001453983150712354c25cc6f9013e0e2a203ce130f7a2b5a18ac93115b2009452d83150a363f5453980051246101c257c31d1c261dbc56b4407804a296c4988ad9062a146c7ea8a73000a248c54e83bf1c262b5c3658a411d7e31cc5124315872624c456c831d0fae384c56b802514b6193c4b887490e9e1b0c17c8a410ede2f04107892314e62fe47ea84c3062a2b44105870f1ec212ac6c28b530a721012095c20b16cd027e1468287013e005c25784b902550fae7098ee715ad0efe7098ad7004a296c1a1802514b6384c56b83eb15b20efc28c83ed00aa29ca1dfc3bf214d0fae20383eb15b6384c56b8f490f9e0f4c1e084030be61a143038be4880f3d2428d83c087db0f9448a43eb877e0fb41f5877c877f101c1df42bd857a29ca203c2d1004a296c7098ad705f214643a38a41002e2a7473f83e70d962b641078a72877f0efc1688cb70c0e0be41e98adb0f4a2e2c3d743bf85f2290417b840d080e103c7098ad7004a296c4b886870d0a0efc2da8faf15b22abc4fd892317763c0c32484f8862b1b34569402595a60094171c76315b503ee3eb85190a36005c7f6831507d60bc48be40258eba0c747098ad716fe1f5c01287150f462c741e98a73074e127417180fa893b0be41a9841e85c7384c3cb8ad6858f055c1c540fb804a1c5458e8a73074e384c56b875d0f460f4c3eb831d0ede0b1c52082e301f60754512835508410b1e1a982c681f7384c56b875d063a1dbc4948c350fe2248401287150f460f7c3d087c70c9e03ec54e42e38b1a2b4a07dc04b127a157c3ef82a30ad100963eb875d063a384c56b864f0fa21dbc4948921125630d441680fb05c605cc5128025214e143454e805108022904025849d08de191426281c30cfa19bc09480f50ae6310a171cfed0a36429a07dce1315ae1d7418e87d10ede248449487f10fae193c17182f914822a743ea8e2f157e1f7c5128355065603ec27ccad109f22b4a3efce1315ae045c4f580ff004a07fc5fa83a722e91f5617c805305e20bdc7098ad70eba0c743e8876f12421f5c32785190a36005c7f6806d03aa228c012815316911f4e38680ee8fa3384c56b87d105f21e5e3cb8a408fa31b0c6a247c795a634cc3e2c767157d1eee5d48a40804b29cc5938b891c262b5c01283051e85066e3b8892b105a2f740cd4431979610c229bc3250aa10cae0ee858100ae33c47f6848100a50c7619587bb067a384c56b8349068e2a245128a4103ba2a7475f82f909022ea47f68ad10a360c74362853715b51ace8118ad28a6f290417c832b0fae1eec19e8e1315ae1db43a782c78e2a0b1a195ce1315ae0cac1a38a4086571eec3c5832b155e232429b8ad104422a243598923168e2eec3c78393124e40c2359c2211c262b5c359876c8a6f384c56b85370f7b1b1454e45379c260cac5578ad70eda248c5dd8b4717ee1e2c46487bb067a1e3c1c98d290a76150c0628fcf0a6d0cae70987bb15ae2a741a48a89144a0cac0758ad10222248c4908bbb17120be400787bd0f1e0e4c86947bda0ca29cc56785b520422afc6188adb0f821c7c37c8e110e9d1eee7098ad70686296a3d9c2f91bd11ebe7098ad714821db43cbc6cb15390e8e0bd83a284b3096441e475d92622b6239acaf9008a2b4a267c105066e06ac76a40d58a7e456406a42498ee224845f08e61033107be17e877112422c9c5c48f4312462fe45dd88d30efe3c0c19c833703de288c7308c25099e3b520f7c771125620b44918bf905fa03444c98b7d024e09240f743e387c606cc444472b8f4a2c6a36bc0df03a5048e5f8877b024519de17c841f175e34fc0d8858c816b248c46785bb1c2e02d2169c8eb1272251466186570f1e0b4c266850e8ba71d5433b44f98d9a1d220f7c5d50ba62fe45a3853f06360c6475981ef073e1b5c0b244018a32146c3eb8c911fda2ebc0d881db03d21cd215ec00506862e7a084ca2f14fa2ae456b8a650682281a012ca2514e60d2466883d9060a3354012407987d60fb40848017081a01e2084c3eb07da005c28c872b196e1efc342840102120af2200c3eb07da005c20084f8857b0fac1f680170e5614643df8cb70d0a342c57b83e914f21d7457a80450f2e291c5d782f9207629841a182bc8f2f1d7457a8347156a0fac1f680170a321efc65b86870d0a1cac1f48a79008a2b4c3a787492116100436183bf0ee62bdc4918797168e298446280c506511e5e002892319a62a8a3c4c2f7102d1e1e24885d68f030bf477e477d80f2005a2dfc4a30b7e16623bdc92b11da24845c48e508d4f3af43538715077a0f041d68a6109ba17cc53c8cfd15be0be478d442f968e1d5455a853b0a7a10bc22786cf0d262bca3bcc2f92075) (ReplayFast.packedGroup 6 0xb5e08a831d0eca01140128caf1b96182456f4291966e1c7c4e586f9013e01141f487c111522ee4397825d086d078e08a831d0fbe1d9438f86f909420114012879d03c62eb44648f1f1246233c034859883c7004c59b871f022a272c37c809f063a1d9402282b10b1e1eac3a3838b03c6135c7bb4115822a11343ef87650e3e1be459b8045004a077c36186cd0db6384414886610d6a135c86182d70e5e1f0476e908b07a636b40368db10ee624845938c1f158a149c16084c10832053a16bc71f0df2011459b8cc903bd0a46009871f0df2011459b81df1c2204543b2858f0d861f7c250809305ae0b347ab843f05c61d1c03487e283bf1ac459c86ae822b1c7c37c8b371c22077c38f86f91c2211343b28b370db6014c392872f0f823d5c3e18edd21161d3c3308291081a1ad408a813f2186152409b47258d861c7c37c87650ec638443ef84a1166e40ac3dc8069008a00943b68923119e1c94022802515ee1f962dd8ade889b1d9438f86f9166e01142808641087e11323f1c045004a23243b68923119e332c2cc47e18b762a2a3efc0131bc11f5600990828fa3004c3b68b0087c70f8c37d47c781b6030a3e2c987159519463df86508e5b1cb400b47bd8a7614f406785d88f77149c56247af808a00923cbcc2305a50dee0a4837a8f03001443a4097867e0bf404b8cd50f021e0e118813c847b251411e8ca483f307e4591477d950e33cc50f476b950a16dc545475d8df22c3c259899f00d91d1e2a689a309b21be22b1c52710be158a392c91b0b311a8628580168ce73644036431f805200ac18f44a39d5229f20f8c4a7094607c2337ce210a7512e64e586fb08d612e2158c6fb0df23844815408197d60c140408009056119263aa86a11e6118563cc839311b50fae1c482871a590c7638f87b916aa3f4c181cb5b0df10b8e38f87b90f6e1d3c6608dea83430c0c116402595122b4c171866f15b2068452d8e1315ae0c743b88921164e2e241c68025159e384c3378ad915ae0c743b889231776068452d83eb1b1e25c456a87090e1603bc4908b891b1217ce37886130431173e30a8c550f410fae012866f0e4a23242f981a114b62b647098ad7063a2b4c3b88923000a29cc38e8f3f0df20fac3878ad10d9a384432443eb8342296c3378ad91c26009456b831d15a619cc3b88923000a29cc3b18adb0e3a1be44908b89164e1c9446485f30df60fac04f8eaf0f1a2b3c2e78bbb1b1e1b8c49588ed17f225c40b280ef004621343a382190aae138c5fe83d3114a070c47b81c10416081407a8235012d1d1e0d08a5b0cde2b647098ad7063a2b4c3b887630e3a1be456d8921171224a43f88a9d1d8e1b14520820b05751c962e78ad30342296c3378ad91c26009456b831d0ee2248c3b18acf1776363c56d892b11da24845938b8912e21dec3c78d4f054e03bc1c682188b9f2b4c3378ad91c26009456b831d0ee21d8c49588ed159e173c26686570ece36ea378c92312422eec5c4802f0f4119ce5698767004a19cc56946b3926e383a339c7630c8519be569876315b6384c56b81a114b60d0c3378cbf10e629ca337cad3004a38bc3b18dba8cdb1b6c7ca464d8e121c2c07746498d621d3417c82248aff38443a641a183422b4a257c3a7065a0ca41a9822683db150c22981ec83431d8c0d08ad50e3a3cec56c8e1315ae0c743b889211712009456d857f14e61d9c6dd86490cd60f4c7a58b1f07c7027c37c40ab8156092a0d0c64d0dc606846298e1315ae068456880251c5e1db44908b890d162afc567866f14e630c41828adb1ea6406433941a19c262b5c0128e2f157e2b3c0d08ad907c629cc3368c3918610f8e0d0866f15b106863598a9d148200942578921183e2e24491831d1c5e2afc56787830de21c941f181a11ba22b6a1f1c025095e248460f8e2f159e2afc308831d0e122c9c4918bbb12e237243a38a730eba28944d38c4319722d142398efd1b7a0f8a3aec3a7063a1e2c0128e1315ae0d548328329155e23240628c2c8e8f184474b870b0b411c960128acf0e1212bc4918bbb1c5e2afc4b887590ce614a4295859704961c948328a731d2e1c2c03e4725804a12bc495882d12422c9c4948c35063a2afc5678a2518862d140258efd1d1e36ac10c46f1964e38bc18382310d26204419c88d304f2310c339906514e51a1e2968b1c8c9b384c56b8a9d0d961b14326466f8f9a2ed2336c3bd17922b6a326c7bb15a105a62fc81688c930c740128acf1c262b5c5f38abe8be717cc5694003800637ca2faccb306ed17ce3b18adb1c262b5c2f98ad90bea0d241a38343151228945208a5b077a084c35b45f595b6384c4ca8a7315ae1dc44908025159e2e2461887c48be71b8c2bf899514e515fe18283d9063a384c56b8025159e32fc3b88615124215a65c48b270a733d0c2ab4025804a2a22281c6611c1d13e6383870500f911ae7bb84630d6a0c942aa44078aea253a1dfc6cb099a13445c142bd865a0ca4110916a84d30bbc0a9c74b0cda1d32095cfc50a05009654e8ad3004a296c7098ad70686054c38e8ad504d20af456c8e1315ae2b4436287d7004a296c1df879b0afe0e4c1d6851b14e63fcc0958a40877f384c56b86c512e216d42f785f5155e0a6c229877312462d1c7518705039d0c563eb8d970afd0af60a986f115a509a63eb81531c26)) (q (ReplayFast.packedGroup 6 0x1f8e1698c2319721e5e21a84368bf71b3418e433f8832136417e840d066617ec4298e310b960e9c1b98759067e1e5c196833b028610d421b80730c56333219fc41909b20bf420688531c62172c19f83728f2f106426c8e310b9610343ac8c21018a03c429e8bb911823a0c3cac60b05a517ee17e840d0bf63cec71845fb8b6a10641b9878b0bf60cfe3d78e83067e10d63b3831c867f0bf426c8c21086e01cc3cb8ccc86770e3c5cb81f883eb023c0fc876880131a5c3ea8009094621cc09540098d2e1f7c74187d509b2002430581f48013130434b87d50fbe1f8c3fa8009063909e631684dd002d07d609581458f9a00c63ca87930bd20f02004ce830e0e1c143458c2107b21fdc2068009006209dc3748d030f4e149428f849f093625144a18823109601f4435887711020e5c70e83f7086a0cfc0a28235020e0cea018c009081a0f643458c21025600c43d387150e2e1c643fd84eb00ce082c0fa839716f2397a0fac0ef00fa086424d88430eb6220c43e8e5d06fd00c64a289431cb222044b2821f06ee0e5c03e4009881a0f643458c21001209e410290370a4200c40fa812b0ff71f3440e41f589d6019c11881f51b7100c638a858d0f4e065c4a2894310d6220472f803106fd1fde79d812a8feb0dbc19947e38d2e1f8c3ea47ed903a13aa3f5c5ab12a200923f4c16d1a2245b42d647e789d205921bdc6e906f614b23f1c4190fbb319409547d98f7e3c9a3e3c10304951f1625b8ebf00cd19de6fe8016816b149c38480b48c870114007463d8d8a22fa0a5c51f0295077e3aa81de84071b8c10140018602000231cc6d50ced139e30784e68c03148460043e393960f8a2c9c5930c01180e2c98602803b164c00e401f8b26007a2fdc5930bf512fe2c984be8b63164c32140258b6200922d5c5ab004916b62d680248c634514012416382c600920acc1590049168e2d180248bc7178c01245e78bce00922f5c5eb0049169e2d3802482ab0554012415b82b600920b0c161004917962f28024896312c401245e98bd20092316c63d004918a631680248c4f18a401245e18c4e00922efc5e1004917762ef80248bb7177401245a98bb6009225dc4bb0049137631c8024897b12f401244b5896a00920efc75703bd11c60148630870713741c1437d85fe16a218fc31f08e1080e34b837c80030004101438d86860e323e1c3411da519de1a986768f771e2c597457b8e1a15ea36cc5930db1021629280848f23368471842e985d238c2265c6db0f21116626584588b7f14842df47ab86a2312a367c0290d9d1da648f8c888bb300b42ec475d80d634e2195c355065519561a986548e8f1604701473791ea3082308c0450c2116962d2844c8e5f448418144138826106233ac67509451c967b78e308e3f35947414713974a308221ec43d208d1b9e6df84ea8b5f16bc01245b38b660092370c74d0e920bc425c465180861f1a15ec3491455004e00982bc85b7004c16d463780264342033c01300cd01ce00980728c6b004c8aa433380260cca126c0130499162e009858a8c23004c44540838026020a2e9c01319450f5e00983d68b3b004c6ae458f80261f722c3c013213913de009858686db004c1b644eb8026292a26cc01315c513060098afa86d3004c1b4436780260d9a1b5c01306d512e600987d8889b004c553443f8026163a21bc013159110660098ab8881b004c5324373802628ba190c0130ed10c760098af48607004c57642e380261b8216bc26706be01420c9ca670b76297206dc14d0b39011600980db008a378206dc71f0f722d5406d83030781036e3dc879301b60c7438f81931a560f1a06dc7b90e3e1e541818010813f1b1479e40459f46036c16b809f0eca1d8c1f482e30e5e181c5308045004a1eec5d28af715d22b141a182fd0ee2248c4908bf11776234c7828b27183e330c24b868d0e1a18442d040db81b637b2171c71f13960f8c5dc42d781b61d8c56f8fa30ec629e43b18765008a00943dd87630eca01140128af705ae182456242d78ec61c7c3e0809f008a00942dd82d705c623a43618fc30cae0be480542e3808a00943b6892315ee0b5e467859b1776174c5c2837311a50a46546825d8d8a2a0a0f1c6e7150d036e06d8fa283bf1a3434785a08257004c549411580263f94549410980262b2439b8a7c81b7045438f86f90f7e1c7c793872f1c7602cc31a8651013e24c43b18765008a10fc009833d05e218dc30387bf008a1e747ab874b201e03ec33186c30dc215341af8bad01b61dcc389892081b7004c0848b00813f1c7c0228b370df2027c3df80db115204ac3978f270a0218dc7ab843f01f6262a095c09f01b604563b1807881b7027c3df871f0df22cdc022902b0a3210fc06d8b3f002e0fc427540db8026027c3df871f166e40ac28c86f9008a146c25f87650ec6128432887b71e4e35ac30386670502077c3ae86c30db62bd43ce8bad008a009484387731246233c6178598813f04541488b37051a1c7c37c809f07e2005c27b87ab2055027e00981150522078c59b871f13961be404f876501b61abc35a86db00a609741c583211eee0ec419284d91e4a12e42c340db822a0a440f1831d166e1c7c4e586f9013e1f7c3b28045004a36cc26b812b1a6e0e2c06d87630726030c583877101ea248c4908bbb183e0b5c3c787c515c9) (ReplayFast.packedGroup 6 0x34fc434872c8d13005c36d858d05de1b84775851c8d0b12ec37c467d80da056c2d646678572199625d86270b5518b61d483ab129d17ee3e7903b05e63662091c9211712182c2dd8122862b12d42d541d18fae0f041d68cef0a36428c68d8bc3062906d608681d1129206d431681c08ba707442c644b782b600921a6c30f069a1b9a1a0c4b7081a0d041b9459b87da0e2a13ec089125a329c13e894e8a83058c2d642d185a20b7c0a944eda02a054216cc6790e950ae62ed85df00d905c63eb82b8829b1b342b0405985e20b643a74009825600240b8805907b605342ed85df1faa01b417b85fb0fae21a43a983ed0cc9053602c812b001205c41ed84870bf60532243c1610c5216b2220c5190c4e1a12214c36b08410526348814887b704ac02c817100121f542ee88d886ff056c154cd9f02c5016602c812a85070aa41758b9080b305c402c8e3100120eb47a4423d898a005a02cc009001e04ac2fd805903aa05362b0831c80b3130402c817106de1064290800f0e1617043ef8e83050630840d788310bf604ac004831d0ac2065c11e8b47119e12a41bf837307b610dc30c859b0b320534375896487b715843c587a907b50dfe20c8c2104fe113211ec009050604ac2608c2100b2106400787df1d0606bc2fd823d063a15840cb88cb128611341bf8767086d0f6e1f387d713ee15f428d86830ec2180a1bfc5210c321e9c02d837987be0852141c31d02d6002409587d7001e05c4366856103aa0a0c3c4806c850704ac004800f02e21b342b083e703aa023c3eb8e0f119a07e44aa8d3a847b00243eb800f0982308438a831d0d9a15843a58749032e0bdc28d852d00da05ac0d742078db61f5c17c81d5173a205a0e9c3d31d7d05c6004812b040e1f541418e83040e38c43ea812b0666128c02c8009098208f418e86cd0ac2074c34886930dca1bb436683d9163a1064610894512862304440837f06ee05c43c686af035e111410f80ad0a81074e0cb8c210eb6210c442894503a60f641bf837702e20cfe34381ae852f3fb428d89f684ef05542d7423d80b2106428f8796845711041ed41d3908625140e94207801224c409541d38dd22c720a4c6930d9d051e441894506f20ddc0a481470dd209dc03e87a70c3a08520dbc1430b590166095822b067e08ac00484c108c60164718870b0e12074c2ba8581086e0dcc0db8fd51fda128c2068005068221d46688296836f1134214858106e615d421b85450a92118c61086ad036e0be417b84eb00da0d14025816b03b60654077883b052e05ac35680ff0c9e0c742b0819702aa072c40641b781fe1f5c434874b0ea63444333867d0846109c2e983ed05be0cf474184a3002e33440db887b040e16ba0e9c22b001208f418e846308c21f5c3668e0f0ac2075424385f11f5e152c265892f05ee3c84029842703a60daa243c56103aa023c3eb86830d12393c3d4874105f23fec232c4650d8108f6004822b047a118c2d4855117a610a6707831c847b08f414bce8305070c7408fc6cd023d08f623180591c623fb42068fd5094600144a189b30c321e5a115c0091e8a1f52050c6db05f20284357400980120c72027c329065a08841b6400980121d8c741400980120a0c260823d08320c74027840d04560c0c36686af088a10a43b384370a3e32f421e88bc845713642da85cb1c621e641de812a809f0c7400484c1050608f402784a30ece106426c843700e6147c14b843d117a239c3688cbd045613b432b8f5f0f4202ec16a84870dca343a368c5b50b9638c446c812a887b2e2442086e50f41013e0278009063a04ac11e8419050613043b3843700e6147c18186d109b21abc22287291c62172c276843d1d911ca636887fb1fe61c9c6e9443d8dca329216bc2f905ae022a115c4d9086e01cc11542ef8da21ca411d82ef0d821d3421e86ae8c571b6c61d42c78db61ce43a582df05b20e2211ec009060604ac3ee823d063a128c71884d91dd60b1c046840d000a250c3b38c31086d0b1e3668eeb09461e7426c8767086e001c497904f1b62240c19e890106e508f63ee8e3102560024181828309b20c743b3823c84eb1b342658c3b058d08f636690151dd63f542608c21086e103c6a582f9099630ec206850702ae038c11e838b018621dc1e983e701ea09d40af440f9dd61b3480a8fd51c1e18ac1f383e50b1a11940af8ffb0a0e103c3a4462b8d9a383c6c090150b220e2c0ab892e8b271b4469a44298ece01ca141c28302550a5e26684d309a20a5c595428386660bf4206800906060a0c1aa83a7006607cc71b845f067f17ec35742838eb2002418184d906e60ccc17e840d074e0cfc21485b50506164c315833a8b270024181833305fa103419f8429095a0a0c88b859300120c0c19982fd081a0cfc21482830b6a0e9c1b9875909b201ac26f8f4d052a18ae0a18435086e01cc31542838bc6179c03682230f0a0a0c878850196160222214c33f00120c0c19982fd081a0e9c184830706e613642608c2110a638c43fa87af1d061fdc3f185d1035e087c21487fd071600942d6850107d91ff60ad81630436301c14187848fef10d403947e385fa1d6426c8c210fc51fd617e840d0666214c71883730eb213642dd87f50eca2ee421b8073028618ae3158cf28feb0ccc17e840d10a638c426c85bb06e61d646108e830c16))))) (q (q (q (ReplayFast.packedGroup 6 0x17942f7812b058a006c07583c307ba119c23e882b1cf63834066447d98d61dd44908b890ba22a5a233c891050e1d743b486dd003e12fc2794037a03200da0a1c3f1003d00de3cc84ad0bee17e469685e50bde16d409582c5003603ac1e183dd006e20ac233814315161dbc635892117122edc54b4143a1e211f43ae403787ba1dd44918921119e2e2401b8c6b0ba22bfc5788acd1502293c2938f18806f1d7412f814307a617445738acd0bfa00da00dc01b05831d9c547401b8f3212b42fb8d2d0036152c2338021065a087431a401b858a04ac3cc85ef0bca12b4160843f00a2154c00d85fa85831dc44908c1f15be17f45438527058117f6304860b159917ee6358a8d0ee224845c48c1f0ba213f42bfc6c5155513f663585d109fa0a0e5738cf31599006e69685ef02d20a0c00d80890b1e1b5413386bf0d7a15fc22145d1976e263c56045af98d62edc56f435b80220ecc231835b0aa91696218806c89fb289c1298a3289e732d437e447d83ea007a1e1c3c308f90b161629019152d0b1608a84d7183a0b1419e84fd09e604ac2cac79d18d601a42c3ca8d15061516362905689fb0ecc78844fb82562a340888a8289af421c09544738c4211ca263c1dd0b02015a0d5c1ab1f3112362a885550cd2135c2d544898c16389220ec06d1a5a1f242a8441380ce1dc2201c4bb0b55068e2ed82b91fda0bdc0d1842684c7014413143f79fc202220d2c4b50dfd022e1f18b1e80cf022c03381a50e3a0c72033c08b0012022c0338637063a0f2676386f8875b17f44bf434185f21f041e486d10daa0c72176c4bd0df107460ee85fb03a23afa173c7cd0806428c1fe879b091a346a161c4fd0c890a2e63f82c283730bcc25a8fa5004a16ac0dc828a85870a1c88c83ed0b4e0b9a12bc4bb07d9070e2d781b79f4216aa0d2c08b001104ee25d91190ccd025675789cb0df212ec25e84b507da005c7ea815c8117095c1a1813b14a206dc31d81a50726019c6f383410c6e0cf417c81c307da2e4c2c680170d1208ec17680950115070e033863b0daa18dc17c834304ae0b0c0a78a5d034a0e4c1a0833d0e4e1d342868517075a10740e181d70cba01b44758bf10eda164c2e843ad80ce18dc17c863b0daa1c9c3a685170a1a3b1c1a182570586053c52c8a5d027629446f38a69036e299c1e98c0520ae251c2e888ed1656279c26585b5096d0bce398868484af06941c98067068218dc19e87b282a3095c37c413b8c7618dc1a081170686019c6f38a69036e299c09d8413034a0e4c19e82f91bd216943b38a5d0b960f6452c858709ce1db463a85fd091232f209dc0670686379c53483d906de06dc31d81a507260d0431b833d02761cbc0d28393067a0d0431b806705f237a431d83431bce29a42d286c520ae1d9c0a7413b85f237a436a8eeb202a23342658c3b03ae03a420e90a30d1206ec0a88545027506de31b8067068206941c98343067a06da16dc6f91e7e095e25a806c834b0d0c53081a50e5e0d0c033863705e61c543fd8ec714ce1c0c37c82da834b019c36d8341034a40540338c3b01be095c17987150686379c5348637067a0be43a5874d0fae1f342868a5d14ce1db4491892112562eec5c488ed0f1e16d42aa869508c629640a78d430dd5095e1798715034a019c1a18de714d20d0431b833d0d86174480a8c3b01be29842c98ff90d5e1ac452e846300da0be43a68ec703ae374c26384fb0ece1b0452c82570dd6050409b89450a8a03d46118c510b550bce0d283430682019c31b833d075a1b0c1fb85d10b02077480a8c3b178a037c53382f30aa10fde1d686c3034a019c1a183410c6e0fdc533859517761e3c2da81930ba2405461d80df0aaa1a542318a610b2601b435881d702b216b401283570c8205b47ea86610f69174639786c50b4916be80a8c3b0a8116561a18de714d2250c2ca87a087ef06946328636875b0eb431b876d12422e241a18de714d21e8c1e987c4875b1db44908b89034a0d0c6f38a690c6e297458e8a5107ee299c1d6879919d617921fbc3430eda24845c48de714d2297458e8a5112462eec4ad878b0f1e1e8c3d08d890b6a064c2e883df0c0e184c10a81af0b5a0b6c1d4c161196a0f8a179cde714d23ebc17985b51f5e318c6768a5107a60ea420e41e79712167c6998218834b104c03383431bce29a41a08637067a0be40d28de914ba06dc2d78a66836f0be46f48a5d1bce29a43e68c93084e16d40e188730062079c52841a58686379c5348637034a29743768a6707820eb452883d90e521b0c3b690571246181c30588810bd206dc1fb47298c6e1f3403383431bce29a47b48d3f09b61c542d287a3128a2fc4088872f119a2982376c4130686069452e80671bce29a431b82f90b5f172c3c78939126624ec5f88b8911da1db4361827b0b2b053c161c3430b2909ee3d0883f0cad0696209834312b6019c6f38a69068218dc3e287d703ba0f4c0e88a6704f623fc3c785b509a6175422083ed18ae294481985af0eda415c491892111022e241fb83771d6a1e8c5f581a5058606622d7c3430c6e16943eb80670d861b1469f8a610e5e163446684cb02aa18a486185ae84f724e44998bf117121db413d87a288e711cc2b3428b802e0a2c61946eb980a30c41e98a511faa1072372c3d307b210747ea84a28dc30f24368c7c105f2) (q (ReplayFast.packedGroup 6 0x1dca0f8c3430c320f6417e892312422d1c44088cf095237245c48b27183e0ed42df87a70702063c2d08717072a0dd20e5ca570a3e29620c8c5210821063e0818c508073295c52c861900710626498801081f3012c3d58127039603e412c41518a422d1c29e853b167a233c0a8844b08e105462908b47119e2cf429e822d03e220d423a40f38c1a0dc432c40698d9e0c6c01bc69b0c9100467d18010803716dc00cc60b0a4201a2008c12b152e00640338011006e1b8c079801b031101a60a88920803304ac54b83eb002203cc00d818f150a2a2c3b58a6b0a4201a41d98923003224820c7c011006e0fac079836f12de0a243618b7120ad06265b8877112422a1454585210b6e05463bd8508817b1ed41778660802304ac54b8a8f0036004431b8771006e1b8c05e8c6b0ece063a05ec0370e3a1be425a82ed07523abc4e582db1fa60e2c5f685eb0a810046547803701e61c7417986f905da1bec25a801120aa17ac2d185a702a20b6c14282ab05020fd4196801701ba02f40c481c0806f00dc095416f8b92096a0b4c521168e05ba01bc03707d603cc00d8169152e31ac34b8a85058216bc4a18947119e23b454885211516182c2db8191083a415a160c8cd088a2a2c0c8c521176e16dc5a04169806e0fac0348923168e006c5428a8f0a420fac079801b119a11143b5853a80d31dc478f833d0c6e135c4298e3709be0d8a01bca9105822a5c034816907d62a3c4668445006e06443b886372046135a0c8cc6b0eae1d54079892312422d1c4408b890a7643944df85b50de617d48b740378eaa00dc31b877112462d1c5fc8a530eaa383c46681ff088a19bc78540378766214c58485b50bd617a45be803700d901a654b8a8f02d20fac0348767150e25ec5294069919a1114811876701e6135c3b88921171201a44df8a870322214a1f5c3eb152d10762cc8657085a1294249845882df233c29e816f1dc10fae5478a8d07d613ec0798a8b00362a144b189211712362414d8767150d0fae547876701e601a21ebc6fb0df224dc86186b4805700b4014802b1efe256a1e3c71312b50ede5ed896c876b14842e18f50870b145423b40f382562a3c3b380f2831f315c033892117122c9c8728beb150a063c54343138daa18ba180c6cd008d03ce54b87cb00ce373c07985dd17a90ace30c8cbe855b2fdc5a388d313e62d72055cc1f0a3e31b4729863d061602aa14dc51f007109b631480168343188c0828ed4831f133c6c5875e830b170c734416980362a1201bc22311bd006e0958a8f003600dc3dc8eeb0d9a30aa00dcf4500362a5c0b48a8b0c6e1dc44908b8911ba05a401b8185151d05a60b48a8e83170c040d04169806e1b3480a8e0f1dd6006c7e987991a5a05a42c982af05561d9c2c887690a0e1b7418641858d9a40547078eeb0bca1e6480382b3058a061420e87b50e3a16b428289df0d8100de01b8a8e829f13fc25f40378ec600da09ac20516a504ce062869c8017002c21984f4815f2b743628a9e806f0b0454b80af003600dc095863701e71dc44908b8917de26fa01bc0f3006e2a5a079c5e5015e3d1400d87930f320e4c0c783c71a420ab4159835b0aaa1534062843f026604d437d873b04da001c4a684a314a218dc2554037825602bc2f2801b0c6e1dc44908b89006e155473d80df8b56181c4df403780363d1431b85e5006e15244df85e5029e45bc17f8614815f02bc06f8a970256179469683b51e8a006c31b8b7f0ba20f4c1f540df952e04ac05785e51a5a0a6c2da8f4500360f5c08b863716fe17441e1879f05921dc449588ed14a62a445418a8b01be1c4c38b877b0b72196410c817501dd037e31b8b7f0ba20f0c3cf8771125623b45298a8301e61c4c545877b0b7219640bb8646815f3d1400d818b0f323f4c1db812b03c616c431b87711242307c1898ae7159a17f42938af90e3a424c4e580af203e39ec06f8554862718dc3b889211712078c2e883c307a61c544e580af062615442aa843f1cf6136c6469093051a0e1424180c30a1619da189c9cb01be10fc0c48dc31f5a3b7c2a681c11cf6136c6469093051a120c35041e3896a0ea4012418b8012062c2468555088a006c31b877112462fdc5298a91151a1a2c54186c50d561e641c980f30626078a1ebc63709e5062e00d8f4508fa1e6424685510aaa10fc73d816d121a16ac0c5816102c6141467180c107ae2a3c11cc6d5047112363cc83930036031431b80f2847308e436040f381e61dc223ec15b02da15542a680e9087d063e0c781850aaa39ec012435b9cf61bfa162c18f030a05b42aa401ba032006c00885f702561234810835b07660b145468a9715061b143ba8921171212b409582c5003600442fb848d20422a1c541835b151a1b143ba892117120ecc54b80eb08fa18644df44f3951613cc3b8448da0321232233c4670f5d13ce4908c1f0ef912367a2801b076604ac2468a9718d63c7c4908b89176e2a2a246c48d003600441d98c6b0bee0d6c09584b50b56181c2c38a96895b01a44df448d858a04ac00d83b3002217dc1ad87cb058231ac21f877112422e2460f80370ba213f455586c515e100de01b855088fb17dc2468fe288cf119c60f877d1515119e4908f1e87873d543d0860b158105b6012816d0b5900de3f587e90a99006e80c87991a5a00dc25685f70bf2) (ReplayFast.packedGroup 6 0x1dfc1c68d4c813b093406a8067013a1c741e38771124624845a38bbb164e307c3878f0303622b345d6804105fa25ec26781de83631dc44918bbb1e061c3c49082590fae20743b8892317763c0c3878921164e2e245a38bf707ba06c47518041071a0b0451f8a9b041623ec22486ce85831dc44908c1f171230241244259950e307c5938b890a3e39842cf8c0901de0e3410c424d802203540338acb15de440417e8aa917c61b1403b910312462d1c5fc8f0511a614fc34684d31c8a1b3a06aca5f006e104c49189210ece004460f8b271712256c08b8a6714d22eec5a38a5903963a14604804100ce295436284530e1e2d1c0b281df103e259406a409d8ece02720f7c771078e05162ff8922813b003c008824d1596042c4bd40378ec600da01cc011202500de3b380370606103420c837302561f5c004871d0fda202422640378022019c0a2871d007200dc55e8a2115762ab407f8771150a248c4908005183e29bc6288094806f004401c8067006e25e457781ef15e100de01c814500ce00dc5198611013a293a01bc039028a019c16083c70ee2248c4908bbb17f22c9c60f8f030e1e0b9c068825905fa264c54380371f7d0b9e5118e610342077c4bd42598fae1c7440e825885830044880801114620344008863d155100e60a2806712b6297c5348a57143629640e587710342248401c8b2719a2294452982898e3a02520a2c011049a404c033800f028907be5148ac30a3e03fc0f7414580222bbc0858a3122020bf40a2425b82c2121c78682b884b300446bc83dd177a096c3b6892b105a254c4908c1f171224a43f88923168e06c422a870f0082156c105807d18122f8415d8214849b00446744243950205a650e8a71006303fc6284011802224c4018414581a20e92084c3ed002e075421040a784161a2c5fb8bf90e0e1aac683831b08a20e5c1f08fb0813b090c5fc89231de90266364844c808f2c9c668403180223cec018801101320024018c01118ca00443e68047006204240b4809d00221f340238c57028a019c01880a70eca2ddc5aa8763032216d41c983c10986137c53c86af0d861dcc4918bf911a6291c49a8e4706322ad421781491549029e126816900221f3402380310602029a126c16900221f341808ade82d30044632816883a31074578416982d205120d8cea10416325a0c4c6130e2e38920b4c067006200440c4819102d2356c0228c570ec63f0c66c8b1083131d940b4c0110f9a019c01880070ee2248c5a38bcd058102b6305877112422e243d087170176248c46785b70a423fac77085990ef612a405684a7027904266f38da8813b00443e6809c814f2be478d8a78808f2f340084031802224c400880310db63da417c8432806306240238011006204240538437159a2b0c52c87af18ca01145568d9d116e2a6a084c01116c206c2053c047028a029c293801100ce04240b48d5b18ae1d8c66c8743162105a60848067008e0514053852715e22bfc53482fd0d16234c491857f0ee504260238145014e149c01880111d0601cc1268d5b06820422053c0450c222be2023c0a71b9e029c3ce81d10f96019c01882890896315c023896d15862b1c5388d9d14b22a6c51186c50ee6248c4908bf911a62c9c3838c851c0a33540b4819104b230620b4c0b71102004463281310e0a3a8c291837c808f051430c85270512004405380310f3a074417c87cd18ae0b9c36a81691a1e011c237822f0d82057c38a81d51a063fcc1e9851b0782108a0b4cc5700ce05a486e8a7682d305a4345842d145105a62168a2c808f315c0338527008e234c0b490f485cf336437b41d183a200420b4c8751c29029e144844b0f3a00c400881b100ce05141de836f18ca064408d82e702d21dc46ce80a714b10b9e0088c65006205140c8828905cd05a630c85b70ee21dec5bf8923124202ec0b4883303cd0ef60a2879d0362019c2258031077a2b047878a70877b1e740d880670896051420e8c570512149c30c83bd0d163ef21deccbf14f50b9e56e8ae10d161e740d88a5d05fa019c22588d3124602bc3b941b180221f341de8baf093a21cc0d882e68513112c0088f3b00ce062401884030022319455a86e315be418465f877114f2006c14444598e2a2072225c01101320022216c3d9127d011e30c8562806310b40238030886700443e68d17186d011e00887cd0db6011a216cf3b002100c60088c6500610966008839307820c5c26182050fcd00c60c487670eca096466c803115ce3a0c5788aab157a04b43a18aff14d2263474180670ee60bf44918bf7168e1c1c5ae8705040a073c2e684f90936234a018c189085a1d9c00887cd0d4e00c43a18d5515bd10b6004825983121d9c3b2801101321d0c0a2842d15ce2bc45558abd16862d1c4918258885b1d9c0c48145002202643a186e30eca10b4558811b0c16252c82b442d8e86019c3b9801b15bd107656e8f0f14ed05160a2801088231b5445e88c7164e21c470a8993045e07fc16b440380221f3443641d786aa075c073814087eb11840ac434f869e3b421f5c40b08d90ece10287da86e309e41a143638aba14a429587828687100c2d68161002d0b0653a8a7714de2d0c536410f8b5616b43f7810e85130a2400885eb0bd201b4145c28705150a2646c801085032b14293916684b72ca4373425980ce))) (q (q (ReplayFast.packedGroup 6 0x30320bdc01100561dc44908b8912462fe40038135015e410c83187a10267004438a8a7f1312025457e870505fa07aa015c135005602ba053c0951d5e1ccc3148342805700dc2d483dd0ede248c0158005006e003c38e86f9012a39ec51b855518ae04ca015c0110ede248c5fb8bf9005624845c489290fe229348218aa902f609340538a30849b00443eb85a903ba0fbc22086070c5234bc4d980170726131453f40a793d60a8c1df80a682f734bc0bd8c0c82fb012c5ee413582fa2a34008813502fa1b545788aef05f2087c56e860b03621dc210fc01103262bba0bec011026a05f458281cf8c22003a0bec77102fa24840e787670e06077e5418039150d073e0be813505f21b540c9876712422e241e185d10f3e06c438181ab158106c649588ed12422e242dd827a8357307c5c485270c323d545f08c0901761d7a0c9c6d5001e1c7479b415d82ba005a0bec135015e05f409c417f9242149c30c8d090a1105f60088b4b00220474572860b05fa0be436a89890ede1224491892112561c545fc8b89164e23b43a68ee71366143455485b90cae07ac2de820d0da6160a08ec01105f21b543eb8f370ea62aa438a858d0d8a04743b78c6114fd04d609a817d15e1027e60f8b890a4e027c0d5898e82fb0f743b7892100222bbc00786e3154200e43b38ac2826b02bc01b81350e3e00445828a4f1dea248c3818aff0e3a1be42508bbb0e1a1c3c4c681c90306219449487f1041614cc12a8aab1dea248c5fb8bbb0e1a1c3c0e4818d106e05944678bf9041e082c224804b0316000434e831709d21e3423a4135815e00dc1ee876f124624845fb8bf917122c9c01581350e060e340bb8a3b00721d9c51f41778e1e1dbc4918bbb03921c340c1886505ca0594077870312422c9c5c489290fe2082c1278d2f1dce08c43c6821909d21874284413580221dbc4918bf717f200ac82180110ede248c5fc8c0d1a5e05ec1538921149a24a43f880a715521c1401c87671595029e0088bf917ee14cc2c1818302ca1a2c432825515521124025818b03d6029c42040af94d202bc529813516f502be5298011015e0be436a8a6914be256c533800f0e1a340438e850d1e6e29740c9860b02ee1b1452a41778ede2f04490892b171223b44d9865b02ee143a057ca53015e297c51a8ef5124229a409ac011164e2e2452f8a67001e1c0c38e809514a2315c06cc3d90a9e14e2057c01114be28d477a8a6914ce1c0c4908a5500721d9c52c40418096010204fcb89007214b47aa409d85e2005a020c92b105a24845c480ef02ca20ec40f8ef301b100e660f8b890a4e263c7aa8c0900b60b243af403780721f7c01c831d006e00e47418419010610343b380111c6213642e584370082147c1d64041802238c426c85cb00e6335c21b40398022010452b8ab315762a640888923000a29bc09a8041156600dc5588a990072011455e8a8500222aec52b811112462eec3878d8f12d21c34077886302ca0014537892b11da24845c489290fe22fe45fb86c5023628f44eb8255057611240258361031620643bd404180ce004401b804112f22bbc8288add14be2a843b88923124224ac5a38bbb18d22e2459388ed001e1e3c3718045073e008c578844f1f521dec6a7854301a20e3417d4041806e027c02087af008a1484007801115522f8c08586c500ee0ab44914041802200dc04f80af013a1d0c0208af6815f04e412e8040813b00dc3b88923013e05f40028041015e1b142e58703155629b40078019051101063b88923168e2fe4387804117ee00ac04e40418eae01020bec0370ee224843b3814580222b945828b891b122624831829b1595027e0088de714ce256c52e8a6914aa172c3b886c508a6027c491892112561dec387870d17821d645a38b89164e23b42a18d4f02f603bc7a182188273004454a4069808a003c02e40418eaa1a3c020404d8512003a020c68d008201a201bc04d006e0c72069c3a10baa034c5ca404d806e013455a41358c6e046c1a6405f8a5214ac02f40d587422f040be8b5080bf017c03e8895043e115c09a407192fa0122026c03715d2193c01b80710e8601744be8aa308a601343aa868f0d1a06c431e405d80222bda026c76d187a248c494820b040a08345a382ad186a1d6430d849b00ba1fe445981cf12c205fc505804c813b1dbc4918bbb1d461c343878f0300fa126c44b4071806e2982024c1450ed900de04e87df0ece027421b8e83081a00dc06a844d0106019c17e813909d604ac00886d5081a0bf438e8e310fae077417c835f1d7e1de445583cf0dca1d441f680710a1a128c024800510ea228419a8499045e11bc59641398022113420c851f060638c447d81390d1e1a340d8c70f0e1a1b3a09cc011089a0c0c20c851f1c621bd43c68c6e81ab002404ec7630022027455d8abd14ae019c5598969006e1dc4491892912422fe400287f117122c9c3878a6f042228f44eb86c70e1a361415d807d01aa2ab42be80531dce30346978a85042a03141c987d703ba138c09c84c5203503560088a571576019c3b88923000a29bc1088921183e2e2449487f1022e2a6400886c51576295c3878bf912d228f44eb870d1b0a0aec000807d0b2e016c6048214813b1d9c06a8067049a02745788ac31cc225ec0d08771124624845a38bbb17f22e24593859f1d0a) (ReplayFast.packedGroup 6 0x41a68e830002000c206803706f20df438e86e3086e0c0c0e98c21032613ac10580af09463cfc37c8faf1cf60bf42aa80c50356302a1bec0030002103401b837d09461c7418181d303261bec275826f13060f64433887f177d0df62d480a8815f082c0028b1307b2213c4a185c70f4a1e8c5f580af0c3e39cc10c437980020c72001c0010fbe000c189c001025501be38e8eaf0df201bc7088312800700041a6843700e63a0c26c840d063a000c251830303a630840048703009a1c742dd85270df212842cc88d7119e22ec6118943127602ec3d08d8f015e242c73c871a80073a0c001840c86c314b46ca8214805f362401787a10f46184c1bc40038006074a1a6c0010869004600886028683004436c42038022080a19cc01118510c6e0088790863300445b443018022180217dc01117c50ba6008910085cf004463d410b8022042a172c01117d10b3e00883fe859300441e642bb80220b3a156c011138d0a8e0089062853700443e84269802241a212ec011225d095e008911a849f0044428424d8022462a11ac0110e49021e0088086843f00444c4420f80222bf2102c0110971074e0088e30839f004453341c5802228c20d8c011157506360088ae483070044582411980222aa2083c0111595036e00883d081af004457740b78022293202fc01114fd003602f83a907da137400640af8e1e1f4a014c5a90b550006000802915d102a61d4805f04ae0092034c7d701ad017e09a83a9132d00ae30581b0800300a4034802900022a3a013c3a907162e5c1f68279001b12ec2d94001805600a457c8b9f16fe02a43ac800117663d0a000c0370a6600a40578a6100be15645dd870f12fa2b7c3868d8f031a02a45fc8165004e1b0c7e182f90002003400286c701de242c42582350e06173c3b8892b11da24845938a7912fa03bc41187590be6155c4f78af307a60ea419c80b7020e2ff408c838b07261c42000c60b09d200040d88c72804f15643b7892117122c9c1c68bbb0e1e25f43868d8f01de242c3b789211712009c38185ce804f2eec387897d0e1a363c0c688cf000a03bc485807d1062036c006884b10c6009c11a876f125623b44908b271712208c3ac89ef067202dc0838d4f17fa04643c68b5081b71dbc4908b890c161224381852f0b7602ec38d84ef18aa036a013c76f125623b44908b8912521fc4105870304aa34bc15d85cf0306009a054c0370a6600a40578a6100be2b7c5cf80a905fa1a6446940a992fa1dbc4918921177600145c48b270e1a363c3878a7901de01f448581c505fa234c66c868b0a6a0ea42e780a90c260e344f740a99c4a19ac38a80a9097a1c042d9828d04f107165c4860b0e0616ec2e7850880bf25f456f9061158a1dc4491892112562fc45fc8b8911da330c386870f017601f40c587590b2e0814000831700be1b140e281838f1a353a02fc7590ee2248c5fc8bf119861c3c386807d0b2e081418b87550306243c4908b89017624ac476805f0e06173c3c684e48317307c5c48c090ae105ee13c85b2826b178c0f140af815e00a403440af815e00a454740d587b2378a057c0af01aa0be43eb802b005200dc5308135124600140bd8a790b52121c1d48cb50b5a00943388627096a360a0bdc02b00522be453080af01aa00dc3a1800514f205dc5158bbb03921c3c5fc897d0dc61dbc4908aa300722b142ba817b0e1a1a7c03e863f0a6905ee4be870d02ca25f417e88d3076613a20bbc7d70ef2131c7ea413580521d0c3b740d78aea16a42f083ef021d03560148af900560354057802901ae00da08ec2e3013b1f5c65a87490e96146404e40d79f861aec491897d12422e2449487f10e1e00145fb8533148e29e4105870d057605dc2d48487196a2a8c2248d8501de0594431881f0316272c17682e50d3a02a44f580d681ab00a453040af801e00ae02e80298ec600440148b05039e0044014802b160a04d45ba804d03a500ae008802915e22c1409a80af006e16a455586c50ede248c00287031502047457f4029802200a401581350daa03540bd84b9001e1c74037420d8ee2248c0028a6a83d745bc4df417b806e16a40bd811d001d05ee36a8037015e3cac007871d18ae05ec314862704d2005a0bdc5a90b5639ec46d4029805604d4057803700520044577817b03a712e4090417b80222bbc0078a450b5204741ee820f14ed00a6008802b026a00a425c80d50243003c38e86fb0df23844791862e81ab00440158a94805302bc09c80370b52193c299800f0e1e1c3408e8f2b18ae0f745e08ca901aa00a4202411d8e3a0bcc1768eaf139609b42a0402b826a00ac08e8011043e05ec577411d805604d4090811d02f70be436a800f11c60bcc28e8d00824304d4015811d0ece004405782f90daa2b948318771197e248c490892b17f22e2428988ed024104ce0088acb14620ba41f98dae824300443d0871514fe262409982890e9a09ec1068afd0a1a134c296865d02f201f208ec1930239029e00882e903a60cd2015c011006e04d4057802b15de029c003804d14ed029e0088a4515de16a41ee820f14ee029c007402b8ece00ac0038135015e05ec3b889230e1e24ac4768921171224a43f88bf917e2003c381870d0e3a025453a8a71129a45bc51b88f91986355c05d86c70306219448782550b9e1c6c1b08bfd0242)) (q (ReplayFast.packedGroup 6 0x29a2006c2f902e21f5c7ea82c6800f001c000800d0256006405e800880330be40bd8008800f00640038a8a8033001c54b80070272006410587708057139c5434019800e04e454b8001001a006405e80070ee2248c4908bbb17120f1c529802f152100660038a97001a001c00c81390ece294c3b889230b121dc44918bbb1b1e248410883c70b96125412c40198002003477584cb0032060c53486110ee2248c407800506262a0200cc007027200040068eeb0996179c00387670ee224845c48019006a11f200cc77112422e244918a53000a07aa003c019001a2b9c0158006806f2eec5c48b27039206bc1c68ee70a5a085430e87a0805725d452e8a9f0ee20bf4491892117122c9c60f838d1dce1d9c56080390a4e2f840c78dc9095204f2003c01915ce25d40c68a5d000200340038ab10ee2248c4908bbb17122c9c60f8f03005602f43b38ae1158231dc3858c09071a0922015c18d0ee2248c5588bbb1e0624845938b8912ea025457087670e162b0463b838d0581001e00c800d000200ac003818b14e900ae0008eeb031a297417c84cb02f6179c3b88923000a29d43b3847c803300ac10f8183006e00ec0d885b70ee202b400c403b8056060c01b860b000200343668eeb0ee224845c48b27183e2edc3d083d30e2a00ec003805f1faa1d9c0838e7708de1b040fd838880770f4c77586cd05f2132c12b8fd50ece04cc1af803a806f00ac0e78183043e0004006803703621dc449189211712307c0d380bd0ece083c08382a305d2021c2cf80bb1812085c17e84a90206372411641a78ee2248460f8b271712248c0d88183043e0254107838d05fa1d9c08382e9010e37240f380e389521f1a01bc02b03060034000877112422e2401b80070316017a01bc0011dd60be4265817b0bce1d9c0838c3108fa017a015c001001a00ac05e80e30ee2248c5dd8767006e2af41738a6915fe2eb45be878f0e120c44153814911a500de3b88037034e295a01bc77104ea0f1c01b4275956e139c56340e380560004006818b01c5082e2dd892b11da20b44908b8917e2182c09187a101761dec6a78b8f0ebe1bc4169418b8ece103a071c001001a00ac05e80070ee22dd46d4895f031502f635987b4805700340718771124624845a38bbb164e307c0158abd05ce29a4308878f18d20e7c61f8aff0e121d9c4c68bad159a0e1c2548dc90b4100ae000877105f21b340158095017a046c1e384e70ece2b1c01b8a58817b1dc44918bbb017a294474b820a817b248c5fc88f90315025638e8095017a383a071c2f9000200343668eeb09961dc44918921164e0ac4534800515023f5480a8c3b01c609d40ab83d3054a030a158c77102d60004366802b0bce05ec105831302b6153423e856b0b59082e3b8892117120f1c0c58a5114c6354419f418b9246001401b8a7a82f71b3438e88ee801b003418e4099875202641d58fd505b612d4391817a81330b8410082f104f100360c58a9703162a2c006809903162a140038139056229aa0c5caf915be01740068099156a1dc4000911314c2248c5dd85cb0f1e0e4c1538b47178e24ac47686971b1e062c105409981320c72170c3a90402257426e82790d4a0fb439182e08133026457c418b8dc6008c26684d10cae14ec30385210401026604c8a8b001a02640c58a8502720ac63b880010d2e294c4918bbb0b961e3c1c982a7168e2f1c63484e7150e0ac401b8a90856324ac4768923168e1b8c00d802307521334268895d0cae150c30380c501a216cc50f84bd1939062e0c5877112462eec529827b0272172c799427b8362001453742558c0e080204cc099001a046c12a8ade82bb0ea419186fb0df20b6c176828d09760eac0ae425580021b6c3b8805d125623b44908b8912462eec17c802b0b961e3c13d83930c0e0804530820b92462eec4908b89168e2f1c1054201875216cc25d859a813302640c541a789ce29620c5ca5d031a015453a4099813229840c5805500b9062e02f895f14f600dc3b84099801a19b4000400d801a0c7201bc92312422eec5c4802f9b1e00ba01ac205006900360068a8e806b0ac438a87230f421e8c303860b07a60d0c09a83a90069003657c805d006e001c0068adf00021dc453c8921171202645ef8a610ee2248c5dd8d8f125623b44908c1f171224a43f8897d20c22a8c5628af3148e02ec70f870b0de21b2c03e80ef0316067c0d3859710c619742b38201091e095204cc099015204d414582258bce01b2006ca6115f200dc003805d15be1dc453c800d124624845dd8b890e26082e6c78af3005f1c2c384802f00f900360068adf00022dfc04cc60b176e1e8433583d30e2a3cfc1f18225180e0eac1c54037951e298402e83210002000c04c820b15f21dc42308463006e000a189c15b062500de7ea82f90db630ec61b803702c60e3c5cb838b1f920fac14943138bce05b2105c0010db61abc000409985f21b6c35780a11876405423186a51faa132c0ab865107160144205826a806f00ac56f400380aa29e2000c001000601141ed400386f200dc000812b0006000418181d3032602642754037806e0c4a07acf3f0ce503067d781dd098e3f54036874701820d5a049c0930e421912057c2fd0daa0be40e9800507b221d419a8337168a08bc07a837305ae1604263903b17a63fd201bc0010012) (ReplayFast.packedGroup 6 0x40c0998619086e041c538805514b1006600180011dd6001c3eb810f03aa04f400c820707ce034200cc001000e003400180e9021e04f4057812f0002001c006800301d2043c09e80af0ee2248c4908b89164e04140af871502a600620afc08f0122057636690151c1e11fc23240af8002001c00180e9021e04f43eb815d081a02bc741415d81d21dc44918921164e041400c80e90ee224845c4800700061f5c006845902a73d547cb413d8fae3bac2c0813b0ef22eac265413b8b021b340298447202a3c8436b4133826624843b88e8306e6320c21b413397122c9c395412f9d0613ac1b984a3069610da087c003000e053400041058306095c17240af894602bc21b4103830629a458d8781150103e61c988ff15090276206809d094503a63b3800281b731e43c7408780aa1dc44af80db14dd000e001831c802305dc0088053010d036e06d89228007000c54740c183de2a12001caf900062982043c1d50fae131c3c480c08007000c1904043813e06ba008c7d70b0205dc0ee84c700a63f5406084c505ee0b0c00b400380060034003804307ce01fc008808700b9036e5a386df118903467ea8428802318cc0ea87d70afa04344fb86830382146c0c3801080ff18cc0ea87d70aea015c3418893102d010e02e8003001a001c021807f010f1dc44918b47145625ac55a407f8fae15f40ee82dd05e213146b88393173a3b94361819c8087001c3eb80010aea18b406880db1f5e010c17b86c30ede24845c480e900fe19ec85387150f460f4c04340e98fae07746f484c50846005c01e829881b715d431687d71882154400b83ed05e204bc04340d18aea18b43eb86db02ee010c620855107da370c1c5400380060c7204ec41903a6281c1b940438aea3ebc17b809d0ea61d2c4348739008619ec50782df00a210946ea826706d5010e7d786af1e4240543a988690086198c607857280ff0dac213407b950228cc5038abc801b001c000800d00f601fc065812a80ff01ec000800d000e04ac017800880f7000400686cd000e01ec03f862902c2121c2d985a91f4101fe03f86cd0b1a03442d482b901d203e400b40d180a2163406586cd0206005c0688369020a02f408780db02b60b145cb410f9fde16aa082c23b1239040e36685190c4e06dc2d68eeb02b61024036407f8d9a01fc081862902c23e842d9410380fe1b342c680e9002e034415c80f985d61d2c33c874c81a31634366801701a2032c3b381b701b6056c25b8ebb0d820c340fd839081b71b340a982d105d60b3406d838881d31b3428c8627036e102415c40d18b1a034436685190c4e03a476282b881d31b340e140d185de005a065c0cb07ce096a065c7d70d9a163406581db01a1032e3eb86cd0b1a032c068c7490e96146c79a40cb8fae177c1d584410479031e3eb81711faa1de2043c36b083d01ee03d8087030501ee006800700f61d9c5298a5914a200040178a63018e286c023c0470ee1031e52c81cf12b600040878a5703961dc4385892312422d1c5dd8b89183e3a14604824907b21c643d1407f9dd616a42c085511c1e37bc0748a4880f7001c006807b0272001c006820d00f7193c000802f0ece01ec10f810700be083c03f81b105d2046406381c5019602dc12b8411142e0b3c1278397072a113c2b640cb81a20bfc66f86cb124624844958c7117f2372460f882d0ca6151c7c680f8818f01ec0008767020e00bc02f807f0362046417482ff041e087c3278097016e334c4918921168e2fe46e488af164e307c70e8e470d26016c053856d089e14fc0658e051c2a092c08282330431029e6588cbd089e052204bc11900be0bfc000802f041e041c10f87d70d9a1a5c123877904ae0e4c0b3809710ea232c0538e0500b608bc08282d703fe341c433887f1d261a443498374812f0bfc5fc88811b9212a4683837704ca0a74424407f820e1f5c00086cd1dd616a408c807f038a025c66f80b70996076c668844110f622e406386070c5236bc2c6801708de35da063c5a90fae3bac26581db08820be436682c50b5a16ac211815504560c3204bc00100fe07140838047808e248203fc5a90fae1b340ee83ef19ea37bc22086291c1e11fc0fb815e80f72e7c04b8767000200bc5a38bbb000a09ec1db8f0314f6426c53887090e161dc403e82c1124201ec03f8b8906c1025e5cf8001021e16a43b3802f17f2001447c8a6d14f629c43b88921164e307c62b8dc9020628dc50e90f508e62fd40638096821f16a43eb86cd07de18a42b0410392422e245388d33183e29b40178a7b1dd6132c01a816b21ea11cc034c361035d00be36687b51f96140a006c00d025600340348007021e0022006caf914c22a3c034802f000e0004087800d12fa01745798a47156a040c562851f1cc21dc4491892117762e2460f859f1e061c2c604836100f9040e02e8ab5021e2bcc4be864f015a2a8c5158cd30d9624844958bbd171220b4384870b0205043e09d83ed02ba32d424385db05160ae2081cc4d01de20ec77940ad8bc21f5c0ee89f70afa1a0c28d851905723f541f68ee280d301a404ac1831d06021e5348055150101a601780070006128c0958009000210343eb81d3000a250c1ec87a30e2a22a41eb400394c2000c02e402f805e2a3a01dc5a90aea178408740358c5637ba017c00700d20c8200cca81000a)))) (q (q (ReplayFast.packedGroup 6 0x88c193800081a32b7c14f8e971aa2184c1828b1d1e860864326875e81930004827806c80771dbc014803b019200f60008575125a253c03583b904461f5c17b8b0b056a3f2485c827d06ba00f4358854b188210e434040c9805202f4495882d17e2254c063cadf00cf018c033403b8ede24845c48a79005202f401d8adf1aa2248c5dd8e97164e220414f8613060a0f6458e8f431d6a1d7c38489ee8183022485c40bd80020d542bc8a08814f2dac6684047860a1dbc49189210916234a014cae915f2011c0148a79158a2ad40d0830507b21dc47df89210d1615a2023c029008e29e41598ac4808f000401480a70b52463c53c8ac5008e28aa053c0290ee202764908b8920c20a7a014c05d00522ba204bc3d9060a2e2459380a7136500a657c80970c9e00a42ac897d14f22ad43b8892312422d1c05e870f013a17fa05eca7907b20c145c48b27053e029e7a18beb014d02d600087d7001e0d4c17c84010346331404340af80c623fc1d188c4812f2ba457c8771125623b44908b271712248c5dd802914f22b7c55a870f0b963a5c6c4870d1a9e0c1404b40a78a9e157a04ec5210b82231418580c90f79021e0078cb50e9d00a657c809d1f861dbc491897d12422c9c5c480870ab200a453c80d5148e0a7c3bb8305163a3854702861d1e861d7c11880f7043238ac12540a1800208741098faf0b49027e00082f906560d4c2ba8c91093a306c28d85ed0a6e075462090a7141e098a04ec7430ede24840438001171215d44968a8f053e0d4c3eb86070e8a11ea014c5750b5215342f08e7b0051021e02e808714f22be435d892312fa24845938b8915d22eec3878adf053e1c3474b8d51060a3d0c3098198810f2a3c04387430ede24845c48af915be182c14f40878002003c04684b5229a021a04bcf4313dd025600080eb2042179c2f18654810f178c13c831480f7018c5788add00cf16ec3ca4063861e000202dc5e105720c5433e4055833e018a01bc93d1c4900665e3896880230a1c15c400d890e199400b400b8bc6118c25a84d509c10006033800080070e742e3878e8003000c3b18000800b16ec5584001951e000c3ef8003006a00640018001023e000c6f38005001a1ebc022897d15e62ad452385c105fa2a8c66986cb12463dac385842e800b002c0018de7008a1ebc0068af3000a25f45628aa31456291c17e80ff19be1b2c02580e5124224ac3498691164e307c4168efd0502049c32f8604800b003400c800b0006379c0088a791546291c0029184801b0064000864f0016000c6f387af001a00dc62b8a79158a2a8c51580050a4e03fc41488751196248c2b28efd09e203f43c38772806f1b6c10386d08033000c01a80030ec6000c3d78de7001600640c88ab50b822e840f740198006006401ac76300b90066001876300021a5c00187af008a379c0058019006a1f040504035948e25f45518ac515be001c669401995c2260456385bb0c12149c3b8892317e22eec4678cc3092e16642648022801b1f0436d82f90dc1002e3b28002800f182405a400380062a5c001812b000600d41b7801901d2003409c800b022e0302001c00d01d200640c8803703063a0c5348acd157a17040018a3314062aac07f87c318e2231c2b2882f09220d3a001c037030629a400680e90032064417e8abd1d06034c2e0898d006a0dbc0008003000e031c05e8a4f15fe2aac3658cd31ed6248c349870b02a100de01a836f003203a400680370017002c0e9840d06e6106467d84368017064404f8771078e18644918921119e2e2460f8be1035630244c780bb18a235fc00580e3043100de01a800d01d2006400180070002031c05e8009032200dc10f81cf020e06c405b820f05fa186408c86cb19a63dac491892912421a443498b4717f2233c5938c1f076a16fc1c0818f00b6052c0a4824b0432362c11983df1ae609c41654037822e1dc41e381ef1246248452b8037156d00d600c80e9001a00d408b805518d60254095808700f500d604e803518ae06443b8809f1242186421e81aa80ab00040038003005e0034074801900aa025c0c18e8314d2293c54080051246334c5554097822e315c0c8809703a63084206844d09d6128c20c843709820e641ec85c10c3208dc0b380d3118221ac72c8f8f063d025e0c88087043e073c02f8119020e06c405b820f03e2334a043c1ef010e295a02ac001000e000c01787d718ae0034074801903221b343bc8ebf07260f4c02a818314d22b3455e8a8115fe2aac2e0800510ea36e411782d703fe0c5c433886f10fe3a4c5cc8bbf04e6029a02ac001005e002408b81910ee2248c02a81ef012e073a04fc191086e041c52c8a23155a17045d0407b9f6e041a02ac27b14ad00d60c1807b14d10066074800100061b3400680071dd6006402a803506ce02bc04f816b0d6201b415d80d105563222068c58d1dd61b34358806d202a3c8415784090a0e14641868590815f014c0684035803200040018eeb01d2003400384cb02d617c401a809f952e04ac1e38f1f124204e454181df035e027c54340558032000400180e9001a001c057805306ce0154068c13b1dd61b342c680d080ab31ac0818a530266186421b810700aa29c2068c5811f0a0764358806d1e420abc20482d91bdd02be00c8c6b0002000c77580e9001a001c26585f1006a) (q (ReplayFast.packedGroup 6 0x4cc3b3819081bf0004079812d00521b3409d803f20462334861812f05721dc44908b8901be2a5a097c20519ca1052096c001005203cc77586cd027601b4076816b025a00fc811876718d61dc44918921125622045c48c1f105a04bc7fc8013152e05544a982430726054c1bd81ae825f081420a412d800200a407986cd0276043c775806d01da179c2aa846117b204ba082c78f04ba2c741ec83050e2a2ffc1bb40c380020d542c08a0881232a643658a3c807f000401480f30d9a030c2988763007e05240828103024e1abc0a68091011e1d9c86c823f0d821dc438a89211712054a081cd8d149d00fe01480f30d9a030c3b1877112462d1c01f80050206052a01fc0c3005203cc36687630ee224845938b89124622045a3810f0d5e1d9c222824d20ba03443858709025a036c01f83d91c0a2c744d9839d17d61c640d48198807f018c537803f14e104b63b1810f02a20972061c02901e61d8c3b889211712307c061410580521d8c08241278d9a1abc8618126820b00a4079810f025a1dbc5f886cd020a1abc222815d029a065c0a3876703222d8c55e817f1559051e26985c10f1a2adc55e896914de252c3858305028d05763b7800519ce052a0acc3d30f4a455a096c76f12422c9c5c4892311022d1c082802901e6043c36686af088a430c093812d02a22f041ce876701a2093482e8b1d035e0f6470283050dd220c403a41518d9a1abc8618127067223f43c683d9163a0c144b3412d92be29bc53d825d0e121c2c08941278d9a1abc09d87d7029a18a40ea81271a7601b2089c0630ede248c5a38bc10746150a082c0290ec61dbc4908c1f171200a407980c3800203047758fed0d9a04ec03680ed1f16408c3b389030486030c0a68faf03b613b2061c0010d9a40543b3813b1dd601b4076843f020a15440c380c302260244047815d0e2a054c14140c180023bac7f686cd027601b40768f8b0182179c194855106aa1d9c21f410f8d9a04ec38e87b51c1e1abc4ef86610ece256436040f381e6003a080c0010fae0d540b981dd05e20bdc2208421002e06ec31481370b3a039c6ed40f381e6011454b80f3008a043c0a8812d07ba1dbc49086e318d60402096c0450dc600a43088c6b16f604065c48b27131e036453840fd94da29bc1e58a7681e705440148763021e1b8c079819102be0f743b9892312422d1c04d81ab00722a6c0808ac281372af4096809b159900e654c8abd00722ab2079c0010052057c1ee81510ec6043c371876f124224ac5938c1f105a03cc327832b02aa2a045558a4f159a28cc2938305197203fc07e804b0c2e2fd477e858482ab307c5938b8901b205a2079c76f125623b44908c1f164e2fc408786e302aa074410585bb0bfa330c386898d15022b343878c950cb20c14079864682ab2b0454f803915cd052e55e820b156100162e08004821f0004014814b021e05dc38e82f30df60bb4761815502b216b488b82b905920a14193832d01ba0db20acc7af0296043c1ee876f12422e240b3415580020bb437c84b50df6055403682c9050a02fc196415585da055489b815882ef1ebc0b8c2050241059e3038250821f052c01487af0c221d9c087877112422e244df860702c31c7436a82f30df21bec1768ebb04722cb411d89df002e0bd413086311a0219e42d6414b80020544014813d02c20f743b98923168e1c743d786e30df21bec17684b51d863fb40a5832d018a03c40b8877312422c9c5c48923168e059c30385ad0b6a036462f4171825a192a0b3d0970ee505860af8028827b1c740af8015800204f437d82ed1d8642e407680150111057e38e83c882a31d9c01440d9860a03620a5c0011fda0d5419780dd01ce00520a4d023000104f603585e3037104ee827800082671dc44918b4715d504be0ac816c824f0ae43148276823f1f5c0ea86290b15043e3b88921171200a41fc810f095a1842087c205024200a2082ca33144e30c451141038a423e22072d01503e500a6014805c81ab2ea400040b380922ad2014c029151d01e62ff8a848053000406a8ba90102000406a8ba9005201143d7897d14f22bcc5238079145602cc32783051546337c0258923124224ac5938c1f105a039455a803d158a10ac14080ff01fa0f5430b85d681cb2d1c29084a90e1609fa059c029008a2bcc4be87af15be1dbc00380e5158901e600087c106aa040c0ee80790166109479c8cb70fb234ec39f86ae8207045c0228af312fa1ebc56f8771000e248c56285ff017a2ad2074c049144103963b2802881c72dbc02440d58c8600a6547805d00522be2068c3b712d100a601483208183034401d80d50002118c23086ad0181035600085a90d6a15541ae80890a3612c477b40d1800216a40ed83bb01da06542aa8f8b07e900ee49780008053000401d802917520202063c39b00fa1a1c011408195461b2c523403b8002034401d876f125230d44918bbb168e156453c80290d2e2ea4040864f156a34142e088ff0a420e6c39e8b630092134401180ef1a12226445a8aa3148e18741c24081925620b45f8855901022e3c063408192422e2406a808081a31dbc490855914f20344327809681a31dbc4908b271712248c5dd8a7912fa0342040c921164e2e2449183d901022c72010c00100d612d48a68fa504f200847a68c590b55034e0008fed00da) (ReplayFast.packedGroup 6 0x35c11a81b100a6046417d8077124624845fb8b4701a607743eb8173098a10841f382dd020e00fc03840d3800204640d88003074e06341a080c7041e080c38281ff065e031431e85430a4614942e68208818f000c0138144813700040018061039a41941aa83a7022e014c1ee8773124624845f88b47171202840ee87d702e6131421083d307ce0b740688071013601244c78aac81432d1c0078029013e2dbc4b4409f8092027c55e40618002000c8328355074e045c3d9811b016a02843b8821f0306035c08c818d05f6248c49086c517ee2d1c5c4814506823624013820f03121c14101870706c207fc03e832f0b9a018205ac00105f20e9c5dc83e90f82457a050c00302360284059c0b50e8502863b88923168e003c07180298002000c1d383a9004e2c7c47983d304aa415a013c001074e009a010c5010001000e00180290042421a043c737009100860008ba90006008409c404796c600b40244003808e000c01483471bc9011e0008ba900062f4402e80218c86000a00cc3471479000e00080290032008484390230052008400c8c6b152e011c3b39087022a04e404383490522000c82b860702c2003a043c2a10001011e000802900422a5c84380190ece408c2ca402180020064014833d014202cc6d680210656077402386cd027614c404387270b1a031c28d9027119a167422f81bd01ba40f2063c00103ba3ce4036846901ce40f2043c6cd0fae22ac00086cd0276240a023c001014200a40598dad00420cac0ee87d700a634340538117067a0f7400180868043000405980291b5a014c68680a700320cf433a80a10042011c27b81d7018e1db436183dd027614c403688cd18ba117c06e81f30282174c20b40c7804234344908b89068e3a52023c00100520cf402386cd0a623bac7f680e4808f00a41ee876d008e04f400740b381420064014833d016602f402b8149032502f600087d705f21b541958ebf0f663fb428d874b135e16340df859c8167028400c8149016602d60af800e8167060c12b80d70546151408c40ab81c20002053c347016d029639385170e9902863b380188087117c466403f924624845a38c1f190e00fa001c0fd0eda248c4908b471776034400185ff155a2a640218038813f17fc04bc0671561017e05b83510389006600c8a8e80af0d240e2401980ba0004014801900ae017c04b8dad022e0cac040809d8eda248c5a380d10165025e000805f00ae00643eb8029067a36b468681dd00a60204043c0711bd210941c98fed07a60e0c28d8c7d20ad01c6000832b05e20bdc03882b90202358c2ce40718c4e09b202fc029057a000402f8ba900ae006408b832b1d7e1d0c1e98af920ae01c430c8aac80bf00045d48019010e017a04ac0011fda324424090a305be10e202fc00105f21f5c028840100be02d2043c00117520be402b80190fae00a419e832b0f663fb403ac5db0a36167402fc629010d015e00080190fae00a419e80571b5a34342be81dd00a604fc08682dd05e2109c21283931fda0f4c1c18ee480af000400c8029067a2ea403a805f00ae025429085c10e862d8c016834901d102561a48a2080af000402f82f90fae15d449680a1013e098c85181e903aa015c046405f80023afc3d9805f037e0ff47f6851b1b2501d60008ba9003200a419e85e100be014405a405f80020a5c3d940198032017c01480810eda0274686405f800200645d48af90e8602743b6404797e2048c033835112ad006601480471b5a045c040876d1a1a0084091801880430d1c5214019808e00a46d680810eda248c5a3833d1776017c00c8a791d2e01d434b8921171235440108913012a1c248934095818e1e3a010c001005236b419e80211fe2034a03acadf0002011c0148dad01021db4491897d05c62eec4908b8914f22be44b9800f00ea1c5437c8edb096a01b417b88ee80eb3dc404b87a280bf000402980bd0af220ac0da8e7b0129011e000802917520af408b80750e8625f4024804715f2252c02f4095814a003a03ac0011752003c0008a7900ea2ea43a1876d12462eec57c89730c0e24845c4888100520cf404a8213064e0e4c0824095812a16ac1568fa4812b000425a84bd01ba1eb203ac001175229e4014809506ca3e4c4908b8900ea003a04bc6130af501d6000808d0bc6144418a405f84a62ac2023c0010af202347c084df105500fe000832b03ba06c409b80c5060100a601f8763005100fe01f81830052011c12b8fb701bd011e01f8029008e043c107818300be095c09c83050232087c0a480c1016e06c4365876f124624844408b89164e2fac58e8f430a9e385470281b3043208c441b849f00ea1bcc4204047807e04e401f80d70306017c01480a703620464362807712422e2459380470a420c1406c868b1ea5011e06b811900ee24845938b890d8a060c055864f012e036434580468157035c0d8811900ee24843b3818d1712035c0c1821f020e0a8c60280ab0b3e116a053c03f01ae060c01481190d8a1dbc4908257014e2e244c780df8ece041a053c001007e035c08c86c50ede24840c1805f01be193c19581c5014e025a06fc03f01ae0464362876f12422c9c5c489231102060c02f818d1aa2095c1828b1d01b238145f58f430dd21bbc03a403f80521d8c01480f3025a043c06f877117e200fc4668445028e))) (q (q (ReplayFast.packedGroup 6 0x4d41d480e300f60e3a00cc03f0006005c0588575020a090403f85b51e26153400c8fc7051e316c0558b908163000c020803f0fc201fe00b80071472000c5e08393189e2e4403dcec301d5010609a83a901c62e5c1c78371050e089201fc321002e001c0018dad12fa009c01f8bc100fe001c6d686bb17e20104001836f00f61c34072892b105a02c40338af88163289c0be8a9e8083293c0338a42807f000c01380071b5a1aec29985b50b7617142e3803f0aea2a7c56e8a4315ce289c387804080ff01fc08e403f800615342a880d90032272c147810f196900660a8806d050e0d6a00bc00f008a003c01f8017003200ce0168a848033000c01f8017004a00cc00c8a96807f003c0018017007e046c3b689211712307c0168003000e02b41d4820101a6181c0ac403f807e003a049c2f90126042203cc3e5051a04ca01fc003002e046c03c802d8a421704001836f0eda41245b18923054e00b4268803e80f3009c0014017801e011400b40638eda01864908c1f00c1005e00b832080c3001c54b8a1f00622a1a023cd4701b5005e0078a8f000603f400380ad01360be4058808d028a055462d845d0966091435483ed00a2053467b826a8027000c003802501fa04d41d480e3011a01b41c580d90bce0792003c04700c2035400987630102004c00180070eca01e43b1801700c2035484387af022e1dbc4918b4701a217fc55a400780261d8c03080170026011406a908700c61dc43d78af3158a25f40038ade80c71d94009404180c60102000cf4d0001022e045800082ab0fdc000404f809e00020a9c46b000105462188000829b12740004147880200020a2c4af0001050631c8000827f018c16940fb81f6000209ec32b000104de031843a816302c400041339e960002096c6350001048e7c5800082431adc000411182e60002087c41b000104365dc8000811302240004105925a0002046c08d00010406422800081fb2f3c00040f384be0002076d065000103ae2c7800081d33fb400040e792060002072c0630a1d038e7bb800081c33de400040df8a62000206ecd4b0001036e472800081b303b400040d3963e0002066c32d000102d6194800081670ebc00040af87620002056c3a7000102ae1928000814f088c00040a18436000204fc2210001026e1a98000810f0d54000407980021efc0758ff904be3c5c0f087b117ad018600b81390c86004a023c0170271004e00b81390002000c03080d5002e045c02386c3010204ec0438013210e14c43b3877112462d1c068807905722334006837f02d9021e03080d5008e1b0c09d809e808f000c0308017022e026c04380a10026011c542401380021b3482780eb1dd63ddc00940a18002018404386cd209e035404fc017025d026e000800300c2035400b80870d9a413c70788cd025e086c05082b9218600340b684b70551021e00b8a8e80df0ae40064061802e04e4053806107ba01bc043809b002e0c62043c3dd002e421c0018087013e2f02053c01700de000c05380011f5e003c1d782870cfd029e8c78000814300042d4918e813f003c1c98011875200440064087810e000a006c00d0001021e00085b5001e00361d4800c802300441c7406f80c2005c08b83dd013e01bc002808680df005c1028003014201bc00740a1800201841718017013e421c10280030fca036c1c980cd1d860e245c885771a3d027e0308017040a028404f8017152d0286000800300c2005c10280eb014e048405040a78002179c2f1800f00da0ea43ae40a180024084190409f824202767e1800f00ef000c0198018805700ac5454061802e04e40308077002e0a4408b809d008f1704023409d80020a8400b8a8480ef005c148806100ee001404dc017022e021e0238a8480ef00041ac80171e220e4c14887e12091011e290804680c3005c09c80610006003c012c001179e0ea415c800d804a003425a833080c3005c03b8a97001e08140018033003201bc3a1403380020ea401940198eda24845c48003075200645cb838b07a62fb41fd87a30b6606ec38a806080ef00041ac80031e223ddc09a800e80c312f405582da80670a3c4ae81a51eed0066000876d12462eec00183931eee41243dd85b503c5005e0008003039a000400183a700320d5471b83290066037422f88cd00ba000400c8355000638dc1d383290066037422f80c5139e419408b88cd0102005c03081dd0fae131421083e705ba0272030c76d12462fc45a3809f118a25a200bc0010032000c1d389cf06aa38dc194803301ba117c466832720ca12c42218321004e15bc23c81f50b560fb400b85b51e960adc13780ad0002000c04083a70652031419381ff0eda248c5a38ab50a8608a429e802d0e6a1d5449588ed12422e244918adf0ef6353c10c849f102608c4523403f968e2eec0574019807e01dc0538001000601dc0e6803f06aa41941d3811700a60f7403081dd0fae05cc262842100320f9c16e8071010e25b402440778002000c8328355074e045c3d9811b016a01dc10f818301ae046417d818d0d8a0444491892112562fdc5a38b8911da0d04063820f04061c1c38281ff065e03142a185cd090a01f441d8e571b122ff41b040778002000c1d383550f6602d48328117016601863b6892317e2028201fc001000641941aa83a700c2073404d8183016e) (ReplayFast.packedGroup 6 0x2c3b18001005204e2000c0010052002c3d7800d000e42ac4918b470036013c06288c51509006e014800b000e42ac4918bbb000203e43d74001803e000c00580310052001c3d7800d0066013c00d80d9013e00d41f88021003a24240004035806200a4001800d000e007c019801b013e013c06c83891f920084833800180da118c000403381c617b40a9401f801600a4003803308cd006e001800d0016001c1b6801b0f5e013c07580d90142007c19d8143017d007e3d7838907160a4c05f808f003d00ce3b2800a8063011400540298006002c1f48133021a02b40068007008a1d943e0802901e2048c06680f31a6207e43db84c51bba1902014c00b0f82011400183e9026604343d7800d000e00a40c081ad1a8e007400f80fb00b20a4c04480f2805302b421184c505ee07e406680d9180d002e003800b0066015c3b98921183e00340188139000e07140c180290362001c0e287670032041c1518ccc8067002c09c800d005600c6005805c8033032c001400b8016003400c800702290066001800701ba36b2005c00b0062003401a8018806300e4005c01900161dbc4908c1f00662af43b380308073003400c802b800605240c5400b80562a5c0158019001a1d9c005876f125620b4490892317762d1c01a8037800e254c5c48a8515222a1c2cf8e85034201a201ac00700061b3406a8eeb02760db4071806d01b202d2015c019001a1dbc491803500562af43b38acd0d9a01940938ae6806b00ac00c800d024e006401587670016001c3b7892b105a254c4908b8912462eec5a3803515822b845588d330b3e3a140344035801a1b34003876f1242307c5938b8904ea00d4273860f1aae301451081311972359c6d740358e12001c3b7892b105a00344a9800306de2ab4134870b119a1114089402b80320304006400b801600d454b400b801a1dbc00c803500161d9c030400b8ece001c001800b02920db400d806f00562a12005c003000e05241b6801b001602bc06c804e801700ec03686b9001500d60068019004e000a018c007155a00c4510402782921ed4366871d03f61abc14486f90d821ffc587814e804b15d40828406803701ac05380e080332a3c57c876f001a000c06e8025003624ac4168019004e00d432789211712248c5dd8b47148e2bcc5628e850b3e068407f836110723bcc094804b154500d656f8af909ce2b12013c003004a003406e801b00321564013864f15462be4019876f125620b44908b89125230d45238af300961c2402a80350e2e00da01ac921171224a461a83611166145423b889d113607f447086250175009e56f802700370094001801b0067001c3b7892b105a254c4918bbb168e000c1b785c10a4223fc0248e4b1cd600b626880e4804b0c840068025156a00f456f80279546006457c80070ede24ac4168953001a000c06e89211712291c579804b031236240cd8068804b2ad40068321007a001c3b7892b105a254c57c8adf00062fc4033801b81320c8200cc0071455004e2908184801b003401a800d002604e2008c06f01660042009c00d0036083c0128007002606c406b8027005a148400c80b700be3bd41e2892312522d1c61a87050e0e003400981b10a42193c00381c501ae087c18383090f7a170c2ec80ef1d4e046200cc7d7003100b6327800d0216083c00380130362035c02b8773124624ac4b2882d0e0a1c1c3b38b47000e07140d8821f020e0ba425487bd0ada05e40678124804f003406b80130362006c107829b12461c1449588ed12422e245a3818d0306001c0e2821f00ae36240c4836111661c1c03e85cd038e033c0f6401b804a000c056800d0306001c0e280d70036004401380b700be00b477a40278fae01e4056809b0125006e371800d0306004c0d880d7031a0a6c00d80c71241004e0068139002600940068007038a1d8c0138183016e046466f802d9242307c014c7670051004e0068139001a035c00381c5004a004c3b38107004e017c05b8ef5125620b44908c1f171203fc3d78183041e34cc016864f02320c6c025847302520d840ba88391de500b600681070306035c00381c51dea24845c48d33183e2c9c10f818d0546062465c80bb06c636ba009c007001a07140228183002600943b38057020e1fcc01840298062041a012c00d00b9004e02280030082004c05480ad064208042d19092801b190c0064019800602b40a0400d801e00640148033004a0034001871d1e7e00640378170804b00a400c8033001a1844001802500ed00a6001800d0e3a3cfc00c8029000e0db400186f9139604b4113808909660382014c019002600343b386e3000e184485581df1241004e001801300f50066007800d00321db449080030dc61c7479f8047005201bc0168038805300643b68923168e00fc01440478ece003200cc019001d009e00180ad000e1b5404682f9014a05041f687d7008e0e2a00cc003001a005e38e8f3f0116272c1f6814501b203d2006c643001e0064013800d000e1db4016892114422af45568c1f0061003600183a9002e003403f82b8802f005c00183a9015a0804069860707a6415c57c40278032009c01980030752018c02d807f816602e2031c027002f2a5c00c80170139009e0018027003200b455a403f8eda00b45f88969012e2af200cc003002e00fc00c806300f7)) (q (ReplayFast.packedGroup 5 0x340058027005d000e0058763000200140018007083213642e5800b001a1b34741800f086e01cc28f8065027e3e1c46588e9118202ec6048991165605bc6a082d4801b00040028003000e0f6c04180451d06106400685c10a42003c21b86191c96230409b400d800204ac00080030f5e3a0c181800700160034327800f086e00441b9844d0106014400984eb009a00040028003000e10641a2804b010a1b2428f84a306660f646688c8f10f214d461a88b30e1a3a2a009c7d7000e002c36a809b05f2051c08087510572047c2c640118006003c00687d7000e002c04380bd00a601c4088807501d100360008003000a1ebc7418007083213642e58083001e10dc0398cbd118204fa003c0010256000400580071dd61b3409d806d0022052406080e909d6048c3b18e83001a030c0128faf03b60dcc21b8555032a0d2c230815709450036000800b000e1b340088eeb01d21d8c741813b00da052427580c101ce0dcc0078437087e03fc1a58551057e128c0c383d30715001e00087df000204ac0018001000e0c0c0058703002e1302003c0010256000400684eb09463a0c0038373001e10dc1a58012801f1d9c005400d80020034095800b0daa0be43eb8f370ea6146c04a400d8006002c00681710002003427584d909463a0c003837306060ccc0098003000a0d141ec860b136625144a1887717760cd464f870d0e1e3a5c11880f700fa05942748535206d0036000800d0255001e000812b001e0114003400f8002000c07684a3027a13640058e83001a00542dd860b1366250c5dd878f001e0e4c38e80a30241005600680ed0027000400583db0e3a0052006c0010016057c004400b80020c72003c001001100160008c208007074c000c0050272001c00080050006037405b86cb0231001e002800101ae1b1408c400580161d8c00080130206001c6d680210016001400c800d0ee224ac416892112462eec5a3801d0ece00da00cc0130036007c002c021000e004c6d6800b0036000c1b78771124624ac5a38bbb105a254c00280190b8214842ff88c50a7623fc067802c80430074009809100010016001801b0016009c3b180ad00021b0c06f813b000a0a540ad816300860322002c007002636b400e800b003600143b88923029623345a38e54803f0004361813b025d007600d801300160004361800700063bac00880e3016a00ac1b6401b80260f7400040138016052400982910001004e007815f0017002c547401181b200ea005c00b0002000c06e8080801b001c3b8892b105a254c4918bbb168e000400186e3002217042ff8e4b11fe004c26886a3054e008a005c7430003) (ReplayFast.packedGroup 0 0x204ac00080090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458733 : (runProg 6 (evenMask 217) (s2458733,get4 s2458733 0) p2458733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h32 h44 h51 h54 h58 h59 h61 h64 h91 h100 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458733 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z4001,Z847,Z847⟩,Z1615,Z2379⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3591,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z4089,Z1034,Z1034⟩,(R Z1795 u100 100),Z2483⟩,⟨⟨(R u27 Z486 27),Z3803,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u57 Z1225 57),Z4165,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1999 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3929,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1456,Z2262,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3417,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z4021,Z886,Z886⟩,Z1636,Z2399⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3653,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z4106 u100 100),(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1852,Z2551⟩,⟨⟨Z538,Z3858,Z538,Z538⟩,Z1306,(R u57 Z2070 57),(R u120 Z2835 120)⟩,⟨⟨(R u7 Z697 7),Z3947,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1500,(R Z2302 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3479,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z948 u91 91),Z4039,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u65 Z1679 65),Z2424⟩,⟨⟨(R u65 Z405 65),Z3710,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z4124,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1901 u69 69),(R Z2643 u113 113)⟩,⟨⟨Z579,Z3881,Z579,Z579⟩,(R u27 Z1378 27),(R Z2142 u58 58),(R u120 Z2895 120)⟩,⟨⟨Z735,Z3965,Z735,Z735⟩,Z1523,Z2335,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3545,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z997,(R Z4057 u51 51),Z997,Z997⟩,Z1727,Z2462⟩,⟨⟨Z453,Z3753,Z453,Z453⟩,⟨Z1158,Z4142,Z1158,Z1158⟩,(R Z1952 u118 118),(R Z2697 u100 100)⟩,⟨⟨Z622,Z3912,Z622,Z622⟩,Z1419,(R (R Z2191 u44 44) u59 59),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z787,Z3983,Z787,Z787⟩,(R u27 Z1553 27),Z2359,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z4005,Z858,Z858⟩,Z1619,Z2383⟩,⟨⟨(R u71 Z308 71),Z3610,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,(R Z4093 u32 32),Z1041,Z1041⟩,Z1802,Z2487⟩,⟨⟨Z501,Z3818,Z501,Z501⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2004 71),(R u54 Z2761 54)⟩,⟨⟨(R u70 Z670 70),Z3935,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1476 u89 89) u125 125),(R Z2271 u100 100),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3433,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z4025,Z895,Z895⟩,Z1640,Z2410⟩,⟨⟨Z368,Z3661,Z368,Z368⟩,⟨(R u70 Z1086 70),(R Z4111 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1874 u5 5),(R u54 Z2560 54)⟩,⟨⟨(R Z552 u44 44),Z3862,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2078 57),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z704 7),(R Z3953 u32 32),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1509,Z2317,(R u123 Z3243 123)⟩⟩,⟨⟨⟨Z141,Z3495,Z141,Z141⟩,⟨Z954,Z4043,Z954,Z954⟩,Z1696,Z2432⟩,⟨⟨Z425,Z3716,Z425,Z425⟩,⟨(R u7 Z1130 7),Z4129,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u54 (R u6 Z1915 6) 54),Z2663⟩,⟨⟨Z596,Z3896,Z596,Z596⟩,(R u27 Z1385 27),Z2158,(R u120 (R Z2906 u118 118) 120)⟩,⟨⟨(R Z760 u32 32),Z3969,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1529,Z2340,Z3303⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3564,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4062,Z1001,Z1001⟩,(R Z1743 u100 100),Z2467⟩,⟨⟨Z460,Z3759,Z460,Z460⟩,⟨Z1191,(R Z4147 u51 51),Z1191,Z1191⟩,(R u7 Z1967 7),(R u54 Z2704 54)⟩,⟨⟨(R Z631 u69 69),Z3917,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1424 u91 91),Z2201,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨Z792,(R Z3989 u32 32),Z792,Z792⟩,Z1564,Z2363,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3386,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z4011,Z872,Z872⟩,Z1625,Z2389⟩,⟨⟨(R u71 Z312 71),Z3633,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),(R Z4097 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1809,(R u57 Z2505 57)⟩,⟨⟨(R Z524 u91 91),Z3825,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1275,Z2022,(R (R u54 Z2776 54) u56 56)⟩,⟨⟨(R u70 Z677 70),Z3939,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1480 u89 89) u125 125),(R Z2275 u100 100),Z3200⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3441,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z900 27),Z4030,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1650 1),Z2414⟩,⟨⟨(R u1 Z377 1),Z3670,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),Z4115,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1883,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z566,Z3868,Z566,Z566⟩,(R u27 Z1328 27),Z2086,Z2844⟩,⟨⟨(R u71 Z720 71),Z3957,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,(R (R Z2327 u105 105) u125 125),(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3512,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z975,Z4049,Z975,Z975⟩,Z1705,Z2437⟩,⟨⟨Z437,Z3724,Z437,Z437⟩,⟨(R u71 Z1144 71),Z4133,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u54 (R u6 Z1924 6) 54),Z2677⟩,⟨⟨Z607,Z3902,Z607,Z607⟩,Z1395,(R (R Z2166 u105 105) u122 122),(R u120 Z2910 120)⟩,⟨⟨Z771,Z3975,Z771,Z771⟩,Z1533,Z2345,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3570,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1008,Z4080,Z1008,Z1008⟩,Z1748,Z2471⟩,⟨⟨Z469,Z3769,Z469,Z469⟩,⟨(R u120 Z1198 120),Z4152,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u7 Z1976 7),Z2712⟩,⟨⟨(R u6 Z641 6),Z3921,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1431,(R u123 Z2215 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3993,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1576,Z2368,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3410,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z4015,Z878,Z878⟩,Z1629,Z2394⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3644,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),(R Z4102 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1821 u44 44),(R u54 Z2542 54)⟩,⟨⟨Z528,Z3837,Z528,Z528⟩,(R Z1292 u58 58),(R u120 Z2045 120),Z2821⟩,⟨⟨(R u7 Z688 7),Z3943,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,(R Z2297 u61 61),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3469,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,(R Z4035 u32 32),Z928,Z928⟩,(R u1 Z1658 1),Z2419⟩,⟨⟨(R u1 Z386 1),Z3701,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1116 7),Z4120,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1890,(R u123 Z2625 123)⟩,⟨⟨Z575,Z3876,Z575,Z575⟩,(R (R u27 Z1346 27) u59 59),Z2135,Z2858⟩,⟨⟨(R u71 Z727 71),Z3961,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1518,Z2331,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3521,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z4053,Z981,Z981⟩,Z1716,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z446,Z3739,Z446,Z446⟩,⟨(R u71 Z1152 71),Z4138,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1940 70),(R u120 Z2684 120)⟩,⟨⟨Z613,Z3906,Z613,Z613⟩,Z1415,Z2170,(R u57 Z2928 57)⟩,⟨⟨Z778,Z3979,Z778,Z778⟩,(R u27 Z1547 27),Z2353,Z3313⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3577,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1022,(R Z4084 u51 51),Z1022,Z1022⟩,Z1783,Z2475⟩,⟨⟨Z478,Z3778,Z478,Z478⟩,⟨(R u120 Z1207 120),(R Z4157 u51 51),(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u71 Z1991 71),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u6 Z648 6),Z3925,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u61 61),Z2253,(R u123 Z3084 123)⟩,⟨⟨(R u65 Z824 65),Z3997,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1584,Z2374,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z849,Z4002,Z849,Z849⟩,Z1616,Z2380⟩,⟨⟨(R u71 Z301 71),Z3593,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,(R (R Z4090 u32 32) u100 100),Z1035,Z1035⟩,(R Z1796 u100 100),Z2484⟩,⟨⟨(R u27 Z490 27),Z3810,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u57 Z1226 57),Z4166,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z2000 71),(R u54 Z2758 54)⟩,⟨⟨(R u70 Z664 70),Z3930,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,Z2265,Z3095⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3424,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z4022,Z889,Z889⟩,Z1637,Z2401⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3654,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),(R (R Z4107 u51 51) u100 100),(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1860,(R u54 Z2553 54)⟩,⟨⟨(R Z549 u44 44),Z3859,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1307,(R u57 Z2072 57),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z700 7),Z3948,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1502 u32 32),Z2304,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3483,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z949 u91 91),Z4040,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R Z1687 u105 105) u113 113),Z2429⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3712,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1126 7),Z4125,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1905,Z2647⟩,⟨⟨Z580,Z3882,Z580,Z580⟩,(R u27 Z1379 27),(R (R Z2143 u44 44) u58 58),(R u120 Z2902 120)⟩,⟨⟨Z739,Z3966,Z739,Z739⟩,Z1525,Z2336,Z3300⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3546,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z4058,Z998,Z998⟩,Z1736,Z2463⟩,⟨⟨Z454,Z3756,Z454,Z454⟩,⟨Z1163,Z4144,Z1163,Z1163⟩,Z1958,Z2700⟩,⟨⟨Z625,(R Z3913 u32 32),Z625,Z625⟩,Z1420,(R (R Z2193 u44 44) u59 59),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z789,Z3984,Z789,Z789⟩,(R Z1558 u32 32),Z2360,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z4006,Z860,Z860⟩,Z1620,Z2385⟩,⟨⟨(R u71 Z309 71),Z3613,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,(R Z4094 u32 32),Z1043,Z1043⟩,Z1803,(R u57 Z2493 57)⟩,⟨⟨Z504,Z3820,Z504,Z504⟩,(R u57 Z1234 57),Z2005,(R u54 Z2762 54)⟩,⟨⟨(R u70 Z673 70),Z3936,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1477 u89 89) u125 125),Z2272,Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3434,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,(R Z4026 u51 51),Z896,Z896⟩,(R u1 Z1644 1),Z2411⟩,⟨⟨(R u1 Z370 1),Z3663,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),(R Z4112 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1875 u5 5),(R Z2565 u58 58)⟩,⟨⟨(R Z553 u44 44),Z3863,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2080 57),(R u120 Z2840 120)⟩,⟨⟨(R u7 Z706 7),(R Z3954 u32 32),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1510,(R (R Z2323 u105 105) u125 125),(R u123 Z3244 123)⟩⟩,⟨⟨⟨Z161,Z3500,Z161,Z161⟩,⟨Z955,Z4045,Z955,Z955⟩,Z1698,Z2433⟩,⟨⟨Z431,Z3718,Z431,Z431⟩,⟨Z1132,Z4130,Z1132,Z1132⟩,(R u6 Z1918 6),Z2667⟩,⟨⟨Z599,Z3897,Z599,Z599⟩,Z1389,Z2161,(R u120 (R Z2907 u118 118) 120)⟩,⟨⟨(R Z763 u32 32),Z3970,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1530,Z2341,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3566,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,(R Z4077 u32 32),Z1002,Z1002⟩,Z1744,Z2468⟩,⟨⟨Z463,Z3760,Z463,Z463⟩,⟨(R u120 Z1193 120),Z4148,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u7 Z1968 7),(R u54 Z2706 54)⟩,⟨⟨Z633,Z3918,Z633,Z633⟩,(R Z1425 u91 91),(R u123 Z2202 123),Z3052⟩,⟨⟨(R u1 Z795 1),(R Z3990 u32 32),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1569,Z2365,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z4012,Z873,Z873⟩,Z1626,Z2390⟩,⟨⟨(R u71 Z313 71),Z3635,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),(R Z4099 u32 32),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1811,(R u57 Z2506 57)⟩,⟨⟨(R Z525 u91 91),Z3830,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1277,(R Z2034 u56 56),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨(R u70 Z679 70),Z3940,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,Z2276,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3443,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z903 27),Z4031,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1653 1),Z2415⟩,⟨⟨(R u1 Z379 1),Z3689,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4116,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1884,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z568,Z3873,Z568,Z568⟩,(R u27 Z1334 27),Z2117,Z2845⟩,⟨⟨(R u71 Z721 71),Z3958,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1514,(R (R Z2328 u105 105) u125 125),(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3515,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z976,(R Z4050 u32 32),Z976,Z976⟩,Z1707,Z2439⟩,⟨⟨Z440,Z3733,Z440,Z440⟩,⟨(R u71 Z1146 71),(R Z4134 u51 51),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u54 (R u6 Z1925 6) 54),(R u120 Z2678 120)⟩,⟨⟨Z609,Z3903,Z609,Z609⟩,Z1412,(R (R Z2167 u105 105) u122 122),(R u120 (R Z2911 u118 118) 120)⟩,⟨⟨Z772,Z3976,Z772,Z772⟩,Z1534,Z2346,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3572,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1013,Z4081,Z1013,Z1013⟩,Z1751,Z2472⟩,⟨⟨Z472,Z3771,Z472,Z472⟩,⟨Z1200,(R Z4153 u51 51),Z1200,Z1200⟩,(R u7 Z1977 7),Z2713⟩,⟨⟨(R u6 Z642 6),Z3922,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1434,(R Z2218 u105 105),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u1 Z811 1),Z3994,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1581 u91 91),Z2369,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z4016,Z880,Z880⟩,Z1631,Z2395⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3645,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,(R Z4103 u100 100),Z1057,Z1057⟩,(R Z1823 u44 44),Z2545⟩,⟨⟨Z529,Z3840,Z529,Z529⟩,(R Z1293 u58 58),(R u120 Z2051 120),(R (R Z2829 u51 51) u56 56)⟩,⟨⟨(R u7 Z691 7),Z3944,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,(R Z2299 u61 61),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3470,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,(R Z4036 u100 100),Z931,Z931⟩,(R u1 Z1659 1),Z2420⟩,⟨⟨Z391,Z3703,Z391,Z391⟩,⟨(R u7 Z1118 7),Z4121,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1892,(R u123 Z2629 123)⟩,⟨⟨Z576,Z3878,Z576,Z576⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2138 u44 44) u58 58),(R u120 Z2890 120)⟩,⟨⟨(R u71 Z729 71),Z3962,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1519,Z2332,Z3293⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3522,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z992,Z4054,Z992,Z992⟩,Z1718,(R Z2459 u64 64)⟩,⟨⟨Z448,Z3742,Z448,Z448⟩,⟨(R u71 Z1153 71),Z4139,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1944 70),(R u120 Z2686 120)⟩,⟨⟨Z616,Z3907,Z616,Z616⟩,Z1416,Z2183,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z781,Z3980,Z781,Z781⟩,Z1549,Z2356,Z3317⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3578,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z4085,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1784,Z2476⟩,⟨⟨(R u27 Z480 27),Z3780,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1210,Z4159,Z1210,Z1210⟩,(R u71 Z1993 71),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3926,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1452 u61 61),Z2255,(R u123 Z3085 123)⟩,⟨⟨(R u65 Z830 65),Z3998,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1585 u91 91),Z2376,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3376,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z854,(R Z4003 u51 51),Z854,Z854⟩,Z1617,Z2381⟩,⟨⟨(R u71 Z302 71),Z3596,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,(R Z4091 u32 32),Z1037,Z1037⟩,(R Z1797 u100 100),Z2485⟩,⟨⟨(R u27 Z493 27),Z3816,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4167,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u71 Z2002 71),(R u54 Z2759 54)⟩,⟨⟨(R u70 Z667 70),Z3933,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,Z2268,Z3096⟩⟩,⟨⟨⟨Z35,Z3425,Z35,Z35⟩,⟨Z892,Z4023,Z892,Z892⟩,Z1638,Z2404⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3656,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z4108 u100 100),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1866,(R u54 Z2554 54)⟩,⟨⟨(R Z550 u44 44),Z3860,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1312,(R u57 Z2074 57),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z701 7),Z3951,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1505 u32 32),Z2306,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3489,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z950 u91 91),Z4041,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1693,Z2430⟩,⟨⟨Z421,Z3713,Z421,Z421⟩,⟨(R u7 Z1127 7),(R Z4126 u51 51),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1909 6),Z2661⟩,⟨⟨Z583,Z3883,Z583,Z583⟩,(R u27 Z1383 27),Z2154,(R u120 Z2903 120)⟩,⟨⟨Z746,(R Z3967 u51 51),Z746,Z746⟩,Z1526,Z2337,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3550,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,Z4060,Z999,Z999⟩,(R Z1741 u100 100),Z2464⟩,⟨⟨Z457,Z3757,Z457,Z457⟩,⟨(R (R Z1187 u32 32) u56 56),Z4145,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u7 Z1962 7),(R u54 Z2701 54)⟩,⟨⟨(R Z627 u69 69),(R Z3914 u32 32),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,(R (R Z2194 u44 44) u59 59),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z790,Z3987,Z790,Z790⟩,Z1562,Z2361,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,Z4009,Z863,Z863⟩,Z1621,Z2386⟩,⟨⟨(R u71 Z310 71),Z3620,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,(R Z4095 u32 32),Z1045,Z1045⟩,Z1805,(R u57 Z2496 57)⟩,⟨⟨Z507,Z3823,Z507,Z507⟩,(R u57 Z1235 57),Z2011,(R u54 Z2770 54)⟩,⟨⟨(R u70 Z674 70),Z3937,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),(R Z2273 u100 100),(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3437,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z4027,Z897,Z897⟩,(R u1 Z1647 1),Z2412⟩,⟨⟨(R u1 Z373 1),Z3665,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z4113,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1880,Z2583⟩,⟨⟨Z556,Z3864,Z556,Z556⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2081 57),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z714 71),(R Z3955 u100 100),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1511,(R (R Z2325 u105 105) u125 125),Z3247⟩⟩,⟨⟨⟨Z162,Z3501,Z162,Z162⟩,⟨Z972,Z4046,Z972,Z972⟩,Z1701,Z2434⟩,⟨⟨Z433,Z3719,Z433,Z433⟩,⟨(R u71 Z1139 71),Z4131,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u54 (R u6 Z1921 6) 54),(R u120 Z2674 120)⟩,⟨⟨(R Z601 u5 5),Z3900,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1390,(R (R Z2164 u105 105) u122 122),(R u120 (R Z2908 u118 118) 120)⟩,⟨⟨Z768,Z3973,Z768,Z768⟩,Z1531,Z2342,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3568,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,(R Z4078 u100 100),Z1003,Z1003⟩,(R Z1745 u100 100),Z2469⟩,⟨⟨Z466,Z3762,Z466,Z466⟩,⟨Z1194,Z4150,Z1194,Z1194⟩,(R u7 Z1971 7),(R u54 Z2707 54)⟩,⟨⟨(R u6 Z635 6),Z3919,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1426 u91 91),(R u123 Z2206 123),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z798 1),(R Z3991 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1570,Z2366,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z4013,Z875,Z875⟩,Z1627,Z2392⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3641,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1054 u69 69),(R Z4100 u32 32),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1812,(R Z2511 u51 51)⟩,⟨⟨(R Z526 u91 91),Z3833,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1286,(R Z2035 u56 56),Z2806⟩,⟨⟨Z682,Z3941,Z682,Z682⟩,Z1486,Z2280,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3445,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z921 u51 51),Z4032,(R Z921 u51 51),(R Z921 u51 51)⟩,(R u1 Z1655 1),Z2416⟩,⟨⟨(R u1 Z382 1),Z3690,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1105 u118 118),(R Z4117 u51 51),(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1886,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z569,Z3874,Z569,Z569⟩,(R (R u27 Z1344 27) u59 59),Z2124,Z2846⟩,⟨⟨(R u71 Z723 71),Z3959,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1516,Z2329,Z3257⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3517,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z977,(R Z4051 u100 100),Z977,Z977⟩,Z1710,Z2450⟩,⟨⟨Z442,Z3735,Z442,Z442⟩,⟨(R u71 Z1148 71),Z4135,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1935 70),(R u120 Z2680 120)⟩,⟨⟨Z610,Z3904,Z610,Z610⟩,Z1413,(R (R Z2168 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨⟨Z775,Z3977,Z775,Z775⟩,(R u27 Z1545 27),Z2348,Z3309⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3574,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1017,Z4082,Z1017,Z1017⟩,(R Z1769 u51 51),Z2473⟩,⟨⟨Z474,Z3773,Z474,Z474⟩,⟨(R u120 Z1202 120),(R Z4155 u51 51),(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u7 Z1978 7),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3923,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1440,Z2250,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z814,Z3995,Z814,Z814⟩,(R Z1582 u91 91),Z2371,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3413,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z4018,Z882,Z882⟩,Z1634,Z2396⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3651,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1063 6),(R Z4104 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1824 u44 44),(R u54 Z2547 54)⟩,⟨⟨Z532,Z3841,Z532,Z532⟩,(R Z1294 u58 58),(R Z2059 u100 100),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z694 7),Z3945,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,(R Z2300 u61 61),Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3472,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z4037,Z937,Z937⟩,(R u65 Z1670 65),Z2421⟩,⟨⟨(R u65 Z396 65),Z3707,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z4122,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1895,(R u123 Z2638 123)⟩,⟨⟨Z577,Z3879,Z577,Z577⟩,Z1375,(R (R Z2140 u44 44) u58 58),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z730 71),Z3963,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1520,Z2333,Z3294⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3524,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z993,Z4055,Z993,Z993⟩,Z1724,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z450,Z3746,Z450,Z450⟩,⟨(R u71 Z1155 71),Z4140,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1946 70),Z2688⟩,⟨⟨Z618,Z3908,Z618,Z618⟩,Z1417,Z2185,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z784,Z3981,Z784,Z784⟩,Z1550,Z2357,Z3318⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3579,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1031,Z4087,Z1031,Z1031⟩,Z1789,Z2479⟩,⟨⟨Z481,Z3782,Z481,Z481⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4160,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u71 Z1994 71),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u6 Z651 6),(R Z3927 u51 51),(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1453 u61 61),Z2256,(R u123 Z3086 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3999,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1586 u91 91),Z2377,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3378,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z856,(R Z4004 u51 51),Z856,Z856⟩,Z1618,Z2382⟩,⟨⟨(R u71 Z303 71),Z3602,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1039,(R Z4092 u32 32),Z1039,Z1039⟩,Z1800,Z2486⟩,⟨⟨Z496,Z3817,Z496,Z496⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2003 71),(R u54 Z2760 54)⟩,⟨⟨(R u70 Z668 70),Z3934,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,(R Z2270 u100 100),Z3098⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3432,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z4024,Z894,Z894⟩,Z1639,Z2409⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3658,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),(R Z4110 u100 100),(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1869,Z2557⟩,⟨⟨(R Z551 u44 44),Z3861,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2076 57),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z703 7),Z3952,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1508,Z2311,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3491,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,(R Z4042 u51 51),Z951,Z951⟩,Z1695,Z2431⟩,⟨⟨Z424,Z3715,Z424,Z424⟩,⟨(R u7 Z1129 7),Z4127,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1912 6),Z2662⟩,⟨⟨Z590,Z3885,Z590,Z590⟩,(R u27 Z1384 27),Z2156,(R u120 Z2904 120)⟩,⟨⟨Z752,(R Z3968 u51 51),Z752,Z752⟩,Z1528,Z2339,Z3302⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3563,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4061,Z1000,Z1000⟩,(R Z1742 u100 100),Z2466⟩,⟨⟨Z459,Z3758,Z459,Z459⟩,⟨Z1190,Z4146,Z1190,Z1190⟩,(R u7 Z1965 7),(R u54 Z2703 54)⟩,⟨⟨(R Z628 u69 69),(R Z3916 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1423 u91 91),(R (R Z2195 u44 44) u59 59),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z791,Z3988,Z791,Z791⟩,Z1563,Z2362,Z3325⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3385,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z4010,Z868,Z868⟩,Z1622,Z2388⟩,⟨⟨(R u71 Z311 71),Z3632,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,(R (R Z4096 u32 32) u51 51),Z1048,Z1048⟩,Z1806,(R u57 Z2497 57)⟩,⟨⟨(R Z521 u91 91),Z3824,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1269,Z2016,(R u54 Z2771 54)⟩,⟨⟨(R u70 Z676 70),Z3938,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1479 u89 89) u125 125),(R Z2274 u100 100),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3439,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z4029,Z898,Z898⟩,(R u1 Z1649 1),Z2413⟩,⟨⟨(R u1 Z376 1),Z3666,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z4114,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1881,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z565,Z3866,Z565,Z565⟩,(R Z1321 u122 122),(R u57 Z2083 57),Z2843⟩,⟨⟨(R u71 Z717 71),(R Z3956 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1512,(R Z2326 u125 125),(R u123 Z3254 123)⟩⟩,⟨⟨⟨Z163,Z3509,Z163,Z163⟩,⟨Z973,Z4047,Z973,Z973⟩,Z1704,Z2435⟩,⟨⟨Z434,Z3722,Z434,Z434⟩,⟨(R u71 Z1142 71),Z4132,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1923 6),Z2675⟩,⟨⟨(R Z602 u5 5),Z3901,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1391,(R Z2165 u105 105),(R u120 (R Z2909 u118 118) 120)⟩,⟨⟨Z769,Z3974,Z769,Z769⟩,Z1532,Z2343,Z3306⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3569,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4079,Z1004,Z1004⟩,Z1746,Z2470⟩,⟨⟨Z468,Z3763,Z468,Z468⟩,⟨(R u120 Z1196 120),Z4151,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u7 Z1974 7),(R u54 Z2710 54)⟩,⟨⟨(R u6 Z638 6),Z3920,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,(R u123 Z2213 123),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z802 1),(R Z3992 u100 100),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1575,Z2367,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3401,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z4014,Z876,Z876⟩,Z1628,Z2393⟩,⟨⟨Z315,Z3642,Z315,Z315⟩,⟨(R Z1055 u69 69),(R Z4101 u32 32),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1820 u44 44),Z2541⟩,⟨⟨Z527,Z3835,Z527,Z527⟩,(R Z1291 u58 58),(R u120 Z2040 120),Z2820⟩,⟨⟨Z686,Z3942,Z686,Z686⟩,Z1487,Z2283,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z88,Z3446,Z88,Z88⟩,⟨Z925,Z4034,Z925,Z925⟩,(R u1 Z1656 1),Z2418⟩,⟨⟨(R u1 Z383 1),Z3696,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1110,Z4118,Z1110,Z1110⟩,Z1889,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z574,Z3875,Z574,Z574⟩,(R (R u27 Z1345 27) u59 59),Z2126,Z2847⟩,⟨⟨(R u71 Z726 71),Z3960,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1517,Z2330,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3519,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z4052,Z980,Z980⟩,Z1715,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z443,Z3737,Z443,Z443⟩,⟨(R u71 Z1150 71),Z4137,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1938 70),Z2682⟩,⟨⟨Z612,Z3905,Z612,Z612⟩,Z1414,(R Z2169 u122 122),(R u57 Z2927 57)⟩,⟨⟨Z777,Z3978,Z777,Z777⟩,(R u27 Z1546 27),Z2351,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3575,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1019,Z4083,Z1019,Z1019⟩,(R Z1772 u51 51),Z2474⟩,⟨⟨(R u27 Z477 27),Z3776,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u120 Z1204 120),(R Z4156 u51 51),(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u71 Z1988 71),Z2742⟩,⟨⟨(R u6 Z647 6),Z3924,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u61 61),Z2252,(R u123 Z3083 123)⟩,⟨⟨(R u65 Z821 65),Z3996,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1583 u91 91),Z2372,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,(R Z4019 u32 32),Z884,Z884⟩,Z1635,Z2398⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3652,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1065 6),(R Z4105 u100 100),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1825 u44 44),(R u54 Z2548 54)⟩,⟨⟨Z533,Z3854,Z533,Z533⟩,(R Z1295 u58 58),(R u57 Z2067 57),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z695 7),Z3946,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1499,(R Z2301 u61 61),Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3477,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z945 u91 91),Z4038,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u65 Z1673 65),Z2422⟩,⟨⟨(R u65 Z399 65),Z3708,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),Z4123,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1900 u69 69),(R u123 Z2640 123)⟩,⟨⟨Z578,Z3880,Z578,Z578⟩,(R u27 Z1377 27),(R (R Z2141 u44 44) u58 58),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z732 71),Z3964,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1522,Z2334,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3540,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z995,Z4056,Z995,Z995⟩,Z1725,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z451,Z3749,Z451,Z451⟩,⟨(R u71 Z1156 71),(R Z4141 u51 51),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1949 70),(R u120 Z2691 120)⟩,⟨⟨Z619,Z3911,Z619,Z619⟩,Z1418,Z2188,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z786,Z3982,Z786,Z786⟩,(R u27 Z1552 27),Z2358,Z3319⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3589,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z4088,Z1032,Z1032⟩,(R Z1794 u100 100),Z2482⟩,⟨⟨(R u27 Z484 27),Z3783,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u57 Z1223 57),Z4161,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1997 71),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u6 Z653 6),(R Z3928 u51 51),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1454 u61 61),Z2261,(R u123 Z3087 123)⟩,⟨⟨Z845,Z4000,Z845,Z845⟩,Z1614,Z2378,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458733 ok2458733)
