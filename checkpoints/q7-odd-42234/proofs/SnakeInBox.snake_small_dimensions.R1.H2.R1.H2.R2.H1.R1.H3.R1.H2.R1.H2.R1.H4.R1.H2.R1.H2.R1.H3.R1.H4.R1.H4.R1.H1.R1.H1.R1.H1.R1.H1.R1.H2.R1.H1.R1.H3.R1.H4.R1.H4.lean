import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2472424 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 130307900334251) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 3211601) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860077) (lf 122060287918230)) (node (node (lf 253959) (lf 7449927759) (lf 253959) (lf 253959)) (node (lf 8560118005452542083208) (lf 1187975) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570617411) (lf 51133398294557)) (node (node (lf 117110136348821) (lf 16980599019) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 138548666662936) (lf 12819226791) (lf 12819226791)) (lf 113813212455107) (lf 123710025179297)) (node (node (lf 6241624093) (lf 3211535) (lf 6241624093) (lf 6241624093)) (node (lf 12013854871) (lf 136355548954736) (lf 12013854871) (lf 12013854871)) (lf 14027448525) (lf 1062977070777794724))) (node (node (node (lf 1335443) (lf 68726792478821) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 3244397) (lf 125906229436579) (lf 125906229436579)) (lf 12685058221) (lf 2040025)) (node (node (lf 927837191354318982) (lf 62129856946257) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 15301927012) (lf 129205167038635) (lf 129205167038635)) (lf 11953940561512599404548) (lf 123709890977949)) (node (node (lf 1237139) (lf 139105067180253) (lf 1237139) (lf 1237139)) (node (lf 132503030833321) (lf 125356405981236) (lf 132503030833321) (lf 132503030833321)) (lf 5436448843) (lf 1859683)) (node (node (lf 6375612447) (lf 3277083) (lf 6375612447) (lf 6375612447)) (lf 12416622745) (lf 6107586579) (lf 1044962122311188646))) (node (node (node (lf 319495) (lf 132507057873101) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 1187845) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1564831) (lf 51133398278219)) (node (node (lf 3422740499) (lf 141303419347177) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 12080783412) (lf 7315267629) (lf 7315267629)) (lf 15503777987) (lf 9298167940976408625308)) (node (node (lf 7969822190145161576596) (lf 141304224751857) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466531) (lf 123159530176596) (lf 1466531) (lf 1466531)) (lf 15906513101) (lf 15504007363)) (node (node (lf 1318945) (lf 3211569) (lf 1318945) (lf 1318945)) (lf 16711622809) (lf 51133264076869) (lf 15638257893))) (node (node (node (lf 630813) (lf 8855504637150434525356) (lf 630813) (lf 630813)) (node (lf 3837174995301750325284) (lf 15033475168) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 12685025441) (lf 122610245066907)) (node (node (lf 46732801122323) (lf 6577340466) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 16107315312) (lf 3288719399) (lf 3288719399)) (lf 15638143185) (lf 1843297)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (node (lf 270245118056103956) (lf 128657893703776) (lf 270245118056103956) (lf 270245118056103956)) (lf 14027448523) (lf 486445941139456036)) (node (node (lf 3422855203) (lf 3178821) (lf 3422855203) (lf 3422855203)) (lf 103916399648939) (lf 990910679573217476) (lf 16175145129)))) (node (node (node (node (lf 286727) (lf 129207851638955) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 3277139) (lf 55528894275619) (lf 55528894275619)) (lf 11658617006051033448476) (lf 1777753)) (node (node (lf 647199) (lf 132507192090831) (lf 647199) (lf 647199)) (node (lf 58827026571307) (lf 11275395112) (lf 58827026571307) (lf 58827026571307)) (lf 13624713411) (lf 68725987057749)) (node (node (lf 7822230220957683957892) (lf 16846250171) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 119858042454056) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 141302345474265)) (node (node (lf 12684861595) (lf 3326223) (lf 12684861595) (lf 12684861595)) (lf 101167016493206) (lf 16174948559) (lf 468430992672604198))) (node (node (node (lf 1089541) (lf 68726792478765) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 3211631) (lf 125906229502117) (lf 125906229502117)) (lf 16980091037) (lf 136904298930389)) (node (node (lf 401425) (lf 508967238281003088) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 15704580202) (lf 129205167022243) (lf 129205167022243)) (lf 117111747289283) (lf 139103053766861)) (node (node (lf 18143619751945) (lf 139104127525053) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466419) (lf 136351522422836) (lf 1466419) (lf 1466419)) (lf 5436448837) (lf 6778806307)) (node (node (lf 6375596055) (lf 3195173) (lf 6375596055) (lf 6375596055)) (lf 2039993) (lf 14295916739) (lf 62129454243941))) (node (node (node (lf 1368199) (lf 130307900350637) (lf 1368199) (lf 1368199)) (node (lf 11745435815) (lf 10201636888) (lf 11745435815) (lf 11745435815)) (lf 12819341489) (lf 423388948615282762)) (node (node (lf 3025491222364862709779) (lf 141303419314385) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11879686315) (lf 14228267092) (lf 11879686315) (lf 11879686315)) (lf 13893165251) (lf 6510338079)) (node (node (lf 1269787) (lf 17249050865) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 131955623329876) (lf 1482805) (lf 1482805)) (lf 8707854109071898132676) (lf 8634112179769926238370)) (node (node (lf 10625756950164884652048) (lf 3211577) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 34638710399019) (lf 414379549934633028) (lf 132506789404841))) (node (node (node (lf 1417361) (lf 1957999) (lf 1417361) (lf 1417361)) (node (lf 3837174995301750308872) (lf 15436128358) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 855787295642878112) (lf 8191345281055680184474)) (node (node (lf 46732801187861) (lf 1859795) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 16912621692) (lf 4228243499) (lf 4228243499)) (lf 972891882010476680) (lf 53332690018385)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 126459138850916) (lf 103916265447573) (lf 103916265447573)) (lf 13893198023) (lf 130307766132963)) (node (node (lf 6644097059) (lf 3162439) (lf 6644097059) (lf 6644097059)) (lf 105015911211163) (lf 990909030104334484) (lf 61030211084363)))) (node (node (node (node (lf 548899) (lf 9224444023324234301610) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 3162463) (lf 55528894341157) (lf 55528894341157)) (lf 12685107373) (lf 66526963769369)) (node (node (lf 1433745) (lf 131407411994831) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 12483354682) (lf 58827831861283) (lf 58827831861283)) (lf 15235342531) (lf 68725718556749)) (node (node (lf 1252017190627065862) (lf 68726792364093) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11216124826914795126800) (lf 128654135607336) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129207314800843) (lf 141302345474209)) (node (node (lf 14832378013) (lf 3277077) (lf 14832378013) (lf 14832378013)) (lf 31339638497305) (lf 132506252353741) (lf 128108608643239))) (node (node (node (lf 565253) (lf 68727060930637) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 3252619) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564735) (lf 136903762026649)) (node (node (lf 1450129) (lf 508967238012370992) (lf 1450129) (lf 1450129)) (node (lf 1053944578930204834) (lf 16644104312) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15369609413) (lf 123709890928797)) (node (node (lf 3246879176145877778440) (lf 9445872513899808129212) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 3959840803) (lf 123157785346106) (lf 3959840803) (lf 3959840803)) (lf 7315497029) (lf 7181459523)) (node (node (lf 12819112095) (lf 3211559) (lf 12819112095) (lf 12819112095)) (lf 12416622761) (lf 1728659) (lf 62129454243881))) (node (node (node (lf 9740061023700435124228) (lf 132507057823949) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005338427555) (lf 12080685108) (lf 127005338427555) (lf 127005338427555)) (lf 12819308705) (lf 423388398255423514)) (node (node (lf 14161191059) (lf 9445818464107210014896) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 15033573472) (lf 11879686309) (lf 11879686309)) (lf 15637995717) (lf 15101321435)) (node (node (lf 50031738707987) (lf 17249018081) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834789) (lf 125358956118106) (lf 33538661834789) (lf 33538661834789)) (lf 6376005711) (lf 57731139264549)) (node (node (lf 15100813471) (lf 3277117) (lf 15100813471) (lf 15100813471)) (lf 34638576115739) (lf 414379549934518292) (lf 136905372803301))) (node (node (node (lf 1679493) (lf 62129856897103) (lf 1679493) (lf 1679493)) (node (lf 97318121808009) (lf 16107217008) (lf 97318121808009) (lf 97318121808009)) (lf 1153025970560958624) (lf 9224371956382669815962)) (node (node (lf 99516071190675) (lf 2039929) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 116558433779736) (lf 7449600047) (lf 7449600047)) (lf 1044953874766004360) (lf 436900847076114464)) (node (node (lf 2214830107) (lf 3326217) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571348) (lf 138553766936676) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040714439) (lf 130307766132933)) (node (node (lf 11476967587) (lf 3342663) (lf 11476967587) (lf 11476967587)) (lf 9224227824150620029082) (lf 14967054535) (lf 495455339820105802)))) (node (node (node (node (lf 1597573) (lf 62129722712165) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 3195235) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 14564368537)) (node (node (lf 1695879) (lf 1080995317913600174) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 14630838362) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 105181121517887267174711324)) (node (node (lf 10671562903) (lf 68726725247036) (lf 10671562903) (lf 10671562903)) (node (lf 11879702697) (lf 102266661453876) (lf 11879702697) (lf 11879702697)) (lf 1053962173398221003) (lf 9445746397716005191840)) (node (node (lf 8117414157133615939732) (lf 3277079) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1405154423310975000) (lf 6107603027) (lf 131407143526567))) (node (node (node (lf 1613957) (lf 110016382146554406048989228) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 1105925) (lf 56628003282983) (lf 56628003282983)) (lf 1564859) (lf 16711884953)) (node (node (lf 1812111379) (lf 132507192107217) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 10201735192) (lf 4094009387) (lf 4094009387)) (lf 1630279) (lf 139103053717661)) (node (node (lf 119307817394327) (lf 901214) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550840499) (lf 131953878499386) (lf 12550840499) (lf 12550840499)) (lf 14832738507) (lf 15772459235)) (node (node (lf 14966579355) (lf 3195179) (lf 14966579355) (lf 14966579355)) (lf 136901614280873) (lf 48933972369477) (lf 66527500738601))) (node (node (node (lf 368657) (lf 139104127590605) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 14228168788) (lf 1384489) (lf 1384489)) (lf 17248542881) (lf 122610379350171)) (node (node (lf 29138736029715) (lf 9445818463007429755056) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 15436226662) (lf 15906218149) (lf 15906218149)) (lf 15638143175) (lf 15101321375)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661720085) (lf 136354072559706) (lf 33538661720085) (lf 33538661720085)) (lf 7449731147) (lf 59930430971973)) (node (node (lf 8264866511433774596240) (lf 3244351) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 279256166205571098) (lf 121510599237829) (lf 136904835899561))) (node (node (node (lf 918828892453732484) (lf 7449960551) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289417) (lf 16912523388) (lf 128104984289417) (lf 128104984289417)) (lf 5033730115) (lf 68725987057755)) (node (node (lf 117110136283283) (lf 140754200232120) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 126454038577176) (lf 16040468655) (lf 16040468655)) (lf 58829979639883) (lf 123710025212113)) (node (node (lf 2214830101) (lf 3260685) (lf 2214830101) (lf 2214830101)) (node (lf 12416606359) (lf 138553901154406) (lf 12416606359) (lf 12416606359)) (lf 62128917192783) (lf 1062977070778040516)) (node (node (lf 12013854883) (lf 3260747) (lf 12013854883) (lf 12013854883)) (lf 1548349) (lf 14161600663) (lf 495454789460115498))))) (node (node (node (node (node (lf 286725) (lf 130307900137643) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 3342673) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 118761350283414)) (node (node (lf 385031) (lf 7449927727) (lf 385031) (lf 385031)) (node (lf 8560118009301034123400) (lf 10200743943) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570650179) (lf 68725718605901)) (node (node (lf 6641530511650192507012) (lf 16980599003) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 98967321215016) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 141302345490641)) (node (node (lf 3394471143134332141588) (lf 3244303) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 12819161239) (lf 138554572243056) (lf 12819161239) (lf 12819161239)) (lf 123709085573325) (lf 1892455))) (node (node (node (lf 1597587) (lf 59930565189709) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 3309933) (lf 99517413531813) (lf 99517413531813)) (lf 12685058205) (lf 1777817)) (node (node (lf 1187857) (lf 62129856946225) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 15435874311) (lf 102816082649251) (lf 102816082649251)) (lf 13758931139) (lf 121510733455565)) (node (node (lf 1302679) (lf 139105067049149) (lf 1302679) (lf 1302679)) (node (lf 16174686381) (lf 126455917625396) (lf 16174686381) (lf 16174686381)) (lf 5167996997) (lf 6913040483)) (node (node (lf 4228112411) (lf 3178785) (lf 4228112411) (lf 4228112411)) (lf 16711622837) (lf 12470404363979179180050) (lf 1071984270166769830))) (node (node (node (lf 581639) (lf 132507057873069) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 1089553) (lf 96218610196643) (lf 96218610196643)) (lf 12819325103) (lf 51133398278171)) (node (node (lf 5570224147) (lf 132507057856721) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 12482723857) (lf 4094009381) (lf 4094009381)) (lf 1695943) (lf 1826911)) (node (node (lf 7969822186296669536392) (lf 141304224751841) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466515) (lf 125358553464916) (lf 1466515) (lf 1466515)) (lf 14832738501) (lf 15504007331)) (node (node (lf 53328528793625) (lf 3309873) (lf 53328528793625) (lf 53328528793625)) (lf 136901614182553) (lf 51133264076821) (lf 128108608659625))) (node (node (node (lf 630829) (lf 9298240007368015970476) (lf 630829) (lf 630829)) (node (lf 3837138962656239321096) (lf 15301640197) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 17248526513) (lf 122610245001371)) (node (node (lf 29139004497941) (lf 2056419) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 16643981329) (lf 4228259887) (lf 4228259887)) (lf 15638077577) (lf 53332690051161)) (node (node (lf 120407194820755) (lf 3260675) (lf 120407194820755) (lf 120407194820755)) (node (lf 270246767524872212) (lf 131956428636256) (lf 270246767524872212) (lf 270246767524872212)) (lf 14027448519) (lf 468429893160960036)) (node (node (lf 6644080675) (lf 3195205) (lf 6644080675) (lf 6644080675)) (lf 103916399648923) (lf 8117540287063797563540) (lf 16712016041)))) (node (node (node (node (lf 548871) (lf 9224444023324234498250) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 3178845) (lf 29140078370853) (lf 29140078370853)) (lf 11658900734477227884572) (lf 66526963769429)) (node (node (lf 647215) (lf 132507192090799) (lf 647215) (lf 647215)) (node (lf 32438613270563) (lf 12080021511) (lf 32438613270563) (lf 32438613270563)) (lf 14161584323) (lf 53332555767837)) (node (node (lf 7822230220957885309060) (lf 16846119099) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695688745) (lf 123156577386536) (lf 62125695688745) (lf 62125695688745)) (lf 129207314784459) (lf 123709890961569)) (node (node (lf 14832345243) (lf 3178773) (lf 14832345243) (lf 14832345243)) (lf 104465954029718) (lf 132506252353743) (lf 495453140528185382))) (node (node (node (lf 73733) (lf 68727060930661) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 3285391) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971885) (lf 123709622493337)) (node (node (lf 663569) (lf 508967238281003056) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 16107044871) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 139103053766813)) (node (node (lf 2066179465188917542920) (lf 1153060609606910172) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 3959857203) (lf 138550545711156) (lf 3959857203) (lf 3959857203)) (lf 6241787981) (lf 7181492323)) (node (node (lf 6375858207) (lf 3227941) (lf 6375858207) (lf 6375858207)) (lf 12416524441) (lf 14295916691) (lf 66527500755045))) (node (node (node (lf 1630343) (lf 139104127639757) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 11274616837) (lf 127005338443943) (lf 127005338443943)) (lf 12819341473) (lf 423388948615282714)) (node (node (lf 10134659219) (lf 141303419314353) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 14630469649) (lf 11611234469) (lf 11611234469)) (lf 127007486173379) (lf 6376087631)) (node (node (lf 32437539397651) (lf 17249050849) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538930286643) (lf 136353669906516) (lf 33538930286643) (lf 33538930286643)) (lf 1695823) (lf 1876069)) (node (node (lf 10805829789) (lf 3227961) (lf 10805829789) (lf 10805829789)) (lf 34638710399003) (lf 414379549934632980) (lf 16712016103))) (node (node (node (lf 1679505) (lf 62129856929895) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 15704342533) (lf 97318121824421) (lf 97318121824421)) (lf 1153025970829459632) (lf 9224371956933029675162)) (node (node (lf 83417800140907063963435012) (lf 1859763) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 92369177608216) (lf 7449468971) (lf 7449468971)) (lf 1044949476048404616) (lf 53332689952801)) (node (node (lf 981871590655615122) (lf 3178761) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996881045) (lf 128658162139236) (lf 103915996881045) (lf 103915996881045)) (lf 14966972619) (lf 128108474425541)) (node (node (lf 6644129827) (lf 3211591) (lf 6644129827) (lf 6644129827)) (lf 102816351084699) (lf 990910679573102740) (lf 61030211084331)))) (node (node (node (node (lf 9518817198302440767492) (lf 9224435015574619766954) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 3211615) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12685107357) (lf 15101272277)) (node (node (lf 1695889) (lf 131407411994799) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 14227767303) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161633475) (lf 68725718556701)) (node (node (lf 10268893331) (lf 8389492828) (lf 10268893331) (lf 10268893331)) (node (lf 11216124826914660876304) (lf 131952670539816) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 129207314768067) (lf 141302345441489)) (node (node (lf 12684861589) (lf 3162391) (lf 12684861589) (lf 12684861589)) (lf 66524279119913) (lf 16175079633) (lf 131407277777095))) (node (node (node (lf 1122437) (lf 68727060930605) (lf 1122437) (lf 1122437)) (node (lf 8412526040113757855876) (lf 3187075) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228341807) (lf 16711950553)) (node (node (lf 1712273) (lf 508966138500743216) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 16912449543) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15369674949) (lf 139103322218701)) (node (node (lf 3246879176145877762056) (lf 1139548160517701820) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 3959840787) (lf 125356808634426) (lf 3959840787) (lf 3959840787)) (lf 7315628109) (lf 7181459491)) (node (node (lf 14966595743) (lf 3227943) (lf 14966595743) (lf 14966595743)) (lf 12416622745) (lf 14698569923) (lf 66527500754985))) (node (node (node (lf 11342651529) (lf 132507057823917) (lf 11342651529) (lf 11342651529)) (node (lf 15503515811) (lf 12482723845) (lf 15503515811) (lf 15503515811)) (lf 17248542905) (lf 122610379350227)) (node (node (lf 10403111059) (lf 8892402629997261095088) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 15301640209) (lf 12685025453) (lf 12685025453)) (lf 14564335815) (lf 123710025195727)) (node (node (lf 10404224882845128286226) (lf 17248952545) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834773) (lf 126458467762266) (lf 33538661834773) (lf 33538661834773)) (lf 7449747535) (lf 59930162520133)) (node (node (lf 10805813401) (lf 3309885) (lf 10805813401) (lf 10805813401)) (lf 34638576050203) (lf 119311307530437) (lf 16175145189))) (node (node (node (lf 1417373) (lf 62129856897071) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 16643981317) (lf 128104984289445) (lf 128104984289445)) (lf 1153024871049330848) (lf 1810525)) (node (node (lf 117108257235091) (lf 141303956185305) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 119856968712216) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 436900846807679008)) (node (node (lf 1946378261) (lf 3178765) (lf 1946378261) (lf 1946378261)) (node (lf 828761849185206420) (lf 128658296356966) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040845519) (lf 130307766132901)) (node (node (lf 12013838499) (lf 3162443) (lf 12013838499) (lf 12013838499)) (lf 9224227824150619963546) (lf 14967054487) (lf 495455339820105770)))) (node (node (node (node (lf 1204359) (lf 68727060930667) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 3309923) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021045) (lf 1843417)) (node (node (lf 1433759) (lf 1080995317645164718) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 15033171975) (lf 129204361732267) (lf 129204361732267)) (lf 55531042021443) (lf 123709890978005)) (node (node (lf 1253527) (lf 68726725247036) (lf 1253527) (lf 1253527)) (node (lf 132503030849705) (lf 116560312827956) (lf 132503030849705) (lf 132503030849705)) (lf 1053962173263995074) (lf 9445746397716005126304)) (node (node (lf 1302559) (lf 3162395) (lf 1302559) (lf 1302559)) (lf 1405189058262794264) (lf 5704933443) (lf 131407143297191))) (node (node (node (lf 1105927) (lf 110016824881924623630434348) (lf 1105927) (lf 1105927)) (node (lf 56628003266595) (lf 1089543) (lf 56628003266595) (lf 56628003266595)) (lf 12819325103) (lf 1794139)) (node (node (lf 3422724115) (lf 132507192107185) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 11274616849) (lf 7315234859) (lf 7315234859)) (lf 1468216364241534982) (lf 8265136760400524181660)) (node (node (lf 101715094462601) (lf 901182) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148170915) (lf 136351925076026) (lf 12148170915) (lf 12148170915)) (lf 15906480331) (lf 15369789635)) (node (node (lf 12819095703) (lf 3244331) (lf 12819095703) (lf 12819095703)) (lf 136901614280857) (lf 51132995625029) (lf 66528037642281))) (node (node (node (lf 630801) (lf 139104127590573) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 14630469637) (lf 26940786663461) (lf 26940786663461)) (lf 12685090993) (lf 121510733439179)) (node (node (lf 46730922074131) (lf 811091) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 15704342545) (lf 15906349229) (lf 15906349229)) (lf 15637995657) (lf 14967070927)) (node (node (lf 102814874558611) (lf 3195139) (lf 102814874558611) (lf 102814874558611)) (node (lf 270246767524986916) (lf 138553095848026) (lf 270246767524986916) (lf 270246767524986916)) (lf 6375989319) (lf 59930430971941)) (node (node (lf 1335331) (lf 3277119) (lf 1335331) (lf 1335331)) (lf 270248416591036442) (lf 121510599237781) (lf 15638241449))) (node (node (node (lf 253969) (lf 61030076833839) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 139271) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570601027) (lf 53332555816989)) (node (node (lf 99516339658901) (lf 136904768684216) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 128653061865496) (lf 11745452199) (lf 11745452199)) (lf 58829979607107) (lf 141302345490653)) (node (node (lf 4093911069) (lf 3293453) (lf 4093911069) (lf 4093911069)) (node (lf 12819308711) (lf 131957099724906) (lf 12819308711) (lf 12819308711)) (lf 62128917192781) (lf 1062977070778040484)) (node (node (lf 15235080355) (lf 3293515) (lf 15235080355) (lf 15235080355)) (lf 33539064504365) (lf 14966907031) (lf 131407546245323))))) (node (node (node (node (node (lf 548869) (lf 131407411962059) (lf 548869) (lf 548869)) (node (lf 29139809902627) (lf 3162451) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 122060287819926)) (node (node (lf 647175) (lf 110620845065368920025317422) (lf 647175) (lf 647175)) (node (lf 8560118009301034107016) (lf 10201653272) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 3615931174303144902723) (lf 68725718605853)) (node (node (lf 7822122132367603810436) (lf 16980598971) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 102265856147496) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 123710025113761)) (node (node (lf 10805813403) (lf 3260687) (lf 10805813403) (lf 10805813403)) (node (lf 104465954128038) (lf 138555109113976) (lf 104465954128038) (lf 104465954128038)) (lf 132505178595533) (lf 495453140528414790))) (node (node (node (lf 1597603) (lf 59930565189677) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 3342701) (lf 125905692598437) (lf 125905692598437)) (lf 16980091061) (lf 16711884953)) (node (node (lf 139273) (lf 62129856913489) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 15436144742) (lf 129204361715875) (lf 129204361715875)) (lf 14295802051) (lf 139103053766869)) (node (node (lf 1253401) (lf 141304224653533) (lf 1253401) (lf 1253401)) (node (lf 16174686377) (lf 128654940913716) (lf 16174686377) (lf 16174686377)) (lf 6241755211) (lf 7181475939)) (node (node (lf 6375596059) (lf 3211553) (lf 6375596059) (lf 6375596059)) (lf 1515689) (lf 1745107) (lf 1071983720075411622))) (node (node (node (lf 1122439) (lf 139104127639781) (lf 1122439) (lf 1122439)) (node (lf 11342766243) (lf 1187973) (lf 11342766243) (lf 11342766243)) (lf 12819325087) (lf 52232909905995)) (node (node (lf 3422773267) (lf 132507057856689) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 12483436602) (lf 7315234853) (lf 7315234853)) (lf 15503843527) (lf 6510338139)) (node (node (lf 7969822190145161576584) (lf 17249050873) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550824099) (lf 126458065109076) (lf 12550824099) (lf 12550824099)) (lf 15906480325) (lf 15772442819)) (node (node (lf 53328528777241) (lf 3195187) (lf 53328528777241) (lf 53328528777241)) (lf 1531963) (lf 48933972254741) (lf 136905372803303))) (node (node (node (lf 9887797121271134814212) (lf 9298226494919463764140) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3837174991453258285064) (lf 15301910628) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 17248526497) (lf 120410684874907)) (node (node (lf 46731190542357) (lf 2056403) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 16644186232) (lf 7449485359) (lf 7449485359)) (lf 15638143113) (lf 53332690051153)) (node (node (lf 120409073901723) (lf 3293443) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447603) (lf 136354475212896) (lf 103916265447603) (lf 103916265447603)) (lf 14966989007) (lf 486444291670442020)) (node (node (lf 2886000675) (lf 3227973) (lf 2886000675) (lf 2886000675)) (lf 103916399583387) (lf 990910679573217428) (lf 9150666052579048063144)))) (node (node (node (node (lf 286739) (lf 9224444023324234498218) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 3277149) (lf 55528357437477) (lf 55528357437477)) (lf 11658900734476825231388) (lf 53332287332377)) (node (node (lf 9961593105864873607174) (lf 132507192058063) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 12080701492) (lf 58827831877675) (lf 58827831877675)) (lf 15235326147) (lf 68725987057741)) (node (node (lf 1237015) (lf 1135045110511911098) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 125355600674856) (lf 62125695672361) (lf 62125695672361)) (lf 120410416439491) (lf 141302345474257)) (node (node (lf 10805813397) (lf 3195157) (lf 10805813397) (lf 10805813397)) (lf 104465551376534) (lf 15101206733) (lf 495452590436827174))) (node (node (node (lf 172037) (lf 62129722662989) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 3309935) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971869) (lf 16711885013)) (node (node (lf 1187977) (lf 4169459615997977296944) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 16107233392) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377182403) (lf 123709890928845)) (node (node (lf 3246879176145877778452) (lf 1153060609606910140) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 3557187619) (lf 116560715481146) (lf 3557187619) (lf 3557187619)) (lf 7315529805) (lf 6913024067)) (node (node (lf 10805829787) (lf 3309861) (lf 10805829787) (lf 10805829787)) (lf 16711622825) (lf 1794259) (lf 57731273498665))) (node (node (node (lf 1122313) (lf 139104127639725) (lf 1122313) (lf 1122313)) (node (lf 15503532199) (lf 11275378728) (lf 15503532199) (lf 15503532199)) (lf 17248542909) (lf 423388948615217178)) (node (node (lf 10403094675) (lf 132506789224625) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 14630920282) (lf 12684992683) (lf 12684992683)) (lf 15503777987) (lf 6376087583)) (node (node (lf 50031738724379) (lf 141303956250849) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638579237) (lf 138552693194836) (lf 31339638579237) (lf 31339638579237)) (lf 5436465227) (lf 59930430972003)) (node (node (lf 10805829785) (lf 3277113) (lf 10805829785) (lf 10805829785)) (lf 33539064487979) (lf 396363501956268052) (lf 136904835915945))) (node (node (node (lf 1286277) (lf 7584211051) (lf 1286277) (lf 1286277)) (node (lf 128104984289447) (lf 15704563818) (lf 128104984289447) (lf 128104984289447)) (lf 1153025970829459616) (lf 9224371956933029609626)) (node (node (lf 83418980732527781374738436) (lf 1728691) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 98966247473176) (lf 4228243495) (lf 4228243495)) (lf 1044953874094915720) (lf 436900847076180048)) (node (node (lf 981886983952629915) (lf 3211529) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 6936804533563976614036) (lf 131956697071716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16040714443) (lf 128108474425509)) (node (node (lf 3615787041520735256611) (lf 3227975) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 7010609527555859234970) (lf 14564352199) (lf 59930565173291)))) (node (node (node (node (lf 1204357) (lf 9224444022773874507946) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 3318163) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16980091067) (lf 1777877)) (node (node (lf 1302663) (lf 1080995317913796814) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 14228185172) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8338874188302428700867) (lf 105180088500219139439820828)) (node (node (lf 10268893331) (lf 8389492796) (lf 10268893331) (lf 10268893331)) (node (lf 11879702701) (lf 136350717116456) (lf 11879702701) (lf 11879702701)) (lf 981897982156300482) (lf 9445746397716005191888)) (node (node (lf 14832345237) (lf 3211543) (lf 14832345237) (lf 14832345237)) (lf 66524279119897) (lf 8855446076609906966672) (lf 131407277777063))) (node (node (node (lf 1220741) (lf 68726792429645) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 3219847) (lf 1368103) (lf 1368103)) (lf 4228341791) (lf 15101272217)) (node (node (lf 1204243) (lf 132507192107241) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 16912539772) (lf 1417261) (lf 1417261)) (lf 125908377247941) (lf 139103322218653)) (node (node (lf 84122774184073) (lf 1153060608667254972) (lf 84122774184073) (lf 84122774184073)) (node (lf 11289668610479358230546) (lf 126456320278586) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 14027432139) (lf 106993846205060452603936802)) (node (node (lf 10671579287) (lf 3309863) (lf 10671579287) (lf 10671579287)) (lf 16711622837) (lf 14698569875) (lf 66528037642341))) (node (node (node (lf 6198790635083801870468) (lf 139104396091597) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503581351) (lf 12483338298) (lf 15503581351) (lf 15503581351)) (lf 12819243169) (lf 122610379350219)) (node (node (lf 7748434236364146507923) (lf 9445818464107209818288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906250925) (lf 15302008932) (lf 15906250925) (lf 15906250925)) (lf 15638077639) (lf 123710025195679)) (node (node (lf 10404368998033204142098) (lf 1157563659344281824) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 29140480991253) (lf 128657491050586) (lf 29140480991253) (lf 29140480991253)) (lf 5302214727) (lf 59930162520101)) (node (node (lf 15100813469) (lf 3162431) (lf 15100813469) (lf 15100813469)) (lf 279256166205636650) (lf 121510330785989) (lf 132506789388457))) (node (node (node (lf 1679517) (lf 7584211023) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 16644087928) (lf 128104447385737) (lf 128104447385737)) (lf 1597507) (lf 53332555817045)) (node (node (lf 99516339626131) (lf 140754200363224) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 123155503644696) (lf 11879702695) (lf 11879702695)) (lf 58829040083011) (lf 436899747296051232)) (node (node (lf 4093878299) (lf 3195149) (lf 4093878299) (lf 4093878299)) (node (lf 846776247694688404) (lf 131956831289446) (lf 846776247694688404) (lf 846776247694688404)) (lf 8781650092566125297862) (lf 128108474179749)) (node (node (lf 15235063971) (lf 3195211) (lf 15235063971) (lf 15235063971)) (lf 9224218816401005428890) (lf 14564253847) (lf 495455339819909162)))) (node (node (node (node (lf 1335431) (lf 62129722712141) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 3178861) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021037) (lf 16711950553)) (node (node (lf 1695903) (lf 1076488969238724782) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 15033491552) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 123709890977997)) (node (node (lf 10671546515) (lf 141304224768237) (lf 10671546515) (lf 10671546515)) (node (lf 16174686383) (lf 119858847760436) (lf 16174686383) (lf 16174686383)) (lf 1053962173398212802) (lf 9445746397715736690848)) (node (node (lf 2214846487) (lf 3195163) (lf 2214846487) (lf 2214846487)) (lf 1515701) (lf 5704933395) (lf 1071984270166999238))) (node (node (node (lf 73735) (lf 132507057873125) (lf 73735) (lf 73735)) (node (lf 10846892702916925472774) (lf 1106053) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12819325087) (lf 52233044189259)) (node (node (lf 5570207763) (lf 141303419363561) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 11275477032) (lf 3288703013) (lf 3288703013)) (lf 13893165251) (lf 9298167940976811278492)) (node (node (lf 6789122479188201341064) (lf 770110) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170899) (lf 138550948364346) (lf 12148170899) (lf 12148170899)) (lf 14027432133) (lf 15369789603)) (node (node (lf 14966579351) (lf 3309867) (lf 14966579351) (lf 14966579351)) (lf 12416524441) (lf 51132995624981) (lf 132506789404901))) (node (node (node (lf 237573) (lf 9298240007368016167116) (lf 237573) (lf 237573)) (node (lf 26940786647049) (lf 14630821978) (lf 26940786647049) (lf 26940786647049)) (lf 12685090977) (lf 121510733439131)) (node (node (lf 29139004465171) (lf 811059) (lf 29139004465171) (lf 29139004465171)) (node (lf 8707709976289488486564) (lf 15704662122) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15638077637) (lf 14967070879)) (node (node (lf 120407060603027) (lf 3219847) (lf 120407060603027) (lf 120407060603027)) (node (lf 270246767524986900) (lf 125359358771296) (lf 270246767524986900) (lf 270246767524986900)) (lf 7449731143) (lf 59930162274341)) (node (node (lf 2617548835) (lf 3309887) (lf 2617548835) (lf 2617548835)) (lf 279255615845777434) (lf 119311307415701) (lf 16712081641))) (node (node (node (lf 385041) (lf 7449960527) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 1187847) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644342851) (lf 51133398294605)) (node (node (lf 117108525703317) (lf 1153058409375531192) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 131951596797976) (lf 12819226795) (lf 12819226795)) (lf 12175256455500821782594) (lf 123710025212065)) (node (node (lf 4093878293) (lf 3326221) (lf 4093878293) (lf 4093878293)) (node (lf 12416508055) (lf 136355146301546) (lf 12416508055) (lf 12416508055)) (lf 12396644407632502292496) (lf 1044961022799544484)) (node (node (lf 12013887651) (lf 3342667) (lf 12013887651) (lf 12013887651)) (lf 33539064504349) (lf 122060287918278) (lf 131407546245291))))) (node (node (node (node (node (lf 155655) (lf 131407411765419) (lf 155655) (lf 155655)) (node (lf 55528088969251) (lf 3195219) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 122059885166742)) (node (node (lf 385055) (lf 132507192090855) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 11274616839) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 53332555767885)) (node (node (lf 7822230218758660702340) (lf 16846250203) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8781505959783715651750) (lf 116559507521576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 141302345490593)) (node (node (lf 10537361557) (lf 3293455) (lf 10537361557) (lf 10537361557)) (lf 104465954128022) (lf 15101206735) (lf 495453140528414758))) (node (node (node (lf 873787397950718084) (lf 68726792478797) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 3162479) (lf 125906229469349) (lf 125906229469349)) (lf 16980091053) (lf 15101272277)) (node (node (lf 270353) (lf 62129856716849) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 15704342535) (lf 129205167055019) (lf 129205167055019)) (lf 15369543875) (lf 121510733455517)) (node (node (lf 48932092846103) (lf 141304224522429) (lf 48932092846103) (lf 48932092846103)) (node (lf 8855234388183685070992) (lf 131953475846196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497035) (lf 6778806339)) (node (node (lf 4228112407) (lf 3277089) (lf 4228112407) (lf 4228112407)) (lf 1515673) (lf 14698586323) (lf 1908841))) (node (node (node (lf 1237127) (lf 130307900350669) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 10200743941) (lf 127004935774371) (lf 127004935774371)) (lf 12819341497) (lf 52232909905947)) (node (node (lf 5570256915) (lf 132507057660081) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 14227767313) (lf 7315365933) (lf 7315365933)) (lf 1892551) (lf 6510338127)) (node (node (lf 7969822190145161560200) (lf 141304224686305) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824083) (lf 128657088397396) (lf 12550824083) (lf 12550824083)) (lf 15906611405) (lf 15772442787)) (node (node (lf 10625473221738958618640) (lf 3178809) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 34638710399027) (lf 51132995510293) (lf 16175145191))) (node (node (node (lf 1286289) (lf 9298240007367613317292) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750325256) (lf 15435874309) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 12416589985) (lf 9224371956933029675210)) (node (node (lf 46732801155093) (lf 2056371) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 16912449553) (lf 3154468903) (lf 3154468903)) (lf 1044953874766020804) (lf 53332690051105)) (node (node (lf 120409073868947) (lf 3326211) (lf 120409073868947) (lf 120409073868947)) (node (lf 99517816152213) (lf 138553498501216) (lf 99517816152213) (lf 99517816152213)) (lf 16040730831) (lf 486445941139210276)) (node (node (lf 3422871587) (lf 3342661) (lf 3422871587) (lf 3422871587)) (lf 105015911276715) (lf 972894631594852500) (lf 1925227)))) (node (node (node (node (lf 548883) (lf 8781713157805590528170) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 3342685) (lf 55528894308389) (lf 55528894308389)) (lf 12685107381) (lf 66526426865689)) (node (node (lf 1302673) (lf 132507192058031) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 12482723847) (lf 58827831894059) (lf 58827831894059)) (lf 13624729795) (lf 68725987057693)) (node (node (lf 1252017190694215686) (lf 2072701) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 11215841098488869093392) (lf 126455112319016) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129206509461699) (lf 123709890896033)) (node (node (lf 12684894365) (lf 3227925) (lf 12684894365) (lf 12684894365)) (lf 1515577) (lf 16174948557) (lf 128108608643271))) (node (node (node (lf 303109) (lf 62129722662957) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 3342703) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298010295745849426076) (lf 14564368537)) (node (node (lf 1319057) (lf 508967238280806448) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 16643981319) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14295867589) (lf 139103322218709)) (node (node (lf 3246879172297385738248) (lf 1153060609606779068) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 3557187603) (lf 119859250413626) (lf 3557187603) (lf 3557187603)) (lf 6241755205) (lf 6913024035)) (node (node (lf 10805829783) (lf 3162407) (lf 10805829783) (lf 10805829783)) (lf 16711622809) (lf 1728707) (lf 66528037642343))) (node (node (node (lf 9739988966106397196292) (lf 139104396091621) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745419427) (lf 12080021509) (lf 11745419427) (lf 11745419427)) (lf 12819308721) (lf 414381199000682522)) (node (node (lf 12013707411) (lf 9445818464107210014928) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 15033171985) (lf 15906218155) (lf 15906218155)) (lf 15503843527) (lf 12913153249393756454942)) (node (node (lf 50031738740763) (lf 17249018097) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638579221) (lf 123159932829786) (lf 31339638579221) (lf 31339638579221)) (lf 5436465223) (lf 57731139264581)) (node (node (lf 123705863954585) (lf 3178813) (lf 123705863954585) (lf 123705863954585)) (lf 34638576115755) (lf 414377900465750036) (lf 15638257833))) (node (node (node (lf 1417349) (lf 7584211047) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 16107044869) (lf 128105521160359) (lf 128105521160359)) (lf 1153025970829394080) (lf 9224362949183415074970)) (node (node (lf 86321931657363) (lf 137454121795762) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 102264782405656) (lf 7449468967) (lf 7449468967)) (lf 1044953874766020744) (lf 436900847076180000)) (node (node (lf 1286173) (lf 3227913) (lf 1286173) (lf 1286173)) (node (lf 846777897163571364) (lf 136354743648356) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966972615) (lf 130307497681093)) (node (node (lf 11208532131) (lf 3260743) (lf 11208532131) (lf 11208532131)) (lf 9224227824150620029098) (lf 14564352151) (lf 61030076801099)))) (node (node (node (node (lf 1335429) (lf 1941613) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 3342687) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665325) (lf 16711885013)) (node (node (lf 1433735) (lf 1080995317913796782) (lf 1433735) (lf 1433735)) (node (lf 10994736881380318609451) (lf 14630469639) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1613893) (lf 105181121531399715726917660)) (node (node (lf 10671562903) (lf 8389361724) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849709) (lf 138549740404776) (lf 132503030849709) (lf 132503030849709)) (lf 1053955576194228418) (lf 8302034753247350751392)) (node (node (lf 14832607389) (lf 3227927) (lf 14832607389) (lf 14832607389)) (lf 66524279021593) (lf 1728595) (lf 131407143526599))) (node (node (node (lf 1351813) (lf 68726792429613) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 57349) (lf 56627600613411) (lf 56627600613411)) (lf 1432179320012783646) (lf 136904298930329)) (node (node (lf 1543675923) (lf 141303419363565) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 10200743953) (lf 3020251173) (lf 3020251173)) (lf 8412670172895966150788) (lf 139103053717709)) (node (node (lf 101715094462613) (lf 7449862207) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482931) (lf 128655343566906) (lf 1482931) (lf 1482931)) (lf 13758980293) (lf 15504023779)) (node (node (lf 12819095707) (lf 3162411) (lf 12819095707) (lf 12819095707)) (lf 101716973658265) (lf 1744981) (lf 62129454227497))) (node (node (node (lf 237585) (lf 139104396091565) (lf 237585) (lf 237585)) (node (lf 8486285992611741450374) (lf 14227767301) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17248542897) (lf 138003676373211)) (node (node (lf 1220629) (lf 9445818464106941382832) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 15435874321) (lf 12684992677) (lf 12684992677)) (lf 14027382921) (lf 15101321423)) (node (node (lf 102815008792731) (lf 3162371) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286629) (lf 131956025983066) (lf 33538930286629) (lf 33538930286629)) (lf 6375989323) (lf 55531981545509)) (node (node (lf 15100813465) (lf 3211583) (lf 15100813465) (lf 15100813465)) (lf 279256166205636634) (lf 121510330785941) (lf 16712016101))) (node (node (node (lf 1679533) (lf 7584210991) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 16912449541) (lf 128105521225897) (lf 128105521225897)) (lf 4765294659) (lf 53332555817037)) (node (node (lf 117108525670547) (lf 140754200363192) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 125354526933016) (lf 12819243183) (lf 12819243183)) (lf 58829979623499) (lf 123710025212121)) (node (node (lf 6241361947) (lf 3244301) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163456660) (lf 136354877866086) (lf 846777897163456660) (lf 846777897163456660)) (lf 1712209) (lf 130307497435301)) (node (node (lf 11476983971) (lf 3244363) (lf 11476983971) (lf 11476983971)) (lf 9224227823600260169882) (lf 14967005335) (lf 486447590205374506)))) (node (node (node (node (lf 1597575) (lf 62129722712109) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 3195245) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021021) (lf 15101272217)) (node (node (lf 1695919) (lf 1974385) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 15301640199) (lf 129204227498147) (lf 129204227498147)) (lf 11953868503918561476612) (lf 139103322218715)) (node (node (lf 10671546515) (lf 141304224768221) (lf 10671546515) (lf 10671546515)) (node (lf 11879686313) (lf 123157382692916) (lf 11879686313) (lf 11879686313)) (lf 1679437) (lf 9445746396616225063072)) (node (node (lf 4228128799) (lf 3244315) (lf 4228128799) (lf 4228128799)) (lf 12416622761) (lf 6107586627) (lf 1071984270166999206))) (node (node (node (lf 188423) (lf 139104396091627) (lf 188423) (lf 188423)) (node (lf 10847144907794660253702) (lf 139269) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1564847) (lf 52233044189211)) (node (node (lf 1812127763) (lf 132507192074417) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 12080021521) (lf 4094042157) (lf 4094042157)) (lf 1630403) (lf 9298154428528259072156)) (node (node (lf 7969714099905612644488) (lf 7382745150) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1532083) (lf 119860995244116) (lf 1532083) (lf 1532083)) (lf 14832771277) (lf 15772475619)) (node (node (lf 14966841503) (lf 3178801) (lf 14966841503) (lf 14966841503)) (lf 16711622825) (lf 46734814781461) (lf 136904835916005))) (node (node (node (lf 368669) (lf 9298240007368016167084) (lf 368669) (lf 368669)) (node (lf 2066251531580122365960) (lf 15033171973) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 17248526521) (lf 121510733373595)) (node (node (lf 46731190509587) (lf 679987) (lf 46731190509587) (lf 46731190509587)) (node (lf 1433647) (lf 16107044881) (lf 1433647) (lf 1433647)) (lf 15638143173) (lf 1008928926708908190)) (node (node (lf 120409073885339) (lf 3227907) (lf 120409073885339) (lf 120409073885339)) (node (lf 252230719546621972) (lf 126458870415456) (lf 252230719546621972) (lf 252230719546621972)) (lf 7449862223) (lf 486445941139456068)) (node (node (lf 2885984291) (lf 3350935) (lf 2885984291) (lf 2885984291)) (lf 105016045559987) (lf 121510330671253) (lf 136905372803241))) (node (node (node (lf 647185) (lf 7449960495) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 1105937) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033746499) (lf 68725718605909)) (node (node (lf 117110136316053) (lf 1153058409375531192) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 136349643374616) (lf 16040452267) (lf 16040452267)) (lf 12175328513094859710530) (lf 123710025179345)) (node (node (lf 6241361941) (lf 3162383) (lf 6241361941) (lf 6241361941)) (node (lf 12819259543) (lf 138554169589866) (lf 12819259543) (lf 12819259543)) (lf 12396716465226540220432) (lf 1062975421309026468)) (node (node (lf 15235113123) (lf 3178833) (lf 15235113123) (lf 15235113123)) (lf 68723570860085) (lf 999917878626533526) (lf 130307900334283))))))
set_option maxRecDepth 524288 in
private def p2472424 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ec2374bcf8d562f3a697c56d0ac2235a696c3bd03ae0512695c6350e3934a621283709a4f13143ce4d258c3231ca691c6d70e2934863618d1f90d224e265ec1910a8e32f268ec32508d5346e253877c9a33236417c88ce9a2f07bc1b74d15848a0e22689c8ed070d344619b83729a1f1b5c686c4c30c09342e446879c9a13014c0a24d0784a60e22682c4d10bcd33fe25985ea99f329ac4108a6299df0b5c03c4ce38e7e1e72633c63911f1318e44388ce987b299c61b8a6293b7023421b89851456276a51cc2350f15049e39c88ee800304340938cef14e600041ca8031005e00b4615835f14a60ca446f8c9b087217341d2838d14ae292c11a8cff18cd017626484ab195100066778a73021a293c6348a411472110421f80a1066e0e741c4843100020e5c525824d14ce0174671893b186e21bc43c8a6314de29ac11387d50e7220f43bd405d889a30f461b8c62800304345278c690862049c02e8a3f005a00ac0008a37127a04cc0d48cf9022207244c98a33134533fe3d98cfe8aa715442a94d0387623282680c4c709dd316e1d88c5a942328cc5084cff9846299a67ec31908d1321e018802d190d33ee19c840f06dd33e6018802d0d861b9c36285d114b6295c2d689898c2a18024b4c08d12d2262267bc3ff07ad33d6475880c997f16b465f4cef8c4233ba679c8df0b9933be6138621024e0434018802d12a2251452f8a7719de253c5378bfd0b4a180c36184c71996299a678c90711dd33be6438a5698bf1f5c612c3a911f525861d188fa824f049c3048c2514e6183c3088a5714be258462f4ced90a201e24b0ca41147204342d28601181215bc36c80a105be069c2188001146e04446348997149e25844ec8c2b086d317e086860f14ae182462f4cbb884a24ba612c609021a309c4a8894f1976297c5378a57184a2ff453386c3199533ae1d687e311f530de018802f186d33a6259877899cf215442b818d00f1339642a88d899c7290401487a70f5e1eac61e8a6f14c6108421184490b1201e4670c85111b1337e0ea8cdd90aa32f266dc86f19b31c8c3c24cd78e461e2266ac72310de1ea43c34c9b8872326a669c24d0f3d3346441893a999f131c3ce4c3d8f4e1eac61e4ccd8d8a332e4378938999300b40158132998f0c040504cc58d8e1bcc2a9c5531271330e440893899830ed447c4cbf8da2180265ec85700f132ee307860d14be25445394cb98fba23d2612c60d184932de26386048f1b21e43c64cb58d5a32ce25785e0933728cc4cd4c5f8b4a317a658c93d0abe24ea657c08d02aa26044ceca35133932b619f841507e132ae41587a9180132a62808494994f24e41788436994b10c449e4ca390ea24e2650c32508e1327e36985110cd9327620d83f099370cfc1c34c9986d61dfa64bc877127532563ed877a992712d403c4c91866e0e8c1c34c8f8db614443384c8d89521782645c85b00f132261df88f6990f1a242e84c859102320e3638938990307c41564c7f8d8624e263ec6b7125531ee30e8c7992a223d263bc61711f531d630b88f8981700c40168c0a98e716943014c71877e31be3f18c4498db240c3354c6b8d8a24f2634c337073a0e1a633c02f00560992632c6dd0c0d318e5318c61844e0dba62fc60118bb1b0c49e4c5b864a11ca62cc8690f3d315e434893a98ab144c3384c5389822e9a628c7e311ed313e4c088830119313643486070d8624fa625c42700f1312619b839f0711311e4a288f8988b188447d4c438e56310643c8784987f21bc49d4c3d94c628e4014822706de23ac19e833b0efa129c0134c3b9056298a61cc679122d30de3918762986b28e40148c3386860d0401349b3946226ca618c945185f0ea447b4c2d873a0e22615c32b185300bc016835e984f0ea447c4c2594ae308e2638c0898431f4c25984f0983f211460ec9011259306e31688f498330ed460bc94f11ed305626387a0982728c44f64c118e562382607c39d180d303625c8784981716642e64c098b4a18543014c07884a11ca602c33707460e22601c32b07fe0d6a600c7230ec12ffe210807897cf14e45f34bfd8b4a185c3004bfb88f2148c27e84a117f327cc51989e097ef1df43bd854510a601e25f7c57117dd2fd6154881497e71c9440c87f297e31c9441087f097df0c140504bed8e86009a5f5c7250ff12fa611a820097c71cec5f14be78a7624aa5f2c8ed07c619aa5f1c73d004d2f8639e88ee97bf2bd40738b1e97472e8c0094bdd81ae172a5edc35b17b3080c3bf4bd781ae0d7a5eac1670cd52f4e39f88ee97a3256c0094bb3802608445d94bcf8d5201e25e6c41f17552f2e1a28347004d2f26406881505b614ec03c4bc78c46180a5e2c981178701945e0c95d12e92efe4358786977b25640708bbb92ae004a5dcc7450a26204a5dbc7450e8e009a5dac013176701944ab8a3312e52ec63da8760975b2eb44bf4baf93e62eb651989fe97572134425807897530ce420783f0974f23ac5ca4ba5898e17f25d1c08d12b628d44c04ba1930202325cfc48d0912202a5cec5af0b62009a5cdc2470f412e6608d8602972f131c5cac24d0f412e4e07f85e697232c8c3d78b26971f2d143d78b48971b12cc2f04b8b97162dbc5bb87a917012e2e5c58b690f5e2db25c5c7ab0f6a2dd25c4c169002a01e25c3c035019a061c0b4808f00f1) (ReplayFast.packedGroup 6 0x38f671386f7016602bc033806b109e38f439c8e3f0d7639063e98ce89c7f251c38e4e3d909e02cc058806700d638f439b87bd0ef223644a384b30d7538f60488093113938ee2d285fc9c4f186c7134e398e6e089c3e1877c9c6f213c4968ddf084a2b0271ac8191c5d301e05880af076a301a719c7d311b138c656e881912ae38be39287609c5b1f0c3bc4e2b93060232714c7bd0ef1389e033806b0c2a1aea712c39d08d1388e42788d49c43206c4894be397c62b5270fcabd1abe2b6270ec7c70fa62b643918ad49c3320ac4894e179136202a709c7a711f6253c1df8ae1157a1ec46f64e11816602b43d387b909e238062598ad48df70fe423446f78dee2b847098ae90d8619cc05980b1015e024c0478939127a245c489886908620fe440b88d50df61b7c23486590cae0e7456083ff1c01373605980ad1b991bde7098ae90dee169436186731c221bec70c8e17066e0cfc5608ac51c370ffc48b4e17873a2b0449c89171c2e0ffc5624e19816202bc49e843108e1384637b86c30126023c36f86571c2237a270bcdb910de2b7456c8e1592122f4a709c6f70126023c35286af0dbd384630a85a5016602b45408a45098e308c2748121094a009c5f6834111dd383e4358e0d8e561e12705c33f07dd382625c8dc69beb035c6fa4e03823634926fac4970bcd37661078c008def3764361806b00ce1bdc35d86550cb2195c6fa8ae11bfa20fc05980b11c06381e68f88d49c0b083c3b14e039c0620fc0488069124e22f4408880b03fe23ac1558ca507e1380e68f8dfa9c032b146ffc33f07e137f656e893910d221e456c87c71bf702cc05888d7124a234a6fcc9411bef1f746174df58dee01ac03386bb0b5a195432b86c31b722b74361809100d237d439f88ef067e0d041558d1f102937d63618de89be7205c3af4df1898e2b626f7cccb1bdb2b646f5c0b3015a376e26387cb0c4213ba6e4c0e706bd1bde36186f70df6376c57288f51bca37246f4cccb15b137963e588f49bb71b445668ac90b321bdc6ed8de51581379e41f889c9bcb19cc6f18ddf1571378e05780ad1bc3046c1d381449bbf183c6ba4ddd90de21b456c8add0e7e202a6edc6fb1bb2303e05880af181d376603580670d821b4435f4dd7866e0fc26eac069148a07cc1154dd3866e2b025f6ca81148a1d045f64dd187f2245a6e7c20f06c537363d384f09b9721a44694dc98fba2b826e3c8690f0937161d683889b87070c3794dc184a61e926dfc2530f4136f630a8ac89b772b846dcc86d127136de28b86709b6b1d244774db390da35e26d3c3a31b4d363605880ad1b1936c61ce84729b5321a43c34d9d89f619426c5c6c30ccd255e3118add0c2a2b244ab8ae91042186c5e8cad112e71a24489495797a22af4107820d040e18846d4861515922ae457287b915822b74304809300d6019c5228db101ae0da40828023016a0344066851712ae36824acc9471269255e6d18a7d1482028c6ce849b0026255c4ac897300ca1a2c0e285cb0b322b344818d8b0ce13676392875f1b3a205c33986751266240c5664db197a22af4101820f158210946d7c33706e936b640b89329b532f4455e820f1582080c56e8da915d2208430a86231592367c1fc89190c361a245684dab8b3616745da4da997a22af41078ac1040610946d3c33706dd369619d833d004d368e3928823093a1d7a6d0c61b15a1367e0338a4506de0ddc19e81049b3b1c943af85d10b92208c2cd8d969b37208448a4d9987460dca6cbca7d1482028c06d80e5176936561fc836e9b2724141f74d918e4a20643da875e9b0b20645704bd19b0a2b6410180b1015a09345e8495b946a256a6c7c0b3015a1f3c26384ea97a31f3c13f495d92ba126c5e84bc5978a02326c5c6c30ddd361656e87251b0a2b8440c886b0f52080c30480b1015a1d7c3c388ab046a077415e827b1b160e7c5604d8d875a0a126c5c25914fa290405880ad01461e1c3c288a9115608d423b852904f60e3c6c5895d12b625d44f1801300ca127c19780df0b3a0d740c085ca9b170b8453e89b1047936161018add0e4a361443c80b1015a1e1c11a87e104fd36263fc87f30a4e13f26c3c0e306b936163d5862115c9360e43c8adc9b0321e43c34d7f8f9e1e726bec6c30cd535ee4b980649af310c449d4d738d861b146b94d77887211a26bac0e70b9535ce3338acc9ae3125c2754bbb92b22eea6b7c43107f211ba6b6c0e706b9323e48385ad191d35ae0468885130e28545164d69851a0a443258649029a054427d84f717692f1e472811b178d27ce51989f29acf122429b84b69acb07bc1be83729ac7169c3354c7d9292358c625885518f9358e497892d0d7233726b0c3f908e533862c88ce09abf0e946aec24d0505312e2148c4a9ab7150429e87789ab3223c128879e9aaf0e941c24d519aa235563598859125535466458d509aa7075435a87189aa324ac49686b51895353e5f385149a9b1ec42638b769a17133c6854d4b8a8e01e435a88649a9316bc266879d0c0e223c44681230141351e2a184b69a8b223c46b4d43815e02cc568861d0e3934ee69b885910b634ea6a0ca6914ca34fe39b877c9a7b34dc42b88551a772f3c03c8d39885224ba69bc92b125a109c5e74d3592061b145ac4d338b5a19c4333860701a61aac0b444d38c02134c3034d31835e)) (q (ReplayFast.packedGroup 6 0xfb448482ff05593a2635c86b700f13a1e35986b500f13a1622f844d07093a0e3d587889d030dcc1b78193020939fe2208117070d39f601c877c9cf7086c3bd4cc78092331a73cc0350072179a73bc7d10f0139d62d28e6d8c2e1792734cab1014139760dd86069ca71c8c3928b7292ff28cc4bf4e4f8912145a721c035007217a271ec82b15c21f1c7294a279466289a71bc32b06b5384e56e8e059042244a6dbc8171225369611a87889a871ea43af4d33867e0e325e5ca45150236925dbc62d1c850fae1f588ee9307260c572862113062b9461386f713062b942ff85ad0c0204845e589030bfa34cc477892712822b845db84311cd134ce7388d4318652ede0478067148a2a04049806b11d634cc5db83ef02d1350e2478670976f2edc4774bcb93062b9437b8bcb0dc225446a14bcb93062b942ff85ad0dee019c03586c10c2e2f2c2fe4bb7976e12446db4de78e461eb47024bcb8c2e0ea447c894f1c2637ac57084b915b2336c7218ad49307260c5e54bed8c2a393a5e5cae90ce6245c1fc8913102e38dc2ff85ad00ce01ac71e86c117962b645f68ac11c362b14485833f08720fc41f7816711de34ce0488069148a2a046994bed816202bc0488069148a2a0419b839d08d20dc421880f9127621a443c8add120e2edc6f34bcb8ce6245c1fc891317c62b842ff85ad0dee2f2c5628e1b15820cdc1ce83710bb6393a5e5c8170bfe242c19f843917960fc456a865f02ce20847298bed15ba22f44054e3d97c6340271bcae917c62b8405980b1015e19cc70ec913122e205c1fc88d510d237f649d843108dd37ee30d871c9797291454087370f7a23bc3bc84ad179537c607c83709bcf23bc405880d0a2607f471e49838bfe240c5f18ae10b5a1bdc4c186070c02379c2668c3311de1e3c3cb8dfa9bcf2f8c5708df109b2379a6f8cbe31ae32524570498397c62b84090811b1572260c25c8d7112922b642ff86a51592240c3398e5d1bce1e9c3c288db0e4638dc56a4d718bfe240c2d68bed099a39d24c1c1210bfe240c5f18ae10b5a260c5f687c70f4227b61c088ee930717fc2d68121120602cc0568ad913061e9c3d584eb15aa129c6f8498382422b646b885ff0d3e1a945688ac90c162f8c570867313da260a6b8c5ff120616b437b808f148a2a0443c8e6d15b927b605980ad11b638746b885c8930717fc2d6869f15a22b6437b85fd17c62b8453e80a30122024c3c287871cee37f444e86c90d8e37ec49d87d305da2b54046895713061d8c518847713da12ea73bc5ff0b5a1bdc0908903011e29145408e6d976e39b26f8ca451502009c6198be097c737c430a8be29cd735bc49d4e699ba624ea404c80907ed374e437886d15b21cfc56e4d3383fe2edc1564be38bfe39a44818ac91be218242d686f70ce639ac56c87af17c634cc25c86231ba62ae2699c6f70bfe16b46f88ac91cd239ac56c8be31206023c303811b157239dc56e872b10d623bc194833f066e2b146998ac109e60e5407387f9187e0f241ae4e778b5a240c0478a45150239b273acc3311dd39ce1d2847297c72b643d78a45150239cc3038121176e38c45f14e738e422b6425c8e50986729145408c329ce3023c033833f1cdf0d0c0b44e6b8dee17fc2d68e69098e181c0908bed1206227c0478a45150239ac736c8ef0b5a181c0908903067e0d046998513004d39ae048809311de0e0444c87a49cd337c4033806b0c361b02733c7371ccb0cdc4774df18bfe16b437b8a45150219cc6f88ae90c0204847328ac1066e388456e89071cc539962d6860102422ba45228a811c42386c56e8ac5120e2edc72fc33f11dd392e5228a811b4a23ba713c3bd08d137c62ff85ad0dee180433986f70bfe16b434f8ad10d4a2b243058e4b1206046c09085fd157212e47138df11ba721bc3c288db0b9623bc0738dd29c4f1c845f68e5115b137a64358adc8bff1bdc05980af00ce01ac71385ff0d761afc4a5871c8bff389c56686f70bfe1abc5688e5f1bd22b82731cbb711dd37a63628e4f1bd1397e71386f71c9e397a730c20f06bd397e72f89490bfd397e56c85ff0d5e2b4456686c51272397605980b110d221e446a883f15b9379e05980b10122024c6fd8de711b1396e05880af08620ea42384e599b062b626eec8691bb9395e3e588fa9cab1f3c6af4e53816602c440b882111a6221c56e4e5190de1e122ffc6f71c4e019c03586bd0bfe2b545748673016602bc38e8e191a03254c57045ff9c4e3404033806b0d7a1afc57485a50dee02cc057871d0162024452280930ce6393c56c8e511582244c48b8e1b102e0fe4562895315c2226c4378e2112762b7421887391212202c23485150046122424785e70bfe04dc0814e518ce61bdc2d28ae90bfa169425f8a45150212cc2f380f9004e0e7419b82211ba20dba727c5a51749393621883849c931ce4723c90911dd390e3eb8e429a0334047238ae10fa637ea723ce4712963922725c0b3015a1e9c3d78df109dd39267138acd00ce01ac56886bb1c861f046668ad89c8f34047138acd0dee02cc057806700d61c7435d8e2315c2391c7214e23816602c47114e479c8e1f0456c4e47816602bc38e8ccd15a1391636289389c8712cc05980ad09e138f65e582aa9a03389c05980ad1c7a2b643e08d009c7f1f043bc4e3d9c7a024404987831135) (ReplayFast.packedGroup 6 0x1a9c55480789a7b03e4656c37306e20b5c1164aa19542244a64ec62d1cad2ad62898494956318b4556c7d711f52aa640582cf10292a96165822a95432cc433c8b2e953b08346004a998e82352254ac94b1aa12a463da8e30951b240c69e402794e2009a540ca59150129fe53c8a7e946b298451a4a3394ea28ca518ca6d146128ae5288a2a943f292450f4a1b94d2286a50cca65143128565268a14941329545044a0794ba281a544c90519392a1621c8cac814329140504a05948a28124efca4313bd01160198044807728ec01d4a3d806e3b3a02ac03300a9013e052804e80a30294028404f807a013a028c03d00a1028651e80a0803f007c050401d803a028200dc01b0141009e556802695032a540134a7f956a009a51aca9d004d28ce558802694632aa40134a2b951a009a50fca85004d286e552802694332a840134a159512009a504ca91004d281e54c8026940b2a0401349df94fe009a04bc097004d025604a80268097012c01340498092009a022c045004d00ee01d8026813302640134047808e009a032c9df00c9004e4ef801292e3277c4b8408d942a02324b2ca1512c927ee50a89fa92f328ac4bc49679456259a4b1ca2b12c527e651589f893df28ac4f7495f9462257a4e5ca31139526ae51889aa932f28c44cb498f9462263a4b7ca3112dd1cd651a8734930b28d44c24335946a0cd24faca35143d275651a89f4937328d44dc49a9946a26a24c6ca35131925f6519897c938b28cc4ea49b7946626da4d7ca33135d264e51989928e6b286439a498794361cd22d1ca090b45261650385a292fb28142d14335938a0cd2046c987011925e64c2808c80cb25f4032497792ee01924b3c97900c9004e4b3801292cb2594009496392c6004a4afc95f00252fd63a3890917e9336e3d48cda9d4f24247534d49803e352265ec0af197934f64a48d3c99eb242467a4e838e463a0a6b2c3411ac91e36395878c9e7724144974e8d80963a32749c7c11d253ce63ec8c889d370d0474d4e7f874e39fa64ec339193937663d68dd89ab31d0c6ac4d4d8f7635326a9c94b1aa532b64828cac862302a4188431381520c4a0e3c0a7038d072605381c881db00b4076430f81520c3a109c02f042508560178214822300fc088410f807e043a11ec041047908fe020823e8483010412044bb808612ea250c03109412fee0188bfa893f00c424f457d815615f2027c02b009d15fe055857e80a300ac02840eb805a03aa5f2c8e717c93cde3eb8c449d9f0b2c7674f35928a3c82603c945180d351e01c8d468b2b02cc2ca4103806a040a083c035020d041601a8104821300d4084432781620c9a02ac04500a9076605781d897df012c5f7410b806a042a119c0370465095e02482569773241c5dc44b7807212da118c037046108b601b822c845f00dc117422b806e08aa75ac0af1d693b4601a8ed09c9f14dc7274d678072359a799c21904460ab2798c33f1d393cbe6358b409e5b21b449d4f2b899e1e925cec43917393ca60ea84729e4f20fc4964f258ae6159446b4f2391a2159c46c4f21920a3b5278fc5110e7e22444054f1d80a613ba78dc5110ae93a8e3648ea29e3321bc6bc4f17898e186c2734f158c3617f2789c053028d3c463fe877a9e1f200c3374ef3844a1dea4c0c18508d925d677b887d011a260451a89751de620a441380649e1b129c24a4f0b908e3c2625887809e0f06e41f84f0581b204b265ec92d197a24ba781c841108601e2780c81711553bfe5d5892c9dfb0a841f74efb82fe245a4bfc97f01193be616782ac9def1a3c77ac407122d3bce48a8913080e101434680649de31b2449e4eef81c6101c1ae4eed82fe0d72775c569101525ee0328a1512f53ba646d875e9dcf065438b4ee5902e1dfa771c81b12293b8633c8b3e9dbf1b146dc4edd83aa11ba76dc7231685256e4ad801297830c3c0328bc113813b66391878511c2120425d4cf599ea0fba76bc47b00ca127c4bb89e594622792671c4c719c5278e51a89e29dab10544964ed390322d1a768c0cd030e0422767c1f104613b360fc81f707dd3b2e47188eb0e721cf415683ee9d9319cc3774ec785960fba762c2fb07ed3b0e47286009d831b1475fc87912712eb62bf8bad01193af615483ee9d77129c3bc4eb98d8617f275bc5ad11dd3ad60d6818503b13ace1438bf29d631f7c47b4e638fb223da5cec3a5173a31bc5a54d2f8fc623f25ceca9515920e9419f83850492326c09180a114b20914090802709922e741268b451cc61e9c5c787ab064a16245a1873b094e1254273856d1a5e143430d88d312922cfc5a08817169a3abe33c89129cc70e9419f8385049a2d1452c8a95048a2e7456482491936048c0508121004e132475782351cc61e1a757c7210e461cac5a18b47094e3ab628784949cc72a541d2833f070a326c0908a59048a2e741268b4510f22d1c4848e629d57254c2c988d698c30e9419f840f18c13aa625887789d4f0fdc1f7818917913a96207846899db205c459485f90a633b242ec85d00ee217a751c30f011a25fc4df49e9946627a2750c7610ece1c9c24f4e9f920e203274ec24d07093a6e129838c9d3301d403988609d2f169c352892f1ac63a5633382db03122f9c03c4e938e6e3a4626287a09d1f1a3c48b817b0ddd36fe3a18dbe9d1b11145f74e8b87e2))) (q (q (ReplayFast.packedGroup 6 0x17946fa84970ce6236c3b3864b102e30745aa5049841e1c8c6ec886f1bea1d8c30485311fbe411e41d806514494016802901f8d8a29745668b5b1fb62d52802d005208e2e1480f8b78a08f3fb4800901f8c2e3792802d01f1fda1e0c60d87dd200925f611f8b17157a29347ed8b10847f353c4be8b0d16122a1c5258abb1d823914823887f136608fc392832b11c240ec2d0895f04120a440f650478d8a391443f887d1c5610d449e497d9a9e25f45ad8b710d8a411c3d387b918362e12823ca7715ce2acc7fa901f9fba2e127fac20f0e4a0e4c3b08ff51c6d25f619585a512fa407c3628b5116b21c941078617183623e43d3838f1be941065f68b52a03f25f46dc893910f2185480f8de51bee2dd280fc5a50c2a39e45728b81203e2dda81ecad715462f12708c31104d125f619585b7072638443628b5114b62b2c392820f0f7223843b0876306b60d7c05e8823104a11ec1fe897d1af5384630a903d0f4e1ee43d98e1116d22fb46119035037a1d043a186df14323ebc08a8054a07b18541c9832b0b4a24e46dc8879207a1c941078df4a07b169430a8e7915aa2db45b4901f98fa1f1c47190349c4719cc3264df58ec637d41af4d4fa03e388c361904115362d9c52f8acf14c22b445858b4f16ca2c7c6a786cb0d9a2d845f6903d16bd41162d286192087046c30050419c461b0c80f86c514ba2c245668b5b16b2353c5aa8bed0c2a2d4c3d988790e561e1481fc4b91c7540f63d9902ca0771cc481cc59f11c140de0e386f4a05b0cac39588e10b42167c80b878710f638ac4af8291040a07b280bc239046e2e8a808cb612022405c81b4e239c4640a45bc893910de21e45c18b7f20571ce441e8e40a0531f0481b4e23a05a40ac3c18939200a21a443c884f1c46233c4688323207239f4814503991c61ce45368c7ca06f1cdc49c8869199d40d65f68c23199e15cc0de86dea05b40ac49c8869205a1cdc66750338efa1de4818c2d9045540be42788cea05b24e44348a6915b2401442788cf11a231f419188e320533a246ad9028a0571f043e99004a053312c49a5027874e409608d8386a0470fec105835aa04309a413381dd0481353e48088451a9e3a24495501f8c2e1f5c47a501d8b42167c0a78ba29a9f216c39c8901125a0b5c166877f101a204c256856d1a9d406e1fc8934a00b24e48028db910f22dd280cc7371692213c468879f0ef60c8c129822aa02f1ef46dc8b62a02b2d1c6dc8b48a0171ce44808845101624ac4968be72015404e5b090119d7e2d7a807cebf168d403639c8901108a24ac49687790a86402e0cb86baa0131f5c6175007878223fa802d00110de400e5bd8ae114e23f6a800ca6915b23f6c5b94fff8b5212b424a4ffd8e6e1de27fdc73719d13fe618588b09fef1d845d0882317853fd649e893910fa208c41283fd1fe710d47f8c43317893fbe47583869fdb29d45728fdb16f93fae49c8db910f22c9c3e28b229fd305445da4fe79b722c4a7f2c6311f993f8e4c789769fc30ea464e4fdf8156029c3794fdd875231d27edc9011f961ae435b8fd997563f5e625892c9fab2b3400f801b003a281a7e9ca5b152e2b2c5848b59041e0e4c7e14fd18942004c4f34fcf865623827e6c3c111f13ee67dc81529f972404495892f08522eaa7e4c34104ad3f1e5f384950a8a150c4954fc5838e259c4d349f9838e13fc4fc89a69f870cac470835f1c6e1c9c39480e901c20fec5dd8d7b1f831a1c7dfc49d0b913ef64af89f69f77268c0e341718b3219d437686ef0aa625e44d381c702e2192a7dcc99d1741153633a88e10b96192c32487270e521bb405c854d17453ede3778cc50d0e2f1269acd3516c93ed614d88109f67179c24386029f632d9433c8b589f5f15942b784ee9f5b3e2424886029f570aa47534fa994e62d945578ae317022bfc37786ed038a070c7d3c57b0af22f127d2c10108460dc27d1c093011e1b7a7d0c1b303b13e7e42f80791f3b12d43bf4f9b85fe0c0c1004f9984a21e927cbcb6f1b362df27cac2a91e0620327c9cf0310153e4604f856b1f1f205455482aa9f1b1f1c3ce4f8b8ade15ac24a4f898096011c301451d8ad614726c0c72b1b013e1e43587f09f0b06e40b44f839ca620843af4f81946228647bfc7250ebd3da67b48b7b10422db273ec0371cf93df601b803506e53dee3a3833b11dd3de645e88c110153dde2d4874511dd3dd625784e89ee712942744f718e821e727b7c7b70f762dba7b6c33b11de07d41b74f6b86e20ddc19d822c9ed3206c4158b6a9ecf169c2f285e10202393c0b4866e9ecb29d457280789ec7169c39c84ad0a2617a44058aa90cde211c5c34f61962a2cec5948ecf16dd3d7e5ae861115ed3d4e3a28747004d2a865508f5312253d767ac86bd0bc13d6e01c84ad1e8d3d662f381950bc13d5e19e85ab11dd352637b86a31a913d5609083869ea724541ff8b1f0cf22c727a8c32705aa3d3e164880c9e9b281c33c8a349a7b008419e8d3c9e97386c489882b16413d263cf84d90f493d1e023804907153d163378f3f1e8701d40b44f41809601243d24f3f90162aa443340cf91de17942f08329019e035c256835d068228aa552c1f115493cf639c880d0ef607f45524ecf841e300a718ca4d157a169c2f38d51092e1c8439f875f0f522c3a6a8c5a70bce17942a18d498caa) (ReplayFast.packedGroup 6 0x29dc5738ab306560f1410787b920f60d7c7fa83fd01ae2dfc824890716f21cfc4778341068629fc289880b1552205440b82ab0ece095424b879f0f4a13642f350818f6639b65f68b78970f2e1c7368b4aa0ff20b42bd88a8a0eb1c9441187f2a09b083c3918dd9110641327fbc72510fe3fda7f3c1c70de13a5e00d8d3101a939b65838a591592240c73686c30b5a3a545e784271a7624b45a18817109a083c3dc8fd8970f169c3528e431fce2e1c1c98ae51fda3a5454686c320e92e1e7f389030d4a24bc49582db07f2169c72183c520fa1b0c74b8d630cce01ac0498b8720f617a456a88451c9d41f67f389030d4a24bc1fc892b0b4e390c83d907d1a7621144278dbb15b941f62d386a51c862b547ed8a8d16d636e45b6507b841e38da83acdb9170141a640b84970a8a1d9c3dc8f64a023083c3b347ef8852312c5f385450cde1fbc2f44fe78d4a169c7218abd1d2a1b0c7ed8a8d1fce2c4211fc00b047e3f745a6500d970621bc5bc4fd794ee2b9c37786f30a5601945078698847f08fc7eb4caf85d632ba805c38f072223e43128af09faf2b2452c8e6d0d8616b474a8bcf0d561aa44818fd705b62eac66e82d5168e2d24436893b08620ea42354fd794b22b247eb4e95920624bc4958e950cd53f667178b469cdb29645648903151a2d246dc8b470a9b3f2c35486ab1fb108fe48183c50b4e1a94497892b05b615340358e75047e2e1c6be4e5b8ad6393a2a6c9030d4a24bc49582db0b4e390c74b854d032601e45f3866f0fdf03347c2454d8b4e1a94736423f85b6390c30b8e750bc2064c2a280791cb624f2005c23f00162c6c58f8a4f15162afc5958b1d20ba2ca42a68b2116362c7c58e86750b321b143258649127a24e41e8886911c2402c3f78b248a9b182c33a85990d8a192c49e814f08660f442a6400b847e002c5b3905d16ca2d045858b4f20e62d741c98599159e297c54d832b20d2404436186cb0d9a40341af835d04060fe460f8b610b9618243078af520ea40b42e78b5f092e41e63e08d3ea01b2d3c36686cb16822c2c8398b5d0b322b3c52f8a9b06560384470907716c2402c80688690f8224ec5af84330e5a1cbc5d150778d9a1b2c81d906aa0eb2c2c3d98b5f20db131c08d8604a0d71ccc4ad906b174140465a08b4f161641cc5ae8393065641b41ae83f9183e4042836cb41169e2c2c8349053159e297c54d80d701d2039c57a8ff10c1224f421883a702360e2c1c3814311da0d041a1906100893fc62cc85c90c96192449e8939029e148c2ac8ff0a0d32c2c8298acf14be2a6c339867d0d022f0c83a86cb0d9a41a48365075959e2a6c49e893920d210d42198b6110fa2e82839c3930b322b3c52f8a9b0656083c3dc88e120a60d7c39087270e521c8c39280e901c22d7c5b08bbb1af612743b3882d16c641c626387c720df221c3ce506d97422d84835c43310fe24ea834cad114c23f2a832d05515e9416e1c7839111f2189457a4fd38f7e1f44711cb5f10de2d8a4bec4970b99002e11f897d20b6002c36286c90d8e2cfc52d8a9715962d6c7e9860b16a241a45d08e2b12fe268c4df8e2320a6418c6a785c90b9603a45e18529206d418e34586871785414e1c990238656408a711c96f167e182c5658a9714b60e4c19588db0b3616744af820506be38dc07480e70b7a0fec0e38bc30dea15dc290857b009e2d5c18887d304be403481781e516aa21a43fc400b92fa388c305893900163f4c5a88b5b10d2402c5aa8db910f22d5c8298b529fa70e4c30588f10656083c3dc8fd320330d7c4fcc8db0b7e1d8a005c93d086610d47ef89390656166433a905f02e2238432485c90b961bbc00580850fde148c07489f89c4725f459f8b4d127a24e480c9063168524c64058e2312614066434900b168e40546dc8879168a1ef480c506395262b1c52b8a5915920e4c10787b91c6e3fd41fc83cb168e24047e5892d0ce6205c32588db0ec1416e83186c5167e2d64832905aa0d310cc49d886910fe402c5aa5067840a082c6d550658d8a0cac832905515e5419610783911b91418e831905d16b1418e49e843120ba2d2c53a905f15fe046c1d38387071623b41a083430092188c830c6030c02133426486df0136095a82fc6750b32353a82ec3a91fd5416e8048b50a0b31efc69f50578b3616745dd50558c4a3f327f5c62111f125f61958b17160e2c24362897d162a24e44348feb161a402c5888ebf1b722c3c58990538e6e40163de8cce9fd71b1449e8433086a182c2cc8a8714962aec2a64d9d823605024becb09160e19d42cc897d11f20f045758d4f8c1a35d24bec6090c4a172c0738aea847f16946a7823f16ce29845688b0b16ba2c7c107832b1fba2d941c987b91fb62d8439286151be908fe6a7823f164229445608b2b163a25f47ed8b2492fb1b14581897d16521ee43928abf1516293c2db893d127210d4219887d1c5627946ce8011040e1d843b18823093d367660e88df06660f446ce895e983b40ec4708c1b8b42257a4bec6c51fd6306a11fcd4f047e25f48028c1d16e2407e56a8a651fb62daa60ed01f041e0e4c19587b906b6169449e83cb183a2d6c828c6152095388e2798e22a09f083c3918dd9198641363b18ba10a622f0a825c35f01ae17946fa867311b6192a60ec20f07260d6c1fc87b90b4a18541af80d70bce)) (q (ReplayFast.packedGroup 6 0x3a5a868c623098e180a865c6c32161428e12984cf1d2d3f0e2188fc312722b9453a9099151a34dc5c08bab10da2df2835ca750c1216b48714fc395ca29d436185ad1d2a428c69b4f65a0ba0cac31d8fc321963d943058c29170e408c71b835f07f2038407390e721a2434c874843508660f2485486c7126e43044bf8ba1002225ac4d189bf1af6418c0e3906b0dea15ec027831104be09a411a90170f4e43ac60f8a6d120634ec4c1892ea1d72dac5b4873f182942a630590a9038e3eda874c32b0c160d7c07380e120462e1c614893b127a1b2436390e9218225fc5d0896b134626fc6bd899d20c6071c0aa86f507ba15ec0f2804f0622097a874c2e505d60bbc12f83dd02aa267c4b7804ea1cf0cac61487b921b642fc872c03d0082099286dc0a5015209a27b2d0db086210d42198f64a1c7046c1c3860321c30d041a184bf1e8d3d965728a752196438449c8f6510ea2a345c04f65a1962b8c5578f6485170a2c1ed474f8b9a238439287290e461d3c1208885061a0982870cae3155e1b1c7b2c97f1ec9437e2ce811102593d965718ae514ea29cc1958b87204638dc1af8d7b07f2039c28f8aff074e11b423581d31eca0b5469b50dd8d86410a86dd0cb127a1b0c2d6832b06be039c86cd0af15fd435e17282ef04c143561758bc4a1970cac31d802f041e081410590cb0c162e1c86890d32186433449b843508663edc85481c701ce43042a98cc310fa1bb4343906712f6261e47085cd08fa261a860c60b2181434e4818a3b14fa34ec54f50cd8c1624f436386c912762e1c102802f065643341058205041e00bc195868720c6419c4bd8ba111c221fc44182eb130e11f41ea83590b9943464818a43014634ec56950cda17a43342cd85c9219f11f447050cd92c6257c4d08e2b02aa4322865c90314ea2b9469d8b6e9f87240c1958abb157a292c5268a87162a34ec3058b0d21960d7c7e188db0b7e1d9440b8d36a1972af44818a4d1a762c345438a4b157639b4104854d2185432617583dc995f08245c3832b217a431c1ac8caea18f172c2e89057093a35ea862c97f174235ec831849d0ba1430e3058b87127224ec36486c7086643064bf8e2b174235ec8318499217a257a85fc60b0656083c3dc90191f8542f62ce80e10b9512662cd84990b9142ee304860b217316b485bd04315fd42d68588afe995f0f5c65783d4a1671f4c46850b18b5a42be08d90ad8c461802855c4970efd42a64d189a512fe418c853c5530dd942962cb88e09a6f240c69b50a392522f3c16a846aa1431cfc74f509f94ca21144278a6d10da29c284ecb6d10da2daa84dd099125211b423582d5118a0c9c04d862503b1426648186ab1a71425e82a8a48a12b16b474a5091915622a41858fa6a1031d1c14f8e9e8a9b293455e8903151a2c4c436854c9cdb293455e8903042234ec586454d8a9a2c425c3c32b07fa03a41ae423f801608fc5c38e6c9feb06cc2374e97803e006c0244e6d970a2c5c5a68e970d8613d68408b4d1fea1b1c36486c309ea26164348b4d0b4e26145bf89070e7223bc1a0834317da29fc5bc851310de202c41e8b82930b2d3443c8e6c89eb2c5c5c28b4d0726414c31d8a7715ce2acc195893b08662e844bf808d208a26fc4da8b010c2226141ad835d040a0364071909312b62f0c27a873111c21fc42408533103a14b43c283110dea09047ffc12904cd26165a6904516022b9c559893b08662e842188b17170a414c1c985a714ee0cac31d83fd07960f245e1909106be03648358b7f120e1ce44778341068629fc23a85131ffe256c4c284cd11c21cbc5bc506b8a4e1cc483550918b4e0cac1ac909116fe241c39c88ef06820d0c53f8513097e3ffa848ca7714f22b9c559852711b61cc4395906b16f202d4064810d0c0e3a6c266804a8a4f1fcc29387f89feb1b1c36486c3162e2e141c9905314ee2b9c559832b16e21ee483d83fd1fea42168268e6c9feb1ee45738ab3127610cc4b489f11db239b274bcb4d162e2e1449c88691fea2dc474b87a70f662de439b84b320631e7c7ebc77d0ef207bc8184e97969a2c5c1c9893d086610d449c90530c762b9c559832b211a3a5c1ad835d040a035c848908516fe1ce48498ba1198621d45bc8fd71705424e4ce89b9052a0f6c05c8154a10b2d342d390850d4e423c2f45091927a10cc21a893915ce2acc0b7817f02e605e484283db0de20a542a989b917413a5e49e8433086a0fe41fe8e96a11b21a42d38b1715d229e4101835f01ae42345bf89070e722a9440a880d0a1621243bb80790d4e17a2846c86915ce2acc6dc887910fa2e0c5bc897f0f7a1cdc4df879f0622422e11a82609d2f24f421889391d2e330c43a887d16f22e0c5bf90498e6e3f5e41e90489d2f2d342d38a7715ce2acc31d8ba11786147c74b908b211a2dfc39c908f0bc21dfc3048817107a3f5c5c181c10af611bc18488b2a11f12cc5a6508d90d229e46dc8879210a2e0c5bc80f70e6e1ef43cf877d04a612b4024508b95d229e435385df00f242145bf90898e7221243bf4e978a3e2d342d38e97210f12cc2f44e9790d2169c5748a790d4e01e48428b7f0e72212474f82c905360a7c74b890715513a5e574865f0a22144c53f83431d2d42165748a791b7221e45c18b7910be420e39b90498f7a1dea7facb850b4e0e4c49c886920a6) (q (ReplayFast.packedGroup 6 0x25d45e18b7d057620dc48383db16de05240aa87391ec6358c33780b51d3e15ac51981f7054a0e2c08b801ca28f1b0c8224f05986a3c147ee8ac6a28b1b1c84d85530d1a3f1437951418fda0a52782c63b22810006016802b000204ba05fc433086a0cac36386e712f22e8466489a113322f0c15d83db02aa02fc7825143a1322bc28a0ce1b0ce60ffc1958c2906ba44bc06b8e75152544fe2598780a27b12cc2f3513b8236050a61ace1b0ce630d489cc32b07fe2b1c83d85a715a644c61ae80d7210d30d61958c29186a386c34683ff122a3bdc21984350c760cac898803f001200f45578611204644ac098897b07b61b9c4de89390fd60a5289bc7391d3e2a9489ac7d30ef544ce39f90fea26318ec897ce1b0d1a3bdc219843506560ffc71b9023225608145e1897b07b62e844de86c7052a25d449c4c359c361a343398ef707fe30d45788a83148e41ec2d38af71eb618245c64f5b886610d47ad51259c6e408c1028bb49eb7408c5e18ba10d8e445a61ace1b0ce610c41ff85ad186a4494549907b074e186408d8a9f070e0d041a18f5b0bc130d652b907b0c320e9c08d8a63070e30d4896c4ad0bc1449670d868d07fe245477b8433086a18ec19591250dc624e44ba912d07b60aec5e1897b1742288c43a8ecf107144b621a83ff225507a60f48240a2570cac811835d12ce02e44d08154a24b10d42198ef71c361a3489291172253408c5e15127801a00442d15117934a445c5d05125886610d436186c7208a2e845a590531785448e4d0899b12f2268c36391178aa6071c379505b8016445c87b905b127a0cac1ff81a507ad416e82d912192760cac1ff82eb07a9416e88f8b0b159e297c54d905b196225fc70d86910d26408c6bd511f96160cac1ff8b65072641ec5ae891507aa24ec40b87eb050e21a487a8e9f16c144760748360a1731824305860d2171446e1958b8706ba03840aa51178016445c87b8b0b20b62c2c88c8ecf16b923f631087dd11f944661d48f36a22f445c87b8b0aa22f10cc21a863b21ee2a6c52f8acf16ca44461c9832b07fe386c48a90531c6e2e1c1ae8533040a03842de8d7b12ee257c470899b136e1cc40aa9101852a0f6a87bc6891c3541ae1d3906aa14f060c84dc6c7214d060e4bf91011741002e1e2800b030629445608b2b21362c6c3f7c9030d4a24ac49785a70fde3a5284dcb2b21ee2ca484d9110a22b3e9c37651138e4a2c92888c93b1bee18846f2910f964e21bc591510d964a21b4593510b920624bc496885b179d442639b877aa1372b045288431075230bc5468e6d11f22c9c592886d127229445608d370d86426c84a50f796562c7c87b9108a20f182c4bf8ba120c643ac2e585c9093a126c6bd80df12b543de581910716561ee487b50ff8f8e333a87bc93b1582294487b887f1cda2c9287bc93d0d9243fa3a7d0eb0b9110363dc893d0d921b0c49d855f157e2a2c52790d7081a42bc57687b921ae1b242af860b21be43dc2e5868b0e9d10364fc897f174202344e7895d136a0ccc05c80df081a0f5a884c9031582294469d8b20a20f2cac4818ac114a210d42198d3b16421ee487f5105840e0834881c60b12fe2e84831910321d6172a881c0e501b644066bd849912b543fe5608a51120634ec5908abf151618ec69b8a8d1cda205c5938b250e4a21b46c88da30fe236e424d855709fa43f64ea8ba08e9f2e8404690c512ba26d451683330e9d43ee21984350c162afc5458a4f0d861b1c49b8ba112d227c487b85cb12ba1b9c199812d1db2043459190f9898e181a87bce2b132e2e844ce88db11be16743b08111025a0714862815505760f6a4aecfb711c21d8c198895c9f6f1ca4393895a881b3edc20650df8f72182c363897f1742023471589cf136a265c7db840d20c605ec0be90df0b953ede15f82c704c21d8460087290481060e005818316ce3edc58550f58e6e1ce4879cb5f10f22d82878c969142e1b3a877c52f0b993ede4818ad114c234ec5ae820f151a34dc7368b63102e2d843db8e2e98cf2d8c4368b60847f08d408d838a8307002c11f8183162e319c7db8b00a1db418c6a790eb8b3616744ad4fb79f6e41745c240bf817e0442873c30908e1430e39c877aa17f2e0c61f8b789f6f039c1c8860d14ee2b9c559832b0c760f1485f8b8720460d741af8b7107f2081486690c3086210d42198869126e43047db8cc310fa21d40e08b7916fe2e0c2378737120e0c8c18e883d0f7a20343cf8f6583ee0aaa633cb171eca0e4c5c2838f18cd3d9658b863b1eca41545c250e38d8642662d6862520853d960928a7715ce2acc7e18e3714ee2b9c8118ab3024a3f0c8748433086a2e1c85486c712fe25ac86083a708620cac1fc8f6511c211ac0f48309009e097a7e1d023170e081486690c3086a10cc49b90a89ecb236c8118b87024a29dc5738ab3065643a4218843508660f2485486c7074e046c860838b046a07b20c1c23f0306002a736d099175634da1e9c4970b91060e82e8f651f862c540c183d31279153608d90d087a70e541abd0cb15d5060e2198435157a29344818d3b161a2a1c5258abb065642642a68a8d1a6e2c4c40b8bab0f6a2c4439288e11b221d845f988a9127216ec2df83571cda0f4c37581831f4d3f0e7b2838f20ba0e4c1c88fc315fe432c49e50d38b5a428c12986070db6) (ReplayFast.packedGroup 6 0x10cc5d040cf941a002c66280cea26720dc54e4cc589323f7458d40cf941a2ca400583c509322c6c55f8a8b149e2c7c8998611019e24f449c8e8f086a10cc43483d90ce61a346628ba11786100448a8817106e20a44199136998b24e4434893d08622c7c487854b198a330c43e887503822c8c5928b270e7e241c8a483f9122a205c74f82cd085e064c0c48d63120e1cfc5608a510dba3cf46a8c2550f4a17c46a8514994a211bc18e8f3d120e169c36e81230cce358c74d851302c602521ecc93d086610d448b89130dda426c200852d1789033e581863b157e2a2c52786c30d921b1c8a486730d1a1a3c067893b23022e844ce8bc30802245415d83d507b20ccc0aa40cf872e169c55f8a8b149e10cc5d08bc30802245441b882916422c9448387390c2a033a8a4c6c70d921b0c3088abf1516293c48b891307f210042018817229224ec434918117422f0c41a8831104e44de5908b27226e2c928c0c88317da2c8a8a4c8170d8e1b242d38abf1516293c1e2843108662e845e1852d106a20c441386f516422c9c59281c1120e1ce423788ef063a0c8c1a0834305562ee4515513389322c6c802caed228e24f42188f4b874e34965288d2491fb0e9c7cb449989322c742cc8b1f0d8a1a2449e89170796192a3e8c401122d126624c88fd1651126624c8b1f16060e5c8c08433086a182c3448abf1516293c48b89130802100c8324499963e2c0c24c8b29200a1f4449e4f3d9582006c00f801d14551f4658f8b0309322ca4344891708061004489900512762c7c2d686c70d92205c55f8a8b149e21a48998ba1178620d4418882716422c9c59287d1120e1ce479e88ee91fb2c7c34483a91e6e3d2c47e8b26a26721a4441887f10ee2c8c5928b270e7e1f146675005875210cc21a84310d122afc5458a4f078a245c48983f90802100c40b846b200a2f0c5d086c71272330c434887d10ea2c8c5928b270f8a1cfc8a45005906a20c45909117164d126658f8689157e2a2c527860b122e244c84d83f90802100c24c893b127a21a4364918722663ffc441887f10ee2c8c5928b270e7e40127ffc60b0d122e844bf808d22062f0c4df8a2d001a004441888270a5a14c418888850dea17443d990171ffd44ce4348abf1516293c5908f4b106a20845938bc3164a2e8444191331645461e34489130c16426c48b83f90802100c24c91818b5a24f436190af15d9419684d897f228a268c29690368933205c3058689157e2a2c52783c5086210d42198ba11786126441a8831104e14b42988b21164e2c9437686f50b921ce449b81c111b61674875846f03b60c8c18e82ab1d3e221c59187b3202e1e1a506ca0d001646048bb83910726461c8328b64a30f283400591671fba45dc1c9800b141a460a8c2c5a502360e2c1c38341068641847a34ee18d123b828c1cfb11c3545de506800b22ee46065859165a2ca2c228bbca0d001645dc63acc75169e0ffc1958e1b22ff0f5c31f893ca2fb12cc69f4c7587fe38dc102832b06ba408c83d8b4f086610d45678a5f15360f145508e1b0a661a145e1897b174226f451186cb18ea449481d8ca3107145ee33f8e1aa2f3046c689854ca2ef2834005917518d6454652d8acb22a13eee7ef909b0dde25fc0bc8fbaa2eb45948975173896645c62d285e6a2df182489e916d95ee15345b4512f95962a5c52d912ea2d70e9c8915169968a21bc5a45167a1ee2cfc8b2c6791c35069e0d3819f0261456639187ad0ec5416e0d1912a98eb02e405e83db11c20ba48a04a0da0b618ec0058c7516162d04805839307222d947f28af48d2b1a544b38a0ca0170ffc5678a5f0656386c48a8eed1e0b14cc34a8a0f2046019263ad05b00163c148058b0722b231d449e5163803a285263ac38f22c231d458a5161872a45768a38aeaa2b324f436386c91dee2a1c5258abb21ab0ffc70d89150d1a0cac71b83d512760b1486a500ba01645641c9839122ba24f2734cae514ea169c8228f970dba1b6c21f8e68a2bf0074519515d9fba456e8a38afea2b333248055139956e04340984cc98c76386c3399139199224f28abc57f0de5332670d86c30dc61b9c8a88cc9208a291a805d15520162a4c5638a571dee24f4890c6c70d92386c3469023178644845d04fe39fc603b28aacac714ae18ec5a5839322a1454e2d6854d1689454619583ff1c363bdc1eb893d0d1a1b248954f05a0b6002c7828b0722a23f7458a5151949a2c1c218863b017e0e3c1ca8d2515d543863398f978c32448a05fca8714962aec219843508620cac1ff8f970c22386c77b89151c6e0d7434682c501b202fc5e189671af625ec49c8ba1134226dc511897510ea055441c83db04120a527cbca4d15d60e9c692c11b1a4a43841c34f05a0b6002c7cb8fdd20163c128a2cbc3228a2e8288bc7d1185d3e5e005905b1e0a0e441c98f97222d453e19188d8a29b21e45bb4f978c122d2c57f91470b4e2b8c5578a73086610d41ff83c51c363bdc48a86730d1a205c5c68b6f1f2e20dc4158bc317022e8449c8cc310d22ddc3e3873f229723448a4c79f1d3e0bd419182530555445e005905b1e0a0e4c5a58391071e445a891c11b070e34941c58341068617842438048a22f2bfc8a385a715c62abc5728a73086610d4218863b06560ffc1e28e8f222e386c48a8939224619cc346881710d2))))) (q (q (q (ReplayFast.packedGroup 6 0x20e0058129010624f421a8433010a2aec5438b09162a2c1c2cc86750c1635d40b84085927a10cc21a893906ae0e440428b4d14ae2b1c5498b4b167e18444a49053169221d46c38cc517863e9c33b86ec810b417c6578b590d161a1c042435786ae2d344a48b49127221bc5a28af1127a0e9c21891788dc724f42198435127221d44bc89a70656429c7dd849987fa0d721abc93d06ae19d4345868714b62a5c5658b590726182c7ad4357927a10c449c8357170a2bfc4a483a7170221bc8bc8b7686af182c7ef90ba81071b1436486c714b62a5c5658b0916b62cfc5ac860b0106414c7ee8357086633144bc9063134e25240e38b571f4e1bd2094c00b0c7604a4371893d127210d42198499162e2aec5258a87162a2c1c4a48b1310ea2e844ce90631f860e547d44fc3927221bc587893d149a2af42188fc315d53ea61fd832b1c6e446c15b83da893324f42198435127219cc7d4839109322d345648a5914ae2b1c5498b4b1206414c4a48b49202a1eec43a8d8717422f0c28f85330a5e312c4c390111685261e422893289330e4449e8433086a24e43458687010a2e145398aaf15c625245c0887521690216073860d072224f4219843512720cac8298c2b06be3f7c1078205093225ec0428cc310fa419c4c34fa9927a10c449c8fa9169a2b2452c8af112920e9c5a4886f18ca2d12854c3fd1dd9429e0e38fa70de53ea649c893d0d163ea45c28aff12922e0443790a716ed3ea649e8433086a10c449c83930c16414c6158fdf215228ec53e8ab3150625241d38aab18ca21bc55146e38ce60cac36186c90d8e1b8c58b8abb14962a1c58a8b07120616b4335814921962bac1ca80e706ba0fec8318cc512760f741eb82b905d6418c5d046e38dca1b1c36486c30ce60cac7d483910dc62d3452b8ac715262d2c48190530b5a19ac0a48d8712922d243dd90cd12760f7461f886910da21dc1438b45168e2e8439f89b917863a7c14a852f108a08140f587631685433649b8cc5115214cc5e146e387221b8c37380e7219a029409950cd87221b1c364863b01062e145398aaf219a24ec4a48b8110ee42d685a8ba0a19b020c5578a7307221b1c66290b5a046418a7d4c6c3206e1b0c85a8fa921622ada853cae514ea10c47e1c3a718c93ea636386c30ce618ec1c990531856418c7d4835721622a0a7d4c431198a28ec5598a83074e240c2d6811b0cce0e1c30383410686123c02540838d8e1b2424c843301050d5e1c98c2b1f8504a6195800b06ae04a449e843508663ea458b8abb14962a1c58a8b07072a182c073894916262e1c1ae86ed07f63e9a7d4c93d086610d41c88caf169a295c5638a931696184482989491692361c88a4caf872224f42198435195e2e144a490230c1a04947d4506b840a0d7a657c60d21b2426c24c41298c760cac36486c702522c5c55d8a4b150e2c5458383950c16039c2e88b8706ba0d7c24b83fb04062524589828b127630fc4368caf161e2c44586873f1e8f21143bf428b8d8e1b242198937198a25fc7d38bc3137e14c418788ae82531b1c364863b06560e441458b4d14ae2b1c5498b4b1206184482985ad12922d243dd8d871e8e24ec61f886910da21dc5a28b4717423e9c39f899d13721bd4094835f0406083c5a1884511de1dfc405834106861224540412987220cac06c812902aa0f5c1ee8359052a07941324f4795262b1c36386c90d8610c4219893712fe3d1a6c3c32b07fa361a7a3cb4b0f762a4c5638a5714b22b247d38d7b21221bd4458851f20fe20740e0830918962d0c5a384690e7223bc1a0834306f22a0425f8606851718ec30690d91e8e24ec0418b8512922e0443b86c30c76183486c808314e629d45728aaf0b5a1b243638ba105162abc1c8860d01ce43645d08a7306560d7c10290ec8e6b003c39a408381ce0e4436386c90656126404190cd06bd3d1e1c88b870d921b1c219849914e62abc073860d07223d1a145c90306560ad41fd8bcf1a9e19ac875814905153d1e19590bd20460d7c10290a68933039c30683910656414c615835f040a440c01f803d025d0d5e0058499162e2af45268aeb06ae24f449c8431074e2524589886f18ca2c3a24cc00b093224e47a38b4d15e225245a4886f22a53d1e49e843120d63f7c49c893d086242ec5c28a7515ca2bfc1d38949170221bc5bb8c658b5a046c1c3838b1d360d0c12a8f4721a6133463250bb927a10cc21a839320a63f7461590a90dde1bb455981c712922694555857b178512663618499206f42c457844998d86002c85d849921b240da24cc6c32176126486cc0ab014e1bd285bc5ad208540de31d90cb15fe291c5418fc387263f0c8744499a06e1262835c60b20d62bfa81bcfdd21962bfa7eec393170d3d2e4a48a70893312642d686c320a64362506cfa7206d126636185ad0932182430590b689331264018802d0ba1126621986c70d9212641d38a83019e25fc7d389a3206d12662d6893708621b0c24c8043147601045578ab31506252408d8aab070e181c3dd834106863d1c266878b1545126621986c70d921b0c4bf89a3038e1bd47d390b1019f2c044a48afc8017002c50684991636033c7ee849916362c7c58e86c5127a10c45948679157e2a2c527891708063d2c30883d89e973d2c57651378802245415d83d49ff321dc7fc4cc5886a) (ReplayFast.packedGroup 6 0x24e44378b0f120221a41e28125021e16946dc8b11127221bc587873f10d223bc1a18341142a0de6266860707021e92087c73f1202252408785a511de0d0c1a08a1504bb3e4426686df037a3022087c73f12022c4c2d386a511de0d0c1a08a150a263d8c405866f102a2aa45868817103a0aac71882551e91033e04180dd127a10c449c800b0726043c12e80cf10ea21bc61590530a42169447e83790c1239e450683fd14161a6455b4a0b8b4a10cc21a8431198a25e44d38fbb14162bcc339916a941b0e4c195907b06ba035c8b74a0b9f4e3f9a47eca3b15060e9c371c619230914861c99053185624e4437893d08620cac2d386a51c8614841bc86090bca035c1af820f171a45b21bccfdf06f1148647e8a82819f002c04180dd021e097449e8431019e14842d286191cf21a661d39184838f071c4bc89a68a430f142d389030d4a390c29086090bc2179425280fd01e61b6c7c48f85068219bc47787471c9d148649e8699072610cc21a8c2b0dc63f7c7ad852112f2269c0e389898de614ac37745219272152c36e8a0a84bb0e4c49e84330c22414c6158d871fbe097434c89891f5228346628bc30cee1bb429086490c9a0f2c80e82051c6d28362a58cc30dbe06f4611894916e926262d3893d0c223f7c1c98d871856414c219843512721b7436d8a0b0d4a169c30a8b8d1311282e4818869198621f44a48ae116f62dd439f88ef06860d0401384cd003e264e12a87a484bb0e4c3088d871856414c49c8869127a1eec6dc887510de0974505803d00822a9c55182650e7e083c6ba8a9e84bb0cac2d386a5132600f4020826704ca083c12e49938b4e1a947ef8d87086610d41958cc51f4e2f0c376852f0a6622cc808825d8c2a17945c680d716d20d7c611825d12fb0434097410f81ba020c0058993141a043c1c9897d20a63fc4615893910de0de430485a517da410c57c4fbb9f4e2f0c0e386770de128360058a0d1f5218447ef83931b0e414c2d2861517da39e471d8601097e04847c4834112923eea7fbc24f07093eee1c98c2b127a10cc21a8aab16ea1ecc661904f205a2db45bd890117c13ea64a48b56941b0e4c3088d871856414c49c893d0f7636e443a886f14162fb45514a0b9fbe10cc21a8fa7198a1bb45e186730cee14bc28f853314ba2b345aa9011189624044c38b5093270e4c5054989811a28b44c4894916da083c8268ff7110926263dc894916d920760c380cd02050de649c8875127a10cc21a83788dc724f4219843506560ff47ee8fbb06b90de637189791fba269c85340dd8106037458a8b850d861b145ac837922b513d6625893286f30e4450540dd8d8a1b0c04185b701ba2c5c27a8b5a81bb03741ca86c50d86020c19583c506f2264c584437981ba1b14361808300160de449d8a0d12922d5c43790408d33252455543798c22414c1ca8d8718561b1c36486c50d8616dc0058431126e1a645068a9714ba2b342d28cc512922f0c5ab851f0af61eec62590cd212241fc45886f5103a2d4418481c116aa11a4480873911de0de44c44a0d872a1b0c505c32b078a264e30a898c8d3318441ca80a700b6029486c813302621a6406c8a0b1326044206ec6c3010603747d486090d8a1b0c50683930d860cac1e28fc3131b169c48186a51c8617842f28d630cce035c0c380cd02d2122429b835d013a023c1fc8517175624ca06ec6c301063ea406e86c50d86002c7e186c322ba26347f8d045156d2636361897d07263f7461590530d8619cc4818d6302921b9436386c90b6e0cac7f8893b07ba0bac5d0898d1372043c4368295001a0814076835e9fe31b0c08787bb21993f7619590a881bb1b14361800b01ba3f0e8228af281bb1b0c06e8fa9a08a2c0206ec5a721b21b0c35289031ac6199c0a486c301ba28368228aea81bb1b0c06e897da08a2a0a06ec3931856414c36386c90d860cac06e893b07ae0f741fe82eb12f2269c506810e86af083c3dc8ff681bb1b1c36486c3086624dc6628979134e26e42798e430656043c50683fd1c6e0d741ed820501ae037414a85e912b61f9c29b8e4f0e62024c3f88c4b1b59043e82280ce81070cac005808315362d9c52f8acf14c22b445858b6516820e4c087893d127210c44a48b631b7221d44378b61198a24048298b871786147c625897d01ce183c1af820f06ae2d74339898692fb2b3c52f8b0b20a60e4c5c38bc316be2b445308a9b15ea0e9c08d8c65070e0e2c74d8b4f11da0d0c51a867d1fe21824830410f96160e4c5a0832b0016043c073860f1fba414c1ae835f07f2080c1078b5d12922d8c3dd83571f52238c481891d169e1dfc2cc897c9f5319cc5678a5f1536261c4998b61102e21b449d88a90aa204a21abc7bb041e2d745678a5f1536172c2e890670a6214a4454886921ea21bc6ba8b5e821f1b0c5a08b0b159e297c54d832b010a2d3c36586cd20e62d740878fdd20a60d5c33e863f178633145d090c91275043e585907316ba166457a8acf14be2a6c195860911c21c84689893b10d235d45af88830e5e1cb45d08e2b12b6265c0a880e1021e03226bac7c1199d344e2188caf874e267608d8d1320850d5e2cc8b0b07262b3c52f8a9b065642f447085c90e4241dc24b8b61120221143bf8203154a38dc409880d09e621a432783cb127504a666290cd0a562f0a042d0cb15e9)) (q (ReplayFast.packedGroup 6 0x3bdc1ff8e1b122a1a343448a57158e2a4c5a4883319463fca63acc0320b64142550c7dd11f523f604185210016253c47e86c30d8a31d45ab8fc30d8a2b2c54b8a5b0d8e0e4477b8aa1224131d64a78c750d860ea47f886c3208a185c71d8c9d1e6e12e457c8cdb15ed4236186883311554106016802f06c13fc68228afc9a933f9c66248fd8016020c2908d491fe224f421888fd208224e443a893d0a423524550c3c51c363bdc550868d0cf220cc52d8acb1fe5410600580830a4235247f8894f14e22bf45ab8631078231ac21891849a93020c005852120823522839c28710d221dc14a89bd12f62b6c8508ad6a0c302ac7d34d49929e24e41d48d4915062aac4378e57154541461ed8205052935261d4894f1a9224f449c887510de10cc21a862d193a299c56b897f155a413c5b44d49927221a449e84310b4e2b845388afd208a3e5c08d8c650cae0e1c5ba88eb10f235245bd504f87fe386c77b89150d1a20dc6bd5041810614840058ff1929e3fc2805c7bf11f53fc649c893d07223bdc1d4862d193a2ab48058aab1fe1402e767886f16d13fc65378adf16ea2db46618dd9198a20d441b8bc28a43020c0058521128a2c5a290c083001614844a28b4d20162d6c3628ff0a0173fc480590e31601407639f87cb199d402e073839106560ea479b8e6116e13fc64a78b83127a24e46dc8431075221a44378b7f16f21cfc5748a790f961e743cf84c1098a094c12a8a7f023b3a5c1a1811d070d3eee1d78e578c72395a734c6211749148604185211f76002c5ad894f17061b1449c83a91cd13f9e1c88d8722513eee005894501053ea647085971be93d8e259877909da1c846064f458ac61652290c0830a42002a734c86f193a2de2682c62d171914861e28d050a421b0c4a29099160134161e2852118eb1b0c09285a7075230d630b8bfd1c7623ec0908c350d4e040c6824c358c2e169c73a85e1103a040c2438d630cd201d448386e38ad2145a290c5a7127221a429086a313061a9c3528a7900f2253c5c18db910de2dfc5bc89070e7e23bc55483430682144c53f4521927221a42d3894f128a2e0c6dc886f16fe2de4483873f11de0d0c1a08a7f1ec6144c7a280bf8a42199a041c083017e1b8c5a590f716c91b8e05f8b15010630d41c88aff071e29d45b28c750dc62d62664c83d0ef131d60418e1b017e020c58a8c3507222bfc1c786731cd130d65b28c3521ee2d2a61acb65162a33248c140bf810602fc54d8a5f159e2c2c1c98c750c7630d45a0911f086a10cc8884c358b6e0e4c31d900a817f020c05f8393186a3e4687b8b06986b02fc1ca839315d629341c78083186a2c24371cc6b08621b8a61ac39322c20e541c78e1b127a10c42d38aeb149a438205fc083186a459487b8b07150e292c55d863b017e24f465886c91dee435261ac08321ee3e4461a8c6b22aa2cfa61ad16721ee30d27c8c0831f221b14664912f22a133262db8c3519913e462db893d186a45d27aec77f154a204a7adcaa50ef53d2639087869db3129c3bf4d518b6a0d0c47749858f7a1cdc427877a8d3319ec4c240dd96fa1c945b740cf821a308a041c00b0106033c5b38b0b01ba1b0c34c84f5a08a2bd21abc9030d4a169c33383570a161fec27a46998d861a645a786cd0d962d945f68d5116bd38c61a08dad8e8e23ba6a8c7b31aa230fc4a48b629aa3169409286c3159e2a6c1958433126e38ac6098ed90c2a2d743008b8d0966048435c81030bcd1a660928b650b4e240c352866b103a17a424b869909662d72506c34117c11a661c9907b0f7240441fc8dac81bb2b44530800b127a24e4218886912922d8c6dc886f16c22d7c06e869915e926160a6864a86f3192c292865081bb2d7c5688a61078a049412e8bec819f020c00580dd127a24e421880cf170a29d45728949170221bc5bb837915fe1a661d38c650dc50de61e28939001625245c0886f16ee36e45be873f12022b9453a8869024a09742d288ef06860d041bc8f4086af1cfc48085a70d4a23bc33383430682144c7a0425d8e7e24041ab85a511de0d0c1a0825d1e810d5e39f89010b4e1a94477834306823d042898815155219bc155881d1aa1033e06e80830016033c4aa835716020e9c8228b0114f224f421886e316022ba453c893910d224f421885a702363e5c63283870d4e195c32a8b7911d63e4c43c8b7e86af033c58b80dd01060d5c34c8b170726361c829893d086610d458b8a7715ce2acc49c85b717da2de43d9904f130a2dc21abc0cf162e037404183570d3316945ad83931b0e414c53b8ae7156624f421984350d322de43d98cc3209e33145b88bc30a3e18542598f5c8d330e4c6c3905314ee2b9c559893910d224f421a869916fe043c5b88a0b8e6e35d234cc5a5072624e4434893d06561a645b8820f20f61ee41e590508d331cfc6ba4357819e2c5c1c98d8720a60374005895514ee2b9c5598939127a10cc21a80830b6e0cac2d386dd0db60d5c5748a7714f22b9c55988690d322dfc0878b710f7a1cdc3cf825304aa3a5a34cc9070e7e23bc1a183411e82144c2668f791ee10d5e5bc87b310f2413c5bf8b71107a1ce4847908d0efd043e43e8356819f037449c893d0862020c00580cf12922c4c4378b0f021e2bac1d38a4d0dc6293455e8c648a4306e4337410f801625245898db91622) (ReplayFast.packedGroup 6 0x2b9c5c28b8307261eec6dc886f10ea2dfc5bc8cc51c561cfc4b789b321522c0402781d70c6a0e9c810830908d20fe483d835d16e2035c3e081410f3e1e740898253098229fa854c7bb072629dc5738ab306563f9c8328d7516e14196107882d06be1d8406c8fb6823b002c0f4894f023934963e288fa823b07a40418b1f164e047436186c5163a16b46925005881a3fdc6bd8fff8d1a20c44894ff78d1e3d8e20189169a4b18842fe8601098e130c25f8b2310de24ec21883a90246048479e8a2b18cb0d047fb411d81062c9c08e81e893db27944bb440d880208fe4198914823b24f421883a912722b04528886910da21bc5928b230e7e1f2c3cf879d04a6095426084c5023a01220f4c171121e020c58f800b12aa07a411f86c30d8a1b243638b1d0b5a2ca458f893b10d22afc5458a4f16061034591887911062c944f68b1b0d12245c489840108063194305906498cb0e5c7ff49ed8c2a38ec30084bf098604840918a2b1e7a093c18e843f054a0c1a3e8c73718ae35d211fc93d03d32ca45608b1f086a10cc11f86c30d8a1b1c49b8b1d0b5a27b40f48aed00aa2c0c4f68abf1516293c2068b23216a319458d86890fa2440a632c6151c7612e43c287230e562c8459287d3107a3d8a206cac10f8e10324f6cac116061e9c3d98b23081b131c54c8dbf0c0e0484515423f9606103449c8433086a10c45948abf1516293c58f823f071e0e5c57689ed1d1e0f64339868d0d1219e48a28b1b163a100431785a7122a2e3441b8b2093db2ca458f860b1a4a2c6a11fc433086a10c444f8b29157e2a2c58f89ed15da0e9c632888112fe25ac4df804f047e099c13282bd062108fe11f8aec98cb2bb42198435113e2afc5458a4f164640144bf8e2b12d626fc4d9804f20420c4402f806318c940163e38869158229442a5887d164a1cfc3cf8f8d04a609542608f411d2e0d0c73f49ed957e2a2c52786111d1e0f643468689163627b443c8881164a3fcc2008915102e20dc5908ce38fa61ce467449ed949e2afc54586111d1e0f64346889f16461f1c4f68c65886610d44b48ff3145e10044428a39905224524f6c86910fa338c592440d9a3e2c0c59487b316461ee459087370f4e333a0b8c08300162cac4a2817084bb1efc3bd41e98b5a1b0c5608a51086224dc1d3811b18ca181c1c58b23097228e20b8c08316522c7c595825d1636182c581800b03d20e3c1cb894915da2c9c2068aed157e2a2c5608a51127a24e42188435086605c20f4c08316522c7c595825d1636182c00581e915da27b44a48b27081a2bb41d38433086a10c455f8a8b1582294449c817182e221bc58e8c65164527b649e840d8d861b148588b1c83d3020c5948b1f1656097458d800b16562c0c4a48b270f7607a44f68b21081a41fc49d9005061a20bc45550058d8e2afc5458cc508661b1458e85ad0d92293c8818bc3040e039486f90fa881b1b1458e85ad0d8e1b2455f8a8b149e24dc43b9105081927b60f486c5163a16b448186c70d921b0c58187bb157e2a2c5608a4f14a2401449d843313da2c8c85a9103056a2f3c8548666a16b1cbc11b8786a153240c5608a51061a22ac40b881f12662c942858c4a93db131c39b87c10f4227b4303500590d221b44378b251eb62c8a0f4cb030f76182c55f8a8b149e24f449c8db9086a10cc434886f10ea2c945d08e2b164626cc7ad8b2103d2440c83182070e521bb4450876083d30c34417820d04c207a43b04f5b8e7e240442287c106af3d6c406425d81064014041800b16522c0c8548b210f72252459385b7157e2a2c5278b1f024a184412e90b50d861b142d28b1d0d4a0d5a85ad09b127a24e437686ef198a15ec45081c52157278c8558bc284bb020c58f867304ba1b0c36285a5163a0d5e6368615103a3f4a12ec08300162ca458190a916421ee44a48b270b6e2afc5458ac1149e294458f83c5127a24e46dc8435086621a44378875164a2e8459189e304ba0d5c58e867b0cee2f0c41790ab841a3a82854c08300162c7c82d86a5124a2c74362894912722c9c4378b231ff71f047fd50a792de25da850c6ed03421bd284cc57b0a6222a2848c35f0ba2080c855508f8b32172282dc4b320a3169430a85e0a03b12cc30a90890bce080c5eb4fd38b4e1a942f244f59202261a041c00b0106253c27a4d1381ae44f227ac5210016020c4a28b6716162d8c68984f5168224ec4368b6110de2d7c39f886907fe386c48a867f102e20ac5a78b5d1d3e3f4c7ad4fc387fe3e461958d4883d707ac8a044f5927a1b0c7c8839109e93e467678b5d0c2e24ec7e98c249a27002c0418521128a2d8c5b38b0b07523e443618fc315ea18946894ff18afa22ba7e1c3911d9e3cdc5ae4f918a42020c49c8db910d221bc5b0901d16bd328e31c8aac98eb25ec4de83ff065631d261ac72d202d23f641888a88a43148447e8f91010623f400583a9129e2c4c61a8aeb228e328a61ac8fd0106002c4a783a9024a3f0c36186c50b4a30d45844fc396260ea4651c93910de327458748fd8a42020c00588fd194643dc7e1893d0d8631ac8284fc387fe0cac49e8d4907223f0c77b8a57152644826a4c3911ad9328e4a78ca30d8635247f88e1aa0a3450c59f4ff18d12450c7704d499f86352487b8a929f872b1c344860d21b1352670d86c70d1a1a2452b8d489947))) (q (q (ReplayFast.packedGroup 6 0x24ea88fc6b5125d447608790e30239446e4a88c26a1cf083c71a50e5927236e44378b72a1c725443198c269c1b0fec1ae410f821e2c5c08e894b16262c545268abd0656439c361861b1aa630d458490e3161a439458385991c1a096c58850e592961abc38c81d721c9438e30d8d531296293455e90e3152a2c4447285fd0972131c58791158f5e310a873cb13023a439c4a58a4d157a43b67e586b51c1943a636c86d71d2d439e6dc8b10a1cb184c2d28d5309161804870c1210205433601e8041153e43261078264a15302ac05488b0a12b10cc64b4c8b90b2322a83bd0db041e2b4a80fcaf11a9b075c1d3846c833b06740e44bbda1c6285e39c8845006e00e43bf47358e6a42a24c6c0350072296435785ea8e6b02bc05986f70e3d122e35781518b4a1792094c1d70c3e3782087ca170656047408786c30e6a04a453a8ae5170a186c6a9815116de30d45ac90e1169616647068b7d04b71c9447041518c36354c5728a7521c62a545be88e50bfa12e46a684c718862dda094c6c3023a04a412d893b10d221b44378b7f16f21cfc2458b0103ae18d438e8a0b098e161c2c685fd11ca16b42d785151e7d04a61c99053065630a43dd811d131a2e1c0a88129041e439486d835f1786039c4fc896d11c2013c393872904ca01045de4129872626345c39053065630a43dd86c3153e299456a8ad30c36354c61a8b510d9616644708e0d16d621b4395893b086204a46ef90ec9c1b3f2c77f84271d0d30d634f909482a304744c6832b0f761b0c1e28e0d0b322384390861b2152054401b80391cfa1dfc3e0884514d21cac5364151823a1b0c19587bb072630a44c683c51c1a166430d8d5311c21b3436590e3152a239476185fd021a12e426384c3112a054461a872b15ae2a8c83b4c35a1d22a9c56d886f186a1e2a0a8c599065603840a880c89c1b186c80f8e0d215302bc059871ca03f354c00a8a5d0d3e16b488a8c6d03a205a2706cd5321c634ec54a8b5511ca21b42fe84b9098e38345a9498d87261eec361832b131a083c83d835f07f2035c5e48ac914b2186c6a98eff1c6a2d1a77fc9011dfd2f263138acd8d5e43224c6cacd065630a436183c516862a7c5698bed131a407c5b486cb0d9a40b2566c32b18521b0c1e28bc90d961b3480e8ac914b2438c30d8b471aa62a5447285fd158e131c5a28a932059263631386af131a1c545a88a5d159a16341078c4b219a0d7a5e4cbc91592296459f8d3b920634ea5e4c6270d5e26346a98b8d14ba2b344728a948e6b1b0c5c08b83072629bc555832b20a61cd45a48bc916da083c3dc835f01ce27e4070895d12da27040278d7584d2099417083109793186c6a98a7115c2438c54a8b7b11ca240c2fe8b57098e16646088b748e6b1abc80e905117da2db424b8de716e9043e50b811d021e1cd45598ae7170a0e4c3dd893d127236e42188435086621a4437887516fe38ac5d08b7912de26cc39f90a91602013c0eb83a721ce408239ac11d0e6a35d457f81d71791445634f86d10e312f265728a75127a24e46dc843110d221bc5be83a708da2ddc480873f08e210a45e482f31ea144162be90fb80ca280a87ac32b07fa44725dec32b20462e1c1af8bbd1af5439624e882d202135d619583930f7630a449e89391b7210c4434886f10ea40046ba90e921da083c86d835f13f20384872895d198943b657b916d11da409a874ca0b14d22b645b990e39202307c2148a949aeb0e4c5788d7503ae2d0c1d3907b20cb0fe42364735823a1cd48328938a1c31abc80e90511fda2dbc7b784970e4a437e40c875ea0cb0e44195886910da21bc7f68b7d16ee2d2c7ad80e7134739845b7473587220cac37087bb1852361c49e89391b7210d4219886910de21d4800906521be2a7c5a18ad3198a38ac4bf80e70c1e265c4d1835f0392081409690eb02221cd447050df9aea352450583f9183e2dca832c3911b0e0cac6149023041e436c1af80e7152633148328ff2a0030cac31386af2002400c80f820f20f60d7c1fc90cd81ae4326497903191ca1792801c4b30e6e1f04818410f97022e0c49e8a7115c210c40878afd03ae18d41d3846d084e312c743858d0e3d043e49c83931b0e408c21a8adf14de2aac19590c9198a3fcc0878b4901ce183c1af820521d643bc2e5410f95be29bc555901d2006043c5b650c990d210c41c98a7115c2152c440887d16ea2dec7ad84c712021cfc5b687a520f6095412983f91ea23a5c0e8846ea17719f42e4506d934e072250bc11d142e42ea80ec61b0d5e16945c64d75968e32be7ad8b44931b189c4c64a178d86252c5c28b8304b624ec434886d10de2dfc5bc873f09162c0431a906c89170e4c361832b17da35d45a68b7101ce398212dc6c30862096c5808635195d096e49b8433086a414c3dd839315d229dc53c8ae715660cac37081251b0e01542458b79216a096c662812912d23fcc50b851f20ca2dc4367861b205a2dfc80e8b4d21d6377a80ec4b30b4a40747ac807884b71b2c2a9855b16b622c466d878b0b5a186c5b8825b219a0d7c0738b4c89170e4c6c390530f7629dc5738ab30d860cac8648cc51fe641945b887c10c36131c2fe84ed1b7e16c42458a7ea1ab1a6c2d38b8ca19b1a6c5c650c98d861b2c5ad85ad174b186c5d250bb927a24e44348433086a10c4195894b1566) (ReplayFast.packedGroup 6 0x33745a889350b321b2c3398ff309ee193a689c43114bb1f4c4a3884f125a238c49a8e7d1d0e0c8c237870f11b124c61c9894707960fec1fe8431065630a449c89310ce61a7c6738b51109e2972673c5990c95297652e911c926324bc49a89031202213c5a88b6b153e2b4c2cc887d06f23fca3f7c431114604743f78a7515ca2e145a589470d5e31f447288e70bca24c462584290b221c7c22e81d721c20e1a498c947126a400c66e47ef914604741c987ef0d8624c45a68ac914b2251c6a98cdd1a2641ec5a18a9519ce248c62585910e29344e5a683f907fa0fec1e48ce71686251c52c8ac914ae2a4c5638937151a43b459f8b470d9641d47f94ce7928e29645648a5715262b1c21a8431177a34ec5a38b3f126a1b2c743832308de1c3c46c87a70f7a40b45a249318d860e4c498907b19ce2dc41c98d1299cf251c357898d8b261c52498c39308620cac1fc907d21aa24c410787b906be436c06b8acd22ba0364195835f01ae44bc5ad86cb198a3edc7d4493187f21b0c4988ae916e245448ae4931928e1abc4c68acd0e6a1c6467389348fdf0e4c451832b023a0f144988a4301462b9c56389470d5e31f43f788e5159645841c9832b07f20f2c49a884f15a6083c3dc904a92630e4c21888a3023a24c483d9111169a2b2452c8b43128e213c5de911d084e10a46258e87152a1644473871f0e2a1174230838519c223543ca83030ae6227288ec947126a3a1c191846f0e1e381a888c3930862228c195811d078a44748b08a7912a6459458081d7074e11c4169842f0d6244428b2c39320f62dc45749151824a45428b0c9470d5e263439a8c7d11ca17948aac0d706b944761c9907b086245548ae86af2239457658089531a994556092839320f60cac1ae80d7159a2ba45b8915180aa30828a4c32311a930862c98c20959b251c566493188620cac1fc907d21aa24c288ec947125e263439a893511ca213c66e85e501fa2bda86ac393185141f651d8a7d15662a4c4a386af125e24d44728cdd0bca400e0c6900188de231c38f493192720f241e583fb07fa10cc21a889f065641f44988cc51fe625a4517837911b616842cf895b040a07b480b888509ee1fdc299864c926324e443483cb07f2220443e85590ca219342cb86732002035c2f28b4d168a2d1c4a38901107e1cfc498500187260cac1af820f20022d345a28b471eb62d0a800d0030726251c800507d87f2452488e91491ec20fe41c9832b06be083c86a8947126a41f44278b50a1ab2d6c86a8b70a23b035c88e5149969a2b2452c8b3f128e30d63688c34a2830904898c31104c1400e5bc900316e144ae4ca89a502220724096511d9ec244bc2f28b5b11ca251c4974f618d5e1a6c5ad48a3823a44748398b1311463d8449e8a8714962aec1ff832b1c361034348869317860f5c84a8cb1034a2e82849c1df056e0a527b0ca8714962aec3708f611279228e8718b152126228c8988627160e0ffc195835d01ce44aa451c6c308622c4c451838f072a267457551018f6a2c32451c6e111461b0c21a8a4b1576386c206867f0d221a4c5848bc3134a16b485b860103922bac086860f01ce04b2451cb07150e292c55d83ff0dc2386c48a840d106220ac4518b0d0d0a4402898c395225718d45755093962a10c45899093071e0e54575893910de45e4587512383c60852888c5a52245440686a8b08a1272a1c5258abb07fe386c48a840d127220c443a8fdd1fe541ce08e90e30ba53d861ff832b1c3624542068f6107ae20c40bb8694a083039c09748a38d2a1b2c7f947eb88da0bd431fc2d3064d174e88e811d0ba6186c3f5863f15ca1b0c451838f07222bfc4ce90430236110421f85b10b5e181451984c300393d8636686cb1c361034341868517864502782c82b115131d636190b691471fac31f83c51ec218fc1ff832b06ba035c8b98b4b1a92455231fc3ff06560e4c3dd8e1b122a1034820835b212a3f7440b88311036081431f83d507ae24ec8bf81a510de44ac8398aca8c7f3f7419583ff208224dc8548d7b18ea26dc31f91008fd70ffc19586e117022aac5378adf072641ec8298e1b122a3f74299897b144620e445183d50fd624ea451ce1b07fe245429983931fba10d42198ff30d96444478245d3a23a04748a4915d0ba6189c1ff832b1696352430f8afe8ba70ffc195839320f6414c8208c030406386c48a893d127236e484a86731fba205c418843510de21d4451903d15b62b4c849873f22a21dfc2e99130a2bb0ffc5c08aab14de2b7c1c9907b20a6386c48a893d12723f742998ff312f621f45118838a2ab367457f5149a23a04748a4893d086245541c78393072229d457f811b070e0e2c47683410686180c25f8048a2ab0cac1ff835d01ae10cc21a89391b7221bc8aa909322a216942f2915b8ce6386a8aac86f10d20f144518f6114162dda451c87510de408c1958c2908660ffc3dd8e1b122a3f7441888a312ee3fcc4d9803d2041454e34186851fe545468bd8ac6a127300c102902322a209044d8832b07fe0d7470d8fdd2125454605280a915c61eec1335149970245245a4839307fe0cac1ae8d4901ae2bf46cec1d7074e36728a4c39307fe41ec5b68d1386561694689835ca28718cc4a18c26a2832e846628c96a25f169c34d85e4a1cf1edc873512994ca43b45b5512190f2)) (q (ReplayFast.packedGroup 6 0xcdc5159177142a0ca48d18a1f01ce0d7c10787d314c9468e00b801500320cdc51591a322ee28548d5832911d628ec01c8029006e0c24462877f14ca083c1af826901ce03844fc88e11f6e25b40275177802e005400c833714560ca44758035006639f453291a1142a083c1ad835f07f2039c524917703ae11b41bf813ca2ef006400b801522ee28aa8d5c47303ae45de8bb9196a34300cc01b91a0a347006400b8015128628cc4758033006e1e9c73e8a650f72468a8d4c7b9041e1d828d3c1bf03720fca8d2c8ed007200d400c8017002a17a435286af140e1b1453051a3949a46861928284a33f20f43bf517592a233024a1c943231d417639387291775250e3108015002e00648ba8a7f20ba250c4a08f45002a005c00c917514fe41744a183490fc605c48cbc33f141145d600c8017002a45d43eb87cb0fba465a8ccc86f1155465e8cc8026a27700d4019913aa323465c0135175a2ea0e3c622517591d639f4532917514b2188447d919f01ce46428cfc3290032005c00a83ad1cc228528cecfc314fd466e3e58a68a33329948cbcfc3143546564a891938fc630ba8c8c3af14913d1601c803300e213b47a284f0a31f0cdc528518d9f86009a8c5c2f11789462624e849b1769461e40b882b0efe29928c2c689122d41564a29054a307224449851818ad619ba8bcc0350066073408b813ca2eb23b430b8e78a2e7184c0a8516f842238ba8b6c849108e01e28b5c0ff06e1459e03a807310c94596215842d00f133be496892b0ef6065c677516187e20b341fb515d85ce079414951519bae0fd417e8ef8a283089c3bd512b8e4223a453c875ea15715f48558a00a2531d8488ec8dd06b5445e291849e9dab239c76a5111844e2124423836f06e6064c03c50ef95a2007400d8a34976708245d9506f8e7e41ba86ac405212320dc48a50858e520cb44704fc38e461ea44378fc30f0941f61d18384a03f010c80f4fc390de24e42ad804312763f0c0d587a90e4620ac854896913e21d7c2ad902388ee12ea80fcbc31c0d400630985e09f870bb466a4f8f8e821d0c5184e078ab6354e0d58ba099bf09341d6828099270364197835c9843253c88b4bff8bca179c0cb8c92977f3e945ff4acd8e562efa498c8e711d63e3a3f7c3910656164c61087ef01ce39844a9873516e2299449e893b0d8621a438a8d531d0e33748a447ef8b26254c39a8acd169a2d2c52c8b430f72083c498893d12761b0c43487150fde23525e4c4af20a12b362c9895307220cac8118d871c0e337c1078acd06be2acc06b8bc899bf254c39a8b7114ca1abc49a8cdf0e3d381e19583f91c6e083c8b08b70959b083c2c98c2906be035c5668ae7170a1ee449e893b19621b0c38a8f610d9a4212610c59312a61cd43e98c2109e2125c01c84b11c0e2e145a680e70c1e174449e86730d861c52703c953109e312c49a87ef11b1257608e861b12b9297600e801f008d257680088a3023a0f1452e890f12ba254c1ff84311f86381c83e4fc3a00229747e1901e9a9b075c0a3498d8d96330a4aec11d0c36257452e83ff0862228c08e90011f86263483a8d4c931b254c4c64d4d92a63532800ca5d023a228c4a987350b260ffc70d89150ce6205c38f81d700aa40024aec11d0c36257283ecaff15ee41d61c9907aa097221c3cf495d914604744a98a5d07fe10c44ae901f131a412c83d501f94ba0ffc1c8907522b6407a83ad07b1685407e1c883ff06560d74801c0d702a12576451811d12a610c4801895d203d35366a68afea0970e3c1c9846d03ae2bfa816c035007217aa4aec7d30b26254c39a8c21006601544ae81d711b21c7c19186b10d5a01e2691c58b1a4540064a987350b261f4c277871f11b2233c800857103a20c74191801d0455400e08e88a312a61cd40928055072229741ff8c030406400a4aec9530e6a217c358895ca007254c2c987d309de400440b8914a003420c46c88cf0ef60c742b8873911392976451811d14ba0f2a7ecc629184d29e624b85e094bb18cc4a68cb88797047430d83ca93471b2c49c4931902e20fc7ec47ef86463a1a1e5c43111460cac08e87ef079629d45728b85128e268c62586b30b22215449849a3928e353457f80e70722268c5728a5c879710c419583c507260f2c1fc8d6d14f22c044a98e0783ae0e9c23882d3085e065c2c9871e94f30cac1c983f91ada41ec53c89470e6a299457b84271c0e075c7438fa98b221c7a53cc9470e6a0cac1c983f91ada29e43598e07989600cc01a8a4903ae0e9c0a34a7986560e4c4a3884f1256238c39a83f906b6080c3bf803918961644498c7150e3e1b0c2308e0687970e4c218832b079641ec6b6915d128e24c44c6cd4d15ed24c621889470e6a29721e5c393086610d4218889f06561b841fe83fb12620f2c5598a7716e2457430780e706be081453c86731319344e7f98cc50a5e43ac2e64a7981ce183c85e85cb21d644aa4c6c43122ba039c195835f040a080c4a98ae914f225748418b791a2624e4361898c9a2729dc5738ab3065621e44408b7f1fe6331439c90eb21de42424aec95312ba217a1e5c89f08660fec49883ca92bb0754800493187260cac3a5820f0f7230a41af90cd01c227e44ae88e113622704394872322810f2e4a3873507960fec1fe89310d86344c5318a9f14ca2b4c8948a8d1aa6) (q (ReplayFast.packedGroup 6 0x2c4738a4500de01b4038810f075645e45c483651c8a35f449c4365802a006400b833f14aa431c5308ef10016009c84a8943066e28ac290890f021e23ac434886f10ea29a41b28cd31c1a299273ec8ed1c8629648638a610032005c00a894314660cdc515833f14aa14844738329072a039c6c3835f06ba0fe416189331cfa3bc621a8ef09cfb005400c8017067e29540058027218e298484a8817066e28ac2908e7d147600a483088a910ea0d9484f50c78032005c00a894314660cdc515852111ce0ca48e28a59218e472449783f92382287c8e5c3951ad947264a58520a18f431c8e08a48a18f471452c8019002e005419b8a2b0a42431c07391bb8032005c00a86730d3e281c8cbc5990b9538362908019002e0054005802711d600e401b877f0f86211450d886b14d90d965218a3b174225fc00c8017002a0d9400580270652290c51d80291c1a3edc417882d11c235ec87580e904120d7a8c7c5991bbd461e43a8c829c1b0d9473e8329147600a47db88e10ec208248754521802a006400b8a7f0a42465a0cec12f033a04ca689c1d70c6a1c62290d187231e24521b2c019002e005419b833f145629548e48a610a4229fc1b28e1a8a43005400c8017239229848d691bb0016009c19b8a2b067e29540068329148628ec01485212396286c61f886f12721b1c8d28a5901c242f45c38e0d1a25472e1d28033006e09343e78280a393471452c8019002a005c8e08a1f218e0cdc51580d923760cfc52a88e7065242f41ae867307f20ffc53f91c7929624ba8e2c019002a005c19b8a2b067e29544768039006a17a43578a7f230e470e1ff8914a18f006400b8015128628cc4768039006a182430790c6a38300cc09451bb802a006400b91bb128628cc19b8a2b072a29248e0861f14c135f66be8a06a383005400c8017071e250c519833714560e5452480350066470408d813ca38346ec1c78017003200544a18a33066e28ac1ca8a4922f20e4c5268139237e02848e0862f150147068dd8609148a01b40378071002a006400b833f071e250c519833714560e5452491791712239c47690bd0ce619d450391810cd546fe124843f071546ee00a8019002e0e3c4a18a33066e46de51583952276292273ec019002e00540058027128628cc47587a70f6a39f28c3c019002e0054005802711d600e401b91868017006400b8015001646dc4a48a7ea36f002c8db895314c146de1b28917067e29548c7c3ff231d46ae84d8939127a290c51d8029126e0bc474791ab0ddd46b600c8017002a250c51988ed007200d4304860b218d468e28880a0a18f179c54045bf854e20321b2c8ed0032005c00a86730d12390c540400ba346002c1c78019002e005419488ed11d6290c51d8039005200dc1b28e4314b246b453f91c10efe29942df8a4d07620ef45158a1f21aa039c777835f237e082434890c68b7f299400c8017002a250c519838f06521ee42df88e1236646ec34986910e521c9c1c78329148628ec0148911106e1d543a98d7b06b617345dd8a5101b60ecc52451b3a366244a2dfc019002e00544a18a330f720ca48e28913122e20dc41a91c30eba16fc8db51c391b6290c51d80290ba21d8c0be91c2a38b236c5218a3b00521a4434985bb0ebe1d8c41b91c3840e36aa8e0c019002e005419488eb148628ec01c8029006e4704532877d107a1e9c3ea87bd14da285450d8d810e5621e43c28239046e238449d893921d6381a8e0c019002e00544a18a3314fe0e3c40b8915122606043488329237e28543dc91baa37f0e3c5218a3b0032005c014801507620ef45158a1f21aa039c6bd835f0412415c47091bd8eae17328ddc329231e46e6808820f236b171c1af51ad86ca006400b8015128628cc00588e7197624ac5158817109e20fc5328a6d074a2854717c7b91c5d0d961b291a38032005c00a8943146623b401c8035006618242f38a590c1e182c5248a610b2613a40eb813f0bf61c721b2c6730032005c00a800b0652290c51d8029234629648d68a6506ca29fc4898917058e208441a8a31236646d48dc875d0ba205f41ac8d7b14a2415c1d88207142946e6005838f065227e48dbc35f231d46d600c8017002a250c51988eb0f5641c453451b391c21d4c2e44f8186be1d742e843658032005c00a800b071e468c52c88e706523e0449683f906ca28ac1d38d6d143d3e063398019002e00544a18a33235a299419488eb007200cc40b883f14da1c944708599140e1a7c5308f810f4e1eac53490ff098e22e42754f818032005c00a89431466426c19491ad14ca29b439288e10b36167444f8f810ec2368c2df91b3074a29328d9ca431476006400b8029002a46a4103820d14a2431c4ad83b31402287c8d8c57f235f071437a51ad91d600e400c8017002a00dc3bf8817109e244c53f4e7d9cfa29928d5c19f1789468e47691778c2a39e2005c019002e00544768039006a0cdc5159177150217a4339800b14fe386c8cb400b802e006400a833722ee2a0401c803511da17a43398e790c1246943578a61127a1bbc21881c108e211b4192841500162952717c20f1c5d45de00c8017002a250c5198337145645dc1c98a4d0fc246828bbd1770fc2005c00a8019066e28ac19488eb007200dc50a91a307f20d6c1078a650efe205c427891514fd468e00b80150032) (ReplayFast.packedGroup 6 0x5c00a8f7d14561c4450f8391149a337c8f78a1b004e41e47ec862d205941e60388a650032005c00a8945233940b683c8c268e2300d40198fe50c62051c816871120f325148fa46258c4a44ea73ec43914aa298400b8015003228ac8bc8082993f41e400b801500320e3c73e8a751efa28ac0388a6500da10e421f844114aa05a4050909714fe0ffc70d8d9b0ce61a2433f8a3114c2281c4838c9ea12f005c00a8019071e3df4515894511ee1f8c50a8391149246b40415079802e005400c838f1cfa29d47be8a2b20f228541c88a49233629fc4a29096a33701c48cd8a64a0f339f453a838f001601c45328019002e005474e87e3143641e40138fc314fe47064a288f6a0f30e3c8d04f7d80163df2772ccd5004d337e01980370f9a337a73ecee514c241e45248e7d071e005c00a8019006e002c01a836d14560e4c52691db22f345e4005806d0032005c00a8431087210fc0b480a1127a24ec3628a070236323c1c48a6d049a21e450d4e7da0f229241c78019002e00548e08a2b072629348ed8033006e112473e838304f5476e0059024a3830fe400c8017002a29148c28a7ea0f30e3c00580350032005c00a8037072a2944522836d14fe41661fc91849dcb0e3c00580350032005c00a80371a9a287c1ca837314a1353631a8d4c9cef199c2b9880a9b33067c0d0893c942f0e9c332c11b1935155608d861f197d01c601c80370aaa29d4038866514e2213c73b4665802e005400c855514ea3664332843100e2285c5368a1b10d624ea731c30104ad366601c803720b11996038855514ea002c0368017075225141c283871cc623e447b87bf04ae026c17a8471027304e430e81d880e3005c00a80190aaa29d46cc8a2b001601bc01c8071006e470401390790f4e1f643df8a15143621bc8398a09075210e41c2823504ae027c18182fb1e921dfc4318ee51c9220541fb86650a2947062aa8c2114e9467e18182569b33002c01a80371b3141e6037803900e200dc8ed4ee580de01c4484890510c515562aa8a69006e00e483c4d7d874e075c2344d41865e238260ec2570719155600c8017002a350450a8d7d007200dc90c8a2b1dca29c48cf90b523821c8439c87850f0e29b42aa87d30f01155600c8017002a205c4278a7f122624541ff87f1080a101c2aa847f183947067728a71007200dc3e9877c983b149460e519f9dca29c490f919f2381487e39c91c190f229b273cc6091cf229643078a49074e44ea772c019002e00546a08a15243228ac44f8d7d148628ec01c803710de41cc61f893903563b948e084371152277440b808d0efe156c39087849dcb006400b80151a8228546be8039006e0bb4185878711561c847725219801600d401b839d06e547065218a3b1276154c49c81ab13b5350600c8017002a0e9490c80271a821f6c8e0521d8ce6244a90dc86f0f1548661d287d52341470600c8015002e470450d8039006600dc3c0877d050a205c39c830914da21ac4555217936208f260eca43147600a44bb8d7b136e27cc8ae87f909fa257c1978c1ca38300e401b91c09e8f1ce47a352158dea15442bf519f807200dc8cf52138cc62042908c67f122d483e2cc867f0b9548361fc83f0a2e318648b8520b854e0fda904c5fb09d1481e4d58214a40b156c3c25203987e286a900c2fb101947fe4828932a3fb1c9c4af51fb8f9a23ea2f1c039006a184c2d285e2a3f3256c70351f7825a070438c51f580da00e401a80710bce40b42d386bca3e7006400b80150fba47c63e59190a35b18dc8d6519b8782006400b80150c7246b455080271e8a3f0c8cd51ef8fbe46828f6c86d17e547ae1fc8673122d47a643e897e9afb00e401b87a70f6635f28f3c5530af947964a4892ca3c720d480891e18a5e244a8efc0b902a508fe202823ea3bb00e401985930c3613c28edc78110c61ce43be51d982f6475e2bf86f4a3ab2964073860f00da01c48dd86baa3a700e401a86a523a3169c2f451cf8d8a24f4325843102920fc28e6c0e70c1e290c0148ddf0b9a060429791c98816259c4e851c592923472087c019002e00540878a2aa3831f0c69f4e798b4a39e28d6c3c11a99469634889129a9b00d40198d4ca18f18dc6a6444786e6111c1ba509f88f213f273ec0350066112c223813c9c1b259c4e884089a831e9c01c80370f6a1ebc6a04d7d9a7e29a25c4c051025d29160058035006e250e21283748a43103c1f743658032005c00a86730cce3d32145c7db0ef905c617c83268017005400c80170a4235f41b28673218e29848d6894314660cdc515833f14aa243c00580270652290c51d802902e224ec72282591272281c36191a514b2291450f839501ce361c6b685d107f60a2a522c3a5067e239c4768a4500de01b4038917902362e248df86070ce215a40504d7d90d2431c00c8017002a0cdc19f8a550a42243c005802711d639f40b84365802a006400b83371456002c0138943146623ac1b28393149a38346be8e7d90de29a4721c7cf19a535f61b28c7f1af9383673e8a4906ca0e3c00a8019002e45e419b8a2b128628cc1c98a4d10d235f42b9811b237e02826beca4500da01bc03880150032005c19f8e7d14920e3c8bc8b89218e298429088ed18da391450343659cfa29244768e4314b2431c5308019002e00544a1833714560cfc52a8521121e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd92014c7110032005c00a8033075228cc0388a65074a28543dc820f00722a04521802901420d7c07180d900de236c3b087630a623b5a037c019002e005401983a9146601c453283a5142a1ee41a4806f09a6205c4708015002e006453f83f900e2299451d80290e521c9c39289651462274c48091e5021d134e00a8019002e29fc0388a65041e002c3b087210e4a28c4480836d8b4a23ba037c7110032005c00a8033075228cc0388a65074a28543dc820f006a29a45218a3b00523b3c504843900de1d84394872723c62ed2037c0150032005c0388a651d9e28241fc800b102e2444415882100de29c451883f107de221c39f8149054e202c279864f140e05948d140a187f21c4400c8017002a00cc1d48a3300e229941d28a150f72083c01a8a690016290c01488dd11be0cac3b087631412205c298843906ca2444415882100de101c5388a3107e20fbc6bd88870e7e0524153902d08f2193c7c68a07098a05940504365802e006400a800b14fe0d94482892d140e24cc4a58673239e298201cc07114ca00cc3888019002e005407383a9074a28cc50a87b9041e0d7c1b188dd11be0cac3b085cb058e24448e640358f0600cc388800b00da006400b801507520e741d383a5143e00e4503836d006a282421c84d302d62a141f88a7f07f2245c3398f4d0cfe178c54044d38016005c04d8123183900d64c68019002e005450a8a2b12ba00d4245c6cd12790db60388a650032005c00a8a330e4628ac50a91a900de29fc482890114aa29b44ae912080df01c45328019002e0054767882106d900e600c8017002a00cc1d48a33073a28ac1d38a1f00e229941d28a15041e1c8c38891a900de0d94767882100720db6504890914610d9600c8017002a29fc8e98a5901ce0d7c1b188df0656473201cc0150032005c2d6871100660e7451583a5142a01c453283a914661c8c8d4881700163f0c767882114e22824518843906ca00e4153888b06da484c1fb4039802a006400b8033073a28ac1d28a1500e229943888ecf141210e43c1800b04ae00e4091838c86db10e4153888b063a0c1c46a837d09a500e600a8019002e00cc1ce8a2b074a28540388a6507521c447678a0908720e9c50f87830016095c050838d0a96043401c8d99025a039c5264365802a006400b8033073a28ac1d28a1500e229941d48a330e223b3c50484390e4646a44108a311f8629c41d38a1f041e01bc2d691590a62002c4a9845f14c20fbc1f882a702ca02842a586db0a2200e41b286c9235504e624f80e313d900e60388a650032005c00a8a330e4628ac50a91a9041e1eac5218a3b006a01bc01c8787127608e44ed403990de00e2037c07114ca006400b8015058e43541b18a7f01ce44ea01cca431476220c5d089f510f201c4532820f22b214c4014904d107600de20380e306c500d600c8017002a28cc0388a650f5628545158a43147600a44ae8d8720a6413449d403380e229940198019002e005401a848b0fc21f3c8c84035806601c45328711001601bc00c8017002a285401c80271f8629a401a8a751efa47cc5158ecf141210e464d838504aa0c9c09c89510c423d1201ac019002e005450a807114ca00e401387b7006620ac388800b148600d401480371c3224541fc818106da28ac86a91e32352404403288dd0e4e279c8dc849e8073006400b8015142a00cc388807114ca002c44f803923e61f1c5198a1b0e463df45158ecf2352282440b8439070a08d412b85d306060bd453089530b262352136d09704ad00e644f80330e22002c00c8017002a00e45048439070a08d41368a330df628ac2e991dd14c11bee0058035006e103c1b645d380e229943dc8a430052083c8f190d51dee09844bd89c306220b941e5c2e3127509b63108aa0807300cc0388a650e223b3c7be8a5080671c440388a650066006400b801514fe2914515826d2382353450f803914aa0cac2458a150ba6047410783cb0fde0d7c31380e714b1122e0388a650066006400b8015006e3b9201cc019002e005413691c1146601c45328d4d001601bc21c8c9b150a241420a83ef070a06d417d823500723ad4236846912920c9c013824d19aa286a136c26d14ea25147f5426d802e005400c8a450e223534245907b04da10c421c8a55023a1f843e79203004d09b603681d90032005400b8a1f148a28ac005838504da295437d8a4d949a2a02136c00b00de241420a83ef08da11a417d894904da0c9a37dc32b023a35b413686faa0f7002c2208e7d82460e1a245c94b0e2235340388a65002e005400c8a451456002c01c844103a20e14236847107f210541368a5520f6285201cc61b1296006400a8017143e29145158711001600d401c8e7d070e04342458a5901ce46ec8fb4e7d9296005c00a8019148a28ac21f80a10b0e1c54357869f23a900e63618ca5001600e40198387070a17ec36b84e901421c1417a84709a9b3534522800b1cfa409289dd1d31501425e1819200919711b423488cb12a904e603688ff08e206bc09c4ee5850209348d082351dca286a83cc431224140b651d8029065e0cb45dd410f821e102a795c58b119d337e4348e9e993f22447954a4d8b4a45da388c019002e005464f8a810e2228cc1c78f7d14560e54524862f002a006400b8c9f15021c44519838f1efa46da388c38f0032) (ReplayFast.packedGroup 6 0x1dbc56a872115ba255c3ccc8210ec11dbe56a88f915ca02cc05880ad00d21e9c3da87ab0f722b8456c8abd0e86487c4698799050609fc1d882308be323e4572872100d617c43b78ad510021cfc56e895710421d843dc8abd0c2a47d46c74c1d91d60e941c3480191f202c457285f10ede2b5456c8fc315c202cc361893910d21eac49e8cc310f22b7440085f311a61d1c21888eb01221f8460e4801886223ac471872114fa028c52088171002244c48a875f0ec20fe40c082c30a5e0fbc7f98ac48edf1b0c49c87370e7239622f8c6c30ede2b746dd876f016602c4048809324422b5439b87d30be2480a910d22115a21dbc56e890f00d201ac3a5882110ca1e5c8958973159148863b786c324411e5e47c8ae5016602c405687a70f56234c277879715b1488639a8add12a636ea7d1c6490fd224e23b7c0af0e7e1ce456c8ad51f862b847d6873f15b21ce456a8fc315c21d143a38a050d8623a447180b301622b447d1876f0bc2179406680cb0cde30243ff880509a2234a3b7c73f15b21ce456a8fc315c21d143a38a05016a23e457287ab0e4229f405980ad014629040358ac923ea182c34484e909e212e43f08e8f0f0a1e2455e8cc3127a1bbc44182372266067c0c145f1816602b43e9876f09d617c4278521f80d201ac39f873710c943ee87d857ea43328042bf521390561d7a8fbc67f122523e6310898311f247dc57048f9929e23e2901c89d11a5480668f88d2a3ef47cc6e951f5891a12da6e9cdd3127147ce47488e3016602bc048808f012601ac361871715a217f430086c51ae612447ea85170cd61d1c0698a049ae723a44718d729bcb1b0c6dc4cb982ce19ba47cc8f50fae2b540498091011e23d447c8cb91306238c6f28ae91256205c034806b10c21cfc1d18f3d15b21f8c6ec8abc9bcb32e45708ad51f86379456c51ef8c3a1cd28eec66b1fa941ae196906aa25b16a489651db8e2e2b428eac0651786280c5d091d39b32455a8e6c0ff0bc947063b188dd06bd46ee04689b504793a9605880af1d4946e642384ab101615c424a4c8188720e7403991b7030e06345d483ed08d224241798c8106dd46de1ce8370a35b0c944684fcb8f863f2a8d5c42914d932263ef8c88a3470ce41f751a190321fc28cec3891cc60e1a8cdc0230209464648482a9102545b61b9836f032645b28c0c33906de45e620b841900f145de19d873d06e60dbc3bd877d032615148b6c2db00f1325e1718c96a2cb244c48b8831080635ea89dc05509d5442e2d2910aa2231cf43bf510b8c2e1782876c547032e01e260dc59f183543a619888e0a1a71b143058e450b921274673893d21361bb40d182f11759425e84b89050d6a318c5da90a3883a24b27dcc6510c92068c0bb8fb8a12f2414497892b083e2ed283dc90114da10b449750718b26189c38a502d84961e7a7f5c3ff080a3f6e21b89c51af53f664a4832511b13f2e3e488669f5b164c4a9871e9f5700c401787669f3f291c55b897a9f2f019451288389f2b1d5488e4f938b4e46046b14f899572007400f801b143d3df60c98102977f0dcc0688bce8017002c5df4f4d801645927a5c00b21d129760058a5c9917002c6454f45801645b277fc00b1dfd3d060058fda986b002c61a4f0380164442677c00b19dd2ffe0058bfe9d2b002c74a4ee58016442a76bc00b1f2d39b60058e6c9a6f002c69b4ea78016428a74bc00b1d2d3a2600590d29d0f002c7cf4e8180163f2a73cc00b1f29354e0058faa812f002c04b4d4d80163e4a04ac00b0129011e00580468133002c04c4049801601226a5c00b1f11012e005804a9a77002c7a04cdd80163eb265ec00b197931f60058e8890bf002c42f4c6380163a1a625c00b1d4d30b60058d3a97ef002c7814bcf80163a025e6c00b1a952ed60058cdc9767002c63e4a9580162a525d5c00b18952a360058a8c94eb002c5e74a7180162fda03cc00b00f129b60058baa94d3002c5e646f791ce23b433786f70ce129960cb818b07e5298600580470096302252cc5370a2929560c4816894a3251c4954a4d905630022edc1950d76177c2ed84e894930b2c155471180161c42522c42508a206440c6892f1487239c1b84a3b873a11aa4f6c19103b123fe75f8a1a8fdf15446a9471190d221bc7a08a1a8df7002c0248047066e30b2312c73f0f49134e00584d28ba7127424d8bb2821f1c8c1b2810f0b7e174a2f1c5930f8e318a087cc01153a043a2e9d017174209841608bc28b7f08e486b878689a7252c8764365841a043e1038bb480e30e9421c8f3080db0824196835e80670e941c540198c66379200bc7df11fd00564a88fd88017006400b8015006628cc73c800a806700cc005807100da2982038c60d14920ebc312406d8016182488d4033802a006400b8a4c801700cc00583a7149100e6484873f112616fa005c03300160e7452840298d5e45ca005c019002e005401c8a81005201c4532821100661c4400c8017002a0ea41d28a33142a1ee48298a090016435453f400b8872002c036801523a61054542816b036a06b41c6823504c20c241868f4b08dd01be45c871a806b1f246694029802a006400b807114ca00d453480330e220ea41d28a33142a1ee4107802906b638dc46e88df14121d8440b806f1b3620ac5188a7101431cfc838406f802e006400a8a7f082a)) (q (ReplayFast.packedGroup 6 0x2b943d584910ffe04fc574898311c6374c57089491ae5313e1b980cb179d1d261ca8d6d01ce33ca248c8f915ca29343b78ad50f56313c03591f5027e2ba44c188eb11c61c8405980ad09d212e42fd8789046a1244495893308be0e22248c7210ede2b5447c8ae50f56293403591f5016602b427484b90f121e1424884f10e921d1c6c147498ede2b5447c8ae5149a2b243d5881718020774390875f09360bbc3c1813f15d229f45208749140a20fc05a87e512b6096490b4c4f8ede2b5447c8ae50f5623a439085fd0c0212e424887851b061d1c6c747ff949a2b244c188f915ca02cc05786c30ffe182430591da8fff1dbc56a88f915ca1eac5268ac90d8623a439087ff189e1d7c24d8da112ae365c3a3874503ba28143c484b90242181a6d0c98323e5365e6cb855f0ede2b5447c8ae50f561c8453e80a31482186c4ab8ad10e8e1d1450280b512b6257c4f584bb0f120bbc3648e2a9b2f1b0c3b78ad511f22b943d588e90e4229f452087850f0e12e42ad84bb03ba17f44f5895712b61d1c3a280b51409313e3ff876f15aa23e457287ab0d8623a43908c4f0f0a12e430385fd12ae1d1c3a28d8f82422812627c13f15d21dbc4c188e3102e24ac3ff82c515aa1d745268ac914fa02cc05880a3148221a42af8c4f00c220b42998ae10b92234c4a387e10b3a2b4455e86c91106081c0c14c4f8abe1dbc56a88f915ca1eac36188e90e4229f40518d970f1212e42fe861b1b1e2b443648c4e8fff1dbc56a88f915ca1eac5268ac90d8623a439087630ec2127424d87ff0f121e1c25c855b097617f46c789ea8fff238c09f8ae90ede260c39088f915ca2b543d58761102e24cc3ff892a9b2f260c1778d9723e61b246d04d978abe260c53e80a3174247cc6c7c8e3027e2ba44c188171256188c30d8ab915a235c45268ac90ede2b540518a41114220bc83191af178535ce4958817107e255c6004ac1929232ea526c98311d2201424686150bca29343a38a0501962b046044c41871a09bc1c34ac18ede2b540498091011e23a44c186150bca20142468a4d0e8e281407c8f3d0e4223e4572873f15b21eac24b8763041e2af40348231016202b425c84d11d0608d413f4a4d95ba293430a80b3015a13bc2638ad909721dbc56a88f915ca1eac3908c40949b2b7447489830c2a179440284970f4e134460485fd019629343f08abd0c2a201424b876f15aa04fc574898311c61c8404780930ebe1d8c40b820f125624cc56089470dbe106c7b34a4d8ede2b5447c8ae51b222b82402c98320a1200605980ad096613aa3b7c7370e7204fc57488010ede2b844c1880515a201ac04987390e76145c56e8d731b7120164c1873915ba36e430d91f28edf02cc058809101261dba400c8010fa62b82400c98311c604fc5748769126624ac39087a70e6e2b6439c8add10d61e1c3ffc23511d63a123cbc12107191dbe4279202827f260c09f45f182ce0fd209fc8f915ca02cc05785f10ede1c5c568813f0c1618445649045157104fe3b788f915ca243c3ff8ac9100a2b5409f87ab0f6a2b64570921f0f2d04fe474876f0ffe2b242f085f1100a2b542468497027e1c843af882115ba1d1c400480591d22e323ffc13f0ede17c447487ff0e761cf4400ca05019618023ffc5f1015e02cc3b7871715a21a2409f80d70b9604fc2f880af01661dbc38b8ad10d1201ac2db91f515aa373447488e30122023c049859912263f54410866b15ba1ffc768413f8be21dbc47485fd0922180409f8ab9015e02cc38b8ad10bca2b2434488f915ca182c4718091011e024c4028a0501a619ac7ea85991002244c2e48d4f15aa20843ac8ac10ffe2b7209fc5f1015e02cc3b7871715a223a42f28ac90d1202b409f81130bfa124450288058e7a1d1c7098ad48edf023c048809311c623a42f8806b0ede1ce439d85170cce3f543048623157236f4400c5990cfe1ce456e88f915ca1cdc56c88eb0e4202cc05885cb01ae039c56085c92422244c710853107f20b1c40b8ae106ea1db411388d3157a21a43d990b50f0a11dc6cb476f8c1217c44878091011e024c3b788010e8e1d145028a4d071e201479e86151592188c55c80e7241e3f546c78ac51c130cac1ff835c9b7720d448948058c122004487876f0c2a1ffe3a28747140a2b548ee8a4d0be223ac47488e3016602c4048808f00d2024c56483b1045a0dd41fc92111faa199c3ff880508be245446a882b15c1363e47488e317a9293656a873f15b21d143a38a0511d61c8405980b1015a363c6dd91dd06e6080c52687610ec62b8440b84970fc213ac70488d2a3bb17c447488e30122023c04980d7019a03e43358ac9241e3f526ddc5f111d623a44718091011e024c69e8cad1592035c066920f23b9363e56a88f915ca1cfc56c87450e8e281405a87e711d623a43908091011e01a40498f3d0462363c4158835106e2b846dd8abd04ae0e4c767820f0ec616fc24b8efb1cb2126c56485e901960e2272cca41014625dc53e8e59046e257a77dc4071df60d8a72cca7d014629044bb8d7b12be26dc196829703d936ee05880ad0fc20a126c7c73f15b21d143a38a05016a17c447488e30e4229f405880ad014602440478a410126244c3b0875f1bb2084410484970a5e2af413d82350f1211dc5dd8d7b0d261a145648fd50bd203343354801921e) (ReplayFast.packedGroup 6 0x2af48f18977210a083c53e835f11c203648fe4067930623dc57280930122023c0688f3d0922255c0418ac5157a083c1f48ab9072a01a40338415120a36141af8dc901ae2b2449990690b4a17a26c2c8f715ca024c048808f01a23cf4248895701062b1420a8abd11ba36148d44ac18126024404780d11e7a12444ab8083158a2af46ec881715822ba44c18d71882a47fa560cac10126024404780d11e7a255c55e8dd9041e23dc57291590a621c8c1f48ab909222b443088a7d0146290477b90d51f8642144708d7b00ca0cbc5dd8a0308ee1e144408de320992b060498091011e034479e8957157a376410788f715ca456429883e915720e5439185bf0922020c46f847b06b60d7c1fc82c701c6036472c8d8510422ba24abc0930122023c0688f3d09222b443a58a7d014629044ab83c506563bc45608def0e4623842cb8d7115d2413c6cf897e9ae30e9405880af1c3a24f449c843110de35c42384e1d9306124456880b1015a0244047806900ce024c36186c51faa31b40b48021024208c4300860709b20a126f7cad91abf02c40568e549583124456880b1015a1b1c661893915b221d46af87c915c1255e0498091011e034479e88f715ca0fa455c849115a218440518a41158a255c5748ef721aa2b04044808b1962426c3468fda9aef277421b4ac191ee2b940498091011e034479e849115a20fa455c861112ae2ba486a8ef714fa028c5208d77158220d40328bc314060e9421c833f1d3a2b646cf8ba11bc7070c36491569b3f220c49d82ed242d35de574882b158324541fc876692af10543b345798af221d44544767816202bc1d28d7687d3188c6f140d18ece2b240688ae909222b4409f8091011e024c1f486791faa169c19b8b9719e2255a53cc4012121255e0688ae915ba208439287671592023c048809309222b441f486791faa169c33987610ebe255c53c43e981a22ba448b8e0507f22b741ce876715920344574849115a202c40578091011e019c049846908620cdc49e837113061b0c36285a501f20fa47ea8169120e19aa3b3cac10ecd0fa62488ad10122023c0498431127624f443486c30d8a3f542d6890b0cd60fa409f89131c0a205c74f8adc95830e7470e4767892201ac03380d10b6e1b045748ad10d1223dc572860b016202bc562839d0ece21a449d84311ba211a23b3c49115a23864570813f14fa02cc05880a30122023c52080931bde244c7028ff7102e2b741ec88d30d8a3f542d68e9f120e1cd47bc40d1816202bc2128e250ece2b042128983027e019c19b8d9f181e32ec2298371020a03444774d9f8ece23dc5728ac1084a260c4998935120225242298add15c2367c6fbc72510321ed46c6c2030ec11d9e212898311ee2b9405880af076611cc4a48ae10f6a0cdc1b782030ece205c40c8d8d12651d9e05980ad0ece300424b8ad90c46131c2744ded87660cdc8b54ac1884a37b43a58983027e01a40358c0f158221847ab8df7140a16947bd4df7866e3dda607c91d181d37b64c1849115a202440478093126624d4480890312922b747ea8edf15c136164c18817126624d448089491b0a2b726f5c023020537764a28c26980f253c6fb48f79bda0ea46f580930122023c6ee8ae9180e3cf44a280b1015e11cc20a8ac511ee1f8c4514deb9bba37e45744ddd9bba3f0c570894f075202c40578d7908e1377605980b110d221bc570894f1bb936364808adc8e6b12445688091011e024c36186c51faa1cd43354d5d8a6614b437a4d0187420dba5cbc7a70e9601a46ae8b9715ca37ac56c87ad157a0eb46c68d01046137ae5cb8deb15c92e5e3d3813f0f721eac55e8b9715b135763d380b1015a488457287b90f562af456c839f1ab948863d3921f8746311239ac5130e69485e3918786a4070cdc83e51f3920a397a8f7c5ad1cbd477641087251b361d841fc820306dd476e33c8e04a34707bc116518b905e35ea831c90b234537763ee88d69a0302c4056828503de0a0a47cc285050607bc1184735811e019c39a8021055205a239ac09100d228140b382aa8c3b20fc49545ff90ee22c2248c7351a02187456486270bfe02bc0598717012612442d28b8d15aa23e457486c3027e02b4048806900d6227c7e1886715b2131c7b98db91272145456e88691bba203c3d289091ec93f26342868317853d9e53e80a313b53a961558e1f91363a7a2ffc61d15921a6c2ff4e1d88723a92709c3f9122937be05980b1015e387230ec61d015a04a26e9c693122d373605780ad00ce051c0a280cb021136f61dd8e569b4324246eb4d97870e3f241c54d8f8f7e23da6c1c5b311dd18ce31988fa9ae7039c1b14d6d9066245415f88aa99e70e9474e4a91816202b43d387af0f76387a4a6c5b502ce242c335461d816602bc4c18a9115ca18748f78717129a1b0c6f78ae0972b20ac8fb4a919572183c4c188f915d229f405980af014602440478a410126186c38b86c30da23f5433f85990b9603942e492111226339c3248939127a148c16381a30ab2462a526c5510abe22a247cc94b0e691ffe28986668f1f1f0c5ca47358c361cd23b7c9031265124605980af0da21c5a09fc491027e2b64035876f149a47d405980ad09e21e3c2744491827e2b6439f806b0ede29348fa8ad511f22b9405980ad098e13ac3e38a9115c104fe3b78ad511f2))) (q (q (ReplayFast.packedGroup 6 0x3b845a0867f169d349e08a8109028d33762b085350b29331e6b386710cce062c626c5430d8130ce1248384981f019c00e801f003629fa5f1c4ed09de14f425b4bd183762fba5e5c05305092ba6181806895cb048c300406980ce01a2570c049008e0e324aec34912b92b7612c907281070d240414a9d8e8a2a7256cc7e71f052b56412916e95a30d0c7aa489780ce061c03c4895912a027c44b4ac9815642aa562c4071fd5257612c895c8e93183c3a44365805e0d922e9c02f0ba5228e1a488a2957b00bc8334ab98082405a54ec5012371071e05381c6952316a47d94a7d94ce40f2524c725234129062d28ed6930f1eb454e498391d233724abc7ad22651fbe05587ee8ecf010c70347358e863e622f6c747232112464838f1e86af0e948df41eb88f2445a0f4c2bb03d504fe17d8f64816707c452440b18e7e3e3a057c4ed0ac613c2056c067003a006c00f8a1a8147349c049c0670036007c00e8d3a81232c541268b76811f019c6634069803a3a5a033c06715ca0ea4034406b882a3cea034c0671b9a2b92033c06700d62b22033c0930122023c0348f3d0b6e02bc0518abd09222b440338ad50fb604fc57480b315c2024c048808f00d23cf405880ad1abe0e945488ad9050a0a0c101823510de39146c087871faa2b7488e89031cb20fe4913413f89222b4434480930122023c0348f3d1c362b146e88766815f0e3c61940a3814607a4574849115a202bc40b835715921a2430580930122023c0348f3d072609640338ad5027e1dec3bc82031baa125c6018ac50b92165c2cc8bd086af019c56a813f19d107a6051825901662b841ab8ac500d223c424881e8816702cc0588ee9129223621abc905082a0f140338ad50126024444f83570bda226450545ed80ce2b544c184f486af227c051825900d2019c56a813f0122024c56c889b0bda2b7472c83568bdb21bc3dd849115a236e449d8d81230e1b2411c8f668147024c048808f00d23cf41c9825911e2019c56a849115a229f40518a410f4e1f4c3e08ae115b2226c0f4886f158a1cd45748415120a260c035898712662b2456e88171bd2182c3958db91b0222a42bc87f106161b242f6830d1f4d17b60498091011e01a479e849115a229f40518a4101d21a2c2f690bd08f2405a39ac13f015e489440b8add130624e4484880d10161cd415489568bdb024c048808f00d23cf42488ad114fa028c52085cd0ba2237c343868b20ce0d7a034c06715aa3804034806715aa1f043e987a715ca023c048809309222b4456c8ae110de39147ea85ed0f0e2ab611a8337073a28166bc83848bdb16b45708be315b221bc395893915ba396448391fc80d3019c56a813f00d217b42538bcb11de01a42f6849700d62b24556849115a2024404780930b2e16b47ea86750b9117b609f80b3015a17b2035c98300ce416c56a406980ce2b5409f80690ef608843bc84a7140a450447388e500ce2b541ce81211eaa467421884c7189a282a034c06900d63ba472c8c0f10c517b627884eb0bda12fc7254aad80ce2b543048ab915ca0e8c5564ab989222b443088e1d157137a640b8e591bd222aa75bc9031d6d48ae0108221179d48a61a288eea44f260c4995225903602ba911cff71fe5488636286790dd917fe64b85fea3fb04fc04880931136203439a880aa12307bc3d04e5980ce2b5440b88451cb141a619b811b07420e22827c11b074e365a7edc02102053ba60338ad5102e213c72c4e71866e2f3c6278021233939660578ae89c27008c0b44e01876a3cda6e6c0671e6e2b52651cbc30fdd30ce1ca8ab90c4637325e8cfd5176f242c4774805875e328a057c0af159212445e8428b8d863292057c0930122023c1458f3d015e24548e183f90ece2b12145c28b0b4a201490e85e0900b019c700428b900a2f2c0338ad5015e089c14585dd1c260dd2145c06715aa02bc113813f051520160338ad5095a2012400c2270def0ec41b740af80ce2b5455e80af0f4e1bdc56c84c710011bde0338ad50f662edc57240af957a02bc56c85a5027e1bdc477849115a2028c048808f1482024c48a89130d1a1a3c33c8fd51216241c5628add1b021004395887904721e1449c901f12751bde048808f01260cfc19b8ac523863cf2057ce5900ce2b54487813f00d201ac2d28ee9015e30cc1a08e71066e12b437b822b2066144c3bf87bd10c502be2488ad1027e29f405880af014629044778fdb158a3ba44838add03d224544898ff71de20fe4200868d17860e742348431127632c443f8ba09dd312445688091011e024c7744fdb89222b44048808f0126242c774ceaf1fa939660338bb715a9316611a8c589263123c4984e5583e208b271ec41b1265303660684e89c6b18bc2f24e258552203270ec49115a218243058983159203fc0a84def848a0e126f1c02102112e5e0108b969b0b00840fc8b9783de2f3a4abc5b10b5e281247bcee90b910fa601284b682731ca40ee876081a31ed471a4067972e024c048808f01a23cf447b8ae5014629041f48ab9072a255c55e820f00ce236c46f91a90ec60d6c1af8dc9058e14c423d81389583279c24f406795822b640498091011e034479e8957157a23dc572806715d2361446e8e3d2351361652080a311ee2b940498091011e034479e849115a20fa455c839500ce2ba486a8ef712ae) (ReplayFast.packedGroup 6 0x2e0c6dc8b7ea60325cc5b14711a1ce2c1a058c71110de21b40588a1aa5ff0ce440e52fd8a561a528c6d18d14314bee03c850b1a993fae8bc8fea9ceb1a9c73a481196f219fc5a9480f9022238c40752f980ea01dc2174e79921239e27ccc9531f31447e3d592168fff241c2d987fe97ab16d45ea4a959296447c54a487b847221ec3c34fa992a63ea297bc82b0ec14bd618c92f3887e11c2978c46b08de0e9c0ec52ef8856215c49652ed8b4e3e4c727866ea2ab45542f452eb9112222c52e527380f249b493952e98a8649b2973c5931a554b9619988e0a5c723ac1b952bf8e6e091c95f52e18c32473296fc22306ed4b7607f9170a5b71cdc3e1879e9fd305347f452498e6e4922530c3430682298296cc7370f8242aa96bcb0b0f762d8a96ac04907194b4e1a08094a59f4b3c1fb52d182360e9c1c552cf85f60e32966c3ff1dc54b2e30a8fa6a593179c7ac8102a58f09241c54c538f9e314a962c31904f54b0e08b838aa5831334025478f8e6e1e3a95fc7c30f414af6091844107194a9e2678441087e4a9a95dc4cd0f494ae61d29270a56f10e41f852b59846048494752b397a233ca958cbed0c2a15947b952af85ee2352956c18d03b14aae09085b10c0d4aa6220808f066e0e7421f8a5d07114a9e00e929aa54b224c4488a5ca54722344478a5ca54326ac4bb529f8a2644ca94ec337073e3a7294dc4cd099e006c0255299866e0e7c9384ea784aa3a9c30345018a0215d429e8494a52f0654082529580aa13ba949c337073e30ca948c079096a1782947c7430e82011a946cbcf020a01cc116528b8f3e0954051528985a20c9a943c22106e54a16114916d0efd4a0e5968b4500e22c1a06fc6d501bd4a061de81d7028149fe17a8326a4fb151c490894524fa11bc2358191078201e416783f307de3ad40d683470d3e05aa93ec54712420b5403c818b14ca0fc41798345064e20fc156527b877e11ac236831f032201e293cc811101607fc15551e990fe47a293bc3a7193549d63e48fd8a4e703ec1b85271849a0e22937c635066e41a408d90251cfe343c047412980a604a2936c423084201e2935c23520d149a607e8078a4cb499433552678b4e358c932c66702be142c03c526391ca23a440a8aa9027d498630b8e3a9dfb242420e8efca4bf1f8c31683ad11f50abe16682aea4bb1eec454525b84361df292cc6b117ed495e10c836ea4ab24bc49588551e99494e25a915384421dfa7e4d0951f92454c4d1c8751345454e21a840d22a625fc8b24fc9a12a103449e8cb10d9a25fc5d08fc922c9494602a84e8a49b0a9400e4f9d886231aa2ebc5d7085610b47ce45d791da23941ba924d0bae322c499524f88860072926c8ed02020dd2925c413082201e2924c7c10145491e20f841d00f14916497892b083e322a921c4f717893e76474807919163e7284bc947212d490621c83849ad724ec6588d6aa47f0a741f7523da47a2c343d98b68a47b1eac3dc8b0ea3572dc43dc8b1680cf019c8d550ed80ce43b28b6c06722d946060339180a277019c89d507b80ce41ea84bc067212d45de033917689a7019c269400b80ce002a7a6c0671e993d2e0338f4a9917019c6454f4580ce3d1277fc0671dfd3d060338f40977b019c5de4c3580ce30d2781c0671e0533be0338cee97ff019c5ff4e9580ce3a52772c0671dc934de0338d369d4f019c7534e8980ce3a22743c0671d0d3a060338e809cf3019c73c4d5380ce354a6a6c0671a990076033801c8037019c00d401f80ce007a63ec06718f9217e033885e9d1b019c7464c6380ce318a625c067189530b60338c2c97ef019c5fb4a9980ce2a625e6c06717992ed60338bb49767019c5d94a9580ce2a525d5c06717552a360338a8c94eb019c53a4a7180ce29c202ac06700a92fbe0338bee80f3019c03c4a6d80ce29b2534c06714d148ee1638e0ca47314c44bb52378f56084460082c706b548d63e3888d098a1e8a919c7230f561d7a918c0670d4e1a8c03c47998e4a1e62917c3ab204948b616c8374a2bf019c00f915ea44f241c405522580ce31f443151fd8a8a151c2f4514180ce089c8a0877d0a8a45b28bcc06722f1477e16d82d906ed46fe07d83b31ed546e60338a6d1019468603385b300f229d4283866680df22dc037516380ce007c8b14bd180ce0e243d08bd10f3d46460c58dcc9e0f06fc783516f80ce1ab43588078a267204c40582ff0555447640588110e8e0bf4155511780ce41ec4954e6d80ce251473650d380ce213c7548ceea157019c2598b8d0ef21df47ac854705b201e200bc3bf129e005a28cc09f054e1462839c569091e14520a5c0250a1e0ab206fc0670a1601e435081590cd503265e1895b01be052c0644c158f9e3052833c21b1f3540f672286750b3221bc8694dcd836a373280bc7bd0f3d3fae0af83f49f671eac5914fa7898617f27ccc1d70e393e3e4db8d7a9f07193c32481a523bd3d9e3f088d89ecb0c8c2394f5580ce234446783230b22318c5d58934823f047c04a4f3b8376035278fc11d16313ba67e18b269dc3019c38281d517ee235276bc2491aad031606281529d2f1a247024e5990f22c92725c2d707dd387649e89390c920bc42ac8d6a9c0f14e428b4e019666083c5824de980e61b026eacb3910562cca6e6c0d302d12976033801b14b9350e3918d429abf)) (q (ReplayFast.packedGroup 6 0x1e407b8ea4a80f1d1c9fc4ea59d4a025c1a0890727e53a9600e8ea4a7d7241c9f554058036303c056801d1432009c4159232a807026c44d52d386864b4aa00c82b23854fc63c88a3b0fca137c26893f10e7e12442fe8c230dba29749528e9f0f4a0a6c09f53f18e7e12444838d47096e359c03b8813017e493489947918b5a28ec3c884df09a21f3c9e989390d864cea7bcc4df1ef14f8e111836ea7bf0c6423553d796923f0c5a2530f8d864c06872931ca4274c0c9a690e526012f3e5ae930f16c51e4651d938b092e1e9c26f84d10f222f3c7bc93d727be04749c38b33166e2ce43929212a7bf1f947e993d58c0604846a54fd386764c4a7bcd3d525da4fc42f24bcf8f22134426f87e52652180c36e86db0d86195c52e85e527f2347c39a47918fca351c25b8d6700ea2f3c33780bf1b9a39bc3c84bcf8fca2f3c3ca8869096e351c63f88e700ea359c3348dcd07192f3e47187e509a21e9426f8bcf1e8704843014bcf91c6094c69d4a3b9fa6241c9c58497147623a447685a70b6a351c25b8d6700ee1f1c3f0922710263de489988bf111207c49268bcf0daa4f8a5e7d3fb073a11c40e68bce94773f4c9c584971e86150c6a385df24624f5c3f083230f8e4fec93693df280222f451d5401a7f6420404a833d26f14f7e2a1926d1a8e48c419187e127ae3f4c9c593df117a11bc23583b313d94f7e2a18d472462177c84093df1d3e23ac9bc53df85964cc27a1cfd3120e125c7a180bf0a16359c3f084df0f8e4f7c45f880727fe4fec9fe85e4a7ff07447d653fd820203e4936807926a202529efcfd3120e3d0c05f87c709be142c3f08d67092e058c6b185e50daa4fec08080f927bd4fee08e8b33160a4dfc8ac8b34a7d30ffc1ed4f439fa6241c9f488691116222400e8f4318fe4dca9f4cfd309a2137c48393e90bca4fbc28893f727f3180c0658d4aa7ef1d1c9268e9ea7d3241c9f453f58e8e0a7c409416382b2058c9efd3df00f14fce30188ef02421d1c02353ef8cce4fc433753dfa10202527e9c5ad1fa54d161c38385008e093c52e4fd3a68a4f6c9ef84df09a24f6c9f7890325da3f4c9f8c1b926ad4fbe9ed890327d14f9e9f3866e8f2323bc3c8838ca7bf240c9ef5345a6561b449a253ed83ae3eb29a2d32b2716137c26887c70fc21b0c9f7934516760e7408e53459ca64d149f653ef8db61b743018ad114ba31946a553ed92720e7472c53eb9a8e4fa625b8d670cde01d49f3cdcd0c054f965b28aff0c1a2d2a620c8e718814f8e26f84dd0e294f8699f80f9008d4f7e33393d51acd4f761078b2aa7b71a946a353d9863a23529ebc69b1a8d4f563339373013a393a9e9d3d310de21b45b953d396ea21e45bd53d1876a0dc21efc3df27930ce49e453cf8542204a9e6c48d23dd4f2e4778347068a352a9e4c345045d4e6e19c939aa78f1dac8f7534992164d2415093c59d3e204c288889aa7870ce447743e794ea107477243df87ce0f7c16e53c18caa489c2b9889aa77f2cec70d8b28a77b0dbc1bb833d02094eee4778f7b067a02529dcc6a100f14ede19d833d1a954ed65938e2116494ece43487a4a7630dd41b783a102094ebe1cf8d10a6630cdc99853ad8402025a9d5cb2d11462c6a9d4c3a11a214e9e19b9378a74b06ec0db8095068603529d1d26d06e14abe18292aea74349b48db539f89a2176499d539d86464d729cdd17906e94e663ee87cb11354e5e2d69376a72b011c3025393836e02542da866aa6e7169c9b9866aa6a72dbc9a98b849e87359c4838f43003e19bc25b88e900ee44ca9c8c4b100f14e3e4858bd52702199a65cc90b0b6a32e2966cb3b16fa2e145c092cd1651002e19b839d00160dba9c6c9170d122d1c7718b48a7170a2c995538988b21c529c3cb3d11462caa9c2c337189e0e229c1c001148d30ae6158a52a703393c2448098a6ff380458c537d8c264dd29bdc39d023a4db272cce5916454de61ce8cac984f253c61353778db6007c00d8d4aa6eb180471d8a5d024213240255373a6ae4dc626f85e4a6df2dfc43c8b78a6db2cdc5998b3b1b222ce21dbc3b706e14dae11782dca6d3242c337936782ce352a8f8ca7f23e228629b2ca311b72009a9b1c3371a514d862d985b501314d7e4b98b309e87007c00d8f43096d4d764a488d4a6b729544995359831237329abc0cd02d1437e5b88b7f21be2e0a9aacf6912294d4e5bb8fc317014d4610e82dca69b3da49a68b70a69f0a8c100534d96fe20645c1534b8b5a199a9a4c30505fa20329a3cb1516762b74594466d92a62352334c66911ca19b29a2c083167a2c145999323166d4d0e99e811d16662cd47e18b38a683254c838533f86824cc4080821d00f105a60c38168a67b047459e4cf7865633da99dc5ad0bf94ce63958786a66f2d1c3958b44a66b240c999cbab12654cc6936932f873a0dba996cc3f17054cae2d6932989be13442fe5309a6122d0a993c76315b22c941078b10a64b0ecc8b55323904246a28a6d14d16f94c865b5887916d14c7e5be8ebf16ed4c765ba8ebf16f5394e7298b6b0e562da298dcb7f1d7e2de298cc6890b914c5e44a8574a3df242c8f74e2f96f62c4c5b68b811c5e2c9a98ac31f05b94c4e3a188eea6231054499530f9f862d7a986c24504014c2e5bf80d116e14c263448b5ca60f0dbc1ba83b702094c163928762a607) (q (ReplayFast.packedGroup 6 0x9a1f0c34707c2025c70f4a158fa628529e4c3e128114eb6485866f07ca204a50ac76b176e040c50a85ad0e6a4e2c73b890b27b6198ca2589df868a277a5dbc103142a16b439a890b2716125c5ea86670cd64994a26851102ca0a845db93c90fc24eb41f783451466025ca0253ad854205944858bd517ca0b5c9d6874728894f265db81030e6a242c2d69265054228549c587e508220fbc67a93c9117e0b725dbc7350206242c2d6926505421dac74f87750cce144450a8bb705ba22fc17c889a976f040c39a890b0b5a199c288866b02ca4994150876b0eea2f5450a8be50fa64eb2081c1030fc200ec39a890b0b5a2edc72d80bf0206513c1a2938b28a60fbc7668aa503fe1b6c9a754539216396c33783e5017e0d1436188ef03f61b6c00e831d1a3e0c1a5dbc735289e0d142d6890b2716514414e841107dd04de0fd813682071cd42d6938b007628545db944f261e0d1448586670cd6359c0af84df004223bc2f281fb026e040a5dbc7350b5a2edca2754519216199c335853702be01e25dbc76b176d513e50a85ad0e6a4e3c3618e5b20fb32e450d8ebf1461285639a890b271641f424880390f8e28541a282a9003a05941fb4a15a0fa1cfc2d68735142a512ca26c5ad0e6a242c932841d126528563e7907d0f821cd439f85ad0076125c3d38a1528971b0c4859437068e23baa1bc0b1004d28564858bd51456009c50a8a19286e29fa058c0b112714d9668f9226a0fb1f1c2d6873512164d94976816720fa1d0c5dbc345176d4d963e085ad0e6a242c01d84b71ace01dc3e78cb9017e199c11986c326ca1b6ca24c345287f1d0c9a7825184a20072a1ccc7f0e294f769ee8b16a86f20ac808539b90da2e0a9c0d43916913b1e485931093bf0aa41fb403b8e6a242c9c583390076277c2a185df246245e4763939a93bf137c4ef53198672103c99249df80761cd49c589df0f8e4e2c39a803b0b4e179407c81010672242c257917900f20fbc150829d20fb28c49c78de5004d277e2d385e501f2040419c890b095e45e403c83ef05420a74518938f14361e463618ebe80771cd4485938b0076150c6a391791bae059c9c0403b89be1cd49c5907d1972242c71e943f096e01d401d87dd0f965114207833907de07c4a1b43658d122d1a01dd43f09a21cd49c5907d1972242c71e833900761f1ca2487910bda277c2d685fd0db60d924efc7431216027404d816511320fdc0fb87a48f232a0450c802714fe28d4330c6891c310d9619c890b0e86007415183f70cc223ba01dd43f096e147c39a890b1c7a4e2c83e8cb90672125c3d394490f221f8401d85ad0cce02fc36d801d0546148201dca331502285450d8097143200ec4ef8a7f0132025451a87230c161a2498c87630b3616741b285d102fa245a3c8d43f0e6a242c9c5907d19720ce43f285ad0cce02fc36d8790a8931cd4485938b20fa3de29a7d34f003950fe39a938b20fa32e49c053fd921617b404c93dba44e4ec651d889aa7031dd419c890b096245e46eb815f276141f619c890b0a6e359c8bc877507de375c9cd8167112e0a8414e93808e6b1cd4a1e907d12064f6c4a2892aa0fb1cd43e587350fba41f2737c8e71cdd41f6a1f943d0e6a1f8c9a1907d095e1cd43f1943d076a49b469e93fd0bbe48c41bb821d288b025c04c809523194ff683e84af24da1cd41da84df287e169c9c585e5239a5114080943b00f2239c1b782cb05a211a49fe81d8a88f3f0c5995445a0fa137c2d385e509a2241c7bd93f8a887228c590544184aa0e12a1fc735002a41f2a19d3f1233941f6a1e87350fba1f8c3e5907d26861cd426f911aa0fb1cd4a1e87cb0fc612dc9c58077076a0cdc83e91a3286550f63eb8734a877169c9f792ed1c9e02749ab4e17920e28ec73b8e169a230cdc1d18d1111de07d4656543997061a245b153d7a7ae2de2a1bc37506de0eec0824e6f91da19bc05f8e6ea86b12e46215415822e29727bcc5ad1ef1298653088ee8e6b1cd43e99414a8670cdc8128e70826f0e1409b838ca86301a452e838aa85f206c4555415a82a1cd42d687c1261e4ca2a16cb371b022cd2a15cb3911462c9aa14cb3711462c92069c0d3008d509e08e8b30a84b2cf459886891659505639a87d3282909de465827708dd39de4838e76a84703f42f24e778a2239da14dc29b062b0c5416e5421a49a4eb2a0fc047009200ca37bc3370ded505648387350eea137c26887db09624cc4a0b9414a83b0b4c21753598b5a19ac9ac8604a837137c26894198da24ceaa0bc341068628244518a2aa75b3a7c57493ad113550562d693f2a8270f540d18154a82322c416088a8a81f0f6c1eb82e9052950366148a4e930306244c05319803a43bc60793191501502e07385cca80f3f7c56753eba542084a69dc5cd02fe17223c8c39f26891cd62d687908127024c39a8d3a9ef31b4433347919ef21e449ed84df09a24fac2579334a7e3032c0234f798f224f6c4818f790f224f6c48184b71ace134403a84df27cd1e462d68790a7af1a245af532b87620dca7dac249060d3a965a193d7169928ee40582ff10251e4699586dd14761e449f8932b0f9e1b6c8c684df09a24fac25786c3120e3a942f292310caa347c7da4ea58db6463475294072815463600d918ca8171b0c14d94099a3e3a7a8c6cc0f015a00748c64ea5a80e) (ReplayFast.packedGroup 6 0x23bc1a0834314121ffc91394578ce636da0d4c3ff2386205c0d45455861e22c2a29c3e10fa61f6ca28c7a728564e1ca14945111460474591861b0da24cec25c9114a82f16b430d86d1267623bc25f9416a8a350a4a15881b27a6294c5618b35160a2c6439588a9127224ec0d58ee31c4221ec2958ac4a863025404b839d286150fe2d68e6499bf169c080943e83530f5449d828719bd06860d481a0a89f07dc136543387fe0cac1ea477187260e5c57641a1834204c23b6c3370b5a399439d873d0eda50cc97147698ee200ea1f0c3e10ed247ba9fed24b1c794fee932866911da200c1fa534ba7a624ea9a4c6c321c94ade20882cf07dd48fe361934a9c7b0cfc95b4585a462358a1f3c58511a90f8601d93fb247e1ce43bf8e3d07ce513ca2583e114ea13d420f80790a1632e49fe43e18e720b5c9a483e109e9513e39c87d5117a2a9474f43e787ce24aa91fd1ef0fa64fec9888a75083a4f4c6bc88eb247e4b52a26c94b1255493e222924e8be30d1c2f84e3d9c7a08a453a544b8b66489a9fdd3fb0e7247ba913c513092a489c2b893daa87f48c42f4543d897e1252a10c4b91c1d50265bf8e0f1705501633984f30ccd4fee3e993c923de23a447592d5261e2f560b38bd522c20fc43389231271e065c29c86c0a5ab1cf439d88eb20fa4b529e6c28707dd4f269e98d78a78f4e3c9d653b98e2a119438b53ad8e36138438c539f876649ca9ccc3471465457e00d915ea72b222c1538e9ea71f1a749dc538b8c3e3e62725ce4b04554dee2888889244d2ede21d8bb6a6d31a6c2f04a39880a28e29b3c405122d484e9559212a6cb4584918535b91061e12102c20526070cb411b81eca47f059c1f84de980ee37a2909d07d0c0d47d66eb83f505fa0ab283ec73b0e7a011a329c5b3003e0594338403b8076150c83e91f5096e16cc3299328a3eb4f1c253943ca3e31c3c23743eb8e561e221f0c90b279e0a8432f851107d645841f083f2a0fb194c9cf803a8e6b012c9ca4663a4960a8450a822f0646492c16e46538ca600ec32a86570d86150c39a86db0cc61f5c3e591f527b64c0280acb1317062db459c8b2715fa083c1c88c029efb492c1f948ff928a34da39ac7dd0ca71cd43298f7d11fe1234243930f0d863e1649c8869132523fe54687350ca600ec361867311fe129c9a68913260523fe01d85430cc61b4436081970322194c32c86572716125c36e8f851bfe23fa7c2c4a70ca51cd6329803b0cae34845cf4663894a194e01d938b0e6a150c32b86530d863e1425b86630fa61f041a3834528093e1632c84df0cae194c91883eb22c20d1c6a543eb868a0a741fb403b807616cc1f593289efb1b6c36e801e97cb15cc44c48f38da61b5400f436586ca2d821f5c03b0912123452a83eb11e62f9273bce771efe2c9273bcf7f20222c426d7c3ef05e611aa5f2c6c30f964c025dbc31d08dd2956483810291e71f741f5c03b0b660fac994476b864a23ca1f5c03b091216cc01183eb0ed6240c33780bf26b51dae1f5803b2716125c3b588e7120e295425386d1094a1b6c36e801f176e1f3c9bd9440976f241c3619213202929563b583eb00761b4424b84a70f8e1f849fd84a3090e00949c5926d0dba23fc4738bc726f206347d0494191ce3b5a3b5c03b091216cc33783eb091a040c9f780bf2716129c4a080231f0a06140398a550d8600945db822d1b5e1daa5dbcbb712aa09da5dbc6d3003e0c644794941a71600ec1f58489094e16cc33780231f0a061405f8a55092e23fe47f88cb0f8e1f841ce93fa91ff254c369846f063a007a479c3a508d11daea158db9285109be18c846904de0c1a268cb1b041e2c1a1f5d3cd00750c56208829906290f8e1078b14826f15942b988d4820716cc05f8e771476007a01dc5ad0e6a242c01d938b07d62edc0818bd50cce4e3c5f283e31ace137c2f28e5f026e3df21f1c76b1cbd040e5db83eb020616b439a890b0d86396c65c866f07c6134449588f31282352c98993008cc71dac47744d18e6a242c2d68103176e0fac72d866f07c6198c98986c309a24c02331ce5b0d86198c47f4bb787d6040c2d6873512164e2c4998bb7271e51441a2923e976f242c72d80bf0d861f7447f83451d9a0fbc15181ff003a15bc2b987a5260123fe72d8cb90d8628c48f88cb90f7e23fa570cebf1621198e3e2907c87d7040c2d6873512160fac3318bd50cce19ac932944d17ca05941f282d70fba144439a8ae10e8e50fca104ae18fba144404b93991d3e1dac5db466387d6040c2d6873512164e2c75e8663083e1074495807911e614dc9b4466389a20fac9c587351d7a16b4570866319724eb45dbc73f2889198e9c587351d7a040c2d6890b0ad620243e583e111dd0fae08185ad0e6a242c9c58a1512660fac5ea9265012e0264150939919e90fae268938b0e6a242c50a81030b5a2b843318cb90cde511439f83eb1025198e485866307e21f2c1a3944495c31f5c08144d18fba040e268938b0e6a040c5db8ebd0b5a2b8275ec90b0bda198c4ef4ae19d7a23ac4048cb915c12026475890b0cc6202275ed3ad0a6e4eb433186c312164f241fb82a1082601e2268c1030e6a242c9c584d1142b0d1475e44d189be16b439a890b27161344475936707e1134650a84d109be2edc08185ad0d864d946b393f90bc9501650d8e1f9996))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2430590bd122e1014a3688831c56060ca37cc1328d151b685a87870472060aa25ca9f15a61b0c31d86e1158a24ec4348ad992a6164c30d944b0e2a210c9c74ac5926e06ac3c3878504720cd62ad90f084db032444f87a71ca609b419a8b6b16222b1456c946d12062ecaa36cb7f16e624e44418cc314d62a9c56d895728a2513c57d936916c2184474791d51b771a346dd53698b4e189c9b454518f4e125c6f9803a95b32c445b98b6b1ca62a3456c4e558596395256ccb4716fe29ac5538adb06924c8c8988b6115b62a9c535893911062b62898c60b12e61a2474783d92476245a56cc6d128a12b1619a8b7301922dac1368e53151a2dfc58887a715b21b0c2d38615158a4ca430084bf0bc2179c09080470d464cfa4f0c93713c12b663618ad9072e42c457d4ad9968e367c4ab86c314d62a9c56d889f0c762b64658945116c21b24883808d040e08dc4e19130a8a3254c2c9895728a2186c40b921d0e29441e364910695b3255c56c5469802208dc25d8788a647127441a875e95b32d1c5358aa715b624dc991433584da03243d38335161e2da4a34946d14ce2a8c56b83490f322b647028d9b041a14bc0c0896713a224e449e887d1fe61022a34cb690f4e18eca34946d951a2de2a35c03b20a151a63618a6715462b5c3cc8ad91c0a366c16186730a5e06040328d7b13fa51745f891e90d922d7ca33c61b0b26254c38a545d8aae427a19ac26d01921e9c43c833528ba24e45468abb1496519458b489ba3ba23b4473889aa8cb1e6456c8e051b36310c6cf9121058614bc0c0901ea8bb394ca2e545f8a4e11fc25d84fd13aa27aaa2eca8d2242310c61b8879223e24e4a2f81ab0ab608e4020808d1c562774609843728c6517447054638ab6518624084baa8bf2b9c19b839d23b9517619983cf157211fc5f54335951a0324586887904da394c3d3863b13c20d2419a52e792a60f1e0eb92e6866b2d0c5b88a9f15a6298c43c8e531272310c43d90b52242156c3b381ab21d638ac4708c1328ba0cd41e3918521e1517600784baa8b3105449a4a1d872625fc50e883b00be48dc197810ea64f164c981c61b0e2909b6546826c879b310c2ad8d8115aa368c89081ab05da407c0468b871aed09b606487a704da2acc5738b7916e22dfc58b936f165624e488f82392606310a136c0c91ca61e9c13683cd16d62dcc5929327162150164f1849ea64f083c1c985bf235220d441b881714d62a9c56d889f13c221a4440944b16c23bdc826897b00ca25dc6cc86c91386280c4b783110afe09a43798611009d278649c94050f090f3672983cd0b6e394c31d887928b24c9c3cc8c371c0a366c5f8852f058606040f589e113ce27cc032807f213d516643c8ad3153e2c345908939188621ec981d1210ab606ac4ae89da84db394c1368adb154e29ac5b58b73164a2c445a383932352083c40b8837106a4c9c76785bf09364c0c5b094518c76512c4349322a607182c3448ef7217a25ec4bb89bd12be0a5c981544b92a6164c30d86d122924f369c78714a64724e43c290b51276156c0d5910721e14136440904c84db394c13683cd961e2c8c9918b6884db4f3448588791ca609b441093270f3238146cd87f309a24dfc1e685bb182109b6590826d1666254c2c9861b0da2456c38a53cd9ca621e4a25811d04da1e646cd882126fe0fe43f9833f08724f32136c87914c62c345ae930912721b2443d826d2241512e2d6861b0da250d42fe542d841e1e62a02c4b923cf1b0c562c6152675226e702940517e109b648989171c0a209c5698ac51641032613689031216241c47388e30ed2032459d87d30fb6228c594839d1136479c5c28b7d1702206c5a5897316ca0e7430d926f0da232fc99d922b25ab0484942c4bf009503263ed876904da238c473890312161f4c4839451073a226c06491e7a4624142064c26d1206242c3e9890728a21e9c473839d27a64d2c9808431035631a41c2810d046a50b421991a101922de45b9881b23cd0326854843303562b343c3878b154e29ac5bf8b4711b62374396872f0ece10348f38831019146865ba8d8116f542e69548386985b0e5c57d489b80ee4a123b9cb3510f22cda1f0c0f923a109b63ed876904da0f8442287390efe1f4ca25845f154a3a7c409850b0a224cd444d8a75043e025c1a18eb688bf10941148a7509e90f8613683e1066e0e74212836f0ee608a453a893287c31f6c3e983e104da1e9c22f881719161aac616894b26021b0c9e99429023a2cd4395945888bf30b44a5934b260210c436190b9126610a4213845f2342047456892d514120d0475b50b9a6021b0c9a581ab27a619cc53a86a5056a50ac9d59429023a294c5478ac3166a2c645828b310e56461c85c90bd285a1e1485a887b1572060c2cd84771a7551662d6866709e61fc2a29c6930d2235ea3b6c67103163d12136c7db0fa609b41f08b3b11461db4594544f8c5e2e4a136c7db04d93c0e11387391e061dfa136c76d04d9505e0898046a3cf10348548915122622a452684030a561b948f389ff140225fc51b8bc28edb0e743b653c58ee6211c8b64b938b4e2e4a136c3e10fa6514c39c87db270e09b4a0b811c84db1f6ca158769166a21bc49c86c328b1093e136944f049e4f12a2dc60709b3136430054598e7251625ecd1c31806205c5ec54598b5a) (ReplayFast.packedGroup 6 0x23245b48a8d16f22d145338aa315ae227c45a8b5f27ae182c7478973127224f484d8835106e0bc48ea48b592a646c49328817118a22d449e89151dc235ba932c9530b2646c436a86d3127202b443493d891932a34464520da48e20fc4838932a2c7047459950b18036458a764c65f07e9303e2c78548943b3d3449948c980c60324136889f1192298c5698a9f16862dc450e8b5d2612182c7478973122e24e466186ed058e220c29691d4866b241c19a48c980c609b444f87a71192292c5438abb160e2c5c50e8b0b0c163a3c6a089731b3e330c41b91d4943b164c8a2893910d21b44a2548c980c642c48f090b100c609b44648a1d169929fe6a089571fee330c7f9893c943b2d0452b8a930e46241c44f893910d222046a0945112ae24f42189223165a287403a80771082142c2c792fb0a9217b447587450ce62a0448b8167241928765498a57168224e44408d4112ae24f49118b2d0862220c434924b040e2c6c6ec8ef7102e475467a8611054e413c5784a1993fe15fa464d0b10e46018c1368907113e1e9c49c88691102220ca288ac5143a232403a80770a3e2104285858f25f6152447586730cb228645b3860b0dde1bb46cc8bac943324f42188723158a30dc4ab8a19122e44c41fc83f11662100c7f948c9927a10c439194510f4e4aac36d86dd181e2324595933d1bb2492c153881719e9232636e86db181e0c74218926d073a0cdca3c902518d211ac02a85f3119213a250ec7a70192018c858893d08621c8ca28893910d209b44838a1d00ea01dc28f88410a16163c97d854911d223ac3a387450ce619c41168ec914fe2f54066937926793b263918c37158a24e44408a19122e44c41fc8b1f146a03341ba4a1d8f4e032403190b10e4630dc56289391106220449e843104da241c3f3889f25562d9c30585ad279a2cac99e93dd1bb2456440b85310936198c50e9265033e3b229e6c5ad0862241c936839d066e232c8128c69035e3ad44f6866aa55724f42188723158a30dc6a08957143244c458f820716623fcc3498f62a3c3501c563860b159d4766936846ca1631b44858510782be4ff2103d26d120e0ce41038ba8a163043c136433587e2081e1f7815f2729018e546806283070ad441d40c1818204b2031c1830d8609b444f87a700c62b5c5518a67161e2d145bc833516be4f5c4b986c70d92182c48b8835106e441c10390d7072e42c457c50d7a1ae24ec17182ed04c1081e103875d0ba217240be8daaa20f2a8c56b897f220e29f28d8c593228a254ca258869117e2224445893b015a10c40e8846f23d61c6a8a2c84100764782031c18304da227c3d3806314962a1c55d8b07162e0cd458586c70d92182c3448d4112e6367c41b8ba112fe45145e18cbf93fe46c219ac6c3021d06a619a893a821f164c30d8cbf02464baca37884311824f32031c1a903061c8c361826d113e1e9ca288063072e40dc08790b11601043ea3a8957021e02ac053946ca06f1b0c81b410f9a821c8c5628c370d86043c8a2c6c70d92182c344897f228a245c883c9ff23b1043e8588af480c71e9ca3a8723158a30dc3f3889f25562b9c5a68b670d8e1b243059107174225fc715805f00c6261c10682c112d6304c3b1826904c251a424d804f046a43ac50e810f1656036c19b839d0b960e243739471821a04b2955d47112ae35043d394750e462b1461b86c325562d0436386c9174225fc5e189ff0d1e15fc48b817b0dea182430890b715e14aae4ab87a728ea1c8c56286c30c76441c19a893b196221a48788a1903362c7ca3c933b09c24aaaa3cc39d066e130c25f92a915a24d12955c39d066e16b478d92ab25524d1455ac745156951be2d6933b0c02130c25f812127ee1cd2883d4750e462b1461b86c70d92441ca378e2aa8e302ac0538ac728db2b3c30586890de906a6064859303061c8c361826d28a206a48f0947128d951de0e88db0a8eb08e44419216a8e714cc3af546d8b264784a3654718b2651c41cb938b156d51c63d390db04064cc2a36c7a70dc21b0c31d8335127621a4a25c59312a64f1c4219148a78f01e40ea93c6a87f49b419b843919020fbc9cac2a100f148e640b8760a3c32104285869d0a91350641a91e1246506a63d384d90f4e06a2562c04300821e220d4c63b0dc20cd40d44a198e464c8c4ab8c37041e374c3b18bc31af625dc24d89eb28d2415c6a0895e866b1c8c6cf89370356485c3c280410669136655f839320ed060e36180c904da241c5b48b0d03061d3c2d68ac51666047419b8eb71ef61d1450c812109b24aaa562c83f120e2b14150841d177217c450c8747068a28549bd939507ea06dc00e4ac5920e29d4932474f920e1a7c4a3861c83072dc40c1874f0e42288e483943e8e9f2d0c54f8ad314c61f9c44f87a7158a2d7498486c70d92182c4b98917058e48e4441808d1c562e845118c13107251a4298874ea4732a7c5698a63216a1e1c11c926b22062bda562c63b0f4e2b4c54f86e1158a06a256cc50b0a9106a649d88690d862b620c1cb7116862a7c5698a630f4e2c840c188db0e5a1cbc6e981a916ba4c243058973217a245c2e4895f080a48e20d4c8dd0e421b0c0d4895d23de2cca6e9c4071ba506a6483893b035221a45998953067e10e462582a1278e075497d418396862a7c5698a6328962d749848ef70d8e)) (q (ReplayFast.packedGroup 6 0x109c49a4feb803e43ba79dd01911c13c6e010810480171f840054ec9874a3af66b78ad1283d3846598832b163d37be4b489f128c5370e3b18531107536ae41b8761058624526b7c3411bdd354e1ab93769a7b0cfc21c924b0669337e1aa85cc994b29e4911432186420ec4210895308d528d62e885c901d236aa031c84300c5081e36386c91fee081a4fac2ed0ab606ac87849e19226470ca1248f3a1aa35ea464c74726f6232400e48cb920e00943a2929e9193222c9fb48bd92a6316a45ac217053e0b7244dc3bd03ae11ca3a7c7450a262aa220bc34717aa3cec00d4163832a0dda087c3391fd601e2031c41706420a8411182dc80172a34005810f00161d3c59d8b850192018c46288c1102e2dbc4218bf702c62d9408e897309b22d2a0b1cb1516ee07540b184231b61081e7f982068e9f002c0878063116a2fda031ca8d0016018c087c10f263d060e3398e04821f03245b78b8516fa208458a8b770f4e043c0b1cdd91651043e3618b7716fa21e41ce889a80c7002c031803b021e058c08e8b3b194a060c2d688c30cc628ca0c1c9070305198e2d6890702ce0d1c5ea8c8f07ee1b74153801a84db1d1c1a28d5282d33664378416380c6002c0878b29162a24f40b1895d1675058e2c99145249624e449e8869086219b4a258ebd066a0c744799398821f241c01d86c3021e047459d85ad118605a413681631466060e2f68a150a16492a0b1c34717a9018e01d806313c2513c9b4816303050f7e0328bc314062e842bf8dc2830749b449e8431066e0e747d288cb06e207640d7933f0136060a0b1c5a7120e1b0c30a88c30bce03e47bd873480c7002c5c280c900762dbc5bb8b150f4e2d2c0b1806316760f7c66189570e462d949918ae3155e29cc911893c87bf002c5bb80c916de2c545c28b4b0e46058c5b289570076018c59d87a726462b8c5578a730d8e1b2410386c715c62abc5399222840f33445d08ff71785018e4838339081e0f7c652820717520fbc285806302ca0a9c3a2937b003d0f7e48386c30b5a230c0b4826d040e2ea4285806284db10ec21e915e82d322242c484c31e35058e2c9895302c61b54369915f11164f620b1c593228a49b44a993c728960c8c444888b28ee457a087c6d1021d018e2f681671465002e064826d00c6058c0058817107e210c5fb8b7109b22c848e188b51665002e0b180c904da018c4f0890700161a943a78a1d241a458a005c03b0192058c031826d117a002c08e8b3302d203240b1800b04da018c45e811d166600ec4f089070d860f7c434893b0862198c91892668017058c064826d00c622f45ae8b7100762da454f8ad314c62784a278f5f11923a3c661893d0862081c59983d90ce61a348e8922300164cfc15a822c9193278493685a70d86185482885e7246203e419188c30e6a0a7c9a848c38e8a144ca1e416384da018c0b186a5107e51aa0c1c2570715058e136806302c6210c46088c317ee48c40c184d9023a232445a8b349193136408e88170e4622d458c91a9160922d6483815f082638f226cd2310b4e337c08093708307189c38f818d225d058e45a80c904da018c4f0803b117a060c0b1811d02d22cd20b1cb7916be299c5518ad70076513c57c8611127221a4747893d0862081c59a83d9066e0e74936867311963e947d0816283071e9c064889f04da018c4f088b5007622f40c18b171616136408e816916090f8621c83e082d324e4434816889b32aec5438a4b289e2bac3088e8f1a82367c66191d5056a337c03c41838f4e032444f826d00c6278445a803b117a060c26c48bf942e2c6226cc11d113e278426c8939127a21a421888c902d24dfc58c933d072651d43918ac5186e35044ab8a351dee04944bd88bf12ed05a64f0816920a1232658f8b31041e0e4c925833502d20ca45eb91d0830700eca27926d0e461f9c3d38c37158a51d4661893d0862081c4648ae716ce2cf45808cc5066e0e74005861113ea232c7d28203038201e460089890305232649e8431040e330c6a08957119228d4a038a7f8c222ada51ac9571a82330c53f8aef0c223a3c8ea48c98862081c5678b311fe605bc1ce800b00f234f4165821d177228d245fc9c312de013c70848bd80764da245ac26d00c627842d389070d86185445a88432462161444b85e4916b1e9c064826d00c627844648b0f0d8622d430a8b5f0d921b1c5bc85a7007622f459a811d1fee513c7ac85e115f201e43398397056a244c41a8a7d21ae080c00548bd80761b0c30a89e10b4e0f7c92588bd117e222444580ad1a6218024f0c8410a16163c25786a30a91232613680630d86241c46488432462161444b872328a24742464c03b019209b403186c3116a1e9c4648b171616185436486c715762a1c52585a71a82367c5d0808d13ba27845828ff717863d6415a807893c30f141ef8869086e24ea464c03b0e46032413680630d8622d43d388c913c21c8c5628c37127635bc08e933d09b22c6459889571dee1b248264d6f927621a43618163246242042d386150bce479c07c92849193492c1ef8869127610c41f0c33f06690f7e92586c3120e35bc0b4926706460a84840936a82d3492c48392311192198c19183de82c7241c6b187ff07c247440b181689adf45e419c90511193241c91882a11d92203a45ac69b2681018e13680c900c6) (ReplayFast.packedGroup 6 0x10a4285866f27de37340a14115877a1aa453a8bab063e22d450d81150286051406681cd191e4132042c0c900161f942328085102e014c3118ca2810b354c23280c900161f940d4913100a604944818623010a30343b7841519b6439425c86c326b13036437872304b21e9c33986a50d5229d415a90370c1642a45628cd5181a15dc2ca88b10dda152c1708ea2a06f2d1c81b8ebe810b2d840428ebe9aa7188c00581a91206354c20a8bab0852019c354850b0076152426a858127b623a49f34d538192002c3f281a922620ef402989031aa642044258a6d03a6051c0a280fd030e323c2d690b78b2a19bc6368d67241142066a9876f0351354e064800b0fca06a453a884d063e22d4064800b0fca014c2d68de1023642dc0e68d5298eb16b466d8c0d097216542b285fc88cb188c00580c90fca06a41db846516f62eb663a8ebe88cb0ef44818bad082a2eac03386a90a1600ec2a484e10b024f6c474892b27de11947894bad8c462eb48988723077a014c3d39081109629b40e98147030e51443c284b909d2323c2ca508192061e9c01d89330e461aa453a831f242e1e1411a84b904f613a451e8cdd0b2a159c4074bad8c46220c440886922622d8c5938aab14de2b7c39183bd00a61e9c5d6876f102e29b40b781d3028e035c07e8b490c161d8410890c524661b2424e91d4975b2aac56f86730d4a29d45a4884d2102182c01d8bad0b5a230c08a8026975b050c0a280d70382174437786f5093a1b245d65131877a014c34f894b03ae18d469693ad0da61b5497a8a5ca197237c2e54f0f8d5224aa6ebc5a71c69328e43787a7115215dc606c7a70e4621bca288c0c941f29b449943b78352240c064800b0fca0edc2128bd512663c3c1d884251bae0ec410c8ca30b6616d437d43b7801606a448180c90fca10941db8a0f12663c3e74c86f7044601e429d923f2601375e1b788ed021f10941b783770676043a651d363021f240c2128933109629b4426810f01ea4fbc28986fa821f057c787810e97ab0ec421286a514ea1aac11193bc876f10944818a0f066e0eda507c6a914ea0f861119330876f24cc1db80fb14d90b9611186f6840f477c91841a9835203241728b5d00161f941038b210b5a2dc45b68b6910de2a7c5698a6304b21e9c11f8ef71272461c49d86c30d9210c413b8c97285e0e941f08bd516d509de046906113865152103c5ad01920b940058b6d16d221bc0d487e5127224ec3618431215e081c30a8a0e840f2db44378b7112722d7454f8ad314c625545a1930912e6245c7b4883310620fe4483820704ee2ccc75a8dd685cb002c0d4895501924d4c3f290cb05c928165b386111601198e5af861115f10b963d38a050cc60b949628fc310562c8c1d28ca285cb0b94391886f1f862d9c5808b2b0d8e1b241ca8611223e336c5738ab304b224ec17692ab1c5625bc60980510976518c097847711c20d543b150cb8192002c3f2935303522554502866321964b141de8fc31056328c591504d86ae02b2651cca30db61b7448a893d015a0fe421893de8cc71e9c5b18b272262413433151318b5a188c02990b7023637840d986db0c060d5c00d84bf003a012a331cb750e462e0c5558a6f15be16b46a0945121aa3bdc49c9301127a330c7f98869118610c43318b38940b16b41d88a05226246bc8f792c599962de28f7c6151056386433985e50bc2245408084af094a0fe403c93b727c546be8988ccb24cd44c63d38adf14de2aac5c18b7516c61c8c8988afd0c2235047478dab1b3e330c1ef4f53866e3d4a898cb750e462aac5378adf06923504a28913125ba2d22502c7a72196413450282e596f22d7c41586c70d923864372868d0d1e22cc454891505ca0afc53e4a05876221bc66a8235066e2812826cadf14de2aac5c18b7516c62bf439186c70d9218446a08dab1b3e25fc4ff8d7b0afe1a3c8d74f53a5ba4b849749324835306a4064800b0fca186c3688b6916da21bc49d8431141f4cec25f83a507c32b446b794448353002c06487e503522dd45bc882b07c21b445078b2319472de45ba8913238624e4872893d0ce62cd443487ff0862198a507cb7916ea0ec48f7891321ca24f4339890708623de46b38f5287c32de45ba882b14ce2a8c56b87a71226245433983f919464f4c507890716463de48e1850b07c22cd2651c181115622a449d82bf192e14ac6514a0f96f22dd441587a7149a186c3618aa315ae1b8431d8877209906a600581a9170621bc5078938a55710c411a810d00654a7e12192c4941f002c0d48b8319b612e494f4697941e1a5a94fc6c3253d46ee49d88e105da079c8dd529f8c364cea8f7d41b26d106a600580c90fca06a43919451260224f421883a51ea716b4368861b11864cec5688d6f0095198e136866328892f5699488c283531b0c0058fc3155629bc56f86e10f4e18eca328b7b1b3e241c0d48881126e4a7c59390f1034a33dc2d68b3923de0cfc21c8bd51ea54a7e7e188810d862aac56f86e10c76186c826d0f103364132942c2a90401499e5ba8b6916f22d149eb8e18a4cb1d1c100525199962e0a911c18d031e0dc2906c69d0b1a1c528f3c0bd01d946c682b92e5177545e625c8cd6a2c70d141fa5145886224fa7fac1bf1fe943be17e83f09dc30c744458ee0a09b51e499d47018e02075c928501990ae))) (q (q (ReplayFast.packedGroup 6 0xec00583b7035203243f286a914ea1aac0858bab063e22d42d688c3146616b41a1812128b6196406a40e389a606a202fc00b01921e9c31d8275102e017c5518b7501c6394c9e98b730ebe22a44558a491b7224ec2948553192e427c4ea87ee81c71e9c1db805f1646021457c800b01921f940d4827509ca240c26980e3168a169c13782e792721b0c335861511ed09be0d4805f001609d43d380c90fca0edc04284e516462be426980e3168a169c536890310d218542f2881d032606346b18f930cde1b0c36e8803127a02b4218826e81c72d7c536839516ea299c5518ad71206039c0368a1f166a29a40af8e3c80bf1e9c064800b0fca06a41db808504ea139440b890304b218ec2f893d30ece198c1e6805f0b6e169c34b854f181a018457d923319b60e540e280e30c2211dc099849f00a225c44f3405fa7a61c8c12c86970a9e017c45482e70d161b9480743cd8f4e4f4c3b38903079a28ac2d392ed09be23de40e85e48cc71e9c00580c903520edc04287e504ea13942f893d30ece205c12c86e111ee153e3318061180222ac4548cdb19aa0824170854f0afa27fc4d7823c91ef240c1e6894b0c4e44bc9b4806b28751d9e391890313c517c63d380c900161f940d483b704ea205c12c8a6d02de1d9c2f8869790de1c8c3318c37180222ac4548ac519aa084417090610d9224e22f8c697001603243f2825903520edc0428275102e29b40b787670e461e9c27294512466414440b8afd0ec208441ca8aab14de2b7c536816f121e2d242f8849d0ba60f144bd8c9313a6102a34bc00b01921f9412c81a9076e021413a881714da05bc3b387a70dc21a5c331c86f186e300491990a91152336c10885290cc51a5e3708723121e1e9c31d8adf14de2aac57e9451180248cc9b482111692183c24e85d300ca1a5c85e47678e461e9c593910f157e293c2698b1f0ec222ac83f8cd5057a04e49f546638a9e4412272c81704b218ec33986a514ea1a7c15a884d1ca60b9c3318b2285cf4f4c27283cd05ce2d045788a93158e295c5a38b9d072a2cb46c88579187e331484c8d87178513969e98b27157e2c7c5928d8b163623dc6d18a491156336c9809121230e427c64b89d50ecd09d604283b70352240c064800b0f4e18ec01d82751ca64f4c2728a1b1546299c5ba8b2316e620646c888a9176224e460685290aa208242cb8a4911c2427c23c832f1f79286e9e989031436278c5158ad923a220749a48d6295b34f4c56c8819149222a427985770a924cd256cccd5158a4f4c61b8afb16c22d1c1ca82e701ce01b49e990a921ca4d2c8c386e50d920bb4a089102945741441e64a1b929634da1e6d3d3079a2d224f1cb27164a20643b08203181a23a447685b30b6a2fcc66a8a2b050e2fa2272c00b04ea4f4c0648e53010a0edc0d487e50f4e19cc35286a914ea1a7c2728b7514362dca272d3d304b213942f889e305ce2d045498ac7168e2cb440c832b1b22304461f88a90af211ec66285292809278e55f8a8b19b6278c66a44e5a7a6491c2728b9d079a0b9e61b90a9158a336c66a8ad915ea2bec30588191b222fcc75f9121217a04e424d82e723f10f3656f8a6f15562bf45bd8395079a24e256cc39501ce377c03690eb21ca27aca31476f8c22183c5a044e5964e1dbc59242758192002c3f282590352021413a83b716462be41ca866316ea299c5518ad70076240c8288b4501ce01b42728b5f143e4c4459a4a1f872a0cac77890951b0e461c8e58dc905864302331caf9072a299c5518ad70ce61a9453a869f168a0ad45af866301ce377c03685d121d6415c24e896d1af601440e2813293c7287c49c427584ea135601d81a91206002c2d688c3266a142c56c8e1709aa138447593f28be32b7c5378aab164e2bf45b18b4916720e5430780e70656238479d835d0b361674104821107fa257c2e989770d0e1742272c94b18690a6e1508bb90be109ee66e85950ace202a13ac1a914ea1a7c35486a50ce61c8c01d8085076e240c064800b0fca1e9c2d688c317560c7c13a860909ca0a6c43785f11272335411a886f2152336c3918ac504b2287c4f18203074a09ea4f1ccdb0ab621bc8548cd50e462b1461b8c010ec620b423b84bb13d627c44f1849f217a256c11d893b035625a250fc55b163e2c6436490950cab37bc8dd45f1863e22d41508b9d0be20b7450f8a2b04060e546ef84db91be372214dcb27169242f45d6427583521aa45d580c900161f9453a831f116a00ec2d688c30d4a0edc04286ab02161a7c48184db0db6196432a86dd0b2a4f6c4758d4b01aa006c2fd829b04ea13a226dc1a90d522eac064800b0fca29d418f88b5007616b4461869f0d4a19cc3918085076e1e9c39a80b5175a31d426d85fc9b172c7c3088aec99472c641ca8aee8be30a842f84bad95be2aac5938afd16c62d241ca861101ce377c46f8f3b0ba2080c2e982dd1b0e0a8459c411594ea249418f846a810b02146a98b7d16ee188c5d640858192002c3f281a9010a04545b993d316ea0ef448185ad1436303453a8929124a0c7c9e4846a943716b44818a1b181b29246dc84f31b15286e3548a7517561dbe18f80d108cb080c75982dc822b188c89883bd00a6240c2d68115109629b435581d3028e051407e8187191e42da08ac5ad077a014c481803b118604543b784151756) (ReplayFast.packedGroup 6 0x1a2c2e551d181d2172a8dfc82f042230024bac87f12e945962069164882f242c20b41158d3e04528ddc6dd272d45de3708082925324a479a50d38fa6434a88bc42322ed29562898a549fbf240488b479786861e5a640c419190135564a392ef18c6495254ac94b152a35545d543d99fbe0f62071c82f01c50f7e7ef83de95933eac564441782ce105a750cfab1d4104564a281148e031c143804a1f873a287a6d7c43b1b5d46e619c91f4a35f16949ba51918b4a4df28c6c01f231924a6494927ca2ef01cc8df51518f56367a770c33922a12b761a48adc84771cbc11d47078e0e3b822a7c4410a9d0ede32b83b6a2631eb4a3a46539216194a883c099286144162ef943aa20706fc9c950ed868a4d3a86ec4c3256121ee395887aa1870e8493750b78f6a4bda06fc90701bd3d564a98f549d1309547444f538b4a3d4a32dc9010cb5136603984d894ab1d1452a50a192124f3a102c72f0409427e4749212a1032424a1f507f90ae4e72835c32b27d11876480861c9b831d0c6e050678b4a4b2a826c3a525e9367630f8d9ca06f151c91250198e7a419a807c9012371401e1c9906a99030cdc6404a4588b2291273cc7471cf13ef64a4901891971cf446549af920626ba4a0c43f1281148e291945c942b242450a49df9212277a7c3c39d26c53c3e19d92868297027c0a54bbd8a46427a52cc94b177912262448a589e070b6c8764bcb877a2f2a439c845218508ee439823b0f0d137e41e84de9d4702e4a074c17982e25147514ec79ca6238275bc53b10c13ace310860125aa17f2751c24f185d305e1d48f37182d3a5611386f69bdf241c39c8e649baf08848bb4633874618ca6a9c20306ed31ee51d80b31025305e60b824f18f531164a88637200d305e60b8d3718892f3e5e78b669a6f0ed41df9342988b093c6224c178752093c60b4d1191b20be444e4c75819a061c0824bdd878623ea5d6c32911be2f741b84a698a8e14fc46c48ff9642206459247dd92061aa453a8f4d05b224b208aca750d561aa41d688ff17560c7c08a847308820762127c00b049e240c2d6945b0c4204844b885fd091e15a402583411d6e1d1c3ee4a33823a2cd23eec51700ea1aa46e68c6c849f093c3eb800a849f1f745d68b350016093c5348b22849f002c3f18bad16f22da43ee8b751056002c12785a70f4e28cc31693d310ba00eca2785e10bce015435180f9115215dc27484bf267e352a127cbad049e2c8c5d68b350fba002c534c7e31145093e0058bad0fba2dd41278b7321c62de440d8b4512e62d7a127c00b0fba093c5348a32975b002c3eb800b0fc61f745d6942b270e28ac7e19442986f21bc5c14c3590de2db2606c09d28052fa62a3886697ab169c34d86290bc11f6683c8c908ed30cec915424f8e72241c3ec876907460cdc73293c50b6a16cc3bf824f0442011c6024bad8b5a002c310945b0bfa2b660919478956b4fc46564a698fc6002a519c5ad0016241c50d4a2ba88e2ce23eec7dd0015287e19b92a92689286e1d18f7b066e3444477919d0e8a4fc24fac879168d278e16882d708dd274e2d386a51d2926be42c8f0e92e3199c8c8867091ef089416e465b94ea196c42693f480cf03a403348cb90b6087c3bf48c384521dfa3f2c227275d06260c480788edb14bca39476796421c8c59146978a261ffc3b688ca8cc70894844465987623c0a32ac72b1f0d17c61d8821906ed15e61d893a28a9f0e94969838489cb0c7c2344465a6e6119226fc73926f51356195915488cb358c9ab91d0879b0e4c76743b78cb24d92173c36516fd0a6e0ea871a82071d14289810284ef16cc55a41a981fa375a071c82d1af601b41af90570eba1732064c873114242845d0406781c2174a02fd3ef23a1002e0d480c900161f9412c87a700be2b4c54f8b6d16d221bc0338b5d01c6394c5b58c43159a3afc89091870d920bb432a410fa1ba24e2071c05f0192002c3f281a916de019c5ae8b6916da21bc54f8ad314c6240c12c87a71aa62bdc0718b21072a043c40b884b14da22ac2bc816f220e2ccc84a8ef104ee09be1fd82bd1c6d043e3d380c900161f940d4805f16da2dbc5b4886f00ce2d746a98f5f01c62c840878af7072a2a7c5698a6304b200ec7638b33065642547788d87230e09dc1fd905123962d0a087caf716420e5454f8ad314c6240c33986a50d5229d45a18bab056a2134073829b0ba22ccc84c918712762e1c7f940e397aa24e44818425126629b41d886c30ffe16b4087866b0432057437d40858c463782033cb6916da21bc54f8ad30f4e18ec37084d316d624e46218acd13ea448202fc0c900161f940d4805f1702019c071826f16fa2ddc481808484df2ddc4378929127610c41d2811481c7002c02f8b8100ce2df45bb81a9120603243f287a701c6021675f886f0d8616b4042866681c71aa453a8bab063e2df440c8b770e461d845be8b7710de1192042c4f31491019e02f8b7700162e0404283b7165206a448180e316ca09bc536884d0d56019c1e68b4b0b4e21bc48182e6879b21bc39183cd16763f3c2cd859d12721b0c3ff859709a909d6391827489ab2b8c5578a730d861b1c36486670cd614440ac815d22be28cc16f81db17450f360af8c7f27f509be0d48903007609bc2d386a523a23b1c99a850b27dd09d660085d30ebd09be26a808500be)) (q (ReplayFast.packedGroup 6 0xf8408d8053077a050c07f80d71a5a4c1c7d7856f0aca1f6c3f087cf0fc6002c274849726a63a945e7860b0b9a16645ad8b5316a23f0c5ab530780a60ef408d8d09039a4a7ca469306a53f086494f801ca60f014c1de811b02860126078804920d10f8602983bd0236050c07880ff29224c1c37d8d09039a0f8425e948d86ae007a1f0c053077a046c0a180f101fe524498386fb084a34b4a4683e100f1523625184ed09d21f842c08cdd23f214fca4654938a8e1aeaa48c3bd01f6523e0e98f12a91b24cc47188e50929522e2c684e91a8e1c5a983c21906761094983548989ca01e2a43c4c50b0213aaa42c09f01360c64141808f08d14b7e93692df00f1520e74e824d17a152061ca832f01b20d7aa3fc79904122b543928e051b361db41a8840711c225dc60d86949c7f1cdc71f547d8ace15cc38e547b884a251449654778d663d32a3acb2f23862c72704cb3b1c122ca2a39c94720e151be39b88ee826b04d4302546d85261fda7a7c8431e9e2342a35c2d505b611baa34c2290ef5501652e8069280951960aa940ea8bb26f4149545b904e20a44bb4a31803e006c00e8a30a34b20c48d24e0782ca381aa2ac7370f7a1e72a29c4970ba11dbe3b78af10c162bd2a28cb3916662cf4a128e18a89f05540ef83daa2cb1034a299164a8972dfc5c187af2671511e9a68912a88b05541ed54438e8632b2a1fc2cb055950ee12692daa7d3207c18688aaa2033dbc5c093e916d93dbe7b79101162950c6596860b1661405e39b9016a8372d7c3d78b62a80b3cf462490b0a8071cfc3e6902c831f11ac238924b24da0b6c0c7842ea2571f3c89553fb96c22d7458f90e716154f3e4f6846e862f4f3c338424385f60fba10bc3170fc2090c10b827ca7ef0eac02992f6a7eb2afc83b8aba9f6b0c6c7da53e98f722c4a9f3cb7122b22c5a916cf0324594f7e5b88cd916f1496e3ed925aa7b72de459191c316694f66112827ca79f15a42478e069a130ef46845111844244429e6cb83164e0ffc59c539da73a2cd20e1c1c320c12fe60f58bf917794f1e29785290dd94f165bf872516e14f062608494a77b2c945938ee316554ede3e7827ca75b0bcc05953a392fe40126e5c5771b95087e39e821f0ef54e7659183ff16f14e66236941d08e14e5e5b88b2b23522c5a9c9cb830f6a2dc2985d30b17054df640c88a89c4f0734713531396fa2dbc4108b84a39b492c1f7512b84961e8a5c9c34126250ace159936a8307060c89543bb8b4e4df2103c6310b4e473407f83bb040e18c41dd8b93007623ea9bed3ef0bc940b6449902ca56709341d692b2a51b4ca42479334985f4a34656448d8f8a30ba09dc73711d2131c310848d0c0623ec09d8054a6f7026c04a834724f935666ac801ca6f30b2415653778ade15cc3ce527da4fa0fda47ac2f905ea1e7a37fc6ff0e0623d29bac2fb05fe1e7a9b9c2a1108620329b8d31f0033254400c5369853a0fd29b2c4cb09294d8e99a808f17de1e7a20bd0ef082d4d661828898a6a3012402587a0a69f15b42b48dc0a693251403553458f421e741818898a6772d244368b46a66b1e84574879c84ef13042538276a65315b42b4879ca63f438c08a52eba5d62fdc407531b982e2c02988cb7516f64bee39587f2a58b3b7442f527b854e312a758c2d9046139b65998b3516723f0c59e418d831a11ca69bc73905423d144094c1795f22bf47e18af694771df416c87788ca7026c04e8652822b045460b86c31d62045460b86dd0db639b460391191a6e28ea8c6c0e706c141f618e843f24f528ee483918d087e2b4463294451b061d142898a3b17d239bc759c07500e6219a758cc07260127d64fa8b449b8b29ac5538adb178924a65318a9f15a62f12023c04b008e181a3efc3bf129e3ac208ac439022a1f7c19f83a9204a3b945688c9b121616b472f907d03f64b1412b8d8305ea0bec1f783f707f23ad4238894f179e3acc361938d26351f7e4a2892900d504561d48c9b024610e45688ee5067e409448585ad1b8a30cc6b78069283e143426486710cce057c08a86c10a7e150c2a3857504ee22544a783250fbe236297bc31b04920a0a914c73d245143be87783f4a5eb208459252e9824629728ddc917122a0b9c41093089b5b0d146d64dc5875a30cc8dd83ad18663712972c85f0ef14b2e27784ed0a7a1652963cc05011e3242703c6711c0e19aa6e2c6db0dba17cc0348dc4891b13b42468be2a3771b6c36e801d237530ce19f84431865345608d8d14a58b011c0248388a4f711c4235818f03b1489ea31878c9e673ccc72a4c2f929e30ba70bd27b1251331e28893610cdd28ee2d985131c2e489c51d93c1198d218e03a807310c54a1639c833904424a12958c073045229c2955c8511d514a1e3bf803b0ef549f68b082ac9dcb0cfc1c2420b92d635ec027820b04d126be77289af248d49be8a28386838b07143774dc5867e3712774cb2316423ba45954bdd8c721f8c5ee46538a26194a5f4cde917d148fe49e8939086221a41364d838e8a360a664cbf70cd9314639c8cc887730ee46284def9bde286a915c8e11ba22eb2912c953063a20f444588d0a4270eac9634d2f91460efc6974d198b263462904c3c10c722a828fcc5410b2947d64818a94a3df0c7c1128bca8abf157c2a888ae9e3b18d42c98f1c99cb163c67251d581d2) (q (ReplayFast.packedGroup 6 0x4a3e2a088609f0b10944a58cbb125a4a5c9168c6281271b6468f80929e871dbc26386090c0617f436181bd0dae3d0c00d928f1f091dbe3b793e49e8718242638f42a6531cdc3e09182a5830b641165183a6ee4cd25dfc8ed177d397672e8b508ff71cfc29d90730ff545065ae86c516a141ee7d58a62887b10f41f7489b9122224c00d409981e20262139c27308e5226603c86bb063e226a2f8c79f1d22226204cd1830f9e02642128097076241ec2a3929706ee0dc42f892df11d64b040c887a104d611ca83dc425076241ec65d88e311ce290c8a081051d32488c62d5183813210941d8833d0b6234a41b780f501960b645368bb500f2151c65d88e30f9e460c04f809b06324d8c2355183a1f24ddc5f2801b0f3e09ac7fa40998f9e02627b6c5b50df716cc04a40999292025c04c86fb066e10941d8891d1eda34a4477874127e24ae237dc3b111d223b42d891411a523a640824099923a249421283b10e7e29b404c80f5066e0dbc47782190b5e1bea72ec7b516ad06de0df8e5c81331cfc8168a6d084a0ec41bb83710be20ce419e86fb258202643d081cb04d606da04cc73f00364a348c14097876202648fe85450a76151ca4b8097084a4ca41b754cd90da2e02a65cb5116aa53260688b56812f02648fe85450a8e525c71c83b1012e091c10c87430402531c42e87fd0f9e1e7aa63c7c9064a09f2a4bc0f90b5617a204bc09923fa151429d8096a6a34aa494e53298432025e04a87410b524f0204ac095012d47f61d88fa524da525a04cc8eb06760cf43e79351094a1f3c19e833b11d64d4447694c701321f3c8fe8e3910ba0c9419e833b11d64d4447683b124da13049e0879d251a22dca6440998f9e47f419e833b11d64d4447388ed07622ecc2528e392652218416c8098a65323b447594c68133218418f827d049613049e0879d2652226204bc099012e006aa64c4730362063a8fed1fd067623b407c873f26a2129426093c10ff71fec3ce54c78a764f028fec73f0f9e53248fe94c6a99323b42d585a9265608649a854c7866e15e20dbc199036e11a2a61c535101552d6443807500ee210446985352969056648381590cdd52d6a5a94c3101d5316925843d08dd530e09f904a9dd7075c77540e38302038a775c6351a1118967758624a98309343e4904aa97f2d2c33f8b58911f223c446801aa97b164c38d54bb92962eac23654b9813e02744489248a96f13147c6504b8e7e412aa5ac73f12123532a0ec46d08e22604a0e54b396861ed45a454b185920c9a97fd3ef25fe19baa57c3a1204952b647285e10bca12bc0808078a957189c5c64d678c6a014c6b352c980464b227f1c209001a01b41ad817d1fc54b4e09f881497df50ec3cb824d0f1e2fbc0dd8389099a4b4aa3dc34306824b0202fd23100bd50de357892ea83f24e4178893c99430ef465053c78fb633a220fc9052566322c35a841f125d472639c8845120224ac3bc8cef8a8633ba8afc901125e1ad477f5107876a311a858c5450bc13fae30b84c70f962fb47d792ca9e7b2404a3d4ed390563aba504c42b125901a67698b42808f1ee4a16401f8d2200764138912803701a463980452162007c00e801b1412011c218895d220e3cf27aec901140d29761af835b02fa0b1c8e4404ba78e1722023c01f003600740238feb127a1b0c0258a5d0c361812034ca5d00d234ca793ccc31102156c3c54d33887234ca70fcc690239260e42287391eb901160228feb003e007400d941f0862011a056d09b038e1bba022c01d003e006c025804514ba01a430d860513061b0c60a80ad1c3e359e2c987e109dd352e19287e11d5531ce310801f003600740258a5d0c0a1b0c6039436946318b461347358d5e1872058c609003e007400d8a31004e1cd436180b0950316347ba4a31a2be182400e801f0036012c0228a5d1e4e31cc540860b1fd6260c39a87c70fa652a436180ad096e359c03a8d4b11ca28c449c54a98b2613a2639c609003a007c00d804b14ba31ca7c4c817246528c643488791a9a28c2793d15f0c12007400f801b0096011427785931fd6182c3088a811c063e2265bc0730542403a503c9491e4d011e00f801d003624f463586c3140e16b402343f38c3632da1f6c3f311ce0fb2a53cbb5020200a2a52c3372281528e2fd81bd2669528607285caa93f0cdc1da920318d252761298c2ea53f0154278501991be0e541ae47978f1e133412687c30e6e3a44a1d879726a20d0474d901925d14796212884f23c920e62b884ee81d716a425685e91e061dfa05dc7b90f31003e2cc921112261724163817d0a6235ec4b380651322279c512800f01d60d4c94f883911c1003e00780bb2366128294fc5c90a6242f494f8bbaa25f18a4897549b8d8a2d6a692c6211a4930663e28c18985f32b40658c2e9a8b2d445ad882116a923d647a8d44a93313047b8510b8ce6442a9b4c34526d1525e9f18078a31720b48c55495845201e2a48c24d182952364278e40838b19ec0e253079abe2d6c5b3867516994ace482892d125610746314839a0ba1cc441c529fa10a0cb441c873311c13aa639f87cd256508c61418281063e08c2696c73719a61e3c686c44117dd1f8e26084a709d50f8603c8c8b1d5103c6311811b077a014c0a18d0901e207341f087e3253e181425f87348fc70f8408d8d0c87c3) (ReplayFast.packedGroup 6 0x2e045b68b8b0f723a745894379920a1f744a58b6308720de253ac8df1097182c2e54379920a19cc46f83291b262ea4165814914ea2d5c362864a859f0ca41958b39082a10e45428d93029254bc4a58b63059e0de41648469204a3ad21bcc67314ea31f45ab8b490d8a339a167c32906562ce4a97894b16c62a140a484391b26241420a832f065a237c5558a6f12660b3c3f3884b14da34f450a82a702ae056c5ab809500361b1423a854b12be27dc328837909fd0b3e1678817050e0ca4a7c93d3262154be21c8905082a01aca95892c820b109442c8c8b044e0754a5d952508e5032e194836f05b22dec74c88610a82032ca77810481970ca401080cb258249c46248b75171608d46c04cbb884a0dbc3578c6305a2088c114821d08e6075c38586fd185e3b0a3eec425197624b40ca87dd19160b645368547179a40dc35d552d91b6244c2dd875eaa57151c236846b03220b5403c552991d60e240fd919caa4f03ec7c3552585ee4a22a91c0ff1f0d391e19c8e46a75303f435385e49f9b03fc9d44d179212397a31cc3c10c723eeca918b271f9a2f7419b811b20d240948ce844d1a2d548e4028fbb17ba0d2431c9522829f053c5e255238782311c08d8c9b22364d0aa90c08701122212a8fd2a708821e848c183831d4d54762118468a6c706fc9b1413b898e04ec6df85b11cd1545682f8b48912f169c91885e10bca4bb425788969be323ac6f89514aa37223c3d14e079216381a1e1c3c31cad39a67348ccea5970154965551988e611ac0d889eca3f70eb48fd5517849a1e8aa8ac7410e860252851c3f521de0ab242dd24518fa216c85155139646228c59a551196022d9c6a78b4caa1f2d745b0881916c554364518b30a48b241492253cb92124f2a921c4f92485542e3858f64aa131acc5d5535d863a4d72a83c01b022e11046cb550596a616645a2550396121664583550180ee01cc35d8fbca9ff027404d889ca2272c141958b0281ab035404a4a65a2262c820fec18b14ca0fc40fe82ac99df33bc4954e698c421f2c2638e690ae63e124fdc557052626f44fd808d0d9a148aa7ec1d712a611ca744c33720d2046c73f8e8899e316b4678507d813641f2955c7d3255553ee0d794cea9eb10e48124ee59dca2c0c08e8b0508720e3c1ca94f515d553e6a20838504a60ab2a7bcb1110422c32a79c4ad0efd53562a38f0329a93b96581839515d60e3c772895329e6228ca7a8b04a71718d438b4113867e11a49c5807305920fb41f7890b1cfe49dc089816aa7170cfc93f83849dcb2bac0eb8b03271653cc238846d05a649fca7988a31dca2c12a79c43911462c129c5caeb03ae4fb49c58f659eca318a9c5caeb03ae4bcca79801b0b1653dc2368431127a1b0c9c554f795d6075c97994f30036162c9f68f0329ee10c42248c570cd953de0cb8aeb03ae53dc23854f395d64fb40eb844129e611b4238819729ef0b4c21794f5867e40929f6c63527d93d962138f64a9e7075c22094bb0d66215449588e71cfd4bce18e92f2a9e3075c4a483b3084a316c239911706462ed463194d6a9df075c31a871e8f131cbc47081e70f1125663578958941f240450741c38dde070c37654d7884a524e4a58934a68b1f049a24f3d925e524c496484d885a535a1dcc945084a3a0479e8eff109a0ee2a76d45309d5049e4808126a59718843eb8ddb098e282c2b392ca9ed712ac03c418d884a2ed442b88c5031a3daaa75c73d045538a639b8e28a9d316c472f433d86760cf404a54e78ce6192aa72c0fb07420dc23f1c7370fc647e42b38ccea9c703d404a54e190b651a29dbd49506dd0c9e236847305ee0c9a1dcc195076a0ee47b5498397ce150c4c14347868e0252951c24d0f923a7493881bb17a24a8c3a1824d0f921e8c91a801b06364bdc9db84d71d62234a961c3ab25854eb646788d10b1612249d6880e91172224445801a81bf037c05f54df897e2e62a6ec5b128dd038e30780e7072a20bca6e85cd0e92237c07154dd81ce0e54036875d29020d8c0c09188a9b7239447494d9901a15b440945b18b6216bc04a5477874a326a905c9090886482a5d3cba724e13f7e7ef947722bd535e74c892c9c2f492c4a28e16a9ab0fc495b818b00f103de07b8094a9a7492c1f84d93882a364a9d1c6c9274525363ff894d012949469288b78a2db1cdc69f877b0a8a45b2a68d27f08e1533e91181d898ab16cc62a516392120aa48b15497910610cc49d429b92a60a6aa45ce9f20e6203a81cc72d20714f962d585a9012a23a49c4c4b324b54afe25284e6a5231d04266917d8bfa1b5c7c2c603294617f225bc7c1096d3d0e8b79290896f024c30484b725b12f8e3bd8779045212d403c4a1f82021ac42f244b78b5616a404a822122f9024e30484c70ede3d0c47485af0b6202547c280930f82088495f8a0b0ef60154434881709de15dc45c929711521eec575860f160d024e30484c70ede3d0c2d885af11d212dc3028d0f0d86024a25bcf430b5e16c404a8253096d17de4368afa896f3d0c2fb8609098e1dbc47485af0b6202545f187cf00aa23b40918a1f073a161c1c284e9096e351c9c4948aa52f2bf43078b489f0b16c42d780951f0a1f046df4f858b6216bc04a88e91f0a2f8e5f187a1048e01527c2c8e511da16c43e38b81252e3e145c2529796de16b45ac8b951695))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x466646d88df1e75446e25285e0a17f1d043a193f0a0cb45bc2f0502d91ca238c7e5c61521553de647288e3098e186c8be4f57845212c49cf4e178caa18f44894d7385320fb26b1c61f2085354607c93f29a5323c44ae491b8d12246a68ac7b526f92ad619e8ab49a0b23b497f4cff86823452663c16126f51ea63d491be867716c49fc433586760cd265dc5a7275132e619b94e498e7385c9a445af8b5e4a42629c6af28e5196e19f920a8b570cdca5743438cb63db20b5cc5301f104262d4816a81f30d04084409581f202520adc15b012905860b080948243048404a40ef81de0252079c0f30129059e0b3809482d716ac04a40cd819a0252084c343012902d605a80948047008c0844107804605aa010c021020d31b6010816a98ab2bc4579921116012f8e584867f160d2b4626186230c092a26307940a9447086c3ed827c93c3161c26184e68fc71f8c7a285a50c2a12cc7ac47e3907a211401387e310231bec5b347e3908a20f488c8b8516f24cb441e8845186e009c7a281d5169a2e0c3d78b5b15ce2acc53b816f102e10c43f18b010c1e332c36686cb115222ac1848c97174220445e1830d057a0afc58b89e116560e546b949e187625472408c5990cfa14a42e447e3908a3d140ea883d0c3e378408d90c324ee014c9c3478f81fa1ac43158cfe8df7526c9284697963a228c59745b58c722bf22a7c63722350f0e06b920e86f3048c6cb43358442080213bcf571eee02520aec6c516a5028e4088b44812311cca92846c804f009c39c8a2280bf03c455d40278e72009c2d38849066a017c042c9071aa238c404a4027804e211419a8849108e021404880a3170a2cec5948b4b15fe0ffc19580e706ba0e4458a8fcb1a5a1e5a051c845107a0cd40519387102e211419a815d04ee5094489427782ba028c08e41f98d12353a051c0270e72212419a87bf0146500c6398277049a153a048c085004e20f419a80911f764d1a051c9070a2222449698e90812302140138845108e21247e582590f061ce41e18277012240b42a780a2830b40b40514085804e21140ae83351092211c0428b19023a3f2c13b82590e7252e4126902d0a9e5012042c15d108a20f44788955004e0cd44248f45108e1ce40428b3d169a4e1c1958fcb0f1e334c8168571008a04545808d2d03960e9483291ca822b0eac5f7408582ba211419a881713c1009e422883d02ba0cd448388491e8a211c40b8027022a061459c8b27279a2d24a15832b2396021457e418582de205c0c293db06f22cac58f81f916310de6478876f0f5e27845598b67167a2d3461b90951de222a4580832b072a00048e583fb20c106160c28a33010b074c0298084830b06143d788f112aa205c61f843106f20ef408e935f27550de640b818f061246620c2c7af11e2255440b8c37270e22ac49d8309077a10c40c7411591e22554918811506f24e1c5bc8ccb030a42fa1bcc379166a2cc443787af115224e4372891286f3470c58f8b2303f32a2c5278abf0353332c3639095274504565c18b3923862c9a013c83d02ba0cd448388490e7206a45c081150b4e017c5068d51004d06a641e8335120e21247a2837903524c7c5bb93470b5a21bc49c893b077a1b0c2188ad1204a1a5c96881f9012906a691881a886f30de4422883d066a241c424931f16962e145bb934716522bfc2d6886f01ce24e449d8e090d8610c41c786971d790de6422883d02ba0cd448388491e8a48c41bc895516ee4d1c43789391276061636184311ac60e940c2941c86f3169c68240dfa71e241c06f415d90924e3c4838f450b5a3de436883790cd6144c0ae80948b67375ca71837086f31ce41a08cf0868f228c576405f8b4e241c28984ad00bd0cd61a38f45108e0cfc361815f120e24f491f843106f20cd40cb8cc6882f0644237437982be241c19f920b00363c1c222819707ee200c0ac8cb90df50d1e7a2815f068e277c8b181970cd214449274347920e3d140af8c55059e2124422894d068e025478181950b6a105a1a3c94d12164d8428886710316059c03c8a9d01290b3e1a28346820b075c9c540a38036224405140f58c36343a065c329059e2c9c694842506de0de407a894b09a6471ca6b88e505b2041406588610a8a400207ac2cf164e0de4194842506de080c69480d7170223745b18a89169229d433a8b57120624cc40b87e30ec22db411084f51916061c07a80270b6631b4733930e8fc72e043f18b6d17161ee404c8b128fc71e9c5c08221044e322c58980fb01ea1ecc02a80270fc62dd2544cb63059e2c9c212832906f234a40808a0f06de2a243d38cbb16ae1b146359301086237c49888c8b17c54c4619493109977283c48185a712660b646458eb7262210e49f74a89859e2c9c21283291a5204041bc836f040623745448b57120624cc40b8c8b0ec22db2544cb63059e2c9c212832906f234a40808a0f16f60dbc10188df11ba1b146358e4526022a2432887e90ec22db46458ffa951310c40a483d115122ce21bcc329059e2c9c212836f040634a44878b8111be23745558a6f0ce60de459c8333066232ec5b194f90d6e31f435293e301f24cfc15a822916ae2c4c0138b6d08ea1ee44af87610ec6288436285311f4620ea65dcd29084a0dbc4a58cbb0fb953e65a48329059e2c9c694867301ae2e0453a8b62a623) (ReplayFast.packedGroup 6 0x241c92f8a1b28552026483833f1b06169c4838d171c6225340b3865b0cde3e4c00d910310113ff63df8ffcaa7b126c3b1553b90da2922a9cc62b0b4a3a8a8fcc8ed0bc13a8e08d8ae5208a0d5c36b801a97ff1094048836e8faf03ac1148bff0bce0dc4256833c81d70dcc07583768ac703b40068ea289db12cc3eb862d09e213b42b191f881d723ac075833c919731f421588ca988f1cf462348cb8d7231f4645822911960dd4a99c8eb29e60cf2465cc7d04521ae464585df0efe232c62354f7905e2ec29b3c67926cd517e48583f6a1471df43c088e30e7a1cec42f88530826056c851433b9bd63f6c19d538b970647b45bf52f599fe4e2a95fc68512ed14f603c916f0e2a14f42f0520d95e6039c59f51d7964e475c7748abf1516293c08e93f91f922c728ebc61b0239442ea9b9024a1f71d040904f698ebe244c24b910a9ecf20742f3483990722272007c67f001d3a7625f92be9a8b1b5c8334ae58db22b92673c571113932fe48783c72626301c7b443c7878e54f4aa58e9d1ca6339c3d58b6b153e2b4c9908c851d7e448436286c91a8a54cc7af8cbf05da0ba43c6945f0ff132feaa38f69113e550c4bf868f197d35166738e9d247a1e9c67c8f689a3f03cc0a14cf9874a188c0298cff27ee37842d881cd20863ebc00d4ce7878e54f4aa58e9d1ca633e4aa38ac5190a339c5b58ad310523afc6c0912118861b24176901f1fee276a673c3c72a7a552c6428cf92a8e3da444f8821106e2b6c68f8ce71b322f14347817b122d347e1e3953d2a96321474e8cf90c22182ca9995391ea64bd477b953b1de2285caa94ce7a2a2321467386c9178a25fc34789ff23ad339e74790fb0de50f1e40b8f691d3a254c2c9890f1ec60f1c02a8d1f0d8623c449c88690cda233c8a4831d00163514673953922de189c38f93ff03aa006c03c856f1ee93d8e4a983251ecd347e7b4895311e2552c74e8e53102e243c68f94f7247a2b146618593241a0c8c8a488d910d2002c49c893b0f0e3514ab282392abe015c3428f6313b548367b48d1f0b263a7491e890f1ca6552c66194f7078e54cc4a988f1102e5574a9c860f241a557cab2893919ce558aab2c8f1102e06ac366893b2ac73514434800b119d55864148ebf2242407c621555f9d3a394caa58ac519f2551caa1953b10f62daa906cf692aba54e4487816f00f203949078d450c364832aaed16f20e13d9e2c98f669a3f3da42c98d1eaab70e946194ef58d0a3bd2aa5ce9d2a95347e7b4832512a6205c7b343c79ed2254c1e388171ed2254c0eb86c31a3e54e4315893910d2164c38f90fda29245ba68fd55b0d86243c68f8d4519cf166433f9547127224f4a0f8ce70c92068c2ac90fd2a85347e3618f6912a623c474e881700161b54369801b063a347c468555ba5ce3da2aacc6d717d9555e2c988ceaaab234c2c4801aa1fb015c342891702ea193432584830ab21fa427f8aa721f9554e59b88211665551e41a882716d515a62b785690ccd545e6e0812107061d043d254ed8dae1b6400d52f78f92545a74ecf690f8e131c6df8e9d0246551a74ec8171ed24bdc74e87c7098e36fc2d8854d00aa54cc61186070c0654e436186090c3654f43448c690dda4bd42bb80e729d94bde3e384c71b7e16c40db888f0f46023ca92858908ae234a74ecf69102e0e9426bc24d246a05ac3e38e9d24e206ec00d888f05ee4bdc89584d711a5554619b91fd1282239447183a518d235bc0918121003613242548ca88af347f42bc81950d81553e36e86db003555364688f231139552e5b4882116e55526370811caa8b04745154f2b92a6223c7959544aa8f223ca4c8120aa8b223c00d831d11a1531e10c94c6a8f70eaca3d4b9b91d22e6c2d8547b82362e9ca3d9270aa7b54f45ae5543aa822dac41b8dc4aa8320a4410892887cf49b422483e6aa7f41a4868c11b04a616c4868553d90422d82a9dc821106e2b6c5e28b72aa732d1c4108b42aa6f10fc220801aa1730cdc85c52a9a55216aaa9ad313180e4d3297ad2f5164154ce57d882115ed54c64a9926d08da11ac0ea832300f154963e38589119d4816207833919020e7421c8c9b070a06d41f682fb03ee50fc67d41b5a40a06d4636520581a606d40834cc3998622049024735928e1cd2a8ec901176553e65e88384a9d736640e454e58f86002aa5cc61f173152be1048762a49b49340905473874e53f27a7d04b1e9e04faa0ec817126946d60eb895319411d5e3ab91b4945728aca0cc621184b1f2c612540ba7ca42aaa02c6c317d9021639f808498f318a463c54039ef60252081c8ef020603e2754c16b1d514fe6263941894570ea479b8a2aa3f312cc8fc859519d21e0403b94eaa7e752943f28dd7188f1cec04a4a2b966a0ea43108c47154228aa9f7c63111f54f8e104919921094f6e0eb83a708e14f363b68fbea76709340b5838ca7530cf41ba538f8a1244ca9c5c5b120d2358c1248f4a945728ac59e537d864a164c3f08d4b11b220fc4278857176a2f3414d81d50ae63fd423783050089175e2eb822102114dee3928bb0a6c31b6408c83f2a6bf1a4ca504bc59a8245445e253118d8617ec9d98938a5ff1b246cc86eea5a71f0c6968cf2801f003c90752918726401c1af83632312237416391a8a4170e4c3dc90110ec64c1482382c71f2946fe19780e106bd)) (q (ReplayFast.packedGroup 6 0x26b44de88e1042a2f8c06381df28250b4e6e983ff122e470c19585bd01c223840aa81a305a5363e1ff8917238614cc11f8ee302060cac71b8361072a00b40bf896712f626844c889bd0ac632262de80e111c20b4c0f4c433086a07a4a2242d3a86633dc16981e897b30ffc00b889f122e470c299823f1dc6040c195863b24221a14a5f8a571526259c4bd8977132226f456e87df1c6e0d841ca85628fbf0ffc48b8685238614cc081832b0fbe2f62610d09328652f8e1ff832b07ae41ac174909297b316d4470473382060ffc8e189170d0a1ccca2d47cda38616dc41483ff1b36245c33985330dc2040c1958c2918060d747ee869501ae516c81d85e5135618243158733001200f45418fe704291cce299810307fe0cac39987df11c11cce39988290f99063e23592f9031d2e8e5578a731745053e6088b76829b005c5398aaf020650cc67b828f029a053a402c7d5227d1f3681d87ed0f991f7e3218c1b03be41aa3e6cfe907b51d5682e88e08c6f43544198b6c8b6b0b1495085ea8a9f4ddc9b14019850e07dc72683d4802f006400a801685a7021c0aa4019802e497c041401787fe0cac1a48017263e00642a782d321ee2d7439b91c3102e4a1c1018361100a2f7a169c019280216d44a78019280216d43a58017263e0ffc48782d30e7e46ea2dac90f2702386a169c32b07fe005c98f854f28020b4c3a5801907fe243c1e291c32376205c443914a8a9f006400b931f07fe243c1e28b412386205c2a7874b280246ec5a4873f110e241c4a787c51e9e3a7a2a7c3ff2386205c98f8349078a2d0c3df87370ef6080c71b838f1b1e253c9c68ea927550b4e3e287cd0b6a35245894019a6e2005e31b801907fe0cac00b82d3167e2d4431b89510a9e2bcc6a48f39161118de48793071c350b4e00b83ff06920f148bd8b431842243c48b93ab232a4c1a00bc3ff121e005c5338b4515462d4c05195051232208441a883702060ffc1958fcf210a1c9c3aa8fe9281e43d47c7401787fe0cac7e1872311c2005c59f8b5705a61f7ca8142d3841e1eb44fc8360802f16645a48e1b129e16641ff890f06560d241e293070c8618841eb8017086213445f182d31c6e0e4457841038c6e2b1c5ec8ae319122b7c1ff8015159e30e48e189171dc62b2c40b882b0ce62b6c2d3890715a61ce40814c89929e0054644808297b30ffc195900b01ae0d741ca8ab700b6015c03e807f00b201ec5ec892906c20824101838f079a2aec4788637158e29ec51f91c3122e366c40b8cbf10561d543398adf11c20c948918acb0c86306c4dd940ea2472954aa580f3048a09f2882c82b1165402e1ff9105159630e4567863720162b1a882c637158e0ffc2d389170ce63a8e30a85e497b323c431b8ac707fe0cac1e28ea31596169c8e18917102e19cc5ec808329ca421c06b836104064a1c3c088e30e724412751c3ff18722b3c5eccbd90c6e2b1c1ff832b1d46035c805d15b22e53a8e309859706ba40641c98ab71d462aea5ecd1c3065623843908637158e205c8058637158e12cc5ec500b87264f1c55d46379c3616dc344867f159e2b2c8918ae3263e18dc0738fbb9f762ada31bc5b7263e01fc03e807b00b6015c02c83ff06560d741b0838f2a922adc31b900b1252083c8925549872244966388abaa2470cac1ff867f23962adc56586890aaa2b3a2f5c7552245138e25986270bce17ac474867309c61dfa7f3c39107fe324c6c3825906923f9c89289a52a92020401f8391039204c2867c47b219d55a63428916aacf252c7a05565863a254c0eb94fd08e23c0c95755638b621532ab0c33720d2398c812555f894a37ac2f347d79eee02522efc039003517662ef85d90fad55763de800aaaa70d4c53a554b8f92002aaa3c33d11dd550e19b932ea207042430a92dd20a2179c7ac8055012a01e425f9102a82b04046454c998bae12cc46585e9188e04046458c99126948ae39490e897b723ac1948bdaa14b42948aa4f8392ce25dc4d0895f08f23e0a0accf6d032e064c0ac851301a9487ea209415070d450607985e6a0ab00943a38e749b07209cab0460d81f223ba2b4c3a506ae0e1caa795370ad2181a1dcd0e3076a446490f87cb263e0ee47528bcf260e213437d8d8316da16d45ab8b750c1a1664391922a9b0738646658b68909b2f3c8a093ef0d8a526c7e18b5287730ed42128945077241546c1954311ce213479e5543884a2ffc1b794cf01364a22a4fd537293d4fbe5ab86c516c54f2e2c684b109e14ec69d8880aa58f1ce44808873108a31ec3bc84890962129c04f80b31ce945d616788eea20714fc27450c781fe1f5a622c73f2795138e40b891887830744a6242d3988a0f040eb847108da4be41698079032e064c38f84e3218d40564a8811c9ceb2034409856d0a2939be1f784ed888a110c00d43bf900a2ac41da83bf00aa13b26c1c945076a109469ec46b08e606c452281d89a0b206c7574bfd812a0dc2128c8e90b621e743cf84cf04a11d3e1d486210e9e23ea50dc7410e8602524b8c3af27dd25365ab886d16a918a631491748e9f1f2c9e94085810a18e640486a31a7902162d380850d4a48c43a789071c6218e430b81211aa22ff42b786dd258e497c80a474f920e169c289874f10d224e4361897117f902164838639010a3ddc2898e6f1a0a39d2042c5a7010a) (ReplayFast.packedGroup 6 0xaee31d80d907fe002c48b91c3003232fc3f382bb26121d7416983cd8d121d2457a42d387fe2bc41ca8c9302990aee2d380170016470c40b83ff122e19cc65f8a55120e020caa583250032080c1d280f904fa09140908568829b470c1ff89170a660064162802f0bd6040c19583951dde259c4bd86951f2e26844de8209281e3bc40aa40d9802e243c00591c307fe245c299867300320b1440b802f0406040c1958fb116ca053487b8ef7169625ec4de80d9162a16d419288e1074a09f4122913f16de4c4c1048d9b14aa503c05a82d281b30d2412c811c8017005c15d8aff0016005c1ff80190406083c5b7832b1a922d2c1c8835d01ae138a005c0170576002c4878349078a2c544a983a501b10d8640b8f628577002c37083ff121e0f1448b80df05763f7407642bb92a60d241c780d91dc903b61958103003200bc1ff8917238614cc2da88e10b2e0b144bd89bd0dc20d742de8695031e190c0048a930f9a503a06fc01923860b141ff89170a6600bc2f5810306560f34694839319ee0d747ee8f9701be16f4076418f8032470c16283ff122e14cc01781030fbe4afa0a6d55d2a960f8c5b7400b92a6162c0c786e10576005c557854b013a006401785eb02060ffc8e18917102e14cc162800b16b21a147f9814d16fa3e5c445820f11aa0c9458a42bb8a96006401785eb002e040c1ff91c3122e14cc162800b057616dc1b08a8315e61ccc3428f9712ee083c3ef43618032470c16283ff122e14cc3d3802f002e040c19583951dde1a548bf843512ba3fcc21985b5158a2a1c3e48a7c857700648e182c507fe245c299802f0206243c1958c55072a472c7778a93167e3fcc8bf400b902e55740058491197d063e2c589530032080c1ff91c3122e205c3398f23119e0c8c4448573197e0a6c9c88780829f18d40a0406f83ae01bca7e40ed8c861a5206cc3252a6e063c7b1406f8b163c8c46b8f251e0601ba00cc32b07fe0d840168e370bd6040c8e189170a6605fc06c874b0eaa00644b38f9713422644076839511c21fb41ea83db034602e42b1815481db0cac00b8755020617ac1ff8917238614cc1b0802d01b21d2c0bf80191f2e053c40b80ed15fe039c7fd8b4a81db04941ff8917238614cc1958361005a05fc0818019178627242f580d90e963e5c3aa8e370736037e8e18017065623844ae87ed2865006619583ff06c2245c0bf91c31c6e005c15d913707b6068c05c80190cfe46340aa899f139623cc19583ff122e470c89b8019231a1a242db8829056a036440b86371c6e243c1a483931dca1f540768af515f6315426f85ad244a037c00d40ed886246d434485b7086219cc487930716c2295407c922e80330cac1ff836123860aec1ed80b9029244dc0d1843110521d5406c891702fe205c31b80d71c6e0e3c487834911920e4c1ca88e11dca03b4390898b1336055431d8c3900322bc48da93068437254c9ed40198faa0f1400c877b0ef2086c25680f901aa505c08f8af515f6222c4a993ac9193005c4648b4a91e725741cd48c98c6e470c40b80d9002e20a46718b7c8eab036419583ff06c2245c0bf91c3102e18dc71b8017020616f405e875510520aec89b83db0346190c0aa899f131e03b41ca839116fa2d2c5ac8b150e72552c6744755817a16f42cb817f0ce614cc06b802d12ce26440768395210e2d2a0f4c12101a9036619583ff06c2245c0bf8673238614cc40b863701ae00b471b8017020632fc06c85bd017a07a4076839507222abc5b78b4b162a4354a608b7705a60f5c7f987550c7645cc7d84755990a1a52169c96713422d2c33981490c8605545ac819b120e29547c988c9008b0114090835683d30ffc48b91c30a66040c195898b1322266c4b382bb226e0f6c21a864302a9036619583ff06c2245c0bf91c30a6600b471b8017020623840f4839501b22abc5b7905d11e507a619588e1238632fc3f383ff06c2245c0bf85330c6e00b471b85eb002e040c1a482d316de2a7c7cb8393057644dc77294c107b62da405c872f0e5a258c4b289a1132226f40f48563a42203b2169c3ff122e05fc8e18533005a040c19590d5210a259c4bd89a1132226f42b1940f0cfe0b4a31bc32b07fe0d840168e370bd6005c0818b811556470c48b83950a6605fc5ec8cbf16da18dc3f3896712f635ec4c889bd0ac616f4070875497b317ac1ff8e37002e2e041ca8afd06560d8448789170ce60f141a4942b01ae0e3c5ec938103ae188c7894bd99c6a006647488ed0212086c00c930c8bd7005c08183ff121e0cac1a483c5113e470c48b8ee3047e205c299882b17b216dc6c786850bd638dc1b0802d12ce25ec4c889bd0ac60e541c892cd16de322458a45eb9b1e0ffc44f8ee3047e245c8e1853302061a14017897b137a2f8c32189ad0656238456e85ea9b1f2f642db83ff122e470c299823f02060d247268d8f005e3aa412c8393023a3f7479cc6e10d293aa67268d8f238620ac1ff8917047e3b8c7544e4d878a0d244878017113e470c40b882b17b24b345b7934719131ce49e34bd98206005c79c8a73113e2d2c8b289b71336374c5ec83ff122e470c1958add1c9a32241b04f3997b2227c8e1882b047e0ffc77189171b1e2b74754ce4d02ee41ac5f181df240e26ea726c02f238620ac1ff89170a6608fc77181030656259c4bd85b51342))) (q (q (ReplayFast.packedGroup 6 0x3de49dd9182868702a4055910484bf2b3c12f82cd8c1618445638f53156d097e567940721b21b0c33986790d122b2c56389070b4e1ffcaa34027804e0f8c1668ae30c66097a166c3e3004e1cfc3dd87b915be2b4c41e8337255638fc84182d324da01e4253822129c646da155c0a901561eec22f820319da1dea12fc02718322b7c12c87b715a636f4965402786862b9c054807f00fa01ec02d80570156016412f8adf004e24a441587b71165009e2da83e30e7e0aac013877b090e0b347a2879f082604fa155c2ab004f097c56f85b507c61cfc05480ab004e1dec4348817115d009e12f85b5157e0f8c39f82590ef6009c3fd85bd10290aae1f1873f090e0aac3cf44878b6a0f8c39f8f1085571cfc1f193750b6a07dc1558909054238f424388910ffa2ba43c0816102ae3daa243c73f0f3a121c7a2815b02ae132c00d448792121e0440584870a6e059c83942ab83ee0aac424877a84bf16d455f807f00fa01ec02d805700b241244948643046a083c05480a504be0e4c1c88ae324122ada321c3e3209516d61f1873f04b201fc03e807b00b6015c02c8aa50b6a24a4117823303de01dc16c864315be221ca4587a28c870d0c57383e30e7e02a4055882b0f6e1e7c43488ac8aab20f42aa8c508b6b09645528abf07c6190c2da8c5115bd16d655f8259154a190c10183e30e7e02a405585b515c63ff47eb88170f3e21a4457464384061ddc1f1855515be16d431bd11915c516f648488a3158516d61c9845e8aab1cfc4438e9f101e14dc839906e88bf1eec86d434387c61cfc1a18ad310e621148e482030ef2125c4a2894915c62b7c3dd845f09c72afc1c990da88bf2964567842508be13d4565867311962b1c2cc860b0b910d0e1f1834318622b8a1a1c4e315be1edc3a5890104b202a405583430aaa22cc9fa88170ad310944964555872e0e4c55b8abf2a4e109477f43438e96240439f8259129615541c7839707262adc55f9527066e3e1c2128a6d141e23bc07f836f0686395435d8539102515562718adf0f6e0f8c39f80a9014a42a462c826689c70f8c4a484658e7e221c480883f1016233c29a8bab140d0f8e2b4846509c60e3c3e0873f04b20e5c1c98ab7157e10947c39117066e0dbc5368e7f1caa0f8c2488793201d119627185550ad22b3c1cb8393156e2afc19b8e7f08ca182c7a98ac688cb2b9c567940721b21b0c33986790d122b2c5638907263211922aacae709c6016402d807b00fa01fc02b87c112521f2c571839707262adc55f8555105616d22aac337122a244c1fc9325158e19fc2aa8aca8b6b1f1c56f44e389c615a63e58ae28abb21a485444e380b2016c03d807d00fe015c3e089290f4e096405480a527ea099c86d823504060cdc3e38adf0ad215741ba84e306dd15a6478873f20d2131c04987a51812158e09192a48abb02a40558425220a2b9a271c0d7014a029c26fc13307662ada248c73f0f4a4a941c443e38e7e1e5412982550092006c287880b101e242409f80b300ee4cc21edcc97061d0f569b793de879b2454600952d0806100491593ea87371c8c85b42d38e7251a215dc337236d086e85a823719ae157425d418fa42a1bba0bbc1d10e1e0536445866c81db0ec467d40df863e01e206cc07922de32ca043c9070b4e1ffc333833d0a1647f200ccf631e06005e3138fac8017162c7cc4009802e17ac0038aaf00160064017810307fe470c48b82c50a66021c06c943303be002412c820f1f2e1fb400c802f23860ffc48b8533058a040c6bd832b06921ccc470811d20ae3ce2004d1c307fe245c2998019058a00bc0818977002e2abc19585b50fbe002447040d9803200bc8e183ff122e14cc16281030016001c0438967139a264400b8125065625742da839b06ba23842de91e6810f005c2f58b8107fe243c1958349078a05bc34781771fba2d941eb838f12a6075c2189398800f002c00c8203002e0ffc1958349122e0364003868f0d0a05dc7ee80df07ae3b94218832504362d3caa58bca800f470c1ff89170a660064162802f02060cac4b3897712f626844d589bd01da020c12c85b511c2001c0c78009001a077c1ea83db086a0552004c01923860b141ff89170a66040c017897b137a25dc4d5896713420cac10a8d9b281e031c0aa808703463082003c0070102002454d82151872366ca3240ed803200bc8e183ff122e14cc162810312ce26846bd80d900160cac1a486e112a6075c06f85b501da23847728ca1086250cc67b81df018e190c34a81550102415a06cc00b0bd62aac56e818f16ae03642aa8b6281b317ac56e8aab031e2d5c4878017078a0d24a1591c307fe245c3398019102e002c37093810b4e03643a59355120e295407c811b0ad103665ab881704062db4a72913e8017006401785eb002e040c1ff832b00162e045558afd15ba470c48b818f072a472c7778c93058a14cc4b38977029a1a52005c3ff00160364041825905760b4c61c8a9b031d0b4e1ff890f122e4c1c2db808304b2470c2998019058a00bc081832b15e62d3c1ca8eef1926259c4bb814d829a26844d58d9b07c50aee005801701b2020c1ff89172386205c00c82030c76552c15d874b0f02125c1e68805010609648e183ff122e14cc00c82c5005e040c1958b4115e20b4c77b83951926516c4b389ab13420f8e10a8ef1289d) (ReplayFast.packedGroup 6 0x12345738267046a0964095839d157e4fd4004883d0e722b0c484833f087209b4625880b257a0e3409082a70a1e006a095c2a5156e01ec03e805900fe015c02d802714fa02a405280cf15c61ecc12e848d15ce099c11a90db0406029c1558ac300122afc19b83850712043409580d7088d0aae19f9240854b01ec03e805900fe015c02d802714fa02a405280cf15c61ecc12e848d15ce099c11a83a720d219941558abe81f708d421892d0816301ec03e805900fe015c02d802714fa033c57187b3127610c405480a504ce08d40588ac725a22adc307807b00fa016403f805700b6009c53e80a9014a033c57187b304ce08d405380fb0262039c0868abf066e0e32058c07b00fa016403f805700b6009c53e80a9014a033c57187b304ce24e4361893b086208d412c80a7208a169455b80b1026204341c68601067e0cdc309811d158502c603d807d00b201fc02b805b004e29f405480a5019e2b8c3d9826712721b0c11a90db040618242fe8601097212fc26181230f0a310c07c812101621c8456d82a50401097603d807d00b201fc02b805b004e097453e448d80b201fc02d807d00ae01ec2468abf019e2b8c0138a7d0f66137c10190da89bf0cdc212932e891b01ec03e805900fe015c02d802714fa033c57187b304b20d2486d93f5040625240678ae304b212345679177158624144d7885b15961b148f0448d819e2b8c24684df156e03ec06b80e700522b1a26fc0270c3e137a246c0cf15c6123455b8609004e137e08d884f0b261f4c687902f10e63442246c60f203a2b1a1f1c6c52601033e03d807d00b201fc02b805b004e29f40678ae71bf2097656f886f0f6242a2067c0cf180e2b7c03d807d00b201fc02b805b004e29f47e18f3715a5033e06783a3157d033e3108c0715be033c62f8ad2819f01ec03e805900fe015c02d802714fa083c655402789be2afc067805900fe016c03e805700f6009c6e28259091a2b8c12e8adf07c624a40238ae70c6607cc11743e384ba2b7c26f848d15c6033c47582590f7a0f8c0f986efa066138e25380f887c7137c55f80cf07c634fc57384a7059e0aae0818ac284bb137c55f848d15c6097406788eb0f7641dc3e082aa891b137c55f825d019e23b4475848d20ee1efc734448d980e2b7c3db848c89bf0cdc067425d819e0974067826309be2b8a131c39304bb0cdc55f40cf80b201fc02d807d00ae01ec0138dc5019e080c12e89290e4a098c57184e315be20645d844e380b2016c03d807d00fe015c12e892904c62b8c3dc80cf04061bbc27147498c22183c56786af158d1bbe3778ae704ba098c57180cf0406016402d807b00fa01fc02b89290f72436c1cb8ab71f0e2a34a7880d701fe121c5658acf158e19d48cb46ef80b2016c03d807d00fe015c12e892904c62b8c3dc80cf0406009c3cc8dc484c7016402d807b00fa01fc02b825d1252033c101826321b61edc6038ade84c7016403f805b00fa015c03d80271b8a097449480a90156098c3d387c515be1d3c40c88ac8c6f1b145654263871e016402d807b00fa01fc02b825d1252098c3db8d2515bd098e1c7825d019e080c12c80a9014a098c11a86370e861d041178ab5180918de1c7825d04b23a4464e8e57156e0e44a4f8abe84bb131c067825d0e6e1f043d08f8d10d2223c0f786368c87278c1154637824616c463f90f884bb080c31b8adf0f821cdc3dd80a9014a1e8411a8262819f016403f805b00fa015c03d80271b8a033c55f825d15c61bbc573804715a6016403f805b00fa015c03d80271b8a097457180cf157e1bbc573864315be1cdc3de8a71210634fc40b84b3158e040c561891512260fe4339867f0d122b2c567890b02be164c14d83f10da64d8a399c88f1415190e05480ab0f76190a377c0cf157e0974571839307c61e9c3e0907687c70f8c56f86338726016403f805b00fa015c03d89851252083c3dc90da87c70e4c3dd90770e6e0aaa12ec25d15ce37e456f802707c5123688c8ad284bb009c02c807f00b601f402b807b1b8a09742468027015202ac56f874f115d137e1c88fba84bb01fc03e807b00b6015c40b95410e6e0972067c0cf15c6009c1f18c1915bd0f8e02c807f00b601f402b807b1b8a227c3a780a9015622bc854881710321e9c8848ad281f7029405383970265033e02c805b00f601f403f805701f624a4013863315ce0f8c0678dc51b360fe41b780d7014a029c1c784de81f718cc57383e301ae033c02c807f00b601f402b807b004e371405280a70e6e1bbc8b6838f05562b7c538813301f62ada377c0a901561e9c3de8adf0c87206c45946338b7a0f8c06b80cf014a029c0998ab7084a34022dec38f084a0dba2dac7c10ef50dce1d98372819f033c1cb8ab7090f0b348618ace819f23c402c807f00b601f402b807b0152029405383e301ae121c57385b512521ee4133926b156e024c067812a8b6b1cdc25b87c101f653841f0448787c6131c30488f104b20b34567848700aa024c2aeca812661121e9fc8acb00b201fc02d807d00ae01ec0138dc50766075c07f8ac70cfe121c7108ade890f1f1c2c98fad0b5e45b46a38f1687c7009c1f1894315cd0f8e02c807f00b601f402b807b1b8a0dd41fc8d9b122a3b8c569881721062b7a013c3e3004e131c39f906f0f3a157456f445f8e7e16bc26385a517da)) (q (ReplayFast.packedGroup 6 0x1f0439b84c7199e1e842738d3f03de159c2d88f8487af0cdc126929d073e4a645e890bf06e10eb615482a102c2055c2848078859b20fc4808df9129215a4594892d129237e41a182cd16dd0d0e480873921a50b361a18df912923d045a5889f151a0b342cc84151f9e2cea1bfc7e123590d0e4a48df90e461c945bb8b7d0f8e1192166cb571bf22d6212ec82b16b906ee3488fbe80af002c01590a700a1002e0dd800b1576015c6378ae28377002c55d8057075a2b8a0a6c415140d005e0ea8016826739ac48a41058c2a12cc9f28f58820723a42d881ef0ef502de2c892748153162c7928714814f1ab47d440a5919617a425a84ad1e9a4ea2043d3e525b101fe9f28b8c80fb1f6c113836f11d6346c19e407b9ec64df442a8baa80bf5354496405b82b601e202cc1d7074a18d43ed8eeb00a63c4c8f78117279601e40c98195290a006c2c38faf0209015e02b8acf0686002c55d83a5016e2afc02f80a5014e016457381031586326c332913880b3015c56781bb088d015e03d807d00b201fc02b805b010e002c55d83a517de29f405b8abf01522b9c0a68133067e001c561413380162aec6b785b1070e0e14090812304923d2c00d84c91e2902a603d807d00b201fc02b805b010e002c55d83a517de29f405b8abf23ea2a5452c8acb120a3714561872b065602a4563859911c102ae4278f6281534074043c08711da03e405480ab159e12fc099837f2a6e1b5c30340ab810e0cfc56180b7157e016402d807b00fa01fc02b89290156002c55d87ab02d62b5a055c00907ae2b9a054c0f911da02dc30494df0c122adc3078ac7094a4b22043c05900b601ec03e807f00ae24a40058abb074a021c56784870152002c55d922f070e0e146b78ab7024609247a5860f23222b1a054c48700b2016c03d807d00fe015c4948087159e02dc55f8431087254dc56180a914fa30fc56f858b00122b9c36b89530c123e6438a8749156d02a6a9b843100b2016c03d807d00fe015c49480b700162aec05480ab049a18dc56f825d059a2b9c85488b31e5a21a440b8adb12021cfc3124637874a4a8a243c05900b601ec03e807f00ae24a40438acf00be002c55d80a5014e04cc0a68ad70c6e4ae20a6c0b7157e10e4561800915ce252c218800b15760e9461f8adf064a053442a8bb517563ca20a6c00b1ec62aea099c05900b601ec03e807f00ae24a40058abb074a02dc55f813315ce0b340a6895315bd04ce05b8abf00be111c0058abb074a029405391b5238a2adc5d581330262164442a80e7021a3f645638c411765053602c805b00f601f403f80571252002c55d82cd000e2b7c561832508d611c41fc924b03a224542c88817029a32fa043c48700be029405380870c6f0434098811b156d021e0438ae700162aec1d2807f00fa01ec02d805700b249c453e87ab07af0f5c0dd8ade890f002c55d860b158e29fc152c11b245e302482282138ade54da0ddc949054a02dc55f805f014a029c055861102661bcc07386c3158e274c31b408780162aec1d280b7157e017c05280a7059a2b7c0438ab70c22040c5618131087204341c340b780162aec078848700162aec02f80a5014e2adc05b8ad30fca035c09940b7956e121c02f80a500fe01f403d805b014e015c02c81bb14fa1eac0998131016e084a0ddc33700162aec1cf807f00fa01ec02d805700b2093494e92990f9e2f440dd873f217e4b8c3aa8dc5040648d40688ade842701ec03e805900fe015c02d800b1576043494c8a7d069229ec51f8111189226544cc823513523edc4f78cd70976004423b82130ec51e662618c4f0bfa08642d84793873e1f6c9f9475580161d5455d448780162aec3048487156e18443078acf158e16945728d450eab006ca9b929280bf017c223448d844e137a1a1c00b15761824308860b156e2b1c2d280531bc2046c8218b99039a0d5c2b7801a859b1ed41a1405f80be2afc1ca82a5956e021e0058abb0fc2002c67c8aba80bf002c55d805f15ae01be126923526a1017e0058abb071e01bc02f82a515ce0cdc56782cd11e201fc03e807b00b6029c02b80ab00b2123433986790d122b2c563954b27e624a43d591dd15b61bcc3618086891b01bc86c8ace854b0c947c384251292471423984412559017e005805e80df0e3c05480ab00de2adc1ca8abf054a123456f825d116116f642c94d6891b0a940058abb091a2b9c2de864792a60c9449d84311a0654c423581d107f2222c48a8cbf0c671f5467045bd8016352c55d42a580162aec43482a51a962b7a246c953064a137c21282231b62318c0ea8bb529ad01be037844795be09741ebd0a9054b21a40058abb10da21bc56d8ad704c71cfc721425f926203e212ec00b15761ed43d78ad315ae04ae0b592d280df0e3c0958abf11e2002c55d807f00fa01ec02d805700b20c944a991b529fa10c421c953707f22b0c037832b0faa1f24aa5892914fa2b2c3918fcf07ae191c49e412b80164bd455d40cf8fb65292058c5a51969009e07c84a523f1002e0678ae301620e5c55b8393157e098c1c7807b00fa016403f805700b6009c53e87b304b241a408d85ab2552558411a9529086207bc2de8ae71b0224f449d8adb0d8621bc12f8adf0c3e002a058c07b00fa016403f805700b6009c53e80b110f22b6c43480a9014a033c57187b304ba) (q (ReplayFast.packedGroup 6 0x2f0a231c00b1af5117e0058ab887d3002c00c897486e700640058d6885e72c3c5868fc316250af68b786272959099e3f084e6830b1f3c39f818484cb1d043a1811e8463103c6d0403d83ae188c01e8fac810f0cf4043418387d208b205bc1b50c0502b62128bff064e00fc4738a08810f01241b8408185e652c2021c019283e3a3c05640418b3219d4425403f88e60b54193403d8b263e64ab294ec803300f400c838f08c62abc01f8ab300862a8c19b87df15060e5c54387cf02564d4412683d7153e027426283f90922366c553403d80320e3c2318aaf00862a8c5458393072a2a1c54187cf00a605ac095824d19e61e8c1184019803202dc54f803f1566118c557804315460f1c41580a115550066040804315462fb436180b7153e131c2318aaf007e2acc00c8a9b008200f47578a972a9e245449c83f910d244ac54382bd0f7209943e68a8a803302dc00c8a870102118c5578041007a2a7c15e87b91516099413382030612117c0c1808711da2a0c07f837288bf2a7c01f8ab308c62abc0218aa3078e20ac55587c7110e3aaa0c1c019150e0af4545803f156602040438a83243a4b82043c019150e2a7c01e804108c62abc3dc82650406020415e8a8b0c4e010c551812500aa131c2ae40198102189c01f8ab308c62abc0218aa30f9e00645558087153e20ac3da85b315161fb40408627007e2acc0218aa3098e117c8be8183154d021e0408043010e2a8a00cc0810c4e010c551832512a6164c6a5888f03a200643a4cff50e3916ce01f8ab300862a8c0048071151d04be19e85b2807f00fc05bc0810b4a010c55187370f823f2a01fc08100862a8c01f8a9b1296559c3578aa7025e2a1c3fd87491256239c05b8aab10da35e467940b7810200fc54d86af12961fec3a48935175604bc5438043016e2a8a3fdc12f150e00fc54d894b153e118c55787b500f62aaa3a4c817007e2a6c4a580810d5e01ac547874915160cacab38aa7153e1c9404088e11efe165c24b90008e9304bc5438081007e2a6c35780431546025ca6b412f953e118c5578041007a1ee40978a83072e1d24545842504ca1f3610195428e93118c5578397057904be2318aaf025e2a2c1c982bc825f020401f8a9b0d5e18ac4a581d70e3e559ca6b80ff29e20ecc8ef928e807f02042318aaf007e04bc543839707262a0ca918a8a825f010c55187490f9a118c557804315460e54545842507ad00fe54f803f025e2a2a15eca9f08c62abc3dc90cc825f118c5578041007a0af454387b9219100fe2318aaf007a00fc3fd8a830c223e1c06b812e8ff7548c04047ed8b4a02023efc0810b4a010c2a68aa28f9b51ec54147c598ae545a3d1c74317a102060408a87057b010c5518131898e1f3c1d29491174e36fc87d40358e6e1f2412680351a5a4b0c447408181021e9c2318aaf0f722a7c3dd8aab0f462a4c15e813115051bbe1918c628263010c55187372556118c557860f007a00fc097813101ae2a2c19b93a0857b010c551825901021e9c2318aaf0f722a7c3dd8aab057a1cdc3df83410ddd1efe73f87b7911e4a2a15ec73705791e8e0218aa30e6e118c557839707262a0c54582bd866e4aac958939e8103118c5578043154602041cb8393150654fc545408184b22a4c020803d04ca080c0408a8b219a04c45418a17151e010c551800911462614559413188c62abc01e803f0c1e4102040c00b007a0104132820304ce0af4549846300862a8c040803f146e0e7426f8ab30f462a5c7448093150604bc09880e501ae0ddc1fc926d122e147c344896720d91e8e19b8a931b2a48423ced19b02411d2602187cf1545189626387cf17362e922b3c7cf28f5118e3108043184a2a8a022c8691415010e02184630ace011454f87ad23262a1a2b3c04308c62b143919009153d011602184632011010e55780450236189447685b10c6e2a1c0218567071e0e2456885b10d863afc2b58573154e2fd49314637875633fa312c0450c462e6425f84c301f2159c5439537245d159e0228043071e442a022ca83008a2a1c1cb80438f66118c020803d0086099c31b878d19ae1e2c1848aab154e2a7c434883d2165011654180410086159c5458e830c4a2a7c30486110c1e2a6c54987db0b4a04146a290ab15ca557c39e80448c4b0e54020803d007e010c7418a9f0c6e1e340978aab154e039c39c883d1c822a4a2b3c041008618dc55587a50e91118e2b38aaf0c6e1e8c020804308c6335c54f446395561e8c3128a8b008200f43d28a870f7e1e74101822908c61edc25384b1067a01e42d9838f04c91ede3d1804318a2310c55344638c4a2a2c3d1804324da118c428858f2556234c3908dc68f3b1894545879d0f6d1efe3e98aaa8f6f189454587b709624cc23dbc77d0f0223ac39e873b10be538c1ba47a5876201f43ea82270f391e8e3128a8b0ace2abc3d387af0f661eac5558a87153e089c1d8807d0f3b49b44288f088eab1cec73247499d062a7a152ce03054a12fc07c46258ace2abc02080431d061d2454f8aab12a6252454d8ab300122a3c3c6833f154e189472447498ace2abc31bc04100861ebc90d45678ace253c55546258b6216b491f86c5152d159e2b38a9f1f86251455945678f06253c4a88aab153621bc49c86c5152e0efc98f4487a27e089463e446591d21cf439d9140888f) (ReplayFast.packedGroup 6 0x10e420881fb0486095a0acc1670cb6323c00d403b853e202488c8b79040e2dfc42e862d0b4e0e8c4b087d90076136417d85e1049e373491886a30cae3e84210933102b20b4421f8468901344645ea880910ba00ec63c4809a4be2f54252869b225e169c483940310124e1a103cbdd040d18c681283af8ade0e240df808e840f25c43e5801516ce18c46138fe5075e44648068a172686081c19b80ff22d6526c6568e851aca49ba521c7e5233918fe0f782568bb718fc236445980f249b40ca8a4288a726e43ff43bb9036385a070c0e101d22a2a14fd31f0b4e241c6f741419c4605049f7426f84de0f6a13dcaf3165e0e546c3415d9b32071a0a1c4b522a90506437815c826b3d042d28619158e559c48081431ae2105463e86b70d4a0a7c1508135059e03cca0b83ef08b2114c0a041358c32169425284bf0e8a0a0c8b8827b15c604d427441438c32050c2d28b3929be3d042d28619158e0eec07e80f3053e176a1ddc61907762cbcab38b310d8a3d042d28ac70bca0a7ca0b8c2319962cd2141c4c91d59050e1e283bb2ace32ec1de805318be29b42ed829f02861d1414145db941e2f245d5414392021adc14f827b0bb645c40a184a5282d176e07984bf0bb532eeab3811c98bf03f462f43bb92021a9465d83bb141e142c5d54ce997da131c36e918299c305aca41401391ba0cb4197876300262b02662c4b308ca390214fc6b718fa1a94480829f20a932d61c98e60994b40c45d94ca191d21792639cd9116c531be3f0858f09e1317e1de948e98b30eaca0b83888b0313142c484ee8503014c1d58581003609241408079095e13c429f85e098ab045c684458180a60eac2c08079015e129414082450507505c68f428185020b441414581895e160427841cf823618d43f08f1d27ee34240e78c418986006a61ccb5b260e38621dccc7107710f06336858b0b220f0400d4c31921201dc19182a120aa4daa610c8750ffd23ee61083a9180e2d6c88c8b5116ae18847e188fb0f962d4a610c6211bb9306e25c8eb895b71cf439b8ada98332a947254c0f8b4a3f2a602cf2d16a92ffe9a48f350a8e10e4639452186721482216c195085a0dc25f7c7fd136608f25f1cbab09e915563de855497b3196425a91fc901f04fc4078795233d2f465d59492978b2eac98a4bc3a1fe2fb461187c7111a528a4acd4a712b12f06147828d14f52eee60987fc974f01944f34ba381f204848ce4ba18d8649825cdcab909fd2b9e4f9846295c7469c36f42e185c226ba243c7db020a322c2434adf8b4a399256dc73b282e54a256bc219275d2b4e04a85e495971cfc5654acf81fe431c78781089597224440a4ac7924a508c5364ac5884a471a561c4ad059d2afe3a093c0957b1adc42a84af181d2aee5da893518fa0c8ca8c4ab993aa1ffa55bc7d5073e4fca559d4952661230e0808c47118601e2557c8e922a60422555c7d3227d2a9e3a38812954715143bb93308cab184c5b340058f5e00144378a4d127100166dc87af154630fc0d587ed13fa1ffc437865525f6245448981810572149431e855d000a13f2551c86f192e50ba54dc86f192e22aa3a7c74f15352a7e39d873d0091194e434943b27a5161604f83a52a6e33f21dbc33f076e006a28bc21901d90c5e0c0869485f70ce421c840f073a550c831838505f63cca0acc5a72a9e0c5c93040bf8a2e05642d3890b0ca6144c3a280bf24620a8485082db234d145e0ac802502ca026c485833f076f111493e4369997e244a0acc16502b2242c2c282cf088a45820acc369059e169c48581bf037a0edc0ac80be86d3169c48582cf013a381c0df83b7017e145c03a816528be331c0fb92ed1e0e06f42f485e1153e0da41c54a9f8c5e3f6a54dd4cd16f90566485816507e2458428589df02b201e254bc2a924c92a4e414882708c52a3e3708d35127119ee328864d12ba19ec2d94a8d9db62d12545c80508c50f3636190708017002c1e64a8780162e8a541c00b1f2d2a060058fc4803300640058f8294ff002c97e400f8032002c0074a7d8016360a0d4c019001606a253dc00b0032490a52ec00b2415295600580192521276e00c800b13b528fe0058019178927ee00c800b13f5038e00c800b01c528de005918a946b002c7f141c38032070a504c01900164e8a4f7c019001646224f1c00b003251fa4e9c00b14b9273600593ea9397002c8b249c980323f424d7c00b1781267e00590468417002c1054995803246c24c8c00b00323292033c00b0032019a064c0190016032213ac00b003209d24c5c00b1c190f7e00c83de92ff002c00c90f092f7002c00c8a3492f3002c00c8d6a92ef006482e49758032002c8f44969801600647e44967801648ea4b2c019001638724b1c00b003240f24afc01900163ee24aec0191835174e00c800b0ba51fbe00c87ee92b7002c80249518016407a4a7c01921d5251600c9056928700647db49318032002c86048f38016006486248f18032002c66248c98032002c55e48ad801600647f9469580161a520e3c019038d216600c906087b300641ec40138032004a428c01912b5212e00c895e900b00645dd47ff8032002c5d047fd8032002c71547fb801600644bf47ed8032002c4b447df8032002c4bc408d8032002c04647cd8016259a3d1c00b12f5019600580648b67002c4bb455d8016))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2411392d306de2d4c3d283f916ae1ebc4378ee301462d5424b8658830b42543fd89ca810f23ec5ac860f03b5002e0438b2f18be23ec5ac839b072e002c5ab8b0900de317c1c78d4b10d2191a005cb090e960d2447d8b5914b6227c3da882b1c321a44349840d001654b45a9922b253a2734220818529950e6e0378c5f03b7430c579408780de317c04381db18c22d420edcc5f00de021c1e28349071e23ec5ac8a5b081e10e40388b5303b62d5c4a98d1c83b71c8c3d593231056386465589150d260b0c4c5408791f62d64584839718a62bca037c38f11f62d640378b09072e2bcc332808716a2317c03788fb16b22c241cb8207167e0e3c4879307169e182c3dc90590736244c3a9849b106a32fc41b8c3916ae2bcc52d8b2f1fee118c4ca81db01425582103caf301fe3f349d381ef20d1021e47d8b5900de2c241cb8af3169e317c1c7808707f2461452e8b3e810f317c47d8b5900de2c2419b839715e60e3c1b8836f19722a7c1108ab3010e12ac04bd56102364aa42d592a70b623e2c303406f98be01bc5a88097121e4c1c1138dd10ded01be62f88fb16b21d2c10387ab1cba01bc5a94207969e025c59f897310562d5c41a8837169e23ec04b8b3f16b2182c74b8b55121e4c1c62f838f14b6245c1fc839b0ea653045a9915119864bfc1038a3f02f61bd21cdc5c90ba2035c6a989f8812f317c47d838f16b203c419b879323fa2d4403b839b16ae1f84192858f0a92080c10c809716a61c8c3d587611a7e205c59788d3081e10e474584d79d6a1daa04bc09709ad34fe62f833711f62d3c1c78b5914b647747fb8a7916aa3bc4a608b531a5b1c8c6618a3e8a93317c19b91fd07362d5c2c783250fc212bc3c98b51071e4cac1b7827d07f2091404a8d9b16aa210428489170ce615221cdc8fb16b2317c19b91fd0a3e1e4c5a88b4f0b6e296c44f839b165e39744158e190d1e103448a85b307f2279437b82031d410e6e62f838f11f62d646308cfb08723cc45a8820307362d4a62fcd2d16390a063178c5f18aa16941404c55839a315269bc2ed17dd34b647d8b59072a2bcc1c786651a4b00245974c7991f62d643d78a5b10de244c454852b062d05f60be898a92db1f6c39c940a83bb07745f748c980122cbc6e985b706a20d646928691033a25b4464897d942e2bca464ca5b11f62d646e985b313ca0d641a888c90b9a433c63c48c980122cbc4648b0900a225f4a3b4d259ba6296c48985cb0ba23e042cd853112c1346e0048b2f0b6e346c4888a17241a432c1af4d1f8e5e212a68dc5b7122e0d8c6af80d71b3a483209ec3bd01de04f2688c4c71a1f16c43034d0399da0fb2680c7c10e6e303a67ec88f249133de19b8341206533b69ba82ac99d71f0439b84c70b62048c09084a7251a1252662c73d271103de08485e10bca12bc07b807895a704245694cbba5fe426c4ed4043a5fe010a5edc32508d6316c8d681b1111d0a36470833305192b0e5618bda995b1c8c66b935b17dd329642f89aa87b33a3c3768913122e0f642968966991f0cdc5e94c278e7e391a4d5c62f19891406264850088fb14c4541419d833a1a0c33f8a570ab9067652d8b3f0d221572051c227073e1f9406b85cd11b61e1c97a82352709015e47d8b59167e183c07385cd092e0e542e586930d2207e41a48a5b047e15744d2847d1b92309c46e849b08ee2d4405180570339028e47d8b59121e09643dd8e5101461f0439b9033098e36fa23ec8fb16b22cfc30780e70b961a4c52d8691047e16cc4d585cd092e243c1018c8f0022126c23b90cf08fa08545a883510f76245440b87810f8239440514c8f81ce183c2e586930d220e5411f85b313ca118c63c835d192607844024c798c1e039c1ca85cb0d2217341a888e10eae1282613c39501ce3724a408363065a2014202846284d3186c613402b805600bc1344c5383ae0e84207843908da254c0894c27898e1f1c6df85af0b624f5255ec5eb12d22c7252ec62f159d2956107868b14ba171c52a4735811a270a28ec5930c4e251c357871f18a61cd47de8ca503aa37ac03c851d157930963e984b30c4e164c5f284f1044a01525f2c7d30966189c2c9916f00fe4a7a5eec6370b612f561ce85910b1654dca984ba7a0fe318a571c1d70d5e18ac0538fbd24d23292570c9530faa0c9496291ac958f2b845874a97844a44fa00ec68d003928664848d3693772c940738afa92e31d0c3a080492885008e01194168773438c1dc4961974e12821dccc07077113e6362893d283e321432581a313b50ee62db83b918e2506427c8a172a8913e627c890f0b6e4c7c47d91191dd2417c98d481181ce003a404c8691c8901f603e8e39096249b227cd119180e243ca0c8bce851f1fc43f984f909f60a3c14888e106660f3c428893f0d9a1ffa146c8e10fe21fcc19884fb09ee0a3454547d9a28600ea37dc84b137500ee603803b0c42438c5b38c25263e1bea37fc6cd13b5195e0b083f08c73507c3ff4617848a2a5a2a9d19b1b6900ee30b8c270075081e2a9820689b325dc3b142078ff6286201dc03b0c2e47ec01d820700aa3fac5f68ddb0f961bfa1d1c43f2a2e54dc4488be485f73f4c04a429f893e1d8a01dc01500762042127c4b918fe38ea121c57d00ca280a01dc62d19d618b42d3803b270e242c19f86391cbe225c1d481fb8556) (ReplayFast.packedGroup 6 0x28040458c971fe1146647d8b59113e1a442958b3f18f222a45a98d011cb9067647d8b59113e081c58e8a5b16aa206c4a6823f1dc638847968db9080e0b2417484570d222cfc33986270339115e0d584630aba1fec4e087ef0abe49741ed42c98fe61fd439885250aae2b9c27e419d96aa206c47d8b5900fe227c1038b1d0dc2296c4a6800516a638846dc86c30e2e07040eb819d0b6e29fc68a85f8833b2bcc00588fb16b22cfc90680570c1e04b42cb810d0c0101fe44f88fb16b2081c58e857708ae2d6c16487130e1a08fc28c8b55129a206c7718e211a2a22bc92e840716a20f6c58489c100fe067228cc20708ae2d6c47d8b5914b62af4597851905ee226448a83f90a8215843dd807116111506484873f0a8201e41508e0a8a831504a6145618aee081c22b8b5b05ee296c55e8b2f0a3222644598309122a0fe42c389090f2a006c1538255060d146647d8b590aee2d4c7e1886f0f5e2d44454881710362d544848739101620342b0853505421464925807900361e560ab8e3c8593115c47d8b5916b615dc44f879516a60b245aa894d103636e492e86c30c4a2c22164c79516a6115c5ad820714b62af459782f70e7e226448a83f9059207540e889210b0615042ef4921921201e455482a10ac2145408383ec8593115c5ad891507f21e545a98577113e0bdc2378a0b0591226639f8909102e20ac4058b510ac2122471f479591f62d6422b8b5b040e296c55e8b2f0aee0bdc7e1886f0f5e2d4445488b1102e206c1848b5512121ce4405880d0a6a0a849258edd00f1115e4a58577113e0bdc1038b1d0f2a2c2434b8905082a0cfc54a845716a20b24873846f16aa075477e80788f2b0bdc1d2858d01bf252c5d594bb08d6075406f475392961abc35a8c630d66109c44c42f785ee1e5417b892116b6081c52d8abd165e161c27642f792420bdc5ab8b5b040e296c55e875285ef24845ad82f7040e19b440b8a5c92430bdc218892113962d5c3368ba7176a317414d49cb924210c44e5844e959f01d4359893514da30124e5c94b08622eac22586b318ba1c6a490c431124216345d54921889e1e562c98b5688af1acc2a08934889f3cb44a5892085ef113c2c98b5705ee113c2bb844908ae164c164cb51061223ec5ac8b571cba22cc4588817105621bc4a68b5b16a6240449a873f101a0b24631444f8892115c2188207089e2d5c3ca8b5113962d6c4158a5d887251d24e5cb571e5a24868af8b548f2b113c5ab82f785ee10c41038c3f16a61cdc3ca8c3f28762d4a3cac697127625344848f50889f0a2c22a844f08ae081c58e871d0e36542c5ad80090ea710e45974659a55649b2323cb510f562d4a2fccd0116a116f619283b108d5152641a855c85af07545fb4207840e0b5a1d1c89f11f62d641d18e5c881b31d471e43a391f62d643dd8b0900fb0ec403e42d796b6137c5ad82d716a2134c5aa894b084a23ec5ac82030632239c1d189351ec2318c1688223043a03445ab94f1073a2f54617907f11b20e243ca919c87470b5c1018b5109a62d5447d8b5929920b5c18c892112962ed40ea839d17aa4bcc1cdd4ed05350c664a584d30ad22b1416c8bcc85af252c21284df0452089c631823129ae0754427839d012108c603c8c630b79081e3708337073a08c45a9831903b6081c5978b57187e10cc16b4319873a0cdc861861b087e54dca768d45098603d42fe8c4f0b6202ec10c8b08840f2f541188b53073a0cdc1c28c6903b654c411a8123165e01dc09f8319040e2d521b5c7a51611081e370820722423afc3c68435066b156c4bf431980ea222c42092eb0cda141417a801a85af23ec5ac8c3f10de1ebc218843512720e14157c97f046a3c9a118c39d066e430c30d813104d2131c584806f01762e9430194ed07465102103d095292e2d5c1348b52817716c447d8b59073a2efc3b48b97040607c45a88389070a4af43dc80bb0bf254dc5aa849129b62d4c40b8c0083b731a46409205036a08c2058c207016237440ed42078b2e4aa431184c31731076e0378b3f010e02c42e580ff81ae0aea058c06f121e430c983408791f62d643058087169d01be1ce806f15e62974103406f873a0cdc037836f26620fe4058406f80de0aec1fc926d0163245c257867320a101be1ce833700de07bc1c284312a6e24f4361906680df0dac04a84a500de08a4881406f894a0424101806f11f62d640928b0916a208b405d82d116aa1d1414180a3873a0cdca9b8469299e06bc85c406f873a0cdc7d2806f22d60aec1b7805501464cfc5598079021202549608b5105a2189c25285e10ce638645ab8bd50cda52a468695308147189c058406f884249b48b786270b4a32ca005c8fb16b20e3c62f806f00162cfc0518b09072e2bcc07f862b159e3f3419b82bb05ae468c936916f1d0a1634a7740a383b6317c037800b167e0e3c19b91fd0d5a04dc28b8ad7043209141b780a317b2311c511833506320aba051cc5f00de002c59f80a316ae2d447e18b531a8a4d420edc06f0016189c59f40a398be01bc0058b3f071e23ec5ac80a315e60e5c5848627014f0cdc8fe86ad17aa254c7d48715014e112c6b781378212323456940a7866e47f4192846b06de54dc10c8137021242c2051c1d70c56029c9368dec801716dc0378c5f071e23ec5ac8337010e002c5a8839b072e)) (q (ReplayFast.packedGroup 6 0x2c7403f82d716ae019c5ad82f710362d544158b510e72050c22b83ad106220cc171844f0ce605c48f582f922de1ac435682a121420fb473a856d0912041c33190890136074494494c485f32bcc47d8b5914b62cfc906860f0b96166c2e88dd312c105c6227820700fe0b5c5ab806716b60bdc40d8b5510562d440a1845705c6075c0b8924b0a7e34aa0b8c73908de11b417c83bd02e24a24850856d09124222227c06716b60bdc2278d13094323ec5ac8207163a01fc16b8b5710362d544158b510286115c418883314b62bcc2b08b3f241a183c02b8dd30b364064032891113ce12842e84561942a0424a554457886213b461f889116a5113e10382d700ce2d6c0a1924b0b1a4c0a0a1cb5714b6050a1d6cb5714b624240a1cabd165d019e17182d716ae23ec5ac8207163a252c1d681d715e60e54227893517a20fe420a8b2f0656472c59f8f411256019c4728142889f23ec5ac8207163a0eb40eb8af3072a07044a582e30d5e318c3858b3f241a109c307812d021a3b0c49643ad92960b8c16b8207075a4acc34b43ad929601fc43483ad18c6109c18f8dfc875b252c1718bd10b1a1c6a171c81705ee2d6c16b8b5711f62d6403f8869040e2c741d681d514da322c5aa8b511cba439c6dc8f2d15aa22ac52681ab05c61cd41ed43ad902e0bdc5ad894b05ae2d5c47d8b5900fe21a4227871b0aee22a43d78e5d075a2d4a227c94b05ae2d5c35a8c6314da51ac6d98b54875b0b5c1038a9511ce2414969869685ef0b5c5ab807f10d2081c58e86e1122608fc48a840708ad0b5e03f88fb16b2081c58e86e114b6254c16b8817117214745ad844f0ce60bdc38d829b03a20eb45fb885f111e2d545a88e53122a1d845a98d4115aa48cc18b83510b76238228ec8b91176254c42a8bb517561ad40ea846f0e360c140df85730035113e6db82d6875b0b5c03f88fb16b207540e8885f111e191a17bcd2100fd0b5e17b867305ae2d6c7b1859312a6081c58e8009165e113c1d6916f0646104448988d90fa630c465f444f80fe21a463f92e6875b2cfc47d8b5916120e4c2c98af300aa48346ef860f0ba2237c24b8dc90c3613c410787d316a10bde2c9895300fe21a430d943885af081c58e8f631612164c4a982d7126a53bc1fc841515e614745978f91167d0b5e7b18b090b26254c33986af18c62cfc213832311b21e9c3e98b51040e2c7410788fb16b20e4c8cc8ddf28e62bca0cec3250c6501fe1038b1d05ee01fc5ab819d16b60eb416b8ae1089e2d5441e873900122cbc50a890919ea202c552805b07e20b3c5cf877e88cf164c3e988ce889f113c2338b5305ee01fc5ab83ad05ae2b84584819d16b6081c58e88fb16b200242a0c7b310f61cac66191211d7e14960d589da88cf01fc5ab82d712a61ef4aab42c992760ba4164444f833a2d6c17b807f16ae254c1d682d710be075423788c7063a205c489867329da1c6a16bcb51089e0eb403f8b57033a2d6c005895305ee081c58e86e114b6164c6a58b09041e0024a168b2f16aa242450a91e321aa0b5c233846f06120984292881722521d84808891311ba1d5c18b4525846a28544848cf5067e38f402d880b0e8a034c1c6446780fe2d5c6a5859312a60bdc0ea81d117ee006c46a91492a4a119c03c82570a0a3534475838485af254c18e8bb705ae19b2227c07f16ae23ec5ac87b90a490eb603f8b570b260fe41d68817089d14966a58b08889f067448a8b5a875b0fe403f8b57033a2d6c0058953040e2c743708a5b119e23543d383251612245c0048b2f2496245428f87d316a2083c86a8f9506c63bec3b185c70d29067603f8b57033a2d4442787d31ea9067617b807f16ae0eb44a9844f0a4a067438288c708dd1496227807f16ae254c17b88fb16b2081c58e8ba7126a205c41f8bb516aa0754392846f064a46a4584444f80fe2d5c4a988fb16b2081c58e83f9082a2eac597859110aa2354192907516110eb64a983ad17561acc2c888550e36118446a43ad92a6052c0ce8bb5118e3b720cec59112a63d545e888cd23e1052e4a98ba7126a0a6c5da407f91f62d641038b1d113e052c5ad819d16aa01fc1e28905082a2a545a88725103225345d88d9112720824108844f14922fcc17489fa80ff0eb40a58b5b129601fc1038b1d11f62d641c9839516122bcc3a994ee875b2cbc44f8207163a228c1d28207163a2cbc195819d16aa052c5ad894b113e0bdc47d8b5914b6037c28f86b3129a0eb45a880671a2a24e41fc83fb07fa15444568ace875b06745aa814b16b60bdc47d8b59152a50ec4738d5716a608d43d78d8080cf2d5447d8b5916a21c9440c8d9106ba2ec424b8067214a2cfa0cec14b09a62d6a0a5c2f7040e2c7452d819d157a2cbc13683ad047e052a1d6c00b080e24546e9881710562cfc5a88109158639220a5c19d05ee081c52d8abd165e24241368525102e20ac5a88739101620342a0855e80b70a9c15083ad003614140a5805a8abf296c4188463142227142ae86e10abe022c367941e8abf1ffc21b8cb08a830a9c15089090336006c282814b00b64ff2292c9090dc22454489845710de2d4c39f85250d222cfc0848e5e8a4b0fe447d8b59113e081c58e86e114b60c5c23185b7067e01c41f78b09010235f4579920d00ae1466803894488af23ec5ac8a5b127224ec28c855d08ae) (ReplayFast.packedGroup 6 0xdc093905a82832ecc471948c824f121c08e40bb80de2c7469288fb006e2d640378b1d169e296c05d8ef7190a049c5a88dbb21aa28fc2ae86c91b3228040a09156824f049c59f82d720b50b8617689da85af049c59f88fb16b200dc5a7867305ae1b240378b1d1dee1b1c52d8917080a28fc5a883f90b4a1b0c05d8b57078a10e419f90451c922d542a08b090ed651dc0d789ec85af0f1401b8b4f127a05040c7d41f1975050601b8b4f11f62d64308897c824f23ec5ac8037169e01bc58e800b0d12182c4898917080a232447d8b59001600dc5a7860b00de346c58e40bb81762cfc8d288fb16b200dc5a7806f163a1ebc05d8b3f03b6243c98381270c16296c0c78b091226374c231855d0192050485a894483b71014419891a831f00dc0378b1d01762cfc4879307234a08fc70c82f9077a19920a0c8e10b961cbc39680e0819321c40644127aaa6245a05dc86f0176096409388fb16b201bc58e80370f5e2d3c0a081b7047e3bdc0c741b78af623f20c7ca5b079626ba0a0c8fb16b21ebc4558817105632245a8412791f62d640378b1d006e1ebc5a78a5b16aa2b34435801d285e08fc77b82e0817723ec5ac806f163a00dc3d783c5169e296c58480bb046e08e40938b5510d6007440d93e925f63bdc3d1945c824f02ec11a833f0872242417b838d1eee048205dc8fb16b21ebc5668b55121202c443787870e42397a030c2c7139e27fc204806102f6063a058c2f70211021e207833906ea0dc41d8822c80df049c5ad80b101762d5c043806f049a0502043c127016202ec5ab8037169e2d6c8c381b716aa296c59f9307010e4bfc0c282d7165d02ee05881b701422d52058cb5301620dac5ab40b181762d4c1ce812716b6076c2188439087e2cbc1d68b510f4a01bc058863f1ce1076e0938b5b16a600dc5a78c8501760e7447d8b5914b616ac0ed8b2f1fee3bc422b8b510f4a01bc738863f167e027c17a905901450dae0938b5b006e2d3c52d81a9187e2cbc21881da824f06dc5aa89010abe2d5c19b84df028208d40f785b1024e323c5a88cd516a509ee4148401122906de05d8235036e12e41b583a316a609ec1f543a3873a133c266825304aa4a6c08f90b886d706dc25c80bb11f62d645ab836b049a44545a9436b806e2d5c0db80bb0fce0dac5ad881b00de357c489436b806e23ec5ac84df084a080c0f794cb045249fc1e392a71cc506de05d87e7240a00dc47d8b5906d6094c12682550b620e8c26f8425036e080c94494cb0e6e0f1c2ddc7c12a3d0f1e19b839d0b5631a4a7d8468874723ec5ac803716b624340378d5f1cce0f1c48941b7806e02ec1268b0904a606dc11a894909be0e8c57992a91c062234a80945504590e8e26f8203084a0e7401b88fb16b204941cb8261061234f21b5cb53017608d46c081b791f62d640db8b5304f61ebc5ab41b78f4e02ec47d8b591b7e09341d182550b622c245ab87b916a233f467581b718d109ee47d8b5916a61eac3d9836b16a102ee1ce85612a6e10c419b8389127621a405d8b5522422d4c267951681771584218839d055641a4597814116ae54dc19b92bd071209ec5a9855f16b60eb45a8836b0e720cdc1ce825900de02ec3b48121094e0a0a2afc4251eb905061ce80370ac254dc2188337257a227c796893b127a2d540a0827b899e1242137cf2d0862157c0918561163a16ec47d8b5915e600dc5a78f2d0862158458e83951b721b248c38a5b04b20e941558b2f04f642543fd89bf04de22ac458881f10b116ee01b8b4f1b721b248c38f2d161245dc87389db16a20b7c43d801b1d262d4a2b0c39d066e0e122afc43111f62d641c6803318d20cfc5848b1d1a522cba152caf3054a2c22250c5b10552536a227cb5512ea24e21d6c8fb16b200dc5a78a5b127a1b243638ff708ad0bde1d682f716a61d1c01b8b4f11f62d6452d890112122d6c597844f1fee3bc464294970ff6256c5ab845716a2088441e877f096a4cc222bca79147d113e4808b5b12122cbc0048b1c85ef0bdc5f643ad8e8e00942d28a6085ef00dc17b86df0ae615bc6e042f7837a308a171d0d5041e118ca408977216d0b5e4848dd1066e1cfc61385b104a60aa464f8e6e840f2f746b141b58246181a0b8c6131e8503de084911b01ed050e3ed8a9680ff042488d8ad280cf0a9c39c8c4a80af23ec5ac87b90f562c2497b8b52806f01fc69082d716ae01fc10382e300ce2d6c17b882b10362d445aa814308ae05c401b805724960b5c0eb83a700b2044a02bc05705c6019c5ad82f702e200dc0eb820700fe0b5c5ab881b16aa20ac5a8814308ae0eb403a844f122e0fe430f83a71c7a044c76881b5250112261d3833f243d113e03b80750c5645bc244871680af0b8c0338b5b05ee05c401b81d7040e0b5c5ab882b16a2206c5aa873902860eb441888330dc2296c33980570b6e18ac34a8717225a05bc2278077091314d47a185ed0211113e9ca8e7480af019c5ad82f7167e1a4c03f8869127624e40d582d716ae20cc1038143078a157a01bc8fb16b2081c58e807f05ae2d5c005881b16aa20ac5a887390286115c41888330dc2296c579844f09420fe49258917006e2cfc8e588df00ad00de2db84b50d2a1dfc1018036889f2d4439c807f040e2c74339870923d60be450a916f02120a8485083ed0ada12247b34171840e))) (q (q (ReplayFast.packedGroup 6 0x171e2d2833f12123ddc6d681208af73f8422b456b867e385200ac01508ad13ee19f890909ef16945e94487a4be115e5ff83a900760ee409d8f37180e3a9209dc7cb18e204ea227ca2b1675105e27d84f7151510263a0812107190fae63e80f687970cdc1c48b97233902962f480a5096a1ddc50e43ad8aba48621d1c7391cbd0dd63a38e2485f308f40f280111b110bc619f8e5f17a61d0c3a08cc702423a9c1c6426f87420cdc7a68cb9276d06e630a913c81631cf439b8a9f282e0e84521406f91b646f202bc73b29e5011e4998cf5054231f201bc32f1095002e0dc8b5b04de2d540378b1d11f62d640588b5300ae0024597800b16ae00dc43f893b086201c4584804716a21cdc3de87b702463a6c6884037806e2d3c0dc8b5b01622d4c02b837500de2c741378ef714b62d5400e8a3900ca280c005855d05e2022436491d285e3058436387fe85c71b24a90893885af10dc4bc426f81622d4c00580a116ad002e0dc8b5b006e2d3c7ff80b116a600dc0058b4f0d9206e45ad806f163a23ec5ac823f230e3bdc0048b2f14b615743ff8071142e2c2457987bb1ff20b8c3728b511a020be2005c1b916b601bc58e88fb006e2d6400580b116a6015c1ba823f169e3bdc0048b2f14b624e4a0f826f1b324bfc4c486f3260e01c42d988a5114e2c244b789b31a0240845a882e3009d09be01b81b916b602c45a9805706ea507c0378b1d047e2d3c77b8a5b04de21642ae868d0dd909be01b8b4f230e18e202bc0570d8602c48148b5282c30fa449c405780ae066c361803703722d6c005806f163a2d3c52d8b5104de00240b0820f1b7624f486b90d51dee1e8c6bb4161961201bc58e81b916b600dc1378009165e2d4402b81bf0336027436180b116a62d3c52d8dbb21aa3bdc49c82d708c621a443a844f16ae242419287c9296a5264925816084df2d4402b81bd037e23ec0588b5316b21ee49d98b0880af1b0c47d803701622d4c5ac86df0a96133c2b9826f16a20b5c02b8e5c85af02c45a988fb006e06e45ad8b5900de2c745a78a5b127a24e4178800921aa36ec77b8b2f0f4628b40388a1716122bcca1682e3110909be01b86df0ae602c45a9809f249106e60588b5305ae09bc1d181bf0f2e0b5c13783a3037201bc01b811d150a2cba1d1c0b116a60b5c01b86df099e4ca2137c0b116a60b5c47d8b5900de2c7401b8b5104de2d5c4a483a316aa1c941d686df111e0f2c58491a9102e54921e5c3250f923c921d6c94905ae06fc0d983ad064a0e9423843ad85ae23ec5ac806f163a00dc584811d23522cbc40b8905082a3b5478343a384de2d5c05880a116a509be5a880b116a60b5c0378b1d006e227c1378b090d2e439c5aa873f075a1b7c2b9856b17ea0e8a1d6c06f04de0b5c44f869703722a12137c89f01622d4c1378033129909be137893885af23ec5ac806f163a02c45a98375121e00dc5a78a5b05ae2c2408e8b2f120a10e419f8a171b262a941d6889f1766261459f920d16a232d446f832f14ea3f0452a43ad806e02c45a9806f04de0b5c08e8b2f087210545ab8db916aa1cfc50a83a38b6247ca17bc46d08d2252404042d7816204c45a9426f8d8609bc0588b5300de2c7447d8b59071e0e4c1ca8b0915e6093408d8cff25a216c4953860684df02c45a986c317da23ec5ac806f01622d4c3618375006e0bdc5aa83a3075a2d443cb8b09023a2cbc4828a1705ae0cfca6e8b57129a094c3dd826e875b2cfc47d8b5900de2c740588b53006e2d3c52d83ad02622c221d6c725041e1ee48cc8763237e4f8c56a91d513dd0e8e03780b116a600dc218893b10d22534a9b84cf08724bdc08e8b2e85ef02c45a9806f163a00dc17b8b2f0066020a1bac037169e23ec5ac860b17da2cfa019c73f049a327ca9b8cf3006603e409192a525750bde0588b53054b240420a8439067e28542d88bd282c3285416783f107de05841538fd481630a9421c88fb16b200dc5a782a5078a1e0c17b8b570f5e02c45aa886b267236e49a58c8501771b2417040b181620bdc5ab80bb16b60a9420a806f163a28542d88ccb16ae0dd45a8873923e50dd6361886f167e00dc5a788fb16b21ebc3058cdb097217f43038623021a2bcc9068395025a1b9c3758a751f0222a217bc0bb16b602c4152803705af54044a48415120a3cf40358a07197a2edc0fe40b181762d6c16b80b1054a24145d98b5710de23ec5ac87af006e2d3c61f893903561b1c17b436b8f0e1e2c39684ba85ef0f144ed8e5f05da3d2216bc0bb16b60a944828bb316ae21bc47d8b590f5e2d5450b8acd046a09ba152c8fb16b200dc5a782a5167e0dac5aa82d716a21c8c3d58b2f01762d6c0378b1d023a3f3ca4b8ef1190a0bdc2cd87ed16ae27c44a4883f0976371c1bf42f79996525c7788c8505ee336a152c36b16aa0b5c5a8872311f62d643d5806f163a2cbc19580bb16b600dc5a780b12a3a2d5c56e886f0c2a0a946fa8c3f1272447c1048433086a1b1c5f742a580de2c7447d8b5907260e54152436b91f62d6401b8b4f05ae2d443d5806f163a2cbc195836a85af0b5c05d8b5b00de2c74597832b0f0623ec5ac8037169e04743ed92c716aa0dac3d78b571292213c192950106fe55346728305175601e420b893486d721e439588e10f0a3afca4b8ef1190a0bde5dd946285af2cbc05d8b5b00de) (ReplayFast.packedGroup 6 0x1992034c0691691187e3a18741066e0e84a0b92710c3d2a5e386881b0e112a462638dbf2ac52a3e3e08737098e4244a6e4853897627ac4f8885104761fb23c7c8530f1e3292429cc2517ca214c55548a7963e1a5c488860b114d2a1e1a483951236002458043af91ce239408d8b99075e410a530c32b06b9187e39b861e946b1d0c12994f8943322ac29688b08497092ca8d47998c3653b43cc801a860341a418085aa840f53b410343db854e281a189c3db0625025e012809684371eb410d4003865a000a062c8df018927363e48a868eaf23743ab41138872044a2ebc92114c1065e0398196876b0dd41da40a58bae0292002c81b0009243647589cc81631cec058485b920a216a35ec073143118ee31d86bc921718ec48646df8c761b7a35fc63b0d7d1aee31d86ba8cdf18ec63641078c76041a28dc63b0a35145631d851482db18ec0b6400b8cde002a333c667001519ae335800a82cf059c005450d8a1a002a351c6a300151a9e353800a8d571aac005465f8cbe002a0afc15f001505960b2800a8cbb197400546a58d4a002a283c50700151aa6354800a8dbb1b7400546d58daa002a369c6d300151b46368800a8d431a84005469f8d3e002a34ec69d00151a6e34d800a8a23144400546db8db6002a281c5030015144e289800a8a17142c00549079eda002a2d6c5ad0015169e2d3800a9207240c00548c19216002a105c907001500660168018805700ac10540978742025a10dc0110435000e0018a34831b23040c64a8b921e511a543c3b117b529ce62890a282270e9c08949919b762642530d3c521bd029e1d880a694bb33a481a47bf8f8e1efa2d4c5a92abd0f9e22683e694b70e9ca8341fd8c1e4d7a0cbc19703f92956a2586ea94934c2c3754a43a72e1baa1dac9090769036631380d8814b232c0524a318f563002517c0771789038601680e0945703e462c4a1d87425582508c7e119f128264a58f6493df00c44f749cd8e6e510a4e4c02f1399185e01889c88bb353b48c84341887e3b5a0d2c341034902c619e80b0868b0d1430b4489aa6e1222141c745050516063e38580819f0e7c06745d58baa17620a6c9090299281e19f8e6e940b185474e4a03873a42e24ffcf032a55278630d89e080f7252c03d49f5911a52da4f6c39f2949273e3ed91ee93970ec496f49af8e7a496a4bec9091b5925e6484937292e32814375437592120dd20dcc5a50371016e154805a8d6f1adc5e442d390920b4a4b0d2970e11256ea5986e692ab506c38b494da862113a490d3930dd5246e651844e9223362c34b48fda5ae1c5a47dd1ab0dd523267af866491772e3c37348b997221a5a457cee50e59229644788a48cd319a400546718ce2002a1d5c7e10fb63ba217ec11b0c6e16c46b194b929da092490983ab05fa0c1447588e701f2123c40a48a793562c6a452c7c9049a4b6c669889991d64a8a44bc9ab096618bc9f28f5910bd0eae08d83ab071121ee33b8ebf0e191026475874304aa102243cc73b0e7a04823c3c7af0f0d21d618e88d290e30e141ce83a50239005600a914c90d700548804859802a2a3a42ac015150d037600a80dc819700540654093802a024a25bc015096d1dbe00a876e909b0054704483f802a3dba3ecc0151c5d1f5e00a93528f9700549b64795802a4efa3a9c015268d1cc600a8d348e5f00547f6472d802a2c5238bc01516c91c4e00a8a728e1b00545be4709802a2e02382c01512a91bae00a8b848dcf00545a54697802a2ca233dc01515fd19de00a8b768ccb00545b74657802a2e2a323c5e10c5b125c919462986ae10fc70f41a58246341a062c6490c9e06940624621965619e458f40fd8c3203f4548415382a619322edce530fe62c445b591a916490efe00a8b8516fa34145b243b9859e195a1dac80d00b6202a1d4c7ed145d04ee15384431f69039630785c90b9603944f740bf8bb611c2042d519126900ee8948ad51926361c1048a8a802b446400a86210752377409d8aa100760ee47524015946218b4a0c925f002a18a47a983bf00aa02fc332920319220ed4091947924c22e8498e80850c8d199619b925f1ea601543168cc12a6e113483384c30aca4f446048f751ee64f821dac86f1922048ca3c8c7f24c102fe00a833724be3d4c02a862d146218a41df941916ea2da405f843124063244091947924c20ed43908e5319e2191e36f809f0aca18fc7ba9330876b18b4883803b10560ed463b87a71ed102fe518941916ea18b400a9107007618a41df8b6910560cdc05f83b518ee1e9c92f8f5300aa18b466087610ebe080c24b93311b4e414429f844d09d22b6464840bf8e42394c67880be802b497c51894190c5a199488c8ee90c8e00546978a2a8ccb0054515890f24be1f6408e46638d8e2822323c015202a28aa1b3c3670fad18e633d86770c9918ce3f98bc10fe1187e4758970890f24045e941f183e250fa139c2730121114e229829288af2d044fa8e4483f7019456040b7854224241f783ed11d60b3c8508bb9091e02da0acc5472161011e4848046817f213449e4015867e115c00a890b0b4e02fc0fd8f771c6205620fdc3a9090e005419f890b08ae169c477862d193a07ec44b4015802a2ffc01d45f9a47e4c0200ac45707522ac400a457b835e076200ac45714620ea464d857b002a243c22b884d2602)) (q (ReplayFast.packedGroup 6 0x205c42a844f10b62a5c3758d7103e61cdc2d691f283e70d2439b87c1120a1dec3bc8aa519de150c49386bb00e6062c11581f307e9216e16582b310aa216c2274875859e230400d8d5926ea2d2a2bbc6c30dba2c24376888f0aee21d23dbca990dba1eda42dc6650f7a1cdc38b885b0d861b1454c88c10b5a45d242dd0290cc9215622f8082827b129c1f081d302791f4648386668f1b09342f8445f85661994165845f08621e5a22fc7d10cc90b2e40b82b30cca117c3c682cb0e1a19dc42a841523fe1aac3548079044a28bc14e9079118232544758b3f07e121561598665015e117c3c685ad0596230419f8439074a0e1c6198d6f10f2048c0908b0924fa006c286815f0992199c62684948597113c16580af0f1a1c3400a86e70cee1c5c608859d0b363afc89086c70d921cac21988f110aa27541488d888f1b216c38643b78b5a230419f8e5f24522cfc87783b71612130c84f45d59182491449686a9248d117e2ea844f0e5a1c3433b8015015e1b9c15986650e2e285c3b78aab1d7e113c38b86c90d8e117c4ed912088bf1b9c2ce87130e2e1b1c2cd86c908be1e34174893a8f1b2d5c3c64b5b8036059c261873b1e192d5e36185991182166c2ce85970e2612e4a31909f13d64f0c42882050d2d2aae3958ebf0d861b1436486c7118216b489089db05d21fe42798bfb0cce19cc2e445d58e1a0acc33285d5023a0e7433b873d066e1c5c76085ad17c21d5239ec7311d7d17561598665102e1bac08e8a97073a175447188e90e7a1d522eac39d0fa61de4093c4b1094e49b40978ab2815f0acc332870d102e049c3758a97015e113c6808e410cee175489089ab886221e460e45d5823a23ac47488e30baa247a057c2b30cca340409386eb152e0acc332870d002a216c460881716ae26ac25987d31c822aac30a81b900aa02bc475873d188e2d662768c1896af19dc40b87d5095a0b3c57981671182169c49c91210d8610c433583f116a71a8c9254af38e7a39ea229c2e908a5216e5798676895b1cec2568778824f0acc3328717102e049c20a885b23fe2524352862f8d8a340498041278566049c5a98676824f049c1598665102e2d5c2d38903126610945d584b50bd218bc2d3870d024a20743c8866a96af1c5c760870c824f113c15986651196049a5aac7370f863bca5a9cd010cc92d46414866a96531aac5944b4f8b4a1854259905122223d64465910300ee18ea5a5c16707ed2ade2d6946e8ad312c471f42cb8e1a0b2c2b4844f156e1c5c19586971f3a16aa59dc30102364aa45848ad0956f0cac34b8329023616ac18085ad161241a473f84311d4e2ac204bc4ab012d15a650b82ca85ef1b141ec42cb8566199440b82f70dd62a5c2b482cb073a2cec2ea876916961e943aa45d5873a2adc2ea8aaf22221d5259dc39d0652205c59d88e916963e94084925315652d2e3b485b09677205c194839d0f4a247c3b487559cce1d545d1491f873a3e9455984b50bd2311c72048298b4e2074843465989e6199a165c2f70d2e15a43758a970cf6237c15986650e2e0b2c0fc86e685971a5c195844f08720ca440b8e4115561cf443c8c1d1831015e21c86a30d4e492c9fe807907de0b2c14e805702cd15a647182f70dd62a5c159866510521a5c32c856890531c34375882911be1c5c389832b065a0cbc22788c10cf21b1448f84170c91247e77a86ea8ad30acc3328329073a0dbc11082bb05ee1bac54b870d0e2615a422783330662247c0b794e3152611d4402491f91c611622b4c8e3190211669558ab285ef0ca415986650e1a205c17b844f06561a5c21285690e62021449a89491b721c22042c8e309be08a411382211f0e0e74212891f119610b422c80852336150c9f8877907960e243de927e8ad30bdc227832b0d2e0e7421283290e2e15a4499874f085a2acc72286a885ef19ec1948717120a105421c8a85126624b41f7818b1d6a25243a78e4516761aa4a4482f69677241420a8933150a0ca421c83ef073a0e9434b8aa516760a740b3873b1db12cfe0b3865d0e7623ba59dc67311be31f46a786e6965f10e41f782ab1b5e11ac766937896531aa403c4b1d8c12410a58ac87d19052bfe3ff89d50e4a2fac6c4801108fe310c3c687ad17dd2bce760871692eb25d449d4ae192925162159c74b153e54d440b82b30e2e1b1457042b38e9654d454f82b310f62bcc34b85b715fe24f2584c6dd0db6006a57fc33708624a742d5839d18d252742b04af38e2e205c5708ae79586417c33d4ae192922b4a56cc12321f12b4e481892d12561aa45d54acf91ce24aa561c7c715212b061c8867a8ad325242b449cd8d165282270c741024243e226ec949084a0aec26f8569126a273448181950d7601dc8d1822d20d23c6a159c74b153e54d415986e71766238c5e186e685671d2ca9a8a9f0dce205c15986b717550ace00a8bb3120a23944a4874b126a1ae463e83231582027404d94ff1a6255348a484dd0fc213842f38a5b14063f6c1594ac1929224d463e83230d722ecc3988ac103b245142374ac1874e45142354abdaa6e4bc2558d1210ced0bee30c8607103a133417d462f8cf618bc65942f19cbe0bc43a184090e821b6c0b383b69543391438b4a7b94f61fe237bc0db13dd154e1cf833712661bdc1b8842d0432088c2d88c7d0aa52a7e38687091032) (q (ReplayFast.packedGroup 6 0x521208cc11911ab188c684463580a61f6c2c386351e263ebc77348cd8a22202a42cc7371a15214e03c815f0cd520e62248907103f144440dc6d30ccd1f4620884131e851cd636486c7126e22c4a088c970e6a0c4a021c6c50cf2010a3d8c50b0ccd1c3e21483e08dfb21bc3d7878511c2332c2cd859d0ab61b2442940239bc6008a37dc85319b516560af800a8a7f185482892dd098e2fb402a84e90a7e15942ca46f9a80a36e2377c7b10f5e1cb22f9c69b0b4e52aa2f7cb7510362de22f5c349072622ba230cd0108c116465bd85eb166d15b627683f088c34f9430a8cc503721f6c607873b27e2087e9878600815f02bc0108a9f152e1bac10f901d0dcd0f0634f89030fa1087e0108a9f015e205c10f84c308c2186c1e04461815e008454f821f09861b5c2c3861b01ea17f408d85b10b5a015401284e909de12c43e0851b262d10ae74d8d0e86fb19cc8cb869e843f008454f8a970dd602bc40b842b043e0df2228d44108a1087e2db87090e1a186c25f8461043e23a443c8de50c011186263867709721e9c621421f8c361de425880f912962a54569902717a2107c4728c630d6a2b94a70821f02da042c0f4437d80422a7c1be873726890df640b8021153e2a5c057861b07821cb421586eb0e9e1c34384881f0e2619dc395894b152a2b4c20f88e5178e113c2fe867b0d8653b416f837d0ac21a5c7c8893f07fa0f2421a8a7a86fb186c54a88e50bfa53b430188e712960df417a84610e0211c22a7c2350ac11186632838517460bd42558bab08d51146974838688570084218935900421c3454f8a0b15610f063ed8af30b62180c43c8ebb02410e8646081670cd50e6e4728a5086f310ac15e425791c62f0a0f8c8c10b5a397a0ded0e91329034e03b80730d7d033625c8f14804306f406680af12a6034ca5e8021102e02bc4a980d3126a54d406681d103e20de2069c021019a02bc4a9870d102e0f0434f8c630d661ad419183a1073607440eb870f0cf6052c447845108d60e3c1d2839d0e5a1a5c07387d30cca083c1af83290656113c5428d930cde041c14c825701a634ca228c1d1111e19dc39581d70b6e10e421f8451089e117434b83371f0e137c1118ab31e3618fc617838888bb16647e7439b815e0f0463183230d3e166401089530e1a11bc6d884392a6e1a5c227839b0cee112e3958fce8743254c46c8f230e1e0e821e0c0af04d20f02224c69d0d4201e21e0d535019a02bc40b83798fa6254c2c988d9063a3d8c973805508ce186c41c4021819a02bc4a9881700425424a9a85930fa6186c46c84610e390086057826908ba02bc4a9881706f23d8c0104379887e1124aa6402188ba02bc4a988170042233c468858b063a116c1bc801a8043205c057845d12a653fc68c83c1019a02bc40b801b209e0084225445d8fa60f02225c44f0cf61cb41fc8953013e162c14d871b0e2a112c22e84611b2e19b46e688790bde15b43348f910d2e10944858e648783033405789532a6a2eac2c89302873702bc2c58953102e22345d388cf0f7a54d20dec6e7015e0e6c35781bc87371b9c05780cd268106f6057878f2a6903360578953102e0334a9a81bd0736254c49a8c630dfa1be45d383230ae60e86a9b846e87372eac359892a837b254c47394ed087e0c740de8bd1126a164418183850c3611747d641bd8dfa248c2374157952a238c4a985930fa64aac46c86ef17a103363e98817015e254c0de80cd02ae346400d41bd8b1615cc467415792a653fc23340cd92a61cdc795854f03a206f46348e9b2766190c3bd4021815e254c40b833f0872008446080cd0df638f41f7815f02ae01e41918299053a0f0400d89070ae615b4333415788720cfc46080cd07de1bec4a980770b22055c156801b1d9a1b4c281838d0e2a17bc33340cd918210e419f89532496164406683f702ca1b442d6839b0cce0c0c281801a833b254c0ce4021902e02bc010924b0b22254c1cd830329da4c0a181c31d060623521cdd24b0b2210e419f895305560e3422e8fa90be61c6a0f8c7bd1e550336925859112a603340abc31d05fe2352066c411055a53b40fb871b08ba0aaa010c0af102e2b84a9a80cd08720cfc0108e3d07de055c1928323063a2a94765913482af10e44a9846f03aa07443378156804302bc40b8ae12a6a10e44a9802108de07540e881570cde0fb414e885882af10e44a9846f03a207540ab90b3013e0cfc57482ff071a0fb40ccc10701a5055e4a9801b0fa63c8a010c8e3015e205c5709535019a0c94191831d143a0084115877b119a0e6a010ca1d03aa0c7447180cd087228bc00d815707da06640f880210ef61dfc2ee83a0945f254c2c5829b0ae6119a50ec32310b3238c9558078819b10e419f8953073a103c6408cfb08da11ac1b882290442074418e82ad0a420fb44608107019921564a986d503a252f237dc8c102ca1b541f888ed0cd51b8e2cb88db0b3a166c33384f30ff245740f286fa8b6b164c719448f891e1b8a1d0c953064623348b78e8703aa1c7a165d2ab256249ca159c3a11bae2872057c2b30cca205c1658737015e1a5c42c8855044216d242cc0af066e1a5a42ac2b30596199438b8855152e1d3c375885929b9216e24b8e3e90ab0acc16580af0d2e199439b87bd1a16131c22fd33503e7048c50140af88be0b2c05782b30cca) (ReplayFast.packedGroup 6 0x11e45cd457f89fe2ebc2bf4be7910e405a5f2c6c3124f16b485742118e461eac66193e30baa1ff44988037042254f2343c901178e19ac35580788bab1c8c3d58c8527c623844a787fe888719cc2e5404b8d0e012a1dbc9030b5a283419f8e5f0e7621e40b383b707422c2422192ce876f175449383b697bb2c248574355970a2b5439293e306a92f6e2d68bdb06022c221aac94511c20cbc4f785cd06aa4c12412c725104a2f725f0ca35120d10262d68903066e1384477840916112f76106876097b741a408d823522f2181a5c2cda3170913867e9833709c223ba5ecc90324aa4bbc5944bc792021aa43d84bc5898e3704ab14bc199aa1c8c5dfc6c90d8e24ec37e82ed0656276a5ddd1691c8900be33a8cbb18d500b6018802d005e47045274bb1976236425dcc7c115212ec65de953a925b2c9476f8b1e8837241420d892c8bab49142ea86ab191506f60de846297430cbc4f78cdf0ec52e5e40b8bb50ebe05bc4f74b91841e1664392825b065a0cbc56a8763170227ba5c7c1cf15f12e2e5c087c3170b2b542314b818b321a048e84b7d8ce6318c1be85c9056a126c07041898da206225bbcfb316412b5e0b286d50cd516be30d87c10b5e03e43e08f7915ad2dbe5a28b2323962be25b2cb49164e472c57e4b558b5a1b4472f88790c012b5e3e084c71b7e5372535cb0505fa2bba4c9c60f14d50b860d582e0912716b436885fc8ac738c409043f393260fcc44994ec87e7264c2b183f293271cfc2638dc1132616c4a768ba4946f1cfc3e78ce084872864121449d8ffe1fec2ae8a37093a350a0f3c1e704792b2e2d68ba4935f4f8c22945f5a10a2b54229443d88360ce44828c630d3e48b421e85f5009226ba0f4c89703d12afe107908a956f1b5400d4243848622c23e1c599093a42ea3cbc15f22c50ea61d488848f1b1cdc3e1943b0f2e0c143c64a6b8b321b2c4568a418d025282504c903156d2726368869f0b5a199a4dcc1ab12fd114e6dc8f2d10da29340d58452935f3c6c63a8ee08743241c1d049798e7221141ba8cb7021231f439c884523fe0fe492384b50bd2035c3194037865a00da4acc869128f308c5f684c70a9a4ad40918dc11afe1b7c090805521b923662898abe808f24f449c843110d2011a12fce3104be23ba44bc7450a12202a43bc50b001620be44b8165111509fe124827e90371cdc72f441d82a2207440d8193083a3f6c1f5481b941e458c3f9c07307d51e46a6c85148c9f193c2f4445388a62fca0f0c1e113911c2e9a78aca8c9f002c72d866a887b241414e9369087a19ba325c8df0c9d17d60128ee1020e026c77c843c8bbb143440d40a5a82a029226ac13700f10de66aa837912b105b609b80950bba17d465440d58b4a01d419b8ad70bd212a40908ebd01aa4e940b6435d91da09146ab417980ee03620b9c81702e61abca2641739766205c5b0817927a639142d386a5126635c40b983f917562cdc5b584b509a905e65d9819f16c22dec53588170e162dac41781730ce61a940bc864b06ba2cda0b9cb6116f6061c416882f14d6205c4998d7107f22cdc71b918706560d744788209115a26e40b9940e8e1725e45aa84b518fa4cca1aec32b06ba0ff451b8ef1212a461c3fd464b80e2067e5b08b7b0692205c8bb94291ae219cc35289a30d8a24e40c3941f11421bc40cf89da82f32d843628b7b105a268c49c88771142061c3788179033e3712319c77f04060d8a2b8cb6118e62d721b9c75f0f0a2da20a1c6150b4a12cc0dc87db12da04144d78c0f10be1cec89f814327e201e4300858f18de1b0c138920085ff237c1e8864a85bb1b9c2cc87e7015e1c4c49f84350fe618cc340837285370a6c134867685371e0c33b87e7015e164c16e82ff176a1e4414d42ff80f61cb4a6b81570d2e376433242dd8cee0bec03d80550b26251c3f380af18c654245d3832310ae53fc46c81570f4e1994504870b0ae2227417f82dd040630022b8c6650fce02bc2b884e9092e3dfa504c59308de4abc00d861b28f90bee9f681d7074e2822109d0451482084c701418798d6169c48186a5030e2eac20a8429127a24ec36186670cd614dc2858dcd0bc217a417d93d2830f061c49e4abf894a2afa0c3cc6b0d861a9448185a70cd62d9450781871d452d965f6934a8313240c495892f05b6199c3358be703112d5e28886668a3714e428d4b4b804a027c54e82ac967f148420783ed0cde2302558c6eb00822d9a22ac1d508aa3322239c69d089249b4191884302ee11ca27ec7f70fe621f427e4aab8fc209f219ec33d24ae025254fc8eb0e8e1d145fe4a998416142c4094a7b844e54cc5ec4a51920e4d940b3489782be073473c8166839b082c28987451015008e3f089cf112e01e40e980228233073408c496d92da1182517ca2f29b22872517c8eb0e8a059c1fa48d58c46014c69388d4943b0a8485084ed0cbe3df24e8c51109d91cd639a893a88171a2c343840b0f9a27424cac687213217424bcc7371c5923de18f8411054223da41cc9090a221af42f688388d9f022c367493780721cfc105837510161444289850b09da006c92583b8924721dc61048cd8e7e224446648f98416202c4bc850b00f118d631a802291d324e46e586ec850b014c3f088f905b20a12187c877061d051e0ac8baa8047188c02988d50232051c00d80230326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56c0b9838f052216142728c7d055a35c41ae8861095e17a20b9c02908720cfc6c98287150a20740ad841d1d6a1ed41848439067e364c14389050b4a067c9e985db17e605cc47f419f805216dc1b98a85120a397c39087430e82059c4968edf033e46a2184c439082a0e9403884e508d24f4c63e83091e0235c220ecb6118ce2fca0adc33f150a10e420a8a151dfa042463e8a0f0bd212940ad441b970e0d521e0c7b516c2319ca878b1f15aa2fcc9bd81df08a50ebe2d68b09043d0df62cc8675239d0dce5858b111b7254ec6c891870d8a2fe21a3ca7511ba038e07191a881bf1a9406f431f83ce1bf215ec81915aa26ba147cb3316722c6459a886f1781087e5ab866b02ca006a0a3c14701bf105406f8a0f0f2e241a0a3c41512021aac3548a6d00f20a8418f88b5145d037e20a89011266283c2ca85130a22200c16784ed1b2502b657e861116c502462d388d880d31f3c39f8a5c80bf31fc33340479e82105401486150b4a107463e86b9124a16a402382cf188a1b1477e8b5f1e322d8a014c0690c12252c0148a9514b2107c4738903203a024402f85af015a0e9c1d79026815b50a49d595130c1e16643958aed1f9e2bba02fc0690052296406f402989a6252c10f802903ae0e9c08d80f52a6e4f6c3f592d0805301a4014821f129602b4a8486b5051e051c4828439067e017a147cf87073a024c8cd8f1b174502b60348029043e252c147894b1f0e137c1ce80ad29ae4b040ea8f1a851f01ac0a3c9612756051c3078346843f01a406fc609019b0a3c06683a5129604c444a821f0e2a1acc06f9537098615d42fe84930a350a3e1d2894b29da10fc1a0894106ae3af406f88eb11da17ec7e3421f874a161c2c6828e819b240c06640999296109419b82e50682318ca7694d7251e1c52014c0690d5e026401483a7042500a643582bd0d5e18242d2802917fe178472993d3092e12bc10f8bd085231dc4457409980d218242d28ae5013235144a0801a851f54dc06f421f902e3a6419d84b906e5081e3888b42828f2ccc58c8b370f962cb43da85b90be903364a5869f13921b4444987150a6a123a04cc6af129650dc0a3892a80d301a452c8099112a2a5448188e51296107c10f93d30122081c147951328521ebc3958ccb0f0a1b0c066428f96922dec5ba8b39164e166422542078122296454a890311ce2394471894b083e09641d283410312081c872934b0d8610c41c380df1d7a048c280801a84634f4c45d8b47168a4cdc58d8ccb06561b2c36688e10c8a2b3484a87f905222fba103c34127a6252c5378b4916f62dd459385990e56081c6188afd01ce0a3c530837d17e9062659c8b19166e2cd459687af0e56332c2cc88e10d961b341968acd1a6e4d2a048ca9511ce02442128800813316bc03440919296109426f839d045202440ea823080d3134c10f86e100d22d0c5b6909d16d6026459081890cae394c5b487851996156c5668f2d05da06ac4ed845d12fd06260c48319826221aa0c4c06901322c845b68b6b213a087c5a1894b0dc23cb46dc83c108621b2c5c0818917f60e946798ebd01be23ac47688e7099a3f1a0c4cdb91e5a06ac53183c500e2276c5868c9727d2090a04cc06916d62db484e821f1686298c562841b1f0e166459980d70132195c7298b690b9a23843c28ccb06620ccc2ad847710a223c4796409989be0c644728ba51b7101a610f894b0dc212643da809900d21b8c7298c3d0aa2165c2cc869f031115469e987b50aa22c945b98fcf242e2cdc11a8439067e285c6ab89bb15f62c442e580e31bb11b8e370809900d230144a58551164a2b2c3e1908518322df4603455190da03446c8953b1e5a36e45f9825b03be0ba415b83cf13f501a63da8b47267601a43888d152a763cb46dc8b2d0aa219140d5843312fd02663da8ac51f0e137c1ce80d7040603445a3859906fa2eb4a6b8e531d32026496090c31e35126610f894b14de2d245bd8725184e195c9e98c25164e30c456788df0b32166c9f189030d3e1b446d18ad5128a46840708b8509321b8a618c3950bd62bf40eb904d040d30967c384df01ae080c6124c2796f61c945a48c27180a2b3a613cac5073a166406588e0984b1d841be881729ad2e963618ba48e232d1c58d8b9d0e212b2e3688aca975b10944708329175a0dbc33982032472535a602c5970b321b445d2441b9296106c0354ac592061a7c5624acf96922c9c5bd8c050ce6096c06583a71bbe2bf21e0cb6d16421a7c4a5909d16d624ec6dc84310d8601ac5fd83a519e6037c6b78acf0a760f02610cdb92a761b0c32c4c1984b62384390949117f62c44a978cb5074e26ea603c7b511ba0cac2fa8b37082a01c449a8b11102e46a22fac8190be901a65a3806916361c947e785f4980b252c392825b01960cac1d28b3910d62c4c20a820f247224d221eca352581106e35a84d3129610f420d421fa03a559c35785a50052184c5ff82bd004e1adc6a28bd12a6e3a6481390e1043d2ffe30985a515ca00a435795672ab254dc00d82550ac24b4435b8c2317a23a648704bfda17e32825fdc8a328522ccc70080d0857b1abc56294d709be0b6415e4bf5902e406a29bc5370a292fae5a28c11168d2ebe5c08c0b06a92e6e81c8d1f11c101be070806f06bd192633a804b8d8a166497f896500961724324941f131a) (ReplayFast.packedGroup 6 0x4a22068c0290076137c101810f04be0cdc72a80bb030e4f241eb80d103de21c2068c25f030e00ec1ce84df084a00a41168ba305a2028c26480d0830f00ec19b839d030e094c0d28561071251e421887c4830f097c01d84df084a00a411682d10146133c068c0290076109426f825f045a0b441e384310b62043c19b8203073a034449e8b610d86181c0c38c2e84bf043c01d84250052124c5ae909d051e2da45b58337084a0b9426f821906820ab405d85b10cae3e1c722825f12062c2409187dd0aa64d5c492866a8927043c014803b084a137c3da828f27a6080c249890301a239145b0449389be394c21282032472154a1ebc0d1166d0a3e3e783d6821f00ec26f842500522404249828f16ba043c243c3c1090d043e01d8493051e24041ce84df00662da4437810e8927240426f8f87066e10940148cb91bda29b450780f11caa124c10e8aa70a724e7a249ce55009208b43a2807710261aec2894301860218fc8344347868e102ea9b921e851f240401d84df084a00a414783c10816121e480839d066e0d9c1e58c2f1ef636142d6841d9f3a15821b3c90109be3e1c35b933f06cd102e0148b5f1c4630fc88f84310a9d0f061ce8337068e54dc051944125110d1e39f8e5529b21c2c960431f834a226a147c03b051e0af67c384df043200cc21282e51202035c1ce83370b62043c1a0836722d231d402082a596121a1a147c4df006624041ce80291c46043e10c83370b6223bc3a28d791d7903ee8cd8ba2817710e46c9403b805200ec05d80fb021e42745b58a17166604742b3865716d218dc08d85b106ae097e7228b09286a181a087c0fb017600ec014810f023a159c9e98637023616c41ab8e4517b9043e05d803b021e285c20e9428821f02ec01d83a70ace4f4c49c893b0d8610c4311899c81f702ec01d802916ba2d84633950f163e1c948d48b0b0c6e16c4311810e817700ec1d3802901762d7407d8b33023a28dc5b4886f199639145f240fb942e00ea05dc901007600a450b80bb01f6047208cc11b054a04641ab8c4081f718dc2d890af0d86046c1ab86370b6224f449c843110d2307412f82a4817703ec01d80bb142e294c59682bd166a0a3c66542bd82362f14434889111363914a9b86dd25a21e6c21542a58c6e188c2d88b98833f21bc5df893881f704d401d40bb807600a450b8b31023a0e9c51b8b5f1c46335407d893a807700a401d876f0176298c5ae8af716422d0c0738041033e2ccc071909d16d636e479691870d92276c64b82a510d62c344ca88b127d2401c37290bd1a9e25ec2cd8616854b038c20d419f872a039c56e90951de20cac8c387ff0ff61ff48e58dc9135225ac4cb83fb042a00340888b8881c7105421c8a85067e285477e8d93054e016c18f40bb805200ec3da80bb01c60a94148811d005a067c21c833f040e364c14382bd221a2fcc59242bd8f6a0a44016890f057a26ec5888cb51b9e083c46e8a7529ee102a152c029007602ec07182a507c6106c8c3934b068e246c47889d507822ec422ec39515f50d1e014803b0ede1ed405d80e3054a106c980934b230e30f422e88f1068e27541e0441b874a105421c8a85067e3ad46c9858509ca35bc15642a584b21dbc3da878300e2461c15290951de21ffc3fd89d507820d1c09c8395148e2bec5c58bb0868f1ed47789187212a1ffc4ea802d068e2e1c243835515f50f06592892d17610d1e5a3933b1c8a2ec2152c91b166e4a0c15e8b1881c71dbc3da8a5f16c22bd458f8b4107820e5420d40bb805200ec3da890101760a4408e802d01c6067c20a8439150a0cfc50a8efd1b260a94153805b063e0df45dd431f920205940af8167120e006c53680790e8a202c2b98bc6833f0a449bf93ab160a2bbc58c8dc901ce0d1a071c7b5052200b457a8b1f16822c2c073820f196a466446e80e31bbd02ee014803b0f6a0e940cf8147006630f412c91870176246c84a8ef10ffa26cc09c831f072a0cac57c87230df90c7e59187670dfa079c66a413995e20e5458d40bb805200ec1d2819f0ede1ed48c38147006630f412c80bb0d92117484a87fd136604e418f832b0baa121c57c431fa21e2c8c3b3831f223d121e1958b8701ce472c1fd88f282732bc458d8b451b0e04e222ec28f165902ee3b787b5230e00cc49c893d1996443c8b480bb11e22be419580e727c6253c6a785cd0eae2382225c6c30d8a16b42fe41479202105419f814706fa2e720cfc2590f6a2bd458f8b41072a4f8c51b8b5f1c461c8c61f911f1996330c17681ab17dd00ee014803b16ba067c5b58db90d861b142d289030d4a414433390671c9d067e01d8029061204745998173950a20740ad403b805205cc0cf803b2852047420ed37f01a100ee0148173033e112c3da8a5f16c22bd4633950f16622c7c20e8e11072a15c468a90cf0a5200ec229c3c91e590c2648085a506ba1854718953707d6130c03985a91aa1067e0cf81730052061c8c38453023a2c1422e951322620c24665445d8e7e16942438bed18460e049884453833e112e0c3843106bb0e9430a8ebd1ade1fcc2d440bba30e00cc59a8cd50176332a184c6c913b5067e0b9802914be2bd45988b1f023a0e5456e8d87027200cc5af4139a12a1ed43d48723187e335466188ad086a2fbc416813882e700a420a8439150a0cfc40e8eb51b26)) (q (ReplayFast.packedGroup 6 0x1a5c38b80470dce00cc33b86650092038c22786570e120964389867b012f025c2ce859b190a3bc437d409790de332c6a786e50e6901260148ccd0e11011e09a830880770e7419b8347078100a601d8047005202c42468f8709be09bc1108097009100a6023803b0052032c08c80d0819700a44818047007608440658be51b72332ca149513108a0e9c4668e3f2a6e138c90f40cb807600a402389cf165207bc3298be5127102cea868b1e805300ec01480b301962d8c5a486c50b3219d406f81132856241420a833f239d044e329893881bf00a40658b6301662d2433a860b0fce012a065c0b3008e00ec01480cb023a037c0f183a715b6105419f81130176074c5528c8b1ae21dfc25886ba81bf032c01d819f0d8a037c6658047142e544a0cfc029023a011c09eca171661037e39c884512021f047ad8e3f10e6224425884a7154a145440940cb8166011c01d80290196194c72283bd16c22d042cc812b16be304419494f51c21032e023803b108a1ce44e787db00a62bcc3bc813d094e505a059c029008e032c06f8c670165037e317803a819704d402340b3a28e24e2023c03b0166123426f839d04420624023803b01663e1c06b839d066e00a45b1804116923e9435b8ab28167011c01d80b301960346108942a8197011c0688b49016600a45b18afd164e0e54537803b074a043c0658b7b0ca62d946e4893b12720b0c363878d16ea0edc3958b391b0e0f2429388ac81a302cc014804716c62bf459383950076037c068942b034a194c63f40b38052011c5b18afd164e0e5401d905f1692037c3174047807602cc24684df073a088402381899206241c3aa4047808e02cc7c38c75150a00ec26f82290442035c1ce848d066e00a40a381891c8a010499d41898ede297c5b08af518ce2d0458588fd166216642e589390cfa4fa44c98f2c828f109448088450e7213d4899842d0a721aea059c029008e00ec0598189023a051c108942916322cc4436819f0e6e1f0450480f9094e33da108ca85067e02ec0af8165191635c4594865f0cba0a6414e8b5a828f00a40c4811d0166051c0f1d4291dbe2cc20a3c0470166241420a833f01760a1c0a38e4506fa4cea0a3c029008e062408e80b316c2319c10881471b7218f440b87f4831302cc01480470076096432981890256106c1168191149e22e458d8b2516462c643958ccb0dfa1b243638331267242545f74191833e0cac12f8191072a472c9a583fb07fa0f2421a84331b9230ac8c38931115a078c37e852716e506465238afb03222be2147c3952081097e1958b47168a22ec9a58beb199610d421986c70fbe4ce4118d12717dd067e59b8a53165a2cd43d7872b033e4ce2116cb6112aa2d7c598872b199630fc21a8433066a1e120c8c72b0df9062601d80b304b200a4023812b08360624118859907c62d845af8e11182102ce01480470ede00ec3a588450e7202cc071810f052204749d58b1916622bbc58280e70f76401c0c8951310de265411684f50ce6174485e8ddf08f6185a116c3f9175612c43194191908a1f0471f8873092e080c26d8a88821f1ce43ed8873044a043a059c03b108a00a4023876f016604740a386c51272507c49e8ccb10d232ec33a8cae816700ec39c884512021f6c4398779044a12c4253870f07c213d40c58191150a161463d80b30f21084657a8b1f231e2d020f7c73903ca0e9442289011d0213d45d58427089a3af46b7938e83cb240420a8439142a53a2023c03b0052011c2468c99014a240c48e8b4e838b54dc22840478076011c352905a834b1a942d3890316a1034635288291509011e023803b0c5e011c01d802916c2319c58f85a508c223f4451893916621b0c482881b23e62d7ca10909e808f00ec48088450e72034405281a5154a011c54c86a517c5011e480803b108a1ce406880a5034a2a9440688691c8a011a0d2c4b31e8d011e01d8901014a0344023415b8ce6514a06fc90101a20294593942b01be20244bc41498e72287428886bc828f00a43b78af5163e2d0459880e70b32110c6b840a5919610940528932808f00a458f88a31662011c06f410f96521c3c27a40d18e7221149e34045808a391201dc0d1021e00ec0688147142e50aa0a3c03b01a200a40a4825916c6159c0a34149807603440148b6316da04d40198637023616c45a48b7506ae258c58490ac81a300ec0a48b6d01a20e7406584df02b62dec12d859710d6080c9828497034a46849e4854e834b3e1c06b802916c614fc5a4804112061024270843f1611056e01d80d109be0524212802916c62404243414981a21094014803b16c609640a4828f028d0526068803b00520af45b140d1805200ec0568afd16da2d8c537890f164e0e54068886b162650ac08e820f150a520440e815b16f61f6456a93051046125c4e988df065a06945a485a50bd205241f186a4834b0e544e6835482932a140a48439120a16942f482f10ce61b140e284170c95056e071815b2a290346014803b16c609640688131028f2dec5b6865727a62dd48d083e326964c0464282ed03562bfc0f28bee81a300a401d8b6315fa2c9c1ca8b6d14de00cc5ba83091692051c59c8d87292e3bc4108403b80760344087c4df01e241a4868830081a3043c01d839d09be0cdc212802904be03445b58f2d08620f1c1c2818785ea) (ReplayFast.packedGroup 6 0x5c5bb876716562c8c6618b21197e39643af90230f0901ee3dc820f27c643546e991e3237e118c4f784d880db1b442d68d6280d71b442d6860080934d843e3854d111e0942014c02908c5011e20980968053039c03689450b9a1d5c014403b92a60c941d280cd114900a647081fd065a0cbc4f740178076005c80e804700521c2401d8017152a240c4a5841f089e2964386804911ca186c2d78677014a1bbc60d8e0e808f00ec00b884f02ad005e01d801700d6011c4a58fdf009221ac06e80af0cca363426f40478076011c00b406b8076005c014804786f201aca6b851d084a011c5ea843f29da052a035c6b51aaa239ca788049008e3e1c1ce8bd52a6e3c6c8cd8ab5174e22348ce40178076252c024807b002e1cb434b86650e5e01ac873870880d700ec4a586af00d6113c19580490e5a083c571867b07222f5c8b9401780f600a401d86af002e2ecc47286af1f7a252c49a842901b1005e00b8bb480f700ec26980850052199434b80290e12012403d872c810b00ec26980850e1a0a6c01d40858132021417d803a81c70e9c01e4085807601240428b0d16222c1c392859911c2425c889408580920a4401d9097010a2dac5a38b25166e2bec107832b1b91021601d909701c62bc45768af715de0cac04240e38076425c0718b2116862ccc2cc832b04d23b1a071c0490522015401d87b901c61824307826909a22d143928763092e50d4a5440e380761c943dc894b0092209401680e316362c642cc8da304b648ac1948333172e039433986811f7a16cc4f784170466212c23a8485097224ac471839b0b26252c30d93270c0653b40908f9b26b9038e3dc88250e4a083c5c887630ec22cb4411832b1b0e40ec0fd40cb8f5a2f0c33b40a5814a1c3205dd1d506a900be362941f005d02162cc825a808f0e7426f8425129201242b0846b0646468a01dc03b008e0cdc1ce80cb09be10944a480490176213c8f28935010a0c0473f8732819710944a493251f4a2aea05dc03b008e25241ce84df17b201240658301017641f431f841c81970e7426f8337009213740c6843c817700ec4a4804717b22d042cc8b5d0abe2d843928049066e0e740718b3114be137c7c38425060243cc1e58c2f1e3605bc216941d0519029633b80150e560b72023c03b1292011c4278f2100923c7c05d803b008e043c4a4884f1e42026402480a50195043e4a480491202307c30e89831755032e8bb87731c8902ee01d804712920d0c01d804716c205044a4884f1e42384404c8b410b3202946088b5e814b213c4a480490e6626143de87371c5211040918cef1d362394473822b0c8639fc0398fa121f1011e01d89490092032c0238905082a10e4542833f0176285c04c8bb31d6a28f45db846f06460ab40ff8ecd257a43b4337819715c2205c4628d0b014a043c58f40a5814a043e1be8456814b2d745858dd916bd011e0248f1f014a012402380cb284e01242f5890f22ee1b145998a53160a2cdc9bf8725127246a443f887d0fd2208c63589d313b6237c0d18650819700ec0a6803b2a3a01240238f1f0fce227ca139177129a192459640ab8c121dbc58e8b9902360e9c31840a58d2e199401d8717008e0b3401080490e5a02940658ae70dcd02966ec8676808f026401dc0290e121c5c052870d1dbe011c01d84df04420e740248188814b011c01d84df045208841ce8337084a240439c84f5014a2ca40f28146808f00ec01487170e12011c3868edf005201241db8752807700a402480ab084a137c01d874f127610c41e381870ac100ee01480ab066e012426f839d084a1c5c3848901007619dc1b38301079630bc66685ad1c6102ae014866500921cb43848697008e01ee873870c809301244a4810f00f6213c3ea91c9015604640988134821f252421283b10b7a316c52281b1197a2ed4473893506de088c63180f1299d01ee08c804900f62524192835d0fc254dc792906680f70464024813100f6043c09a8857064a1f844a48ce51756044c4818b29125d04d619287e1129233945d5837f2a9a24d4a7f8305279d044e024810f064a1f844a48ce5175601ec09884570262394c03d80490b320e9420d91c5086231ac70888e0821f0c943f0894919ca2eac7ae40e3920a105459740df88ba2c92066c1d1088211c2065c257176502664a4890315a6215c5da8b291a7101ee03d8048812f13b423740498092109474a8049084a025c30a86b71f0e0b9499f83ea812f00a404c8049084a025c38b870901e204c433b887b199a1b0c39885ad1f0e0b942a98c751d6e19c204cc04906ce00a40248425012e1c5c38480330cee03c466685ad066e3e1c172834118ea0a9204bc049084a025c54a88e71001025e024894b1fbe186c04c40498092134c024861b0199012604b8029008e1a5c02486e7023200a4386878d0cee22541d2874f0e2e19ec20d873d20be1f6c2d68a0d1d7e24ec36184311d7a1cec25f84a711de181c3be84951476048c1c08cdd0a1a0ac4275801b04e20c1a04bc0290e121994023871700921b9c12c86970e2604c408c86770cae19ec20d8097089d0126023813102324f241ae4047808e00a438b804901961b9a068d563063e2f12065c90100521d4c20a833f06fa038a024c047005204d40b98752808f00a438b8709006619dc43780471c8a043a023c1190052))) (q (q (ReplayFast.packedGroup 6 0xa404480e10132005c3058a5f16ce1dbc03d8a111615026644f801701ba43546e98099281a01bc02687ab16be4f5c4b98dbb25fe426c7c083ad01ce2a0437a4099802e374c86a88dd11be0cb4197809913de1eac9eb85c881bb005c53b8b7916ce1eac39193e31b3e03742ea88e1246e1b246cc92ff128a2624345846281bb005c5b38c850f56237c19580bb167a1f9c50b80dd1601038600b8029011203843b7860b0ace2d9c074ca5f00f62c2a037c8db0e5201ba071c887126d0386087813100525034044802b014232fc03d80e280df1c9c0dd806e8057005ca068b6711f62c5c9ee93e3196a0d6c79d8dc9233246fc07487271f8225dc01582bf01c1043e014808911be0cac196832f021e050486a8dd313de17242e6868915862f7a0a0c01700e22cf2087c0170112028405d88fb0f7232fc071c973161502ee00b88df11ba00b404c8b6701762dfa044c01716562c7c4b9801716561a24305909b122e2c8441b8cbf25fe293c44f80a116ee2c8c6cf8a3f0ff63fdc030402981c600a434b8089021e1cb2044c95301c60e3c04486090fc23d8c6a58325029a033475882d9111635bc5e680a92a6d043e1c78391007a19ea071c0e3021e00a413486770cca1eb439680890c121b9c34b81410cf6039c1af8203029b0c946a58953074a0334555814b8492091457494ed0b623e9a087c0e3005209a404486650cee1c8c373810f0b722382087c2690052199433b8697021e379c3968141829a3d8a087c0e3005209a433286770dce1a5c33d80e71cc21cb43918df31ec5038e01482690cee199404480e30f5a1cb43d386970656113c194860912a610e47b18d4b064a0e946ab89ff019a02a457440e38d2e038c33b810f0dce300424b832f0652083c2e9872d02de1f847b18d4b068227845fb889c821f005c196832f0dce171437588370eba27bc203836281c71a5c37380e3002e237c37386eb021e173a071c0170dd6170c1a98916811309a401486770dce1a5c33280e3071e02240a085970b32186c572889300d612fc2618121003610fc6324089802e19dc39186e70dd61c4c195832d065e0d341a7834b02961eb40ab88370eca126c01b89d913ee483c00b82b508921cb43758d4b10aa222c3868869106e2fc497d8bbd0a460a240448437127d055e00b86770f5a1cb439186eb06c2246434989ef0ec9052e00b834d065e0cb439186e70dd61d8c0a589ef106e09d20a5c0171ba61baa071c02904d21994373814b01c5053619283bd0509052e33b87ad0e5a005c37386eb12a63d8c40b91f712261b44339932681c719dc33280e3002e1a5c37590d5002e1bac34b8dd3002e1c8c3758713028216742cd93230b664f8c42541418e462382071c0170d2e199437590d50cca038c34b410f8ce619fc08740e3802e0cbc19688df0dd6038c33d80e70b9a374c4f74099a7c6238486a8dd3174100a60148b4304d22d145468b1b013205020a3c82f1c79050600b8b4d0f56295c370800913c6350486a8b2d168e24240a0859711be04d430d8e5f12fa1d1405a81210266167c0354141802e1eac5a68cc30dc2295c4f18b4700122cb430d81410b5a224c035897d25a9050600b8b4d0f561b8452b89e3168e435477a8a3f0d9a24f44a980c10346539a04ccb1b013204e209ac4071dda245a099c06508c6279c402849f295d044e0af808597ee20ba014c0850052044c30780e315ed044e00b8b7114c6227c0898125001e01b2089c01716e2374c531889f15ee039c907810f0ce6112448983690ba20ad43f3847c821f1b44a33402984d200a4092810f247a1eac5c7410f84d20214014810f013209a49f18c3d21aa374c03d81130e4635048a887a308c626d44a2823d11c23a0c25c8d67142e444a089c125171e2c3a087c01716f21c8c08788e10b3201b2087c0170656285c59e4099839e17aa026d3e3014900a604282690c36026401487a7247a1eac57c860f01ce00249078b350b5a224c03588c115ca397c25f84c3021a048400d828f03ea0c6c026827e8053164c014838f0522254c7b183251a9621a449d893908621b0c23589ff277100a69f18c3d21aa374c03d80290c1e2be457587231a8245447cf89b5047a36a46a54099802e227c04c8b008183186c2c993270e3e1c1ca764099802e183c5bc83950e461eac30d8cc301821f9c04c80dd802e183c1ca87ab27c61c8c0738a7711c24f342e6832f093600dc4288a21136227ac8118cd726b6079c8d48dcf058e20ea060c01716f21eac1ea8b7f09722ebc4494029a1aa374c9f180a511b6237439181bb236600a457c40a5a1aa374c9918463128a2e84470408584d2021204bc9531ec60c946a5881717ee21a444581cb02650216071861b012e021404cc5970b32224c035820b097e158a042c01715da025c30d859316462ddc3b38b211656021412c83ab01320e3c4a983251a96033444540998c1e238466191511a8207f404c849709e2139c02684b919ae1e245f781a1034e24f204cc76324660b140f04097802e2c845918b2b16ee45446a08767149e32fc72c83691462245449d89390f0a1a4c1618950810b005c576860f0ece2cac5bb88e11646330c5908d410c36293c1488b0303fa255c2318a3f13d2066c6cc821b010a222c04b86f7018227ba04bd2330b92205c33f81cd0b5a01ac1058562810b) (ReplayFast.packedGroup 6 0x2849e2402d817600b20a3c7a3138616cc4f289b5002102ee00b88fb013221aa016c81700561e0c01485b7005a02ec77a8821106e20d400487a30b6626d44e189dd145a2794008814716161b1463582e3194d051e08f8b128023083c86b831104c209040088729053d02ee00b80bb028e04745b38b3d0d8a31aca0f8cbb142e25c20a3c0171706205c08fc9530f8e04cc2c9914f22dd02ee00b93dd162e2e0c01688170a66016c0a3811d16ce2cf44e986c51c8a31ac46f832f283e21a405d8b7f133e1cfc4848375076a00e4160880b27fa09842828509046a006c08f8d3281771b1458a87e912bd016e0bf818106c5011e0ea80468057005c5908b2b005216dc0158e1900b605ac05d4187854e0eba05dc017165620ac48a87b5149e01c458c90950176198c8c38173932224f205dc017165620ac52780bb028105ae00b8a4f165625a40388b1880b7005c01485b71656293c590802b160602142d38e19105624540c083f90ce6227c0b58705023a2c7c78f868d067e230421c8e3d07de262c610816502be020415a8b25113601e455e873f126e285402d854514a105ae00b80290b6e2cac5278b211606021470c882b122a1ed4370814114ca005c2db8b2b149e02141058e190b4e19cc313802717a5021670c882b122a06044d189691da61a0c4c587b5061a2b24459402b964e2c8403d8b030f72005c5938b21149e2cac581802b023a2c7c78f8dbb067e10e40b58913122a3abc34783f91182262c1f8882502be0214592416b802e2cac40b8cbf0e7e221c4848937076a18846e88e3c8057005c5938b2b005200ac48981478ce604ca0a0c1810ec21db4161869482671f1c31393ed27fe015444785811d56013618e801a8057005c59389531656205c2f18cbe8053005c014802b009a1f5a064c1310e59013e1c786970e5a1d4c1c88c9b023619ea026c0290056013434b86650e1221ac00b86eb280201c4227404d802e00ac33286eb00521c2441586e70d2e002448a91f7089e0fe400b86eb00e20294396942d0e1900ae00b802900563a9400b80290056195c027804d16e24c245ae8b2116da2da430581db1ba6469406440e98b322e6a064c01716da2dc44898a630aba03244f592ff187e461c49480b985da0daa026c0290056013c05c80e9009a005c0a0404d802e02e432b804d0c162f3a074c0170052013c05c802b026617ac1ca8119160100ae00b802b169a2d0c58d8029169220ac0278b411c3219e4004891528a20fe40528206805700a4027802b1642005c5b8930916ba182c5b690f728a2374c11f91a5002e2dc448b83f906d2461c97f8929283e1b14052402b8052013c05c80e1005600a402780b901d20c6402640e98ede182c2b380e88057005c014804f017200ac2f583950ace2c0205dc721292100ae00b8029009e02e40a385ad16ce182c490813100564e1c2b580ba828f005c5b385990cea3914a888869178902e600b8b2b163e1984593404f802e00a40278ea5009e2d0c58d80291692256c0708017169a2c6c4158a570dc2386400489e321aa24545968407173a2c1c26891e32352435c34a855d08c6236c46e872712ee268c3ff89f3196a13fc05c86cd0ca104f61f98b7e814b23042b58907142a0aa4385924e809f005c01480a50cae013c3708147027a298c5b88b6d16d200246e9823f234a30d461f855d127206ac4eb8157886e022e0458c970485051e00b8029014a013c0a0c5eb072a046498d413d802e195c099804d0012183c7368a17263504ce00b8657187a40345c18b7912764f7c49c87a91b3e06ac2ad849d170e276a052c04f00520384052801716e22b2c1f9934d23ed03861c785eb072a52440b5824d146e1d0c3a08cf3145610c457e85f71275029601480a5002e0fcc098934d10d61f6473b85c11c324f1452140a5809e00a400b8acb07e604c49a6886b23ee2ebc5bf408980e22ce2027c01700523ba40148b271642005c5958e190cfe2b2a014c04f0052022438b86e70d2e038408c80a481c30e3c34b867b07221cb482f85ad0266082c070801700121baa099c0170dd61a241b44089809e1a5c01486e701121dbc06e80a5942e020c2274089802e1bac33286970e2e022433b80a50e5a04cc08c867a8267005c37587170d12049482f891707f20ffc22784391182043e26b8e3c81c3113c72f84390e8a3af2052c7230d12255c10787ad1e76237c196832f1ba627bc2e4407b874a01ea044c0170dd61c5c34480a106d101be09e8af4809b4354037802d009901be46e806e809f005c027808916362d342f58b9d00122cb2044c04f01122c842f5839514222bda044c029009e02242f580a501bb28443b740a58052013c04485eb072a0374027838f005202242f5807b072a0384344810f02322be452387ab0e464bfc6e980a511c208244fc90d522a23214479410f8d120d3c53a40e194222bd206ec01714222c0203dc8992921013e014807b1636013c00b876f169a002450b894c809f01ec0148b411686227c00b8b4d16363bdc6dd8a5721aa15744e085b3136625bc2318009165a2e7458384d10f72435c6ba8311009e0984a408977026600441208c85147e1b241ef407b802e00a444f808900f6298c5b8930916ba43dc3058b331ba6245c1b4891307f210143f38909102e2a0c2969221028d02660508cbe80f7)) (q (ReplayFast.packedGroup 6 0x169430980a9122619cc32340a992a600a40c6802b16e62c8c53380290c2600b4192805b0b6e394c4a986e113c60da43d386731d5602a4434889d17e20b7c3208cbf0012421447090d506d23bd419786830395078600b87230f5629dc3f687fd144a00dc470923712ba08246e18c0083a7164c7b182670343205c316418d8d361b44838405b805600b401480170dc22de43d5805b0c2604cc5c1900d049e336a099c953018249647b1405b802e4dbc1ea893909721b0c32a8e3a805b005c01485b700561b8491e802d031a068461e813300b63f0c589820f22b2125c0048e6d1212169430981d30d361b441d791f90cce0a9c21d850b2399074e00b80290c263f0c589820f22b2125c39191a9102e002473690d5247a30f477a8d2d03361b342fc822f0bb20c54832405ba1aa2dd45878e19041e478c02d81a70d2904ce0158029247a30f44a981d30e46330c099861321aa066c0e886d9147e1c6477a869a83b7254c44588cf11a2162c02641d392a600240b48b34839f254c0b441a1802e00ac774818d0052184c2d28ae50267222c4a98132831b00b401586e1005216dc0d0818c8397118c20b89b728d9068665f8e53247a46a452589e31621063665f802b16462c945818e59223e24e42ed8239046e48cc4c3891517e224ec1e489fa82d303048b786ad10860c8c08f8177298a222a099c0c124b2047e2c990fd0181042600b8b7f16f23764411915914ee0f5423b8012805b005c0158b790e462c5c595923d0052290c6cf8cc3021200b45c18add201a30fc2928938805b005c5958b1716f24f748ac85310fce227c0168b3d092e205c2d28613142e2b9444583750bb23d9c32d402d802e29dc0169053133d042600b8b790e46330c6cf936f127224ec0d58d2913b5024631387c70b2604cc08f916f05b60b5446b888f03a21d22016c3fd20e900ae014802b005a04240ed809102d201a42db81cb002e227c9a687b51c320634346868f001241ec11f918700ca27f45d881ce831b005c44f934d0f6a002483d89e3039d02460ed8109005a227c0158029114608fc0c681e103422d745998ef7230e2d741058091059e5014a0f893d247e10c40b383f107f2245c48a868d102e24a40cd813c834307840c6802b005a076c41f823f113e228c084882b03423eac48a84070b6627940d080290b4e16dc0488ea103a638020f0c017031a00ac01681db107e08fc44f80290b6e4d349fd836920f63bdc34685b313ca072c1b9820f1d41063600b81db005204242d3802d113e00ac2db86e10d36078439f820b031a144c2ee866700161b5444d801b1016205475982a71c25063600b820b0e7e1b8411f889f114606345318b3301120b3c44d813d102e244c48a83170a3e078a0c6c01704161cfc370883f047e227c451882b1c323eac48a83170a3e14ac8f188a9160a21a40c682cf03c73cfc433851109da4ada0f0c017107e08fc44f80290b6e4d349aa836920f6101c18b8a7f0a5e22a473b909c83b700a4084802d034a05a40348017005a227c9c38109034a00a42d3809103a7185462241a5802e2dc444f8b7f0bae4e2ca9d8db91e5a0ba42ab852303562ae20b4c109159504f646081a4821300b401580290b6e04f40848ef5047e074c0dd8a6316ba157433c86c51c8a3abc49188a102d1074e76981a68213005c09e802d113e00a45b38e4510d24e6c5bf8263002e2d9c362889f270e48fc0848946839f01c459b41bb90621a0c48941b1a9da38ea09ec02d005600a4313813d0f9e06ec0d885b70dc2069c0e5c6f916d5069e3da81a68377005c09e87cf0052189c01686f916fe06c639f85a52ab2131c7c2413d8dc200b444f802b005216dc41f88a3027a069c11f8ef513461b841f98a63113e2dac84e8db91e5a022c37f41a7847e3bd44d1882b1c323eac34187a30aba16cc4e18a0113ca15f47508f051166083c187413d802e2dc4016802b162e439c09e41a5919a177a044c8c115ad00b6016802b034a01ec04441a5802e00b403d8b82833f1f245e18bed098e308c132824b161102260048088805b00a40168b6d03134ad45e140e3802e2dc448a840512261a3c3468a63162a05841f482c9125100b600b802d00561e0c01485b7033e038c4358b8314de50ac5898b63041e50b486a81a11dee435c5bd84630b66289c4f282e30ff61b1c49c8869126e205c75040e3833e038c0c4802881c7005c08e8029005a169c01588fb162e2cf40d28a43202223749e28497196a038c06b8bf70d4e17a20d2c017167a2d9c40b8a1712e21f1c30a8a5d17da308c85f85770ce632820d0cdbb23c62c2a0cfc029005a1a6c0998017005200b434d86e10b4e00ac2db886b170629bca158b13041e278c86a91e316f6063440b891300b61a520c6c8c1126e00e444d86d5043d05ae30a80170b4a028452e8bed1846099485f8ca10bce223c36f85430b1218ec8b388d2805b05ac0158009005a01ec044418981422f0c30a8c2306d242fc339815082ff3abc33c881711d105ae00b8b8300f600b205dc3b9003502663398bc3184618545fe402d805200b404c801716da2dc448986730cf204cc5ae4099802e2db404c8b70805b00ac014802d017605ac43587b904d23abc585416b8f0616dc48986730cf205ac5858133162505ae48986851f561a0c86a81468177005c0168b831486) (q (ReplayFast.packedGroup 6 0xac0058029002e2da45b68657186a031c5ae8c3f16e224e40d586c3000a2dac2188009166608fc2d2861300b606ec77a89a312520bb481f878a80b7242434d805b043e144c28582a70395031e00b8c3f16e224e40d5823f14c6321477b81b7125216cc1768c1306d5016e2d3869b0416199a009c0f31941002e00b800b00062dc401580132642394c5b58cbf00b5030e2188ec880b724e4489863d0fe1004e00b801312a6000c5b88b21005200240b48b328017004c001802b164200a400b869b12a62dc40048b3300164c841e68938801723042d3811300b62744005405b9212054c089924b1efa0fc415082cf00f2144c353800a805b1b140bf401380062d7400b800316e2227c0158b691642298c77b8c850026391436286791d5e4d9c7608883150614b491086f10c220572009c01700062dc40158b2100122ccc01485a50022005c5b8932116d632fc49c86c901c50046460815302264ff2001c017005a00ac0148003179e3ba40088b7916ea00244158e191da639b448a86730b4e23041fc8c2116e60ebc04f83da8023005c01680030056195c6cf872319863ba45e78011186e24e449d86c900260f144ed4013802e00b401580030cae1c8c6618d9f179e00a42db8ee9002230dc49c86c90fbe39142d38b830f0e4cf412c823100b5004600b86571b3e1c8c6618c3d179e350400490d51dee3f0c7368d2d0cae1b2461e8a17182e02b41ef40038026000c00887ab00121c8c6d5802b187a00b401485b71a82330c8a880c31dee34b42d987a300ca1f3423186c9131e26cc60989bd13fa24f475f8297034604d4063813b224e08f4a308e828277167c33c84ff0c99031e46f8cb5018e479a09ac029005a1eac0158c3d0e4636ac0048d41198645440618ef71a5a1b246cc85a50b66304c4d9889f11c200dc23a813b026a09640f38e830972408c1d692330de632fc304820b1aa104d619480290b4a24f42188c3d113e04d446081470226534c0a9c8c10d46210443b4147997e46a4563413b8cf213e209ac329204e2bbc30883de81871eac8a88d4100121c8c6d585b713c62cc45b089090b4a030c09a88e11a5a1e8c231819b137a222c14b806f0872031c58583a502763af400d87450a1e0a0c0d0880a818f083c1029159290211ec40240c38f56002459889090e4636ac06184071dea245c08986730cb60eba061c009166210e419491511a821eac44f8d2d0b661e8c0cd80371386222c23a831104da0484a3b838d157e2c2a008c01300061eac391802d005630f444f8b1f1a82330c06180111fee1a3c58c8e0506d2245c48483f902ea05ec0638141822638f2084c6c30ce1031e34786c50b3e19342bf86f0818700b458f80030f5600ac61e8723002600a447083290b4a00447fb868f16320da448b890907f2473c05ac11307e243bc2768b090a2219c2008cb1f0f561c8c6d58d2d0d923bc449c8b191cb2005c4848d411316245c3398621075e044c32d4003802600a42db802b005a2c8c5af80b50022185491e8009166a000ca0f80bd874a10e422584bf1d79000e01485b7005600b444f8b2321aa299c5af8dbb1dee1f3405a85b300221e9c91e83250006449c004846313e626dc2ae8a2913ae0a4c05e82e305ad02f646d88210fee120c27e40038d8a2574001861102fd00465338dbb21aa3bdc2d989e508c6266c2ae8a29138226c43e68009166a227c0088b0f01860e9421c8a171d7a2be4a3b84750c2204342d180bd192604b41fc81c10ed5030e3628e4523b6168433c941f110a1564a908152816b00a4015802d16462d7c2db85a5016a185491e8a67001236ec77b90d5166a16cc08488e10e9a1d44489835f0ce6400a05aca67113e00246dd8ef721aa2cd42ae84630b6628a40618b0f018e230408488e10e42394c4bb8113016a1b0c338850b27f902d64608939247e21a405a8513102a19c41538b088213299c01b8475074a10e475e40c78d8a476c33c82e312c9030e6dd90d51dee051a009c017005a00ac0148b2b0026030c00b8b79074a0aac64d8235223e171c9b740c3802e2cf400b8b790f561c8c6618d9f16ce3bc404689bd0fbe169402d88df246e096444f85b701521f9c0849127195a0a5425c84811c06168c5808971017a031c0618c93025a0f741fc81c108621daa084c59f03c102a600b8b7919861ff44d987ed13fa2dfc9b78ec105f2360202dc01716f21c8c7e78b3d074a10e475e8c330556326c11a8123223e006c434936f0506242424b8f89173d004e00b802b16f21eac0168d9f0e46330c5b38b2b14ee00a42db8b1727ba290c08e933d27ce205c29889d30b4a0424484801302264ff435188768027005c53b853113a60cbc46f86c518d6257c23c8012805b005c0158029005a016c0548ee9002e05042db86e10cae30f44f180091cda3f0c5bd8909034e169c34d86d1075e199c153843b0a26142c0e5c2cf2399069e00b8657001239b486a8c3d1dea072c6964141802e16dc3708657187a278c0048e6d21aa09645ba8b731056386448489150302069c34a814114fe147c3908f05116621a41898f3f137e144c288897709da09b405a41a796ea1b842db81a68397066c36685f92ab617620d8c1b1080655a20d8ca790f561c8c6618d41147e22b424540a9815200b40998028831b184c19f8341036102a602d8cbf0052) (ReplayFast.packedGroup 6 0x68c34487948213227c3f38a830a5a14c437685c90d86165c2cc8022805b1ce441e8439067e242408980bb07ee277c4348807120e042449c401f8872227c3f38739107a242432480bb022621a49fe89df1272142c4838108801b00340828b9d005a07045b090f314be05a458f9013127606ac0aa8dd3003e28e43e689a703920f1450b947700de2f7ca3841c1830e063205dc11313be2424406880b11f207341538511082602ea0c3c909107a23dc39c8439018a014476484a129b22d2c9254155973a0f14087c60f00dd00b6192818d0faa00b40ba810f03c23b048908431022323042d69477018a014476488792496143426484ab0929043e305889f0fce1ce441e89090c9216b4089810f0d86008c33586710a72492a087c909127223a44348673030e2032046c909074a10e406293fd153a3af2016c60b064a00b434488c1122e0fe4028c439142e043a011c8c1022619c42898511059e15b2006c00d163e05a40048b30801b04140c6874b004600345278b1b03422c8c58c8b250d12182c4b983d904f6209c3638ff7003b22b4890400d801a2cb40fa80e3129a294c59a8b3725fe1cac0b086c7003a245c89089e90ff6554c176922711c1008e192818d0faa04143a5889f0fce1ce441e8023149e2c6c0d08b231632229c3448973005a4bfc1058ff7122e3214a4b83f908021f7c54189a10a6235742e481c111be16743b58155086254dc1ee828729b1008e0c6874b00460036004817502fe182c6428ef1292e02343ef87fd135a26644b7825900a20cac12c8a110336472c1478dc907f6044400682148047063441e87390fce1f5444f8b2d03ea2534628877b15e6192424b82250416174489980e70a22142c57783bd00450416082818d02860474227871720560054722822a803b3bdc00e82c085032d7c5b08541161508ae3e984b30b4e2304914903311d61cec5398167154a08ac20883f4820b041408e8280851b067c0f04281831a0a34140418f8d8a19e40c78c6a80af285c21c833f0b4a230472f8a0d00ae1cec43c83a1105234cc7628b08851b169425987d30c2a40b40dc82c3181e3d64914833b11d6130c5ac8a7285032cd4582854120562cda082c18d0b4a1f5425982810c2a04140dc828d0676130ca9b42c38b4a18642328f5925c90b0651c8462851b1f542f38f5910be438460e8778839f0cfc21c83a50faa169450b8ebd186635bc72484ad1df2217c209876b1d6a0fb20cfd1211d7e0b846c0418d831a002c014807b12a602420c6c00b0052000c04c86650cee189c3d6872d0b26254c6a58f63074a21a449c893b0d8610c44ff871480271d14009416b831a10e406284c91d91032e19f808911820924122801b24fa17740b340c98872382a061c20b103d026604c80290006002c33285b70d2e1c4c37081a313c61c3204cc029000602640ff84fb00661d4a04cc0c30052002c00186970132470c0d140c38052002c00186970cca068c4158709001202660e7844e80d301ec08e400b8006068c332800b0e1220ac0e581ff0d2e00a404c844f00d224541fc80c3051a230405e40c383461c24415891507f2026422781cb121202f621c833f142e38f41f78eb5010211ba034c1ff0e1201a437c870c8133068c76780c88017000c33280290132002c33b80bd0e5a4ad406540bd800600a43328099001619dc3d3832502d6067a005c7170f5a1cb430a800b015e1c3406180bd1d7d002e3d6872d0f4e1a5c00580c300221b1449e8431057f031476485891409030e34b81a32386113a032c0c31279002e3f381a30e26002c227801103461c4c0058ef700c9031619f947706824ba2032c6c5190a507c032400b906a20dc00580c7190a3bc44568cd10ffd026600186650052031433b82bf0e1a000c33281a30052026470242bf800600a433280c5014219da069c9091c79005e00b80d2857b005c2f742a9802e2ac2152c01712150a8600b863a853f005c35f429d802e2a1a14dc01724a10a5e00b8e6c852b005c3104293802e25c2146c017077d0a2600b8eb2850b005c32a427f802e15e213ac017271509c600b91d684df005c8064265802e4c6a131c0172659097e00b940884b7005c52a4257802e4e72128c0172789092e00b93bc8487005c9ef4241802e514211ec01717d108e600b8a48846f005ca9a4233802e3ba2118c01710c508be00b8ea4845b005c5e7421f802e0b9a108c01724cd083e00b8de88413005c9c04207802e4cf2102c01726dd07fe00b87d683f7005c2eb41f5802e50920f7c017269907ae00b938683cf005c97c41e5802e459a0f1c01714ed078600b8b7e8397005c38241a3802e1baa0d0c0171655066e00b8b0082ff005c5a6417b802e2e0a0bac01716f105a600b8b6682bb005c3604153802e10ba0a3c01710c904ee00b8b70826b005c42e40f3802e2c5a071c0171679031600b85a50e2e1a5c3758783018a1c3400a8e450012113c4608e451c0a19cc75f86c30cce13cc5f840c5802e1c5c34b86eb0b6e038c00880c51d5d0196362893d106a20dc33c8065018e27f43ff81a3027613e2062c0170dd620d441b87170cf20f143898ef7122e1f344d085b313ca1c8c062903911c2127ca57895c818b03141a9835103d64702008c5a50021038e00b86970dd6002422740c7906e1522005c3ff0d1e245a001c0031642))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee006801100ca17ac148838f023a2c6419f82ab24ee094ca0b87410f7d0196095807a8023004407e8697001a0e3c01e867b07221cb4032800d071e00f434b867b0722026c39640fd802200341c7803d05220194006838f007a0a4404dc0290c26164c0998f6302ba0534133854505b2051a032c5930c363d8c0ae814d0eee099a029d5390bd50046006838f00221a5c02980650cf60e443968325038216c404d80fd067e073c5ce80ab01ce045207ec0110e2e014c032809b034619e43ca409b801a1a5c33d83910e5a1c5c0d181111236050c87b86e680cb004434b8a17089e2844041405380221c5c34b800d0052014c33d83910e5a026c36280650fc2057430a8a05181238ec2c4818c81371a5c006867b07221cb4013c15d0c2a38ec584834101f2009c35385a880a70e3c08d90450c32380c2b780fd0dbe026c0d981bf028a014c6cb40fda08a2c2408d8a170c52113a008c0fd00220654008800d01fa064a008c01101fa003414881110b5a0e3c19281c10faa05740a988790246067409084a701de1434a9b801b20fa09249ec8779056222dc7da41c1848a288a0cec12310f220f4105888b033a073440685892499054e2d681531612181a088c4390221067641e888b11a5057625f84c32a6e3b2207eca1701fa284478f40fd801a28442f54011805203f4008815d032b293c0d08b1f052a244417b419385220e3c1ca8af515f21b1414e833f032e10e40628ec91d7e2bec48487451116143c6a6841300a1063609186de802300a40ae8a4f164206843b38b77163e2c8c6d58c8502c22c640cf8011164905867fb8ef11a59057601480fd001a0a443f0829d08720afa07ec00d071e046c8228a170426380c2b79537204a03e407e81531612296c00d82a1064a079c713415386ae18a42f58b18829f19e45a041178fa618540dc84b320b60654278858f054103be25f8f0c809319fc6ef404592a6075c1d392f3008a02742208117019a11b40a78323032612240a940458f7a1cdc447801b0f3e51542c582530996233ca0b885f01de053a006c18d008a1ef4006815d0db201240b04197888a39f20b0c5930c36131c312929482bb1ccc0c64115a41e068a089c1fd12cd0116006818d022a0114023c1550fa6254c089815d008e015401e81612496116c53440478226186c3c787d30b26254c27793cb09860a7c00d831d008d05864a992e703ae2edca76415d8226186c3c78953033a0c946a5829f03aa51f40234115822a00340aac1d112a6164c36c8dfa822b0454227818d001a011434b81a307fe1f4c3c786e70cfe007c0578918822b00340c68045022a0684071878f02fe166419581750fa6007c60881e0822b003408a8673008a0554591818d0f1e2c6452787d30ce6254c00f8b2502ba1ecc581819d064a3d8c14f8f0303aa39ca0aec913122e100ca4b8a7c82ab06343e9801f008236dc7b14115801a0634089c61b0b26254c7d6871503aa53b442f831d0b69043e4a987bd0e6e164c4fa88f50036074436a871b0d42112442f914e8213244c3f886730cb1040e5838541168d02ee4608739107a044c41c84ed0176277c445890701121a740a48448808b0034016818c8083002459a8b05006b150459b402d92a61b44993802d0d42217a016c9530da24c9c2da83230891008e92580790532281a00fc83d03b500360c6800d00461c5c0228023003e063400687bd0e6e00d408e802d089d00d63738071064a1a5c0d1818d0f7a113c4268c0301ce080c5e5867a804700340c680350082008c08e8b3102122d8400f8b410b3205a433f87bd23ee205c7d186c3067e1ccc95e8123020643e2011ca5f02d22c7c0c6889f021e2d0401181058cfe166440885ca808300d40b48b1f031a00343de8737003e0024598802d02d200240388b30806b00340c681050342045400f817f0c160104073819b005e00d40414115820a063400687bd0e6e007c095811d01c600b6084802c821f34040c64105801a0634022818d001a04140878109003e1ef439b802d9a161edc276887501361b74016410f803e041408e818d001a1ef43c1889f129a2cb40fa89730002205c2d6857715b21cca000c6790d8a010c49c941f25fe426c00083a902c20f62084c555154a4122082c00d02560632016c8c11a1616b4276801b02ca19c433581970a720572011c1150edd007e0c68d01001b0634082800d023a007c373871703460704227871703461a2433b802d0b3213e200fc00d023a04140c6889f02aa007c58f816914be2cc4140810f005a19fc2cc8ddf001d007e082800d023a05540c68023040e05d40798c850f660a34305801e80470414006811d02aa182c0c6874b113e1a244b98c87122e0fe40e3810916462c0c1ec85410d861b1459285ad00450426344891707f20b1c3058c870e96227c77b8109044a2dcc5878a1715262be4073851903f1089677b8689122e0fe4163860b2136321c0c788c101922a9411585d1142e0892115c8170e96125c298878115061e9c0cf422581ce26ec0e4c54115d5071e3058689122e25cc163909b25fe321c08e8b0514662c643d985411dee2a0c2988d5d0b92174446d80e706b216fc0e34155831a05fc5a08b45165a2c1c2a08b4702aa061e0c7802c82ab285c3b7400d820a00343738717034606340aa8187038300844b941558e2e) (ReplayFast.packedGroup 6 0x4e40338ec91ade03142cc867f0b62172424b8282808b009c58c80270026293c4b4804480cf003417e8aed0c1e023458d4045800e004403682910033186c00c40278022011401383950bd6004c002801108720e3c003800d142e03140b58ec904ca037c6b786d70992143c09c873b0b6217f424a85990cfe18241e9404580220e541c98013000e00140048a6b166d009e0088027072a004c003800d000a10e450b8afb00460992013c011000e16b43688d63053900660ae88928023004c0068027002222e4591910f187e24e40d58045134606ec0028b25187e0f140018a170076276c5768b1b04762a6c30785990cfe483c41981fd0b92036c00c404580222c8c009800700ce009a020c9090e7210c41e2833f008a276c54d88170081019e61f8431000a2c94001802392120cfc01184490d3a53540a4404190724ec400d850b02ca4ff2008c027078a000c0098007001a285c0088af9008201245a2816b00762c3c9e98b730f7624e415e89a30d9a22ac9a5830b13b501262cc80488083285c57c8a670dc217cc5a2860f01ce374c03389a529d604b4086861b00d500460138007078a004c370823f00223bd40dd803680770cfc2d28e48806f21bc61f898d12721b344ed82ed0f0e23746148463138a0102008c0070026009c00880030be600da011c6d1118216b4335815f075e01bc0618022806f16b44608a17078a1b844378c3f127200dc01d808b2706019a045c3c50746040a033c23f234a374c2ae403b8356275c50986cf086d00de460860916a9004611f87af142e10e419f8003074a3b246ab834102d603146b78475046a53b45ce84c90b622b348d28dd30bfa18249c185b3006e0044460809b0bba26eca6a8838804f000c01380131646001c0028b250e72003445c910f1272293c58c8969041630fc21984350dc216b44bf854b149a205c9d885130c19009e0098007004e002411f8c2b166a00ec77a81bb0aba275c37080418f5e21bc61f89390d9a055a01dc003001a1b442d680410e72082c477806701f1009e0138013000e00ec0048b34807706ec77a8c2b047e15744e080090f5e0964001874b001a00144378c3f0626164449c8431116229ac76487ef08ea08ec01d4027800e1b442d68d6301162cd412b832b004e2dba045c0070da216b40018013001a001461f859108621ce41058ec900cf144c333867108921a847098c0d1551019604480c3003501161e282df00ce276c62b4013801a2dd459380130bd601141e28b1300060194537808b1692041446085ad0a820e8c5bd408b801a2dd459380130bd62c4c00180450b4a0f1419f8e490a822dea02dc073109202da009c00d164e001c045839515fa01640068b2701160e5457e8a6f16ea001c37080290cae2db42db862b13c600245bd8b39067e10e40d385a718aa016c3618012811701940068a6f164e001c00180091672022c57e8091173a039c082809b8b5a23041d284391d7a031439d850d0bba13240ad8494812300340018007011b184c4b6408b8006020e02c800680cb00345938b75000e182403285eb1626011400183c5010625842d28b8d227a1a6c35686b122de37ac87080f50a2a150435e8b7a810700345938a1700890196006800700ca2c9c1ca8afd00b2014c01440138d36169c98085f91272030c009886924f6006a032c00d000e000c304896d001a01941de81d70fb618d446a40658c1225b44b0403b8f4616cc4d68064800f020c006800702ea05ec01d81a103360e5400187af02d2072c13781eb023a332c6428e451182067c36185ad017a078492587390fc6142c54c83e50ce1020e12c8007034200ec0cd8395000600340bd817502d209bc1318e45086216b4764807b004e1cec07785130321019610a94811095001e00681cb000e293c119910f163e2c8c5938e45000a332c0d48b250d862c64484807b017a0fe492589170ce601ba003c0070106047400681cb00ca297c71180b316be255449c8005187e1b0c0d58b61121208fc05e83f92496245c339806f13463bd404589da80df16b43d84065800e020c01d82910006047400681cb00ca544c57c8611031e230405e83f9122e2454344881700ae2d12032c2910dde21bc61f89390d921b1c032823f1dee06dc9c1806e810700ec1488003023a00345ba8b63162602b40c7854116f61ce400681f12855001e006803b000e0e5457e8c1715f22bd4523800501be020c0d4891a81071ce41d28439018a3b246b7850f0b6203ba037c55d13b627ac05c4007801a020c00183a50396001c5af8005187e2d8421880091d9235bc59885b1067e01ec04681971302041a003c083000600ec0378af90c22001c0c7807b166901be001800d000a21bc61f8e45086216b403d8ec90b22144c0374083800600ec0068b63015a001c0c78b3900f710e406285ad1d921434037c73b01dd019636386c90dd217fc4ed404580122ce201dc119023a04940378a17001a046408e942b146621bc61f893908621b1c364904f05be276a008c67f217a03a2006c0650022003401d88af008a01a63b88ac10d2d011600880650076254c02280910051019603d800d002201944578697072219ec1c780690f7a020c227833f091249dc51a888d282e132ca2a408380f6004403280830d2d01a603d800d002201944578697072219ec0348a17089d)) (q (ReplayFast.packedGroup 6 0xe742d28613143e1584a98807702b214f418194ec80a7000c000804f0c2616945728337001a48f461e8a1f073a015c4b4805916d22dd48ee895300a62dca02cc003247a30f44b485a50c26287c0d88b6d12a62f5402c84312a6e24ec36b88692642115438e405980062db41ce81792a61015e00185a50c26287c14b8b35160a254c2a08b3700a72fdc445811e801b00040298003066e184c2d28a1f00ae029c1a0805b266205ec00681a480af000c111821922de1352029c0030b4a0004309805700a6287c572839f00b21e9c32b80d90b2635141118a0500364ebc10b809480b330f402c405b80060e7c30985a515ca0cdc1a091fd29da006c35680d51c76160c26493b9067901664b4800300b206c40538b6c80b3000c0538b7480af000c14b8b3516660c9402b85e10ce645bc48983690842205c0bb88bc80af125c1b0923280a70004027c5a50c261a6c0a885e10da22b9444993570cd619a41058e4f0a06123a015c6a3179100062d2800102ea038c09d81690e461eac6cf802b000603cc0ba813b0f56367c0b48ef10e46330c3fe8c1303c6012410280290d8a31ac2188561046a3a0c811821b097648cc3b1903908fe0b141e886388093000c19b911f127600de11a843110e100ae0718ef104b202a4001839f066e47f47d28341001a3914635886904de10c45fb9551112e3b22006c20b0d462c240374001801a009c91e8c3d0b4a00ac01b8001008b00145ae88c9008319e417b400192d206c45af8af90c22000201bcb31031e1844577402b803a00aa013c00306023f3200ec003247a30f419b839d005232fc7298369004e24545b48b5d16d6100c2008cc30d1a0072014c003066e00a2015c003066e2cd45828541166e00a61058e311eee02549d34027800647745b98b611b560582011c003073e0cdc59991fd068247743518b09166e082c037400d800603c430a839f066e47f47d2815d001612bc6048e3b20a2048c36f85651f4219cc13384e909ce072c13c8d61122d002e0018615066e0d040ae8b091c7500161a48003801a0014001800b177204ac011400b800a0034005838f0052004630985a52ab22b94a9b8451003623ac07c8255099a0e2c98885fc801b000c002801100d21cb433b800d0e1221bc002800b071e24e449d86c3086201046b785b08023002c001800d004e01640084027800600340ff400b8006009c005800d000a04ac02740278052002c2d28005000604c42a6802380d21cb2005c0030cee00340ff8003001a1c244378aa100061c5c0d1800b0dce1a243ca80050006285c034807b0e59002e0068003004e050c3a940058056008c00580050e6e1f0430d84c7199e3de4223917d0f4221a425885b1249635e4766402b8006008c005800d02561d4a011c003001a1c2404c883f0262002e00680030e1219dc005886f03fe00140d1861b004600ac38683bb127100ae001800d03fe1ce421c8d170b6209b450a89df181a104c3374023801a000c384886f034616b436888c100462a5c386872b0211008e011802b13a21af2015c5ad0046104402d4023921216b4368844900de214a005c00300161b9c00680050d2e068c3a981290cf6039c426400b801a000c00281ff0016169430987d100462b9421c85a50c2606e45c68d45103a45bc6b9801a8047001450b800b800600340ff808d0ea500160068003000a1d4c01586e70016008c39b81cb0e2e068c01b918507f202f472288c0806f285c21c833f00060034434874f04da242462585b1017a0f94209924b02163d140f4402b804634040054023801a000c00287530d2e008c33d802b0dce1dbc07380370e2e068c34481cb1ba202f201bc115118100ae0068003000a1d4c33b800b004f169400680030e1221bc38b833f087200ec72288c100ae283495b90370c2a03da011c00d00060014008ca170ea50016001800b0e2e1a5c0d180050dce1a2408c867b1c36113c82f807a800b050c00540038006003400281a101c2008a004c43509150016006800300120e3c00285eb0522285c5dc82711631001600180050256093401495592a6e11444758c148013000c01580050256009c5dc800915da293c58187bb159625a40dd8b19002200ec58d85992422044c8fb4011949e003488693b504964234342898a8013000c0158bb90256003401b80450012012400893aa801300240088aee808b000c680802a806f000c5658004804f000c015812b001a2c9ca158a1715fa009c0248d011691009e39b81f0802310e45058d210021001e7578006800b001408e80230bd622fc1484023800600ac009ca0b10d224ec49c84310d86004626387c11b7e33ac2154007a3ee2d02002c13100070014006817b02ea0684008819b072a09bc49d87af127206ac02983c5008a03cc00180070dc2004c4c6819f13b6078464b8a9b05da00ec1308a19058a05fc01b860f1701004e137893b086206ac0bd81750f5e008c009802680a70014022800d03d5009e1e2817b02ea1ebc0134045801a0014003826f127224ec21886c31d9200942d880418c3605742fe4011942e0042013c19f004d0046006800503d6020c008402780820782009c55b04bd00460028029000e06840298002800b0014003801116460e5457c81290bd500160088013000e00340138233000a2c940228439071e285c011803b0522) (q (ReplayFast.packedGroup 6 0x1da411a80b704b5016e000804d006e030c13780c701360a94001839d0b4a016c5068754818f39140b440c3809a05d401b889f0002030c03a817f02d2182c7608648818700dc04b8000806f01340ba8001006e05ec0618c3f086201a40e580a6818700042f980370002030600181cb00e600ac5594037800201340718075000605d43d280f30f66000c19b8175017a08140f0893b006e360205ec5ad0e72082c04140b18fc6338a04dc003066e0e747d28ab3000612d403b8847155e036203ac00317aa0e743d287d30122015404d8075084604bca9884a72a6e12f4275409b80061e9404880550fa62f544a9885f1566119c2da84b1063a13ac6288ce68123000c1ce87d3066e02c4165408b80060e7419b85a7011501ee0018c0f188e06e2026c003000201ec048804d01360e7405987690b6202e4152934b010626ac3aa40b980060e740598769016f000c39c85b101660e7430d80cf15ca01545d19479094e03bc2fe84e90506142438087032a6e4762059d0c30005026e0e5809b0862029e0018337073a01cc55980770ac2409c6348123189e533c11394d0813724ec6358e22809b024403d80010136007e00187a5066e0e745ea803d0ed20f2c73885b11746048c43c88ef054a20f400f888b0eea19b4141804c8137000c3d28337073a026c22b921107f20aec1b780d706021dbc907409b8006001c40b87a50e72026c053876f2706108c02082bb07862d02053c4590005026e001839d066e16ac954830111120f9c1b7409180d201ec00080910396000c1ce809b0ed2029c039c003073a0cdc039842324463a5419340a780060e7419b85ad1566029c9a58431070e21e4090850701dd029e03b873904163d1428591328137000c2d680b10b56020c218820b2695024603d8001011b000c1ce87a50b5a1f4c1598dd700aa0f2c5d18879094e12fc07792ab0ef213ac286926d118e028a03dc00300021694048808d0c26287c7a18077000612cc82d807b037101be00185a500dd02360008003066e0e747d28ab3011a0266001905b0a8e2d3a046c003011a1f941528c4715bd01060028040812f000c3d285a5066e0e747d28ab310be01dc25a911117461d5425682a50a120a0c40795370ac1024603f8000811b000c1d8822701d604047a28a7a81173e9442f8ab30d46247a041ce65000501be309806e80ff000c259905b037200ac03dd457118501be50f8f4300ee2aca036c003166218447a98aee80d7000c313807e80cf189c0534019841610c4a9b893d0d862d5a006c005242205f49074001803200040bf80e3001a000c09d817500ce09bc556911e80cf000c1ce817502761c8c3d58cc3292e078c01e819b0c1e186c0aa806928f2166400487c303a61ffc02a94a9092e1d8c9198d3b058a157200cc003001a1b84000806d00322da45998a631686525c0338b6d186a25a461f8939086210d4157856080cf000c5b49497073a00f457b860f00ce47dc034406796d2019c908898d0b32002433f840308021724298892880330004006801900d62cd2036c003073a0cdc32b923d007a0d0430d815d02aa1e64a76860480d72d145338a7900d62dd44b4806880d7000c533839d007a2be403480498c1e166433f920f2456036c07240198f5630f40068001003201240d88069800616b430d8ae528f2224a033c003197e0e744a9847301810126001839d052e2c1401e83cb1ce20154091820322b2125c30d9479295100663d58c3d001a01240d8801880931c8c3d58cc3052e067c04b8b36801b000400680e302ea04ec0b4817f292e321477887fd18261ffc4b1860b03c60124434820504de011407980590436205c5fb894f130e05bc7e0855c808b000c1ce817502761eac391833706820c940ae8069102e1d8491987e10406408c6d2827c801b00140018045247a30f4000800d16d22d745998b43261225cc30583d903520da440b86c516da0164445888903e50036022923d187a00040068a7900ce08445af8b45113e25cc30586891fee426c6dd8e970c92205c65f88ad18ae0162033ca791a821c8c0248161036221a48798e231682016440b8bf7246654b40b7849b03790166001820b073a0cdc0e68ba30e8e202c406851103ee54dc438404580060cdc000834100b2195c19280dd02ba03c49c186570f4e00040358b5d16864c24022897306d216b458488170c0e048c033406b8f562cd45af8b4514f225cc3448ff71de2426c6dd855d08c61d643ad874d0ffe26442e4893b11be251417582ef03d901a62d68b090c0e048c3f080679116555202ccc3d0002003402c822d045e08444b98ff71de23214a4b81a90ffe01860638b6c80b3000c000800d187a01645b48b5d16864c24a4b89730c163fdc7788c85122e1ffc1fc84010aba14c407f85d080b3000c44f8001001a30f419b8341073e29e402c8b5f168a25cc30586891b763fdc74b8817197e192484d88ad041616b4584893b10d2073475e953716ae1444107911c80b3000c53c8337068201240d8816110d243cc2d68b0902ba181c091801b0b12014e2888574801b001414b8b35165a2cc40fa8b33129a227c8a88973190a245c03092ff0ff50006000800d247a014c09d861300ae05d4137824f19b1015e4a980030b4a184c50f8ae500ae54dc21f86d71a4646bc29e86ad043a4cc202bc00317aa) (ReplayFast.packedGroup 6 0x30b45884007800e0004013819b072e03cc192838f008a254c0668d4b003e000c19b861b02960d043cc8c48808b000c00381750002009c0cd839701e61e9409d87230f56038c0b48d9f190a3bc43f680a913e2019c0bf89630089019e00180070002009c0cd839701e60cdc0ae806c804f001c00180912186000c0ba813b01e248f40b4802702fe258c5ed4027800603c4013405b961a0e5c57b405980061a6c2d3862700d617842f284af267d014e3698ab6803f019c001400780a6001c000838f00ae01a400f8017800602cc02a80570c360554a3c94a900b2005c2a1926d053e060c0b140598006186c0aa947901660154a548953264e348ca76953718ca54c42518ba280a7001c000838f12a6352c7b18869127224ec361843113fe4c9a021c34101860076001879901e9004e0218041072e292a004c20b0b5a027c36d85110ce22d5c107818b17ee49e2003c0030012227c000838f0026001c00e809701221da41e58ba30b621d5443c82a5107a01363e98eba803b000c91e8c3d003a049401385ab001e10c4797401da47a30f402080aa800f004c0038001071e014c055801d0116023200ec0030b5a0cdc00e805b0b5a152c36d804d04162224288805916ae19c40c58bf681572c2c1cb8af480b7280ca9b80c318ca30ba029cb3b0005004e00480070002000c19b83410186152c3d2832504b21f840ae811900a601b402d801301562d045ae8a5f14f20122055c369015602fa061c00325d2280a05fc5891112234a055c8171d5d01b6001861523fa163c257826680a7000c08c815d0fc21e9419b83410b5a002c58486070246006c2a58589006a014c434804d16be2d748099151137224ea029c003006a0c94469857503ca14ec28689cb1e364fc2026ccbf1fee0da448a868906ca1a342008ef114ae040201ac88900a5004e0028af915ee2bd41cc8af1138e1a2497f91510ff50026003801300121f4c048807b0edd0026000804b071e008c01a88c915f2291c57a8aeb0d8a19e43919151131a002463587ed0ffa0bfc4f888e104362572025c3970c222c2a01ac0030b5600ce08d92a905162b42011c003066e16b40558f5300563e94936933100f20b4405180198db6419a009c003066e18243f0815d01ba47f42c784af09cd001e001800716622cd400987a5160a063c05e80348027000c19b800716622cd4000838f16661eac0c785ad009a082c4778f7b0e8a2e8c0908ebd0682008c501801911121444107827f108249e2003c06d129900060008013017e001c025817b0276038c00080c302fe166406d8003006603cc0bf9095134600243ff839d01a1036e09d817b03c2094413a8f2d079e2382068c59903c60fcc068816905520a4c0cd86c50cea1a6406d81c312860834a7b40c3800202fc003804b02f61be407281e0817f001c02580e3000205ec0d280e70512000c1ce8033066e131c56585ad01ee1534061849103960e0c0ec8255017d00fe2d3803e8187131c2d686dd0369012e003804b0002038c0618003066e1cdc95580a126620a9454740c3821e0412025c007018605fc44f80e3000204241348599027605a430586c50cea012c635872505fe2382084cacb020b000c3e38337073a28d448380e9026203dc85f890c8203118c456897481ef18a458490f881d7035c60580ea81d3000c1ce83371a16547c22840d9985e43e2026ccbf20f60da448a8181166e2ccc392876d0099035e52b80f680fb30ec83d405b8cfe053a027c82b041100fe02d8002800f000403e8d01007e013c40b85af000d01f600080d7009e04d439f803f102e524443589130cfe41ec07480f6807f013c06b8001007e000c09a807d0f821cdc1188aa31566356c2638a91227500fe0018001041600fc3e0833700060e745f08e66807f035c027828900021cfc40b9491122619cc48a83f901b2000c39f9491073a2b2c2d681cb003200fc2bd8c6881b3000c1ce833704160d1c1b7405b8416323a027c00301ae000406c805b009e024c9c1810101ee166433f836910b6172207bc0f71659040600080d700b6013c56585ad039603fc39b87c12a3e029a07fc36926aa0904984820906ca114c8f6404f80b6000402782a501fb000c19b92b506d9013e00080d901ae000c19b839d1f4a013c95a8bed005629740e58fa124da09cc99840ef965a37548fb40eb80822cc44b48b6280b7000c00080d9073a03a4049938301ce016c3e081271c7d016e06b800107e6001c020805a81cf000c1ce833701ce0712074c0010e7e5244680802901cb169461183f30246226c4a340298b4e00a206cc00301ae00041d980f1066e187c07280e901de32fc07589130cfe036452b80f792d22d22077c0030f8238fc7ab877a81d7000c00083b3066e102c36d892681d3034400040e784162332072c00307660cdc20584c51cfe03c46808ded1f9a0fe421091a309224d52070c0030e6e4ac206fc7c7111e3cac75581e5063a0c8c03c801b0a8a521a06bc0d704d2000206cc003166e2c1459987b923b9035e00080c3019f000c3e38337073a28d456184c7014204c40678cbf000e30bc68886db1405035657a897315e1033e001873710b2117a061c1890001016e12e8b62809b00145998dab131500de3d3807a8003000c000804d02ea00dc061826f02f6016c61f8e45086205a41ce80b30ac2)))) (q (q (ReplayFast.packedGroup 6 0x440cd800d02fe183c0b48649000d003600d8013000a00340bd80d50276000404780ed1bee078200dc00500260034000826f003e1b84142801b004e021c0f0401b80b6043c07586ad0231004e002800d00260004460817b00b613dc0d24013800223040ba801300a201242d3869b00a60224460810f01da059c10185dd047200c400d40138002230402480110396098c218810900da3ad4237846d00460202006c18900260014006820500ae007a013c00502ea00041e289390d96067a00fc005018d004e00088c100a200040248005001a08142d388c100b6008c08780eb00ba1a8c04a850700bd003603180ca800b009c0418013019e00341b4801f0cfe001200fc01f010600341b48027009d014e460805b21de014c335404f800223042d68acb0ce6087c1048c21261100e600880011c7a032403e8c751caa0182006c0cf004e004400f80830126004c01c800d000b2d0c0028b488073020c0138001003e00e448a83f9014900e60008909003e205c042803902ca11146ff89df07f2241c48b867300ca013a041c0cf0106035600080d180b6012404f807d020210e464d81971caa0fb40928198819f007c03880008107020c00088c100a1020e00f80cf0002169c46080230106397c5a980f0819f007c062c4fb0001023e39f890900b6043c08e40838b4e23040418b93021a1d040b3864e804f007c0088001078a03540498111197e0da448a907b0302009c047800d0d062d0c5a380c5160d023e00880d50222009c02a801f06d219cc047885501bd023e06a80cf003d009e008801f012632fc48a8369030241ec0008049078a1f240118b9d004e003434888c101b20ad4068816502ce223c3a08f7119da1e7c265808f02110446050801e81a71cfc02483b501a5040e0b287c7246a546ca2484c102cd03560c4801e818b209406c401f803e03547298cbf00020f1448a8c3d06d21a0c34280c481af00041e281031689007e00088c1003e014206ac01f01970004043c90900a301240648e550201003633f800d1225007e00f8cbf0002021c5ce91f70002007c011804900b623042d6805108722a2c59781130ce6032c0e540518002230402840c581b236ac15c8b6916d64c8497d40518046012421c80c900a230cc6b780d70559007e00f80008063242421d82a7021100362cc867f00020f1448b85c9058e00c4298800c803f2424011804900b6007c0cb80d5018a10e404f8ec91c7a16c46198283020e150c1d74087800203b421c808704d6044a043c049087205ac08840418c220102031c5a50002018c02d80490046043c07580870242047c2548509287900160028b06809f013c9844085902e04f40f74005800a0212001c16d0005049659f8002824744440014121953e000a08fc33d0005047613b8002823304dc00141158b7a000a043c0870005044e2b0800282230f1c00140a38146000a087c5170005043650d800282172acc00141098a42000a082c2bb000503b607680028203550c00140ff85a6000a07bcc47000503d6954800281e7280c0014095812a000a078cdf10005024e049800281df12dc00140eba3fa000a071cc2f00050376942800281b74b8400140d9800a262a06bc3210005018e031800281ab420400140d1a372000a05fd319000502de9368002816b4c9400140ada73e000a055c769000502a60028966813f3204001409da302000a04ccfa50005025e63080028123399c001408d98d2000a03ec39d000501b65d4800280d70cdc001406786de000a030c377000501761b8800280b70ce4001404b8832000a024c40f000501161148002806708840014023873e000a00fc00304320d12009c07d14dd001e00180070001004650b80008017000c003c5ad1182103c19c80b48003000400f85af000d0006001801f00020e3c005801300221da45d1873b0b62020c0038069016e0a92003c001000e004c00f8011071e072c01180030e6e1da405385b10b75008e0018001071e001c0058011003e004c3b481cb000601cc55980a7174616c4a9b873b00b9007e00180110016001c0008033008a007c02d802301262b2c00380ef01ae47dc53c8c0b1056012400740458006430c019c007001600440008013003e02ac3b7802301d603fc073881701aa25cc1cb8b068027000c000838f066e00cc8124011800600041c783371f4a0044559801d002500f62d28170803b1ab482d40138002002c0088003071e0cdc7d28ab3013200aa008c00b00020074003838f004600440094023803e305c1cb82f2802702ac02d886b003e0e3c2d28013015a008c0258fc315f22564722401d9ea6000a005c00b00020e3c08c803d00060cdc1a080c3013a007201ec0030002002c19b838f0b4a3e940bc91fc801704c400183370232001c000838f00163a543c987db044e27b49368c4f1e164f247f7400b8006001c116811904ca184432b8c3d007a0a5c778833704b20d04061854b001608bc10894970fda1ffc4f88045027605ec13782430e46335481181dd0ec501167788ff712e60614030403d8d8a010414d40278006091ca634007800e00041c7802700060cdc01e8057026200a404e888d099e1b5c3998dc10b620362013c007000204c45618027003d00a600183370389009e0038189019d007e07983970335004e001805b066e0e3c00991dd0052) (ReplayFast.packedGroup 5 0x1e9c008805b00fa326c51a80e280270034001886b03120012006c00100e20016002800d0061003e39d804c801b0014003c03700050016001923d0cae00040248011013e10e408a876b12a607640d794768007000c01880048007001468080050006001c1378001001a031c04f801d02150036003800500b20302003c003000a001c058820500de031a003c08b0009000e0028031000e0014000800d001e000c062801a800700342db8002801f0014000838f00b6012402e80f703e10036003838f000a000402d809f0092217c02e80f71c81001e01380130022001400680ef2706007c017800f037600041e280071dc6388443681810049003e0078b48800f004400083c516f62bec5a381bb2422001c8fb403180020124008807d013e0414055879d193500be00f800d000a004c3de80e10002012439b801100fa10e408280ab18ea340a00dc05b25a6012403e8439013e0414080801b19365104019928927e20ab423483ed035a041a013c00d00260014013800100b6230439b8091120e00cc129820105461f042f84027800a00043de88c10e6e016c04889070066094c6df8a7102061e7c0258e8d07e100966b680d8800f001c05440138026001200fc00d1a020012007c01112c2003a006c00d000a16dc00880010092025c03e809f020a02ac07d400d801a000e0028013269610c400980110002016c024809700fa027c082808d0226019c06b801b021600f407b927f0066028c2d2800303965462009c0110002016c01d80131c92211c2d8924b015603741bd8a14803701dc022809c80271ce448480bd1cbe16c42508025024614dc2f6400d800a000404b801b001a004c30785b7113e003c4608001009200442068104801b006c0008049113e0014484800d0282003e008938300020f1433f85992422003c489908f03fa14c4054401b800a000404b801b01ae004402a806f022e01fc002401b8022001400d9383003e009c0028001001601040238b40804f40ac002401f80360044578801f0f1e2bd200fc001078a061a00dc001012e003406b87d300f5004e0088001078a2be40e48afa801b0044000902b0ede011c05d40078b32183c5204005800a04ec00083c500360784003817b047207ec13a953b1b723cb417482b703be27ea003c00704d20014008819b001a05fc3078001078a05a4017800d000e000446080128037001c000800d1212004e000804900e200e2003c00502ea004c00381e1000a04ec3918001078a330c0cf4013800a04ec0ba872300020f1414d826f04c61e140d5855b1b3e276a003c0011212003400389530002012401c84390229001e44f87e7000a)) (q (ReplayFast.packedGroup 4 0x1e00280010e110016000800300121b9c00591f70002001400387bd01c2205c0108555110e2f9c069813e8017001400387bd0e6e16b407440078016001c0018001001200368fb86e68017000400280a1046d00260c480058002002c0028009002a391403a871680130014005800900ea0004001883d0e721b9c33f87d32556003c07f8c5101f202b424b876f211d0026000800900160014722878f0e2d002600080090009002e000800b000a00340578011005a1c5a008c001000625cc373400d817a0012005c08b000900268158014800b0024003800500fa005a004c009000a0c94011895300d6033405980428013015c002c001000e1c5c362800b000a242402d804900120df4373400992120022002c00700021c5c33b8e450002113c362888100021994001800502e5002e000887a800f01a400080030e2e001c00686e70d12002c1b48002801b001c4608009817e012421c8e3d09ae0142003c0010006003438b80070dce1a241b4807d00d6002407a80c32a6e03cc63280e2801b001c006400991120022006c00100061c5c3738689000601ac0ae83411612030c2c4803506d1001e035800700fa026401580b700f20c8c00c80a2800f169c05a80db0d4602da002c0010e25000e0d18001800200c40038001801a004c00080050006) (q (ReplayFast.packedGroup 3 0x3f40044011801e0044004807d0b5a00a436d90f9023602ac67540119a020022007c01100021b9c0048001001e000c3328acb1d2e1c5a008c00900fa00a436d8bec801f001c000870c8017001c001800500022a5a003c00707e60022003c00503960014004800700e6042c7a28568800f002c0078001000e000c3738b950cc9003e00580091596002400285ad041601f40738029047a1b6c5ab400b80160394004400b807e002600180050002002c00481ff001e2a5c037800c801f0014000800903fe026c05c400b80d2002600380010cee21bc38b8e45000e001400081cb03fe19dc4378073021600ac0028d79014d) (ReplayFast.packedGroup 1 0xe001400480110006006c00040038002003c004807101a1000600380010016000c00882a5001a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472424 : (runProg 6 (evenMask 217) (s2472424,get4 s2472424 0) p2472424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h61 h63 h64 h91 h96 h100 h107 h122 h127 h188 h191
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472424 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z840,Z3690,Z840,Z840⟩,Z1490,(R (R u107 Z2219 107) u123 123)⟩,⟨⟨(R u7 Z292 7),(R u63 Z2823 63),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1001,Z3942,Z1001,Z1001⟩,(R u1 Z1655 1),Z2336⟩,⟨⟨Z466,(R u121 Z3136 121),Z466,Z466⟩,⟨(R u71 Z1153 71),Z4030,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1879,Z2468⟩,⟨⟨(R u6 Z653 6),Z3384,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u91 Z1362 91),Z4162,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u100 Z2038 100),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z3813,Z880,Z880⟩,(R u96 Z1518 96),(R u107 (R u100 Z2257 100) 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2862,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z3966,Z1039,Z1039⟩,(R Z1716 u36 36),Z2359⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3192,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨Z1202,Z4056,Z1202,Z1202⟩,(R u6 Z1909 6),Z2488⟩,⟨⟨(R u7 Z695 7),Z3446,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1404 91),(R u57 Z2083 57),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2782,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z924 u27 27),Z3900,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 (R u91 Z1566 91) 96),Z2281⟩,⟨⟨(R u1 Z382 1),Z2896,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z3984,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1775 100),Z2381⟩,⟨⟨Z576,Z3301,Z576,Z576⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4115,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1947 70),(R u121 Z2528 121)⟩,⟨⟨Z739,Z3546,Z739,Z739⟩,(R u96 Z1420 96),Z2128,(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2802,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z973 u148 148),Z3924,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u96 Z1627 96),Z2315⟩,⟨⟨Z431,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z431,Z431⟩,⟨(R u7 Z1116 7),Z4008,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1842 100),Z2435⟩,⟨⟨Z618,Z3322,Z618,Z618⟩,⟨(R (R Z1294 u58 58) u154 154),Z4142,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R u71 Z1988 71),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u1 Z800 1),Z3632,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1459,(R Z2164 u122 122),(R u100 Z2692 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2745,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z854,Z3703,Z854,Z854⟩,(R Z1502 u32 32),Z2223⟩,⟨⟨(R u7 Z296 7),Z2835,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1008,Z3946,Z1008,Z1008⟩,(R u65 Z1673 65),Z2341⟩,⟨⟨Z472,(R u121 Z3149 121),Z472,Z472⟩,⟨Z1163,Z4039,Z1163,Z1163⟩,Z1884,Z2473⟩,⟨⟨(R u70 Z667 70),Z3390,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u91 Z1372 91) u123 123),(R u100 Z2043 100),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨Z35,Z2762,Z35,Z35⟩,⟨Z889,Z3820,Z889,Z889⟩,(R u96 Z1523 96),Z2261⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z2880 u64 64) u184 184),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z3970,Z1048,Z1048⟩,Z1724,Z2363⟩,⟨⟨Z538,Z3204,Z538,Z538⟩,⟨Z1216,Z4060,Z1216,Z1216⟩,(R u6 Z1918 6),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z704 7),Z3489,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 (R u91 Z1408 91) 96),(R u121 Z2098 121),Z2648⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2786,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z929 91),Z3904,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1615 96),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R Z391 u137 137),Z2902,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1086 70),Z3994,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u107 Z1783 107),(R u63 Z2392 63)⟩,⟨⟨Z580,(R u96 Z3305 96),Z580,Z580⟩,⟨Z1269,Z4119,Z1269,Z1269⟩,Z1952,Z2537⟩,⟨⟨(R Z763 u32 32),Z3582,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1430,(R (R Z2138 u58 58) u170 170),Z2680⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2806,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z977 u148 148),Z3928,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u96 Z1634 96),Z2324⟩,⟨⟨Z440,(R u121 Z2942 121),Z440,Z440⟩,⟨(R u7 Z1124 7),Z4012,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1847 100),Z2440⟩,⟨⟨(R Z627 u69 69),Z3328,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,Z4147,Z1307,Z1307⟩,(R u71 Z1997 71),Z2568⟩,⟨⟨(R u1 Z808 1),Z3642,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1468,(R Z2168 u122 122),Z2703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2750,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,Z3750,Z863,Z863⟩,(R u96 Z1509 96),Z2242⟩,⟨⟨(R u71 Z302 71),Z2844,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,Z3952,Z1022,Z1022⟩,(R u65 Z1682 65),Z2346⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3178,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨(R Z1187 u32 32),Z4043,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1892,Z2477⟩,⟨⟨(R u70 Z674 70),Z3417,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1389,Z2051,Z2624⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2767,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,Z3854,Z896,Z896⟩,Z1534,Z2265⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z2884 u64 64) u184 184),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1055 u69 69),Z3974,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1731 100),Z2368⟩,⟨⟨(R Z552 u140 140),Z3208,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u57 Z1234 57),Z4082,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1924 6),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z720 71),Z3500,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1412 96),(R u121 (R u107 Z2106 107) 121),Z2654⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2791,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z937,Z3908,Z937,Z937⟩,(R u96 Z1619 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u65 Z403 65),Z2907,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),Z4000,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1828 100),(R u107 Z2409 107)⟩,⟨⟨Z599,(R u96 Z3309 96),Z599,Z599⟩,⟨Z1274,Z4133,Z1274,Z1274⟩,(R u7 Z1967 7),Z2545⟩,⟨⟨(R u96 Z775 96),Z3602,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1440,(R (R Z2143 u58 58) u170 170),Z2684⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2812,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z989,Z3932,Z989,Z989⟩,(R u96 Z1638 96),Z2328⟩,⟨⟨Z450,Z3052,Z450,Z450⟩,⟨(R u7 Z1130 7),Z4021,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1851 100),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z635 6),Z3359,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1318 u122 122),Z4151,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2003 71),Z2579⟩,⟨⟨(R u65 Z824 65),Z3651,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1477,(R u107 Z2201 107),(R (R Z2721 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z3767,Z873,Z873⟩,Z1513,(R u107 Z2253 107)⟩,⟨⟨(R u71 Z310 71),(R Z2856 u127 127),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z3962,Z1032,Z1032⟩,Z1698,Z2354⟩,⟨⟨(R u107 Z507 107),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u96 Z1194 96),Z4049,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1902 u69 69),Z2484⟩,⟨⟨Z682,Z3427,Z682,Z682⟩,(R (R Z1396 u27 27) u32 32),(R u57 Z2070 57),Z2633⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2776,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3896,Z905,Z905⟩,(R u96 (R u91 Z1561 91) 96),(R u100 Z2269 100)⟩,⟨⟨(R u1 Z373 1),Z2888,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z3980,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1746,Z2374⟩,⟨⟨Z560,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z560,Z560⟩,⟨(R u121 Z1249 121),Z4086,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1940 70),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z727 71),Z3519,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1416,Z2119,Z2662⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2796,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z3918,Z951,Z951⟩,(R u96 Z1623 96),Z2306⟩,⟨⟨Z424,Z2911,Z424,Z424⟩,⟨(R u70 Z1102 70),Z4004,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1833 100),(R u107 Z2415 107)⟩,⟨⟨Z610,Z3318,Z610,Z610⟩,⟨Z1286,Z4137,Z1286,Z1286⟩,(R u7 Z1974 7),Z2553⟩,⟨⟨Z787,Z3609,Z787,Z787⟩,(R (R Z1452 u61 61) u157 157),Z2154,Z2688⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u63 Z2817 63),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z996,Z3936,Z996,Z996⟩,(R u1 Z1647 1),Z2332⟩,⟨⟨Z457,(R (R Z3101 u122 122) u123 123),Z457,Z457⟩,⟨(R u71 Z1146 71),Z4026,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1866,Z2463⟩,⟨⟨(R u6 Z644 6),Z3376,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 Z1351 91),Z4156,(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z2019,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z832 65),Z3666,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1481,(R u107 Z2211 107),(R (R Z2726 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2736,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3696,Z845,Z845⟩,Z1491,(R (R u107 Z2220 107) u123 123)⟩,⟨⟨(R u7 Z293 7),(R u63 Z2824 63),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1002,Z3943,Z1002,Z1002⟩,(R u1 Z1658 1),Z2337⟩,⟨⟨Z468,(R u121 Z3137 121),Z468,Z468⟩,⟨(R u71 Z1155 71),Z4032,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,Z2469⟩,⟨⟨(R Z656 u142 142),Z3385,(R Z656 u142 142),(R Z656 u142 142)⟩,⟨(R u91 Z1365 91),Z4163,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2039,Z2594⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z3816,Z882,Z882⟩,(R u96 Z1519 96),(R u107 (R u100 Z2258 100) 107)⟩,⟨⟨Z315,Z2863,Z315,Z315⟩,⟨Z1041,Z3967,Z1041,Z1041⟩,(R u100 Z1720 100),Z2360⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3194,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨(R u96 Z1204 96),Z4057,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u6 Z1912 6),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z700 7),Z3469,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1405 91),(R Z2086 u43 43),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2783,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3901,Z925,Z925⟩,(R u91 Z1571 91),Z2283⟩,⟨⟨(R u1 Z383 1),Z2897,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z3987,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u107 (R u100 Z1777 100) 107),Z2382⟩,⟨⟨Z577,Z3302,Z577,Z577⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4116,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1949 70),(R u121 Z2529 121)⟩,⟨⟨Z746,Z3550,Z746,Z746⟩,Z1421,Z2130,Z2677⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2803,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z974 u148 148),Z3925,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u96 Z1628 96),Z2317⟩,⟨⟨Z433,(R u121 Z2939 121),Z433,Z433⟩,⟨(R u7 Z1118 7),Z4009,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1844 100),Z2436⟩,⟨⟨Z619,Z3323,Z619,Z619⟩,⟨(R (R Z1295 u58 58) u154 154),Z4143,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u71 Z1991 71),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u1 Z802 1),Z3633,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1460,Z2165,(R u100 Z2693 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2747,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z856,Z3742,Z856,Z856⟩,(R Z1505 u32 32),Z2235⟩,⟨⟨(R u7 Z297 7),Z2836,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1009,Z3947,Z1009,Z1009⟩,(R u65 Z1675 65),Z2342⟩,⟨⟨Z473,(R u121 Z3150 121),Z473,Z473⟩,⟨Z1170,Z4040,Z1170,Z1170⟩,Z1886,Z2474⟩,⟨⟨(R u70 Z668 70),Z3412,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R u91 Z1373 91) u123 123),Z2045,(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2764,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3823,Z892,Z892⟩,Z1525,Z2262⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z2881 u64 64) u184 184),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3971,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,Z2365⟩,⟨⟨(R Z548 u140 140),(R Z3205 u122 122),(R Z548 u140 140),(R Z548 u140 140)⟩,⟨(R u57 Z1223 57),Z4061,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1920 6),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z706 7),Z3491,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1409 91),(R u121 Z2100 121),Z2649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2787,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z3905,Z931,Z931⟩,(R u96 Z1616 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u65 Z396 65),Z2903,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z3997,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1784,(R u63 Z2396 63)⟩,⟨⟨Z586,(R u96 Z3306 96),Z586,Z586⟩,⟨Z1270,Z4120,Z1270,Z1270⟩,Z1958,Z2541⟩,⟨⟨(R u96 Z768 96),Z3583,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1431,(R (R Z2140 u58 58) u170 170),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2807,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,Z3929,Z978,Z978⟩,(R u96 Z1635 96),Z2325⟩,⟨⟨Z442,(R u121 Z2943 121),Z442,Z442⟩,⟨(R u7 Z1126 7),Z4015,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1848 100),Z2444⟩,⟨⟨(R Z628 u69 69),Z3351,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1312,Z4148,Z1312,Z1312⟩,(R u71 Z1999 71),Z2570⟩,⟨⟨(R u1 Z811 1),Z3644,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1471,(R Z2169 u122 122),Z2704⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2751,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3752,Z866,Z866⟩,(R u96 Z1510 96),(R u107 Z2250 107)⟩,⟨⟨(R u71 Z303 71),Z2845,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z3957,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1684 65),Z2348⟩,⟨⟨(R u91 Z503 91),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1189 u32 32),Z4044,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1895,Z2478⟩,⟨⟨(R u70 Z676 70),Z3422,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1390,(R u100 Z2054 100),Z2626⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2768,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z897,Z3866,Z897,Z897⟩,(R u63 Z1549 63),(R u100 Z2266 100)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z2885 u64 64) u184 184),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),Z3975,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1733 100),Z2369⟩,⟨⟨(R Z553 u140 140),(R Z3209 u122 122),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u57 Z1235 57),Z4083,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1925 6),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z721 71),Z3501,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1413 96),(R u121 Z2107 121),Z2656⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2792,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u91 Z939 91),Z3911,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1620 96),Z2303⟩,⟨⟨(R u65 Z405 65),Z2908,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4001,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1830 100),Z2410⟩,⟨⟨(R Z601 u5 5),(R u96 Z3310 96),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1275,Z4134,Z1275,Z1275⟩,(R u7 Z1968 7),Z2547⟩,⟨⟨(R u96 Z777 96),Z3603,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1442,Z2145,(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2813,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z3933,Z990,Z990⟩,(R u96 Z1639 96),Z2329⟩,⟨⟨Z451,Z3095,Z451,Z451⟩,⟨(R u71 Z1139 71),Z4023,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u6 Z638 6),Z3372,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1319 u122 122),Z4153,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2004 71),Z2580⟩,⟨⟨(R u65 Z826 65),Z3661,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1478,(R u107 Z2203 107),(R (R Z2722 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2755,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z3773,Z875,Z875⟩,Z1514,(R u107 (R u100 Z2254 100) 107)⟩,⟨⟨(R u71 Z311 71),(R Z2857 u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z3963,Z1034,Z1034⟩,Z1701,Z2356⟩,⟨⟨(R u107 (R u91 Z510 91) 107),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨Z1196,Z4052,Z1196,Z1196⟩,(R Z1903 u69 69),Z2485⟩,⟨⟨Z686,Z3441,Z686,Z686⟩,(R (R Z1400 u27 27) u32 32),(R u57 Z2072 57),Z2639⟩⟩,⟨⟨⟨Z88,Z2777,Z88,Z88⟩,⟨Z911,Z3897,Z911,Z911⟩,(R u96 Z1562 96),Z2276⟩,⟨⟨(R u1 Z376 1),Z2889,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z3981,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1768 u36 36) u43 43),Z2377⟩,⟨⟨Z561,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z561,Z561⟩,⟨(R u121 Z1251 121),Z4087,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1941 70),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z729 71),Z3521,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1417,Z2122,Z2665⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2797,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,Z3921,Z952,Z952⟩,(R u96 Z1624 96),Z2307⟩,⟨⟨Z425,(R u57 Z2926 57),Z425,Z425⟩,⟨(R u70 Z1103 70),Z4005,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1835 100),(R u107 Z2419 107)⟩,⟨⟨Z612,Z3319,Z612,Z612⟩,⟨(R (R Z1291 u58 58) u154 154),Z4138,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R u7 Z1976 7),Z2554⟩,⟨⟨Z792,Z3610,Z792,Z792⟩,(R (R Z1453 u61 61) u157 157),Z2156,(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2819,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z3939,Z998,Z998⟩,(R u1 Z1649 1),Z2333⟩,⟨⟨Z459,(R (R Z3102 u122 122) u123 123),Z459,Z459⟩,⟨(R u71 Z1148 71),Z4027,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1869,Z2464⟩,⟨⟨(R u6 Z647 6),Z3378,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1353 91),Z4158,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z2025,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z834 65),Z3668,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1486,(R u107 Z2214 107),Z2729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2738,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z847,Z3697,Z847,Z847⟩,Z1499,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨(R u7 Z294 7),Z2829,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1003,Z3944,Z1003,Z1003⟩,(R Z1661 u161 161),Z2339⟩,⟨⟨Z469,(R u121 Z3138 121),Z469,Z469⟩,⟨(R u71 Z1156 71),Z4034,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,Z2470⟩,⟨⟨(R u70 Z661 70),Z3386,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4165,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z2040,(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z3817,Z884,Z884⟩,(R u96 Z1520 96),(R u107 Z2259 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2865,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z3968,Z1043,Z1043⟩,(R u100 Z1721 100),Z2361⟩,⟨⟨Z527,Z3198,Z527,Z527⟩,⟨(R u96 Z1207 96),Z4058,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u6 Z1914 6),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z701 7),Z3470,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 (R u91 Z1406 91) 96),(R u121 (R u107 Z2093 107) 121),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2784,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z926 91),Z3902,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1572 91),Z2287⟩,⟨⟨(R u1 Z385 1),Z2898,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z3988,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1778 100),(R u63 Z2385 63)⟩,⟨⟨Z578,(R u96 Z3303 96),Z578,Z578⟩,⟨(R u121 Z1260 121),Z4117,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1950 70),(R u121 Z2531 121)⟩,⟨⟨Z752,Z3555,Z752,Z752⟩,Z1428,Z2132,Z2678⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2804,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z975 u148 148),Z3926,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u96 Z1629 96),Z2320⟩,⟨⟨Z434,(R u121 Z2940 121),Z434,Z434⟩,⟨(R u7 Z1120 7),Z4010,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1845 100),Z2437⟩,⟨⟨Z622,Z3325,Z622,Z622⟩,⟨Z1296,Z4144,Z1296,Z1296⟩,(R u71 Z1993 71),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u1 Z804 1),Z3635,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1462,(R Z2166 u122 122),Z2695⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2748,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3746,Z858,Z858⟩,(R Z1507 u32 32),Z2236⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2838,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z3948,Z1013,Z1013⟩,(R u65 Z1676 65),Z2343⟩,⟨⟨Z474,(R Z3155 u127 127),Z474,Z474⟩,⟨Z1176,Z4041,Z1176,Z1176⟩,Z1889,Z2475⟩,⟨⟨(R u70 Z670 70),Z3413,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u91 Z1374 91) u123 123),(R u100 Z2048 100),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2765,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z3824,Z894,Z894⟩,Z1526,(R u100 Z2263 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z2882 u184 184),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z3972,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1727,Z2366⟩,⟨⟨(R Z550 u140 140),(R Z3206 u122 122),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u57 Z1225 57),Z4079,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1921 6),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z714 71),Z3495,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1410 91),(R u121 (R u107 Z2102 107) 121),Z2651⟩⟩,⟨⟨⟨Z141,Z2788,Z141,Z141⟩,⟨(R u91 Z933 91),Z3906,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1617 96),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u65 Z399 65),Z2904,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z3998,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u107 Z1786 107),(R u63 Z2398 63)⟩,⟨⟨Z590,Z3307,Z590,Z590⟩,⟨Z1271,Z4121,Z1271,Z1271⟩,(R u7 Z1962 7),Z2542⟩,⟨⟨(R u96 Z771 96),Z3585,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1433,(R (R Z2141 u58 58) u170 170),Z2682⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u63 Z2808 63),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z984,Z3930,Z984,Z984⟩,(R u96 Z1636 96),Z2326⟩,⟨⟨Z443,(R u121 Z2944 121),Z443,Z443⟩,⟨(R u7 Z1127 7),Z4016,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1849 100),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z630 u69 69),Z3352,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1316,Z4149,Z1316,Z1316⟩,(R u71 Z2000 71),Z2571⟩,⟨⟨(R Z814 u145 145),Z3645,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1475,(R u107 Z2198 107),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2752,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3756,Z868,Z868⟩,(R u96 Z1511 96),(R u107 (R u100 Z2251 100) 107)⟩,⟨⟨(R u71 Z308 71),(R Z2853 u127 127),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z3958,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1687,Z2351⟩,⟨⟨(R u107 Z504 107),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u96 Z1191 96),Z4045,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1900 u69 69),Z2482⟩,⟨⟨(R u70 Z677 70),Z3424,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1391,Z2061,Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2770,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3868,Z898,Z898⟩,(R u63 Z1550 63),(R u100 Z2267 100)⟩,⟨⟨Z368,Z2886,Z368,Z368⟩,⟨Z1057,Z3976,Z1057,Z1057⟩,Z1736,Z2371⟩,⟨⟨Z555,(R Z3210 u122 122),Z555,Z555⟩,⟨(R Z1237 u27 27),Z4084,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u70 Z1935 70),Z2511⟩,⟨⟨(R u71 Z723 71),Z3505,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1414 96),(R u121 Z2109 121),Z2658⟩⟩,⟨⟨⟨Z188,Z2793,Z188,Z188⟩,⟨(R u91 Z942 91),Z3912,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1621 96),Z2304⟩,⟨⟨Z417,Z2909,Z417,Z417⟩,⟨(R u70 Z1099 70),Z4002,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1831 100),Z2412⟩,⟨⟨(R Z602 u5 5),(R Z3311 u127 127),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1277,Z4135,Z1277,Z1277⟩,(R u7 Z1971 7),Z2548⟩,⟨⟨(R u96 Z781 96),Z3606,(R u96 Z781 96),(R u96 Z781 96)⟩,(R (R Z1450 u61 61) u157 157),Z2148,Z2686⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u63 Z2814 63),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,Z3934,Z993,Z993⟩,Z1640,Z2330⟩,⟨⟨Z453,(R (R Z3099 u122 122) u123 123),Z453,Z453⟩,⟨(R u71 Z1142 71),Z4024,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1858,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u6 Z641 6),Z3373,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1320 u122 122),Z4154,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2005,Z2583⟩,⟨⟨(R u65 Z828 65),Z3663,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1479,(R u107 Z2205 107),(R (R Z2724 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z3810,Z876,Z876⟩,Z1516,(R u107 Z2255 107)⟩,⟨⟨(R u71 Z312 71),(R Z2858 u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3964,Z1035,Z1035⟩,Z1710,Z2357⟩,⟨⟨(R u91 Z512 91),Z3186,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u96 Z1198 96),Z4054,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R Z1904 u69 69),Z2486⟩,⟨⟨(R u7 Z691 7),Z3443,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 (R u91 Z1402 91) 96),(R u57 Z2074 57),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z919 u27 27),Z3898,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1563 96),Z2278⟩,⟨⟨(R u1 Z377 1),Z2890,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z3982,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1773 100),Z2379⟩,⟨⟨Z574,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z574,Z574⟩,⟨(R u121 Z1252 121),Z4088,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1944 70),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z730 71),Z3524,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1418 96),Z2124,Z2674⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2800,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z963,Z3922,Z963,Z963⟩,(R u96 Z1625 96),Z2309⟩,⟨⟨Z427,(R u57 Z2927 57),Z427,Z427⟩,⟨Z1105,Z4006,Z1105,Z1105⟩,(R u100 Z1837 100),(R u107 Z2421 107)⟩,⟨⟨Z613,Z3320,Z613,Z613⟩,⟨(R (R Z1292 u58 58) u154 154),Z4140,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R u7 Z1977 7),Z2560⟩,⟨⟨(R u1 Z795 1),Z3611,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1454 u61 61) u157 157),Z2158,(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u63 Z2820 63),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z3940,Z999,Z999⟩,(R u1 Z1650 1),Z2334⟩,⟨⟨Z460,(R Z3103 u123 123),Z460,Z460⟩,⟨(R u71 Z1150 71),Z4028,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1874 u5 5),Z2465⟩,⟨⟨(R u6 Z650 6),Z3380,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1356 91),Z4159,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R Z2033 u36 36),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z835 65),Z3670,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1487,(R (R u107 Z2217 107) u123 123),Z2730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2742,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z849,Z3699,Z849,Z849⟩,Z1500,(R (R u107 Z2222 107) u123 123)⟩,⟨⟨(R u7 Z295 7),Z2833,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3945,Z1004,Z1004⟩,(R u65 Z1670 65),Z2340⟩,⟨⟨Z471,(R u121 Z3148 121),Z471,Z471⟩,⟨Z1158,Z4037,Z1158,Z1158⟩,Z1883,Z2471⟩,⟨⟨(R u70 Z664 70),Z3388,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u91 Z1371 91) u123 123),(R u100 Z2042 100),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2761,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z3818,Z886,Z886⟩,(R u96 Z1522 96),(R u100 Z2260 100)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2869,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z3969,Z1045,Z1045⟩,(R u100 Z1722 100),Z2362⟩,⟨⟨Z537,Z3200,Z537,Z537⟩,⟨Z1212,Z4059,Z1212,Z1212⟩,(R u6 Z1915 6),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z703 7),Z3472,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 (R u91 Z1407 91) 96),(R u121 Z2096 121),Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2785,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,Z3903,Z928,Z928⟩,(R u96 Z1614 96),Z2289⟩,⟨⟨(R u1 Z386 1),Z2901,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z3993,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u107 (R u100 Z1780 100) 107),(R u63 Z2390 63)⟩,⟨⟨Z579,Z3304,Z579,Z579⟩,⟨(R u121 Z1261 121),Z4118,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1951 70),(R u121 Z2532 121)⟩,⟨⟨(R Z760 u32 32),Z3581,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1429,Z2135,(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2805,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z976 u148 148),Z3927,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u96 Z1630 96),Z2323⟩,⟨⟨Z437,(R u121 Z2941 121),Z437,Z437⟩,⟨(R u7 Z1122 7),Z4011,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1846 100),Z2439⟩,⟨⟨Z625,Z3327,Z625,Z625⟩,⟨Z1303,Z4145,Z1303,Z1303⟩,(R u71 Z1994 71),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z806 1),Z3641,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1465,(R Z2167 u122 122),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2749,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z3749,Z860,Z860⟩,(R u96 Z1508 96),Z2239⟩,⟨⟨(R u71 Z301 71),Z2839,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z3951,Z1019,Z1019⟩,(R u65 Z1679 65),Z2345⟩,⟨⟨(R (R Z499 u27 27) u43 43),Z3158,(R (R Z499 u27 27) u43 43),(R (R Z499 u27 27) u43 43)⟩,⟨(R Z1184 u32 32),Z4042,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1890,Z2476⟩,⟨⟨(R u70 Z673 70),Z3415,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1375,(R u100 Z2049 100),Z2623⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2766,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z895,Z3825,Z895,Z895⟩,Z1532,(R u100 Z2264 100)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z2883 u64 64) u184 184),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),Z3973,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1730 100),Z2367⟩,⟨⟨(R Z551 u140 140),(R Z3207 u122 122),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u57 Z1226 57),Z4081,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1923 6),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z717 71),Z3498,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1411 91),(R u121 (R u107 Z2104 107) 121),Z2652⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2790,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u91 Z935 91),Z3907,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1618 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u65 Z402 65),Z2906,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z3999,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u107 Z1789 107),(R Z2404 u43 43)⟩,⟨⟨Z596,(R u96 Z3308 96),Z596,Z596⟩,⟨Z1272,Z4132,Z1272,Z1272⟩,(R u7 Z1965 7),Z2544⟩,⟨⟨Z772,Z3598,Z772,Z772⟩,Z1439,(R (R Z2142 u58 58) u170 170),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u63 Z2811 63),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,Z3931,Z986,Z986⟩,(R u96 Z1637 96),Z2327⟩,⟨⟨Z448,(R (R (R u121 Z2945 121) u122 122) u123 123),Z448,Z448⟩,⟨(R u7 Z1129 7),Z4018,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1850 100),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z633,Z3353,Z633,Z633⟩,⟨(R Z1317 u122 122),Z4150,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2002 71),Z2573⟩,⟨⟨(R u65 Z821 65),Z3647,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1476,(R u107 Z2200 107),Z2712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2753,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z3757,Z872,Z872⟩,Z1512,(R u107 Z2252 107)⟩,⟨⟨(R u71 Z309 71),(R Z2854 u127 127),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1028 u5 5),Z3961,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1693,Z2353⟩,⟨⟨(R u91 Z506 91),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1193,Z4046,Z1193,Z1193⟩,(R Z1901 u69 69),Z2483⟩,⟨⟨(R u70 Z679 70),Z3425,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1395,Z2064,Z2632⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2771,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3895,Z902,Z902⟩,(R (R Z1555 u27 27) u32 32),Z2268⟩,⟨⟨(R u1 Z370 1),Z2887,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z3979,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1744,Z2372⟩,⟨⟨Z556,(R u63 Z3231 63),Z556,Z556⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4085,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u70 Z1938 70),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z726 71),Z3517,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1415,Z2117,Z2660⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2794,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z947,Z3917,Z947,Z947⟩,(R u96 Z1622 96),Z2305⟩,⟨⟨Z421,Z2910,Z421,Z421⟩,⟨(R u70 Z1100 70),Z4003,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1832 100),(R u107 Z2413 107)⟩,⟨⟨Z609,Z3317,Z609,Z609⟩,⟨Z1280,Z4136,Z1280,Z1280⟩,(R u7 Z1973 7),Z2551⟩,⟨⟨(R u96 Z784 96),Z3608,(R u96 Z784 96),(R u96 Z784 96)⟩,(R (R Z1451 u61 61) u157 157),Z2150,(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u63 Z2815 63),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z3935,Z995,Z995⟩,(R u1 Z1644 1),Z2331⟩,⟨⟨Z454,(R (R Z3100 u122 122) u123 123),Z454,Z454⟩,⟨(R u71 Z1144 71),Z4025,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1860,Z2462⟩,⟨⟨(R u6 Z642 6),Z3375,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1321 u122 122),Z4155,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2011,Z2586⟩,⟨⟨(R u65 Z830 65),Z3665,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1480,(R u107 Z2209 107),(R (R Z2725 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z3811,Z878,Z878⟩,Z1517,(R u107 Z2256 107)⟩,⟨⟨(R u71 Z313 71),Z2859,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z3965,Z1037,Z1037⟩,(R Z1715 u36 36),Z2358⟩,⟨⟨(R u107 Z513 107),Z3187,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u96 Z1200 96),Z4055,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1905,Z2487⟩,⟨⟨(R u7 Z694 7),Z3445,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1403 91),(R u57 Z2081 57),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2781,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z923 u27 27),Z3899,(R Z923 u27 27),(R Z923 u27 27)⟩,(R u96 (R u91 Z1565 91) 96),Z2280⟩,⟨⟨(R u1 Z379 1),Z2892,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z3983,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u107 (R u100 Z1774 100) 107),Z2380⟩,⟨⟨Z575,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z575,Z575⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4114,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1946 70),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z732 71),Z3545,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1419 96),Z2126,Z2675⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2801,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z972 u148 148),Z3923,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1626 96),Z2311⟩,⟨⟨Z428,(R u57 Z2928 57),Z428,Z428⟩,⟨Z1110,Z4007,Z1110,Z1110⟩,(R u100 Z1839 100),(R Z2432 u127 127)⟩,⟨⟨Z616,Z3321,Z616,Z616⟩,⟨(R (R Z1293 u58 58) u154 154),Z4141,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u7 Z1978 7),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u1 Z798 1),Z3613,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1455,Z2161,Z2691⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u63 Z2821 63),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z3941,Z1000,Z1000⟩,(R u1 Z1653 1),Z2335⟩,⟨⟨Z463,(R Z3104 u122 122),Z463,Z463⟩,⟨(R u71 Z1152 71),Z4029,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1875 u5 5),Z2466⟩,⟨⟨(R u6 Z651 6),Z3382,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1360 91),Z4160,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R Z2034 u36 36),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z837 65),Z3689,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1488,(R u107 Z2218 107),Z2732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472424 ok2472424)
