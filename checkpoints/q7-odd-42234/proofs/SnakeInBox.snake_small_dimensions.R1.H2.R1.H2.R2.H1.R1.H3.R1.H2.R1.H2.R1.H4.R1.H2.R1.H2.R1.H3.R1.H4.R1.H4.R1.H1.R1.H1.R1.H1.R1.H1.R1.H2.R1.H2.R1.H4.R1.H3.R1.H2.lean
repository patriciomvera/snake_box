import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s2473943 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9445818464106941382832) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 3473791) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1581121) (lf 1826911)) (node (node (lf 647215) (lf 3260675) (lf 647215) (lf 647215)) (node (lf 3288703013) (lf 16912539772) (lf 3288703013) (lf 3288703013)) (lf 13490512067) (lf 128108474179749)) (node (node (lf 1269787) (lf 3211569) (lf 1269787) (lf 1269787)) (node (lf 434227) (lf 126456722931776) (lf 434227) (lf 434227)) (lf 14027432139) (lf 136904835670185)) (node (node (lf 14966841503) (lf 3342687) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 6241804357) (lf 9298240007368016167084))) (node (node (node (lf 873787397950718084) (lf 17249018089) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89462576903014139050622984) (lf 12885991488) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744817) (lf 53332690051153)) (node (node (lf 663569) (lf 3260685) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 15302008932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436416069) (lf 131407143297191)) (node (node (lf 120407194820755) (lf 3391803) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363446580124630417428) (lf 128657491050586) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5302214727) (lf 13355938164705535475754)) (node (node (lf 1335331) (lf 3457383) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 991305) (lf 7449960527))) (node (node (node (lf 1237127) (lf 141304224522429) (lf 1237127) (lf 1237127)) (node (lf 128104984289417) (lf 16644087928) (lf 128104984289417) (lf 128104984289417)) (lf 5033746499) (lf 1153045214564942032)) (node (node (lf 10403111059) (lf 3162395) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 123156577386536) (lf 11745452199) (lf 11745452199)) (lf 1044949476249747592) (lf 66527500754985)) (node (node (lf 85837127663781805736280084) (lf 3424579) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1396146674166186006) (lf 131956831289446) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 8781650092566125297862) (lf 62129722712109)) (node (node (lf 55528894275619) (lf 3375473) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472891) (lf 121510733373595) (lf 1076488969238724782))) (node (node (node (lf 1286289) (lf 141304224686273) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 13422878792) (lf 129204361732267) (lf 129204361732267)) (lf 112713432342723) (lf 1876069)) (node (node (lf 1302679) (lf 3326245) (lf 1302679) (lf 1302679)) (node (lf 91882494582086001678942224) (lf 136351522422836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129207314800843) (lf 128108608659625)) (node (node (lf 6375612447) (lf 3211601) (lf 6375612447) (lf 6375612447)) (lf 12416622761) (lf 123709085556937) (lf 139104396091627)) (node (node (lf 125906229502117) (lf 3473785) (lf 125906229502117) (lf 125906229502117)) (lf 35738356244511) (lf 8389402717) (lf 132507192074449)))) (node (node (node (node (lf 548883) (lf 679987) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 1105925) (lf 127005338427555) (lf 127005338427555)) (lf 96716463925156082222497824) (lf 6376087631)) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 7315234853) (lf 12080783412) (lf 7315234853) (lf 7315234853)) (lf 15503794375) (lf 1892455)) (node (node (lf 50031738724379) (lf 3375413) (lf 50031738724379) (lf 50031738724379)) (node (lf 483379) (lf 138551351017536) (lf 483379) (lf 483379)) (lf 14027432133) (lf 9150634525732254580904)) (node (node (lf 53330676293661) (lf 3514795) (lf 53330676293661) (lf 53330676293661)) (lf 105015911211163) (lf 761877) (lf 9298240007367613317292))) (node (node (node (lf 303109) (lf 140754200363192) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582280) (lf 14630821978) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197728433) (lf 53332689952801)) (node (node (lf 1712273) (lf 3211535) (lf 1712273) (lf 1712273)) (node (lf 4228259887) (lf 15704662122) (lf 4228259887) (lf 4228259887)) (lf 128106595147973) (lf 127558852591782)) (node (node (lf 981871590655615122) (lf 3522875) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685058213) (lf 125359358771296) (lf 12685058213) (lf 12685058213)) (lf 7449731143) (lf 131407546245291)) (node (node (lf 2886000675) (lf 3391851) (lf 2886000675) (lf 2886000675)) (lf 35738221977629) (lf 52233044189259) (lf 110620845065368920025317422))) (node (node (node (lf 9740061023700435124228) (lf 139104127525053) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8560118005452542083208) (lf 1187847) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97322144410151951708749891) (lf 1153045214564843680)) (node (node (lf 3556941843) (lf 3490077) (lf 3556941843) (lf 3556941843)) (node (lf 16040452263) (lf 131952670539816) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 62129454227497)) (node (node (lf 14832345243) (lf 3162439) (lf 14832345243) (lf 14832345243)) (node (lf 4362543157) (lf 136355146301546) (lf 4362543157) (lf 4362543157)) (lf 62128917192783) (lf 68726792478797)) (node (node (lf 55528894341157) (lf 3482023) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 122060556427418) (lf 62129722695729))) (node (node (node (lf 1679493) (lf 141303956119745) (lf 1679493) (lf 1679493)) (node (lf 102816082649251) (lf 15033491552) (lf 102816082649251) (lf 102816082649251)) (lf 918844288368394372) (lf 55531981545509)) (node (node (lf 10805764233) (lf 3309863) (lf 10805764233) (lf 10805764233)) (node (lf 106114751783085) (lf 119859250413626) (lf 106114751783085) (lf 106114751783085)) (lf 1053962173398221003) (lf 136904835915977)) (node (node (lf 4228112407) (lf 3424597) (lf 4228112407) (lf 4228112407)) (lf 136902151184553) (lf 8265082710607389065360) (lf 130307900350669)) (node (node (lf 8412526040113556504708) (lf 3219847) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362592287) (lf 8389369933) (lf 141303419347177)))) (node (node (node (node (lf 1335429) (lf 2039989) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 1187973) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 11806208975238511067168) (lf 123710025195727)) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 12886089792) (lf 12684992683) (lf 12684992683)) (lf 15503843527) (lf 61029808136231)) (node (node (lf 10404368998033204142098) (lf 3506485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 126457259802696) (lf 3959840787) (lf 3959840787)) (lf 15906480325) (lf 61030211084387)) (node (node (lf 12953329823) (lf 3391845) (lf 12953329823) (lf 12953329823)) (lf 855787295844155546) (lf 14966907031) (lf 62129856929871))) (node (node (node (lf 1351813) (lf 208915598770236) (lf 1351813) (lf 1351813)) (node (lf 97318121824393) (lf 15301910628) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933595545776) (lf 12986944728738600452128)) (node (node (lf 3422724115) (lf 3326223) (lf 3422724115) (lf 3422724115)) (node (lf 7449468971) (lf 16644186232) (lf 7449468971) (lf 7449468971)) (lf 128106595147913) (lf 62129454243941)) (node (node (lf 4093878299) (lf 3350935) (lf 4093878299) (lf 4093878299)) (node (lf 4228325427) (lf 136354475212896) (lf 4228325427) (lf 4228325427)) (lf 14966989007) (lf 130857723322538)) (node (node (lf 87650737709102135901454371) (lf 3178861) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810925) (lf 52232909905947) (lf 132507192058063))) (node (node (node (lf 237585) (lf 25636487230) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 11275395112) (lf 58827831877675) (lf 58827831877675)) (lf 111063963566275) (lf 6778806339)) (node (node (lf 12147925139) (lf 3293473) (lf 12147925139) (lf 12147925139)) (node (lf 35737416622121) (lf 105565196386356) (lf 35737416622121) (lf 35737416622121)) (lf 12175328519692063703115) (lf 66528037642313)) (node (node (lf 12684861589) (lf 3424585) (lf 12684861589) (lf 12684861589)) (node (lf 8120705081) (lf 138555109113976) (lf 8120705081) (lf 8120705081)) (lf 101553310987325458780586000) (lf 62129722662957)) (node (node (lf 99517145063587) (lf 3473779) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 6510321755) (lf 13577312605488510795824))) (node (node (node (lf 918828892453732484) (lf 1157563659344150720) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 15436144742) (lf 837765199746654370) (lf 837765199746654370)) (lf 1026932878649892996) (lf 13134568226422340206660)) (node (node (lf 12416360585) (lf 3457321) (lf 12416360585) (lf 12416360585)) (node (lf 132504104607919) (lf 128655343566906) (lf 132504104607919) (lf 132504104607919)) (lf 6241755211) (lf 132506789388489)) (node (node (lf 10805829783) (lf 3277145) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 745555) (lf 139104396091621)) (node (node (lf 56627600613411) (lf 3441021) (lf 56627600613411) (lf 56627600613411)) (lf 516143) (lf 123709890977949) (lf 141303419347121)))) (node (node (node (node (lf 1597575) (lf 138555109966004) (lf 1597575) (lf 1597575)) (node (lf 31339370061863) (lf 12080685108) (lf 31339370061863) (lf 31339370061863)) (lf 106115691421857) (lf 14967070927)) (node (node (lf 1187857) (lf 3227913) (lf 1187857) (lf 1187857)) (node (lf 15906250925) (lf 14630920282) (lf 15906250925) (lf 15906250925)) (lf 4899528773) (lf 13208364209916567142438)) (node (node (lf 102814874558611) (lf 3424567) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286613) (lf 138551887888456) (lf 33538930286613) (lf 33538930286613)) (lf 5436465227) (lf 59930565173291)) (node (node (lf 15100813469) (lf 3539301) (lf 15100813469) (lf 15100813469)) (lf 35738222026805) (lf 14899789974) (lf 7584211023))) (node (node (node (lf 188423) (lf 17249050845) (lf 188423) (lf 188423)) (node (lf 97318121808009) (lf 15704563818) (lf 97318121808009) (lf 97318121808009)) (lf 9445602263833815416992) (lf 123710025113761)) (node (node (lf 5570256915) (lf 3162391) (lf 5570256915) (lf 5570256915)) (node (lf 11879702699) (lf 102265856147496) (lf 11879702699) (lf 11879702699)) (lf 1044949476249747652) (lf 66528037642343)) (node (node (lf 6241394717) (lf 3473729) (lf 6241394717) (lf 6241394717)) (node (lf 4228276263) (lf 131956697071716) (lf 4228276263) (lf 4228276263)) (lf 16040714443) (lf 1941613)) (node (node (lf 93469629776035) (lf 3211631) (lf 93469629776035) (lf 93469629776035)) (lf 95509714816837451367415836) (lf 12765561280206010400794) (lf 1080995317913796814))) (node (node (node (lf 368669) (lf 141304224751857) (lf 368669) (lf 368669)) (node (lf 10994520702001000833058) (lf 12483354682) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505183301) (lf 6913024035)) (node (node (lf 1237015) (lf 3178789) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 125356405981236) (lf 62125695672361) (lf 62125695672361)) (lf 129206375243971) (lf 108807751488355205353373736)) (node (node (lf 1302559) (lf 3244363) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 123709085573325) (lf 68726792429613)) (node (node (lf 125906229436579) (lf 3375481) (lf 125906229436579) (lf 125906229436579)) (lf 9298010295745849426076) (lf 6241869853) (lf 141303419363565))) (node (node (node (lf 253959) (lf 3187075) (lf 253959) (lf 253959)) (node (lf 3288703019) (lf 16107233392) (lf 3288703019) (lf 3288703019)) (lf 56630151012419) (lf 13134568226422339960868)) (node (node (lf 101165808402580) (lf 3244331) (lf 101165808402580) (lf 101165808402580)) (node (lf 132504104607913) (lf 109964048269376) (lf 132504104607913) (lf 132504104607913)) (lf 7315529805) (lf 128108474212521)) (node (node (lf 12819095707) (lf 3490139) (lf 12819095707) (lf 12819095707)) (lf 34638576115739) (lf 6107586579) (lf 139104396091565)) (node (node (lf 3154436131) (lf 3359103) (lf 3154436131) (lf 3154436131)) (lf 105565935583406) (lf 139103322218653) (lf 9445818464107210014928))))) (node (node (node (node (node (lf 155655) (lf 9445818463007429755056) (lf 155655) (lf 155655)) (node (lf 96218610196643) (lf 3506559) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260913) (lf 6510338139)) (node (node (lf 9961593105864873607174) (lf 3293443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094042157) (lf 11274616849) (lf 4094042157) (lf 4094042157)) (lf 127007083520195) (lf 15906676933)) (node (node (lf 32437673631771) (lf 3244337) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857203) (lf 128655746220096) (lf 3959857203) (lf 3959857203)) (lf 13758980293) (lf 9150666052579048063176)) (node (node (lf 8191210140627843104918) (lf 3375457) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834533905444192282) (lf 6241804309) (lf 8855504637150434525356))) (node (node (node (lf 1089541) (lf 17249018041) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 13422362629) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197744801) (lf 53332690051105)) (node (node (lf 1187977) (lf 3293453) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 15435874321) (lf 1433647) (lf 1433647)) (lf 44535120437257) (lf 130857454854342)) (node (node (lf 120409073901723) (lf 3440955) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464594523139899412) (lf 131956025983066) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6375989323) (lf 13355938164705535279146)) (node (node (lf 2617548835) (lf 3539303) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 8120967241) (lf 7449960495))) (node (node (node (lf 1368199) (lf 16980484317) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 16912449541) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 1013431976714698912)) (node (node (lf 84672462880915) (lf 3195163) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226795) (lf 125355600674856) (lf 12819226795) (lf 12819226795)) (lf 1044949476249731208) (lf 57731273269289)) (node (node (lf 10805813403) (lf 3490115) (lf 10805813403) (lf 10805813403)) (node (lf 1396149973103722518) (lf 136354877866086) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1712209) (lf 68726792478821)) (node (node (lf 29140078370853) (lf 3408241) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 122610245001371) (lf 1974385))) (node (node (node (lf 1417361) (lf 141304224555201) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 14630469639) (lf 102815948431523) (lf 102815948431523)) (lf 125907571876035) (lf 57731139264549)) (node (node (lf 10671546515) (lf 3162407) (lf 10671546515) (lf 10671546515)) (node (lf 91882494649641645491191824) (lf 138550545711156) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 129207314768067) (lf 136905372803303)) (node (node (lf 2080595991) (lf 3342673) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 132505178579145) (lf 132507057873101)) (node (node (lf 6641602578041397330052) (lf 3506553) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592315) (lf 6510321693) (lf 132507192074417)))) (node (node (node (node (lf 548899) (lf 203416228479026) (lf 548899) (lf 548899)) (node (lf 783718705347707014) (lf 1089543) (lf 783718705347707014) (lf 783718705347707014)) (lf 11806208975238779568176) (lf 6376087583)) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 12482723857) (lf 7315365933) (lf 7315365933)) (lf 13893165251) (lf 61029942616163)) (node (node (lf 50031738740763) (lf 3391797) (lf 50031738740763) (lf 50031738740763)) (node (lf 417827) (lf 119860189937736) (lf 417827) (lf 417827)) (lf 14832771277) (lf 9150666052579047833768)) (node (node (lf 10625612834976808796176) (lf 3162467) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 855787295844155546) (lf 565269) (lf 1957999))) (node (node (node (lf 565253) (lf 2072701) (lf 565253) (lf 565253)) (node (lf 89464347826477860678565896) (lf 15033171973) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197728417) (lf 6510321745)) (node (node (lf 1204243) (lf 3244303) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 16107044881) (lf 7449485359) (lf 7449485359)) (lf 110514274869385) (lf 1071984270166769830)) (node (node (lf 1286173) (lf 3178813) (lf 1286173) (lf 1286173)) (node (lf 12685058197) (lf 126458870415456) (lf 12685058197) (lf 12685058197)) (lf 7449862223) (lf 130307900137643)) (node (node (lf 3422871587) (lf 3441003) (lf 3422871587) (lf 3422871587)) (lf 68723839311925) (lf 52233044189211) (lf 132507192090855))) (node (node (node (lf 9740205138888510980100) (lf 1153060608667254972) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8560118009301034123400) (lf 1105937) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 1153045214430625952)) (node (node (lf 3557007381) (lf 3178785) (lf 3557007381) (lf 3557007381)) (node (lf 16040583343) (lf 136350717116456) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 66527500738633)) (node (node (lf 10805813397) (lf 3211591) (lf 10805813397) (lf 10805813397)) (node (lf 3825639465) (lf 138554169589866) (lf 3825639465) (lf 3825639465)) (lf 62127843418185) (lf 68726792478765)) (node (node (lf 88253503491431971867082756) (lf 3359091) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021021) (lf 120960977551514) (lf 13577312605488510992464))) (node (node (node (lf 1417373) (lf 141303419248833) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 15301640199) (lf 129204361715875) (lf 129204361715875)) (lf 8412634141899923931268) (lf 59930430971973)) (node (node (lf 12416458903) (lf 3375401) (lf 12416458903) (lf 12416458903)) (node (lf 132503030849709) (lf 123157785346106) (lf 132503030849709) (lf 132503030849709)) (lf 1679437) (lf 136904835915945)) (node (node (lf 6375596055) (lf 3473749) (lf 6375596055) (lf 6375596055)) (lf 16711688377) (lf 8855378520966094717072) (lf 130307900350637)) (node (node (lf 8412526040113757855876) (lf 3375485) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 516155) (lf 8389369885) (lf 132507057856721)))) (node (node (node (node (lf 1597573) (lf 2072805) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 11274616837) (lf 1384489) (lf 1384489)) (lf 11806208974138999439392) (lf 123710025195679)) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 13422362641) (lf 15906218155) (lf 15906218155)) (lf 8486430125394151096454) (lf 13208364209916567371846)) (node (node (lf 87421711769747) (lf 3522869) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482805) (lf 128656283091016) (lf 1482805) (lf 1482805)) (lf 15906611405) (lf 61030211084363)) (node (node (lf 15100813471) (lf 3424613) (lf 15100813471) (lf 15100813471)) (lf 103366643761306) (lf 1818822) (lf 7584211047))) (node (node (node (lf 1613957) (lf 208915598639164) (lf 1613957) (lf 1613957)) (node (lf 128104984289447) (lf 15435874309) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595545760) (lf 123710025212113)) (node (node (lf 1812127763) (lf 3490067) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 16912449553) (lf 4228243495) (lf 4228243495)) (lf 128107132035269) (lf 66527500755045)) (node (node (lf 6241361947) (lf 3375425) (lf 6241361947) (lf 6241361947)) (node (lf 3825623079) (lf 138553498501216) (lf 3825623079) (lf 3825623079)) (lf 16040730831) (lf 1071986469458493610)) (node (node (lf 11208532131) (lf 3195245) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 12765570287955625001034) (lf 132507192058031))) (node (node (node (lf 368657) (lf 25636356158) (lf 368657) (lf 368657)) (node (lf 58827026554915) (lf 12080021511) (lf 58827026554915) (lf 58827026554915)) (lf 1613893) (lf 6778806307)) (node (node (lf 99516339626131) (lf 3391779) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695688745) (lf 109963242962996) (lf 62125695688745) (lf 62125695688745)) (lf 120410416455883) (lf 66528037642281)) (node (node (lf 14832345237) (lf 3490121) (lf 14832345237) (lf 14832345237)) (lf 8120639529) (lf 101553901283135817486237712) (lf 68727060930637)) (node (node (lf 125905424130211) (lf 3506547) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 68725987057755) (lf 13577312605488242360368))) (node (node (node (lf 253969) (lf 1157563658807279808) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 15704342535) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1630279) (lf 13134568226422340206628)) (node (node (lf 12416458889) (lf 3522857) (lf 12416458889) (lf 12416458889)) (node (lf 106114751766697) (lf 131953878499386) (lf 106114751766697) (lf 106114751766697)) (lf 7315497035) (lf 132506789388457)) (node (node (lf 12819112095) (lf 3359067) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 680003) (lf 132507057823949)) (node (node (lf 3154452519) (lf 3473789) (lf 3154452519) (lf 3154452519)) (lf 516127) (lf 139103053766861) (lf 132507057660081)))) (node (node (node (node (lf 1335443) (lf 2039929) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 12482723845) (lf 57727649128487) (lf 57727649128487)) (lf 106115691389105) (lf 14967070879)) (node (node (lf 139273) (lf 3178765) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 15033171985) (lf 12684992677) (lf 12684992677)) (lf 5436416071) (lf 13208364209366475784230)) (node (node (lf 120407060603027) (lf 3473719) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638464533) (lf 123159932829786) (lf 31339638464533) (lf 31339638464533)) (lf 5436465223) (lf 61030076801099)) (node (node (lf 123708011454621) (lf 3359079) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311931) (lf 14899789974) (lf 7584210991))) (node (node (node (lf 319495) (lf 17249050813) (lf 319495) (lf 319495)) (node (lf 128104984289445) (lf 16107044869) (lf 128104984289445) (lf 128104984289445)) (lf 1597507) (lf 141302345490593)) (node (node (lf 82814444134824463330082835) (lf 3211543) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702695) (lf 105564391079976) (lf 11879702695) (lf 11879702695)) (lf 936859236700815496) (lf 62129454243913)) (node (node (lf 4093878293) (lf 3522881) (lf 4093878293) (lf 4093878293)) (node (lf 3422871575) (lf 136354743648356) (lf 3422871575) (lf 3422871575)) (lf 14966972615) (lf 62129722712165)) (node (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 12765570287405265141786) (lf 1080995317913796782))) (node (node (node (lf 630813) (lf 141304224751841) (lf 630813) (lf 630813)) (node (lf 10994736874783114616866) (lf 12885426183) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6778593349) (lf 7181459523)) (node (node (lf 1252017190627065862) (lf 3195173) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 62126769446957) (lf 126455917625396) (lf 62126769446957) (lf 62126769446957)) (lf 129207314784459) (lf 132506789404901)) (node (node (lf 2214846491) (lf 3293515) (lf 2214846491) (lf 2214846491)) (lf 66524816023593) (lf 123709085573321) (lf 110016382146554406048989228)) (node (node (lf 99517413531813) (lf 3408249) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 68725718605901) (lf 132507192107217))) (node (node (node (lf 647175) (lf 3195139) (lf 647175) (lf 647175)) (node (lf 3020251173) (lf 16643981319) (lf 3020251173) (lf 3020251173)) (lf 12027628456416746422278) (lf 15906709733)) (node (node (lf 101165137297544) (lf 3260715) (lf 101165137297544) (lf 101165137297544)) (node (lf 7084346957107568115856) (lf 119859653066816) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241755205) (lf 136905372803273)) (node (node (lf 14966579355) (lf 3162463) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051498) (lf 761939) (lf 139104127590605)) (node (node (lf 56628003266595) (lf 3383707) (lf 56628003266595) (lf 56628003266595)) (lf 105565935583390) (lf 1008927827197264028) (lf 9445818464107210014896))))) (node (node (node (node (node (lf 286727) (lf 811091) (lf 286727) (lf 286727)) (node (lf 127004935774371) (lf 3539327) (lf 127004935774371) (lf 127004935774371)) (lf 35738222010417) (lf 6510338127)) (node (node (lf 1302673) (lf 3326211) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 11275477032) (lf 7315267629) (lf 7315267629)) (lf 13893181639) (lf 15906676901)) (node (node (lf 50029859676187) (lf 3309873) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557187619) (lf 131954281152576) (lf 3557187619) (lf 3557187619)) (lf 14832738507) (lf 9150666052579048063144)) (node (node (lf 1318945) (lf 3408225) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 5570600981) (lf 9298240007368015970476))) (node (node (node (lf 73733) (lf 16712016057) (lf 73733) (lf 73733)) (node (lf 89464347790445215167578120) (lf 13422862408) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557171377) (lf 6510338129)) (node (node (lf 1319057) (lf 3326221) (lf 1319057) (lf 1319057)) (node (lf 3288719403) (lf 15436226662) (lf 3288719403) (lf 3288719403)) (lf 7047094345) (lf 130857454854310)) (node (node (lf 120409073868947) (lf 3473723) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608667668) (lf 136354072559706) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449731147) (lf 13355938164155175485482)) (node (node (lf 2885984291) (lf 3228009) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 189124053827656) (lf 7449927759))) (node (node (node (lf 1630343) (lf 16980484285) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 16912523388) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570650179) (lf 1153045214564941984)) (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 126455112319016) (lf 16040452267) (lf 16040452267)) (lf 1663051) (lf 66528037642341)) (node (node (lf 10537361557) (lf 3195205) (lf 10537361557) (lf 10537361557)) (node (lf 1396149972701069334) (lf 138553901154406) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 62127843434573) (lf 59930565189709)) (node (node (lf 55528357437477) (lf 3441009) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 122060556427466) (lf 62129856946225))) (node (node (node (lf 1679505) (lf 141303956250849) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 14630838362) (lf 129204227498147) (lf 129204227498147)) (lf 125907840311491) (lf 59930162520133)) (node (node (lf 10805764245) (lf 3211559) (lf 10805764245) (lf 10805764245)) (node (lf 91882494649641645356941328) (lf 105565599039546) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 981897982156300482) (lf 132506789404873)) (node (node (lf 4228112411) (lf 3375445) (lf 4228112411) (lf 4228112411)) (lf 16711622837) (lf 132506252353741) (lf 132507057873069)) (node (node (lf 8412490009117514285188) (lf 3539321) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 532543) (lf 68725987057741) (lf 141303419363537)))) (node (node (node (node (lf 9518817198302440767492) (lf 2072825) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1035920284480454790) (lf 1187845) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 11806208975238779568160) (lf 12913153249393756454942)) (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 12483436602) (lf 11879686315) (lf 11879686315)) (lf 127007486173379) (lf 61029942616103)) (node (node (lf 50031738707987) (lf 3424565) (lf 50031738707987) (lf 50031738707987)) (node (lf 417811) (lf 123158724870216) (lf 417811) (lf 417811)) (lf 15906513101) (lf 9150666052578913616040)) (node (node (lf 10625756950164884652048) (lf 3309923) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 104466222637226) (lf 6241689621) (lf 62129856929895))) (node (node (node (lf 1122437) (lf 68726792364093) (lf 1122437) (lf 1122437)) (node (lf 101716168335525) (lf 15033475168) (lf 101716168335525) (lf 101716168335525)) (lf 141300197630113) (lf 6510321697)) (node (node (lf 1543675923) (lf 3260687) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 16107315312) (lf 3154468903) (lf 3154468903)) (lf 128107132035271) (lf 130857387475110)) (node (node (lf 2214830107) (lf 3277117) (lf 2214830107) (lf 2214830107)) (node (lf 12148056213) (lf 128657893703776) (lf 12148056213) (lf 12148056213)) (lf 14027448523) (lf 131407411765419)) (node (node (lf 3422904355) (lf 3457387) (lf 3422904355) (lf 3422904355)) (lf 68723839311917) (lf 51133398278171) (lf 132507192090831))) (node (node (node (lf 13490266249) (lf 7449862207) (lf 13490266249) (lf 13490266249)) (node (lf 8560118009301034107016) (lf 1187975) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 6913040483)) (node (node (lf 10182836931262867980292) (lf 3211553) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8781505959783715651750) (lf 138549740404776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 66527500738601)) (node (node (lf 12684894365) (lf 3227975) (lf 12684894365) (lf 12684894365)) (node (lf 8120639541) (lf 136355548954736) (lf 8120639541) (lf 8120639541)) (lf 62128917192781) (lf 68727060930661)) (node (node (lf 88255274378863047984037892) (lf 3391859) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138605) (lf 122060489179290) (lf 13577312605488510992432))) (node (node (node (lf 1679517) (lf 1157563659344281824) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 15301927012) (lf 129205167055019) (lf 129205167055019)) (lf 1026930679425286276) (lf 59930430971941)) (node (node (lf 12416376969) (lf 3408169) (lf 12416376969) (lf 12416376969)) (node (lf 106114751783081) (lf 125356808634426) (lf 106114751783081) (lf 106114751783081)) (lf 5436448843) (lf 128108608430249)) (node (node (lf 6375858207) (lf 3490133) (lf 6375858207) (lf 6375858207)) (lf 16711622825) (lf 8855446076609906966672) (lf 139104127639757)) (node (node (lf 1368103) (lf 3391869) (lf 1368103) (lf 1368103)) (lf 4228341807) (lf 123709890977997) (lf 132507057856689)))) (node (node (node (node (lf 1204359) (lf 2072757) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 11275378728) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421881) (lf 15101321423)) (node (node (lf 1695919) (lf 3178761) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 13422960712) (lf 11879686309) (lf 11879686309)) (lf 1646665) (lf 13208364209916567371814)) (node (node (lf 102815008792731) (lf 3359031) (lf 102815008792731) (lf 102815008792731)) (node (lf 29140480991253) (lf 131954818023496) (lf 29140480991253) (lf 29140480991253)) (lf 8707854109071898132676) (lf 61030211084331)) (node (node (lf 123708011454623) (lf 3457381) (lf 123708011454623) (lf 123708011454623)) (lf 104466155389082) (lf 1818774) (lf 62129856897103))) (node (node (node (lf 1105927) (lf 1711436585126035516) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 15436128358) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595480224) (lf 141302345490653)) (node (node (lf 5570224147) (lf 3522835) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 16912621692) (lf 7449468967) (lf 7449468967)) (lf 128106595131529) (lf 57731273498697)) (node (node (lf 2214830101) (lf 3408193) (lf 2214830101) (lf 2214830101)) (node (lf 4228325415) (lf 126459138850916) (lf 4228325415) (lf 4228325415)) (lf 13893198023) (lf 129758144315562)) (node (node (lf 11476967587) (lf 3309933) (lf 11476967587) (lf 11476967587)) (lf 95507501207548606221221916) (lf 12765570287955625000986) (lf 131407411994831))) (node (node (node (lf 630801) (lf 210014103650366) (lf 630801) (lf 630801)) (node (lf 58827831894059) (lf 12080701492) (lf 58827831894059) (lf 58827831894059)) (lf 55530505150531) (lf 7181492323)) (node (node (lf 12147990677) (lf 3457315) (lf 12147990677) (lf 12147990677)) (node (lf 62126769446959) (lf 119858847760436) (lf 62126769446959) (lf 62126769446959)) (lf 129206509478091) (lf 62129453998121)) (node (node (lf 14832607389) (lf 3162443) (lf 14832607389) (lf 14832607389)) (lf 35737953542185) (lf 101553901350691461298487312) (lf 68727060930605)) (node (node (lf 99517413499043) (lf 3539315) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 6241869901) (lf 13577312604388730732592))) (node (node (node (lf 385041) (lf 1157561459784024256) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 15704580202) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56629748359235) (lf 13134550210374361710628)) (node (node (lf 828750302433935496) (lf 3162411) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 132503030833321) (lf 136351925076026) (lf 132503030833321) (lf 132503030833321)) (lf 5436448837) (lf 136904835899593)) (node (node (lf 14966595743) (lf 3391835) (lf 14966595743) (lf 14966595743)) (lf 33539064487979) (lf 679955) (lf 132507057823917)) (node (node (lf 56628003282983) (lf 3506557) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 139103053766813) (lf 141303419314353)))) (node (node (node (node (lf 1597587) (lf 8121032761) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 12483338298) (lf 31339370061861) (lf 31339370061861)) (lf 141300197744825) (lf 1008928926708908190)) (node (node (lf 270353) (lf 3195149) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 15033573472) (lf 15906218149) (lf 15906218149)) (lf 7047028807) (lf 131407277777095)) (node (node (lf 120409073885339) (lf 3522871) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782372) (lf 125358956118106) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6376005711) (lf 61030076801067)) (node (node (lf 15101075617) (lf 3408231) (lf 15101075617) (lf 15101075617)) (lf 33539064504365) (lf 794697) (lf 7449960551))) (node (node (node (lf 581639) (lf 141304224653533) (lf 581639) (lf 581639)) (node (lf 128105521160357) (lf 16107217008) (lf 128105521160357) (lf 128105521160357)) (lf 4765294659) (lf 123709890896033)) (node (node (lf 10134659219) (lf 3227927) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 109962437656616) (lf 12819243183) (lf 12819243183)) (lf 8560226109437932765320) (lf 62129454243881)) (node (node (lf 6241361941) (lf 3547567) (lf 6241361941) (lf 6241361941)) (node (lf 1396149973103820838) (lf 138553766936676) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 16040714439) (lf 68727060930667)) (node (node (lf 29139809902627) (lf 3309935) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187757) (lf 122610379350219) (lf 1080995317913600174))) (node (node (node (lf 630829) (lf 141304224751809) (lf 630829) (lf 630829)) (node (lf 10994736881380318609451) (lf 12886007872) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 6778626117) (lf 7181459491)) (node (node (lf 10671546515) (lf 3227941) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446953) (lf 128654940913716) (lf 62126769446953) (lf 62126769446953)) (lf 120410416439491) (lf 136904835916005)) (node (node (lf 2214846487) (lf 3342667) (lf 2214846487) (lf 2214846487)) (lf 106115288703145) (lf 132505178595529) (lf 110016824881924623630434348)) (node (node (lf 125905692598437) (lf 3424633) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 68725718605853) (lf 132507192107185))) (node (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (node (lf 4094009387) (lf 16644104312) (lf 4094009387) (lf 4094009387)) (lf 12027736546106405347334) (lf 15638241477)) (node (node (lf 101165808402568) (lf 3309867) (lf 101165808402568) (lf 101165808402568)) (node (lf 8855234388183685070992) (lf 123158187999296) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497029) (lf 136905372803241)) (node (node (lf 12819095703) (lf 3211615) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051482) (lf 680005) (lf 139104127590573)) (node (node (lf 6912532515) (lf 3408255) (lf 6912532515) (lf 6912532515)) (lf 105565935485086) (lf 1135028616763637916) (lf 8892402629997261095088))))) (node (node (node (node (node (lf 286739) (lf 811059) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 57349) (lf 127005338443943) (lf 127005338443943)) (lf 35738221944865) (lf 6510338079)) (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 4094009381) (lf 12080021521) (lf 4094009381) (lf 4094009381)) (lf 127007486189767) (lf 1062977070777794724)) (node (node (lf 32437539397651) (lf 3326257) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557187603) (lf 136352327729216) (lf 3557187603) (lf 3557187603)) (lf 15906480331) (lf 8855486620552901755048)) (node (node (lf 53330676293663) (lf 3490145) (lf 53330676293663) (lf 53330676293663)) (lf 103916399583387) (lf 761925) (lf 9298226494919463764140))) (node (node (node (lf 172037) (lf 141303956185273) (lf 172037) (lf 172037)) (node (lf 89464347826474012186542088) (lf 14630469637) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557105825) (lf 6510338081)) (node (node (lf 1450129) (lf 3162383) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 15704342545) (lf 3288719399) (lf 3288719399)) (lf 99135754491495030974873608) (lf 1071984270166769830)) (node (node (lf 837756402579759250) (lf 3506491) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 138553095848026) (lf 103915996881045) (lf 103915996881045)) (lf 6375989319) (lf 131407546245323)) (node (node (lf 6644080675) (lf 3359083) (lf 6644080675) (lf 6644080675)) (lf 35738221977645) (lf 1794139) (lf 7449927727))) (node (node (node (lf 1122313) (lf 16980353213) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 139271) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644392003) (lf 9445746397716005126304)) (node (node (lf 1946329107) (lf 3277083) (lf 1946329107) (lf 1946329107)) (node (lf 12819226791) (lf 128654135607336) (lf 12819226791) (lf 12819226791)) (lf 58829979623499) (lf 62129454227529)) (node (node (lf 12684861595) (lf 3227973) (lf 12684861595) (lf 12684861595)) (node (lf 1515577) (lf 131957099724906) (lf 1515577) (lf 1515577)) (lf 62127843434569) (lf 59930565189677)) (node (node (lf 55528894308389) (lf 3457393) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 999920078253801626) (lf 62129722695761))) (node (node (node (lf 1286277) (lf 141303956250817) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 15033171975) (lf 129205167038635) (lf 129205167038635)) (lf 125907840344261) (lf 59930162520101)) (node (node (lf 10134659209) (lf 3227943) (lf 10134659209) (lf 10134659209)) (node (lf 97318524526761) (lf 109963645616186) (lf 97318524526761) (lf 97318524526761)) (lf 1053955576194228418) (lf 132506789404841)) (node (node (lf 6375596059) (lf 3391829) (lf 6375596059) (lf 6375596059)) (lf 12953526441) (lf 132506252353737) (lf 139104127639781)) (node (node (lf 8412526037914533249156) (lf 3187075) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4362592303) (lf 68725987057693) (lf 132507191877809)))) (node (node (node (node (lf 1204357) (lf 2040037) (lf 1204357) (lf 1204357)) (node (lf 1035923583082487942) (lf 1089553) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 11806208975238779502624) (lf 15101321435)) (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 12885426193) (lf 11611234469) (lf 11611234469)) (lf 15503777987) (lf 61029808365607)) (node (node (lf 10404224882845128286226) (lf 3473717) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 125357748158536) (lf 3959840803) (lf 3959840803)) (lf 14832738501) (lf 1925227)) (node (node (lf 106113677910173) (lf 3375461) (lf 106113677910173) (lf 106113677910173)) (lf 104466222637210) (lf 1531274456344330260) (lf 7584211051))) (node (node (node (lf 1220741) (lf 208915598770268) (lf 1220741) (lf 1220741)) (node (lf 128104447402149) (lf 15301640197) (lf 128104447402149) (lf 128104447402149)) (lf 7121298999747529801888) (lf 53332555735073)) (node (node (lf 1812111379) (lf 3293455) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 16643981329) (lf 4228243499) (lf 4228243499)) (lf 114912455614601) (lf 1908841)) (node (node (lf 1946378261) (lf 3309885) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163456660) (lf 131956428636256) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448519) (lf 130857723322570)) (node (node (lf 6644129827) (lf 3539307) (lf 6644129827) (lf 6644129827)) (lf 68723839311901) (lf 52232909905995) (lf 132507192090799))) (node (node (node (lf 7379454313395251101828) (lf 25636487262) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 11274616839) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 7181475939)) (node (node (lf 10537312403) (lf 3277089) (lf 10537312403) (lf 10537312403)) (node (lf 1450033) (lf 102266661453876) (lf 1450033) (lf 1450033)) (lf 12175328513094859710530) (lf 57731139051561)) (node (node (lf 14832378013) (lf 3342663) (lf 14832378013) (lf 14832378013)) (node (lf 4362543145) (lf 138554572243056) (lf 4362543145) (lf 4362543145)) (lf 62128917192777) (lf 62129722662989)) (node (node (lf 95119098552483) (lf 3424627) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138589) (lf 1810525) (lf 111225344864161882050265136))) (node (node (node (lf 1679533) (lf 1157563659344281792) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 15435874311) (lf 129205167022243) (lf 129205167022243)) (lf 1026932878448541828) (lf 59930162274341)) (node (node (lf 10805747849) (lf 3424553) (lf 10805747849) (lf 10805747849)) (node (lf 132503030849705) (lf 126456320278586) (lf 132503030849705) (lf 132503030849705)) (lf 5167996997) (lf 136905372803301)) (node (node (lf 10805829787) (lf 3227993) (lf 10805829787) (lf 10805829787)) (lf 1116998273120764072) (lf 8855446076609906933904) (lf 139104127639725)) (node (node (lf 2751782947) (lf 3416479) (lf 2751782947) (lf 2751782947)) (lf 4228341791) (lf 139103322218715) (lf 141303419347153)))) (node (node (node (node (lf 1335431) (lf 1876149) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 12080021509) (lf 57727112241189) (lf 57727112241189)) (lf 106115691421873) (lf 15101321375)) (node (node (lf 927837191354318982) (lf 3211529) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 14630469649) (lf 12685025453) (lf 12685025453)) (lf 44535120453701) (lf 13208337187768711561254)) (node (node (lf 120407194837147) (lf 3408183) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286629) (lf 136352864600136) (lf 33538930286629) (lf 33538930286629)) (lf 1695823) (lf 59930565173323)) (node (node (lf 12953329821) (lf 3506533) (lf 12953329821) (lf 12953329821)) (lf 1548349) (lf 1622166) (lf 62129856897071))) (node (node (node (lf 73735) (lf 17249050861) (lf 73735) (lf 73735)) (node (lf 128104447402121) (lf 15704342533) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933327044768) (lf 141302345490641)) (node (node (lf 3422773267) (lf 3227925) (lf 3422773267) (lf 3422773267)) (node (lf 7449600047) (lf 98967321215016) (lf 7449600047) (lf 7449600047)) (lf 128107132035209) (lf 57731273498665)) (node (node (lf 4093911069) (lf 3440961) (lf 4093911069) (lf 4093911069)) (node (lf 4228325399) (lf 128658162139236) (lf 4228325399) (lf 4228325399)) (lf 14966972619) (lf 130857655943338)) (node (node (lf 11476983971) (lf 3342701) (lf 11476983971) (lf 11476983971)) (lf 95509714830349899919622172) (lf 12765570287955624935450) (lf 131407411994799))) (node (node (node (lf 368645) (lf 210014103650366) (lf 368645) (lf 368645)) (node (lf 58827831861283) (lf 12482723847) (lf 58827831861283) (lf 58827831861283)) (lf 6778560579) (lf 6913024067)) (node (node (lf 810733704834072708) (lf 3522851) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737416605737) (lf 123157382692916) (lf 35737416605737) (lf 35737416605737)) (lf 120410282221763) (lf 66527500509225)) (node (node (lf 8117414157133615939732) (lf 3195211) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023605) (lf 114912858317001) (lf 68726792429645)) (node (node (lf 125905692565667) (lf 3252619) (lf 125905692565667) (lf 125905692565667)) (lf 7084401006900703232156) (lf 8389369947) (lf 132507192107241))) (node (node (node (lf 647185) (lf 3162371) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 16107044871) (lf 1417261) (lf 1417261)) (lf 56630151028807) (lf 13134568224772871192612)) (node (node (lf 87970997764232) (lf 3195179) (lf 87970997764232) (lf 87970997764232)) (node (lf 132504104607917) (lf 138550948364346) (lf 132504104607917) (lf 132504104607917)) (lf 6241787981) (lf 136904835899561)) (node (node (lf 10671579287) (lf 3440987) (lf 10671579287) (lf 10671579287)) (lf 33539064487963) (lf 6107586627) (lf 139104396091597)) (node (node (lf 6912548903) (lf 3539325) (lf 6912548903) (lf 6912548903)) (lf 106115691405471) (lf 139103322218701) (lf 132506789224625)))) (node (node (node (node (lf 1597603) (lf 206716307046456) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 12885426181) (lf 57727649128485) (lf 57727649128485)) (lf 106115691323553) (lf 1843297)) (node (node (lf 401425) (lf 3244301) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 15301640209) (lf 15906349229) (lf 15906349229)) (lf 4899528713) (lf 128108608413863)) (node (node (lf 102815008776339) (lf 3359035) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782356) (lf 126458467762266) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449747535) (lf 13355938164705535475786)) (node (node (lf 8265006124671624773776) (lf 3424615) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064504349) (lf 991329) (lf 61030076833839))) (node (node (node (lf 1122439) (lf 141304224653501) (lf 1122439) (lf 1122439)) (node (lf 128105521225897) (lf 16643981317) (lf 128105521225897) (lf 128105521225897)) (lf 5033730115) (lf 141302345474209)) (node (node (lf 10403094675) (lf 3277079) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 119858042454056) (lf 16040468655) (lf 16040468655)) (lf 1044945627757707400) (lf 66527500755017)) (node (node (lf 6241624093) (lf 3391811) (lf 6241624093) (lf 6241624093)) (node (lf 1396149973103820822) (lf 128658296356966) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 16040845519) (lf 62129722712141)) (node (node (lf 55528088969251) (lf 3342703) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187741) (lf 122610379350171) (lf 1080995317645164718))) (node (node (node (lf 9887797121271134814212) (lf 141304224686305) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 13422362631) (lf 102816082665643) (lf 102816082665643)) (lf 97926681079912863791333380) (lf 106993846205060452603936802)) (node (node (lf 1237139) (lf 3309861) (lf 1237139) (lf 1237139)) (node (lf 91880723694654925561987088) (lf 131953475846196) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129206509461699) (lf 128108608659657)) (node (node (lf 4228128799) (lf 3178833) (lf 4228128799) (lf 4228128799)) (lf 12953526453) (lf 132506252353743) (lf 132507057873125)) (node (node (lf 125906229469349) (lf 3449251) (lf 125906229469349) (lf 125906229469349)) (lf 4362592315) (lf 6510321741) (lf 141303419363561))) (node (node (node (lf 647199) (lf 3227907) (lf 647199) (lf 647199)) (node (lf 7315234859) (lf 16912449543) (lf 7315234859) (lf 7315234859)) (lf 113812943986883) (lf 15638241445)) (node (node (lf 101165808386184) (lf 3178801) (lf 101165808386184) (lf 101165808386184)) (node (lf 8855301943827497320592) (lf 125357211287616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7315628109) (lf 132506789159081)) (node (node (lf 14966579351) (lf 3318163) (lf 14966579351) (lf 14966579351)) (lf 11584834534455803985946) (lf 679957) (lf 9298240007368016167116)) (node (node (lf 6912598055) (lf 3441023) (lf 6912598055) (lf 6912598055)) (lf 105015844126878) (lf 1135030266232406172) (lf 9445818464107209818288))))))
set_option maxRecDepth 524288 in
private def p2473943 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x5d43b880971997200c15f87f893230cdc4c88cc78b3e28aa4c8c33701b201341b080fb01a203f40c9819d143e331c35786f90dda28bc5198bf5132222244ed8cc986a2207a663ccc7098218e42cc4cc7941a282401184850902025c01081d1197b080c1244bad975a0cdc65e8353142533162428598997b0cdc2d08a230b3e28ac5d6834701b2013465e4cb58f621a8a62bc3dd10a52eb619b8cb5142e03642cf85a11456288c62b8cbd009a284c5d68cc38d8233065198cbf8912165a65ec0fd0c76165262bccb5142e315c65f8bad866e32f45d6881e997f284c19b881b0da628ec435836e997b00a4013890b19770c041904c5781b231945138571066e32d450b802b0052009c1b38a1f06020c84484890b1222224c444888f13f2276c4b6858f0bae290c42f8a3b195a2d6c62b4cb983da1ab265bca370e8628ba65ac815102e290c517833701b200ac013859f0b4228ac5118c650b2e289c24485710bae28cc2c786b312da207c44789e298bf0f94428499583da1a9219bca3f132a317c19b4ca9931e1e4c44989f910ad0cde06c8cb51952263c44989f90b2a180419b8852996b0d1c4144c5f932a28fc62f8349143e21a442e88671456290c51d80d9101e0cdc2ca8a2f0c021d342f08853196320bc645cc0313d5265651f8c8b132932a64068a43101e28bc357802b005232a24cac811142e00ac0148027196220a4407880d0d5e0c045178a430642243c4468995195332a433c874d1475322e51f8811142e0364407880d0b2a165c5178a430c0232d451588690c1e287c51383ab0bae322a65ac02b005216742f08a23091228cc3268c8b0756287c4338a3b0f261d344278c8d0ced32ce4fd898e991700a40138c8a9963204450b80d90052009c1b58a1f06020c84484889313f21654657c601195b0f944294b97972e213a655cbcd131d32a635786e30dde32966528a32994f2654428888d140132965fa8a2e98d714746354ca389121302650c35d183525ee44889e49163279c4bd48878106221c4584c9f87420df264ec301142d326e3008c9988e6166a64bc125072932563b980709927207c4ec889313f221443c98a3b0ace324a479c89111e5324e40f89d913b627744498889111627e44c8893710a22fd4208878b0f3a28bc1678a370de21d7c3fe4c918f4a213a477c9df11dd323e4298c8d9806263a645c325191332044194c8793f2224c4c7867497eb00ac0148bf4990b1ddc4014c838ee6200a630c77718c132065af890c98ff1e4c63ec64d0d2531ee326869698f319343c986b10d2931de63188ec98eb12243514c73909e300c4c14c71858e025a5cbcb9713f131be30487a110ad31b6633893498d7147c4274c6992560eda633c9ef12153196307859498c727bc4c84c618ef201c2475cb7b11d5317e50b8811147d31765ad879317b9316e5f4885098b31e4c4284c57946631563008c5389121662628c397071d313e3ce869a989b24544fd89329897222c4ee4c4990a21a3440f4c4791fe23064f388c0988b27744ef8936988706041fe4c4190a614ac42848a98106044445488c393d2230a61fc74d0d622f225ebcbd7121130f617c843698770f1c1c74c3993c22e9c34a4c37873620ca61ac88d11e130ce30c84e10b991df63be80709863224c4fc884e985f20cc616c9db185727bc4f64c298c2e1652613cb7b121130963c989910d2a308e444899c984318042ca4c1f8ace19225f9cbf311e1307630d859a98370be421c4c198f16214260bc39906f5305627185cc982722444894c1193fe2f1c44589ce981f0f4c0384c0d93b627bc48583209817223c4b6496793de259a604cb9d121d301e32a879d0d2530164ec8c0393f627e2600c74d145d2ffe5e689d897fb1f4c5fdc9dd13be27125fcc5d310652fde23b869297eb193433a4bf3939227825f8c3e30815239e4eb88e697df0dec48fc893123d2fb61818beb8052009c1904953911e254a5f4c9df13fd2f9e4078a2e97cb12243544be3915625364eb894c97c319544054bdf88e61a4a5eec9d917b7224c4fc885097b32eb44854bd7912627e44294bd587a210e25e9c8c711f726ec47d4bd186060e8418e4bcf86020d2c0fb83210d2e24245e6c9fb13352f2e22d8674979319343394bc78ae2202a5e2c2a504b12ede29e8bb6978709bc39b4bc18c9e1cec3904bbf8f561cda5dec64f0e861c7a5ddc9eb177327ec4d34bb78596025a5dac64f0e492ece28385ca9763097c1c84baf93222eb64f789da97570cf434a8ba992362e9e4e489a0974b07f40ff8b6596ca00325d1c115071d2e8609285c8973f0fdc1c74b9d911a26525cdc1f706792e6643d800c972f224c4b24b81801a07245c04b958be601c25c9c3cb16ed2e463988737053e141c0384b8f858e06e25c6c8a91717017c44ec87d11392e263c68694970f21e4064887790ee00325c2c4e30e692e0e0068b8180be21dc4f3889a96ff0cf45bec9d916f727ec48a4b798d8a19ca5bbc76f0eda01c25bac3bb071d2dce1f5885096e31d345b7c3ab10612db6244859296d7116c5864b6988fe2d9e26e845096cb020c43d89e911512d8e454808296c320bc5afc88b13e12d76226872e96b71ae440f4b598d8a207a5abcadb0d722b7a5aac34d06a22b425a9cb5316762d0c3588b4c96a72d4c59a86b916712d4e35986c51681) (ReplayFast.packedGroup 6 0x27ec48c89dd13f231241a14dbf93e236f669e833e99731e2c65c4dbb927a24726dccba70d25349e00e80c11a4d36de1f5833e9b6b19343a688789b631d344174d918f161cc24d0c3d113422a944f6c5930912168454a49a19b56366c55a8d9107a2173c2c98473014e02943c98db113b627844ee89ef1392277c4f689a113fe20cc34c8851072e07dc1ee83e5150a2a446d9c367085d36c63c98473014e028c5088a4d103e0d1c1a9834d150a2a242d080df152a120401081d1048609340f686f90d322a844ce874d1b3b27bc6ce4dab87a216526cdc8410bde36562cf8a9c9b231b446a78a9490830f4405480a500c201946cd8aa10bf617f4324885f1b22218c420883d155a2ac454886c51b2a36ac6d7c8511b5b27fc4ef89dd199136ae04480650f2634fc5528d9709c936a623985929b4f30144274d999b32214a6d2c0a9014e1e2c3ce87ff0ec22aa26d1c64d0f262fa6405884f17d2273a6d0c6b118fe2f544294d3f8f1634fa6cfc2050d4930b6616881e9b3b27b44174d9b80c2019440985fc9b33301440f4d4f8152028c35786b91a9e13026cac3dd1b29365e24785929b2b021403083e3151a0e3c09480c10b29364e50087d3138f27244e34d9190b619226c7c85f0c91363654283611511362e4098aa09b130f8c4284d878e76360a6c2c6f11005360e3278672915722ac0414d818f161ffa6bfc3eb0612214c6a0833e930f26244c34d7d8e7a20ba6bdc01d024a349a6bccbbb0e4135de1d0883296c32d643a68b609aeb2f344f54d739066071c6b8c9f718260c726b7c7cb1adb27e46b5c9fb138135a63df872e9acf322c4194d65905e358e645884e9ac32d8440f4d5f985626126aec78d0caa1a4a6adc301063934c62398d309ab3071c5e44cb3996624526abc453097534ee0e3867487a334ec1e88a9d101a35562cf8ab09117267c4458d5393fe213a6a8c7390ce1353e2448aa497c711ec5f180829a9b02a405184890dd213026a5c1f70d290f4669d83d11a9320345584d478602308e0fb880b0d2a308c4e64d4587ca32b419e8d4193fe34f64ef891897ab27fc449c9df133d21260e3831d18122f2a1e8c3d115123504548834d060234f44ec889313f2183c54c86351a7618042e780a7014a2f544248c57086934f61e88a891a822a441a685a1152a34f440f4d439016272c4498909131e0c842c586749a7b02a405186af098212242c88aa5111e1b045424bd58ae218045ea89fb1a792f564b989cb13f216cc405884f098a1c6c3c58bd49a83183c54c85710c6a34ec30085cf0152029c1ab8d3d112625cc4fc85b50b66213c4298101098a1e2c1ee83e3151a0e3c42487ff155a34fe3c78bd58e5e2aa21e8c60f153218d469d85cf0ae22f5430080a7014a34f444989f9195a214c54883dd07a210d25eac0a7014a0d1c1a88bd5152134f64ec896501520294051881f0d5e168454a84c10986164422980f7018a163a61dcc3b151934ee03280610bfe183c2fe4d39872e20ca69bc473097534d616e87cc9a671e2c3fe4d318f161a4a697c78f109d34b664686729a572ebc3394d2989ce1712693c4e70b993496502893b881a2246448893a9a47139c2e54d2196be342a68fc3e5067934763c78cf09a370c2419f4d19842a1f325afcb5f1325345e22c86709a2b18042e24d1387be0cfa688c5e1105d343e2b9857517053436327874508ba19c2685c7431061342619e8d0798b62462682c64f0e761b14338487b93d221ea5ccc54f0f1e1f2a43ec87d08ae2e625c6cb8d0105340e180833e9a031c9439084f3099933fe3ce8c5e99fb1e7434a4cfb86ae0c0c1cc831c99f30e345464cf78dda1a8a44dc89b00bd33d635786e50dce2a545428cf3838e2f2a678c3dd10a12d865b089dc99df1b2c43c4ced860e21da675c3dd071921e622d867090ef21e443b4ce9875620ca673c45b19cb19c4671cb61132526f604187a9115e25fc4de4ce184a2095c2da85b30212043426584c7170525564f3895499bf1134281846e99bb19343278b430f562d2266dc83313d6336644989f916e5320e2b28c82981f0f546074cd78f66335610486a499a7122458b4cd1833617e43224ccf892232d2666c51300e217e43c34cc7803e123c35186a90f66082a661c50f08dd324e6498cc3157a1b245874cc38daa1b1c5614cc18f662002649cb39162a1b3c5644bad975a2c443678ac4975b1ad435b8abc972b180c59249a78b9a17142cd80c10bea049a4c8c17102fa10d24bdc5f5172923c624584508b5f20d44f58893134e272c38f85af1015223e1b38889833a03f219bc337111e2224509833706a603644bd8cc1066e22245098029004a07dc113888d91e222344f0881e92f72224509833701b2330a4b6c19d1835244e3c5884e9217244c4bd881e91130cdc444888f8b42288a444c04d066e036444480fd111e287c0ce8cc6911f283450480d9009a222407e80fb029626442cb84850b2a05d404b84891466061419b8a17175a10041ab819f0c72223c1f28c92911f1abc35c8a3b05de2004164824a91130cdc4c88a170052009c1a38367143e0c041908909121624444498889111e27e44ed896d0b3e28ac40f80d9199a32bc2cc4ccd8d5e2eb419b80d90912121451986b30d7228bc51d8a0d141200ac0138c650ace289c2b8858f0b9e175c32586411486)) (q (ReplayFast.packedGroup 6 0xae417f404f805a013a025c09b0095012604d8048809700dc0254049806e012200cc019012d005e00b8096802b005404b402194f200824ebca5d00412756540802093a729a401049d194fa00824e7ca750041272e53080209393295401049bb94e200824d9ca6d004126965288020931b2964010498b94ca00824c4ca4d004125fe5258020811b0234010408b81160082022c0450041010e0218020807f00fc0104035806a0082498ca090041023e047802080830104010405f9262017a006c9310019241e498890691c324c4470408392fe020a441c97f1105256e4bf895a91a325fc46848a193762282442c9bb110922064dd888090ff275c43f497993ae26924b7c9d712dd23764eb88dc917b275c45e48b793ae22da44cc9d7113125d64f489b292af27a44ab48f793d223da46dc9e911b5197e4f3865e91eb279c47a48e393ce238a45cc9e71171235e4ef88d6916b277c45a497393de3722224c9ef089122be4f788ae928727bc4ba492193de248246ac9fb11a924f64fd8972915b24f445640bb927a02ea494c93d125122ce4c488b2828326240a048a5931222924a0c98912f106c64e481b090172754405493f93a6202a46bc9cf101523564e5880a91a72744405465f9316197a464c98d0cbd112649f8448916b250422448b3928611220d8c8d5036122be46981b0915b235c0d841419192050205dc8b50175229645980ba810722bc04148a1915a020a02fc8a500bd227e44f805e910b228402f400d910a0032441c88300192206440800c90ff21fc00649518d62254272ec64f178d21263678848995719346554cc78032331a5d2c03b174936d635d8db49ba719346e94c4f8caa313a72dc36d1bd539661b68e009ab31adc6ac4cd190c6334206dc03901b50b8e04f82e285c3027c17042e5813e0b920c5c09d0315063604e818c85bf027c16f41cb8052072a0e6c0290399080601d820088f700f423d447d807a11f222fc02b08bd15460508550809700940254049804a01222aac0a10aa9154e0508552819b009c0664e09851e382217fc0a705fd373e0548dce998700cc661456f815215ba249c045092511b6019846c809f00fc0274569815215a22b6c0a90ad915ae054856a81af00bc06b42fd814e0bf217dc0a705f52f1613c8bc4976f01145db420f8086083a105c043041511a6019846883d700c40f5419f814a067a106c04304190846021821088df00cc237446b806611aa238c03308e107a601881e883cb00c40f241e78062079a0f1c03103c5382e0178e0a9b83140c6e04cdf8066337a17fc28d05fd395e0aa85ff1cab01bc1ed4e538aae12ea6b6c4910d592f866b68850939b27bc4e68be09ca3065c21c4e4f8a7e14c44004e4d8ff614cc4014497892e1f2a725c6a903da3422724c4e10b89391e27087b50e5d391602684c09c8713842a049ad939226b2720c489097138fe1f888509c7b013407f4e3b8ed21a1a71cc72b0b9538de091838e9c6b0c74486c9df121926a64f789a89c67050c2194e3182f60e3a717c5650c8d38b63b1876500e138ae133838c914f229c0414e29852609ca713c5e71c4b0ecc4194e23856e0ad419e4e2187e6387e30388529c3b04f418f48a380be25fc4514e1b82a6190a70cc73d106137866f087ca9c2f34bc6458d7c9c2b066c21a4e13891233da43dc87b0019384634c8c9981b2326244ec2df00be2274480494793ae251a707c26d071938361cb838c928b27a44a24e0b817e051406b4e09836a07a2703c04d01e938160db838c9c0735b43e64e01809a03f26ffc5d3105d37f661383409bf7322c4184df98a62164a6fbc1fd0cb21a526fac79d109d37ce137838c9be318042c94def88e6150c25d4ded8e9a20c26b5c74d1bc5266e6b5899a9bd71c044144de98916164a6f3c4df08a1379643585671001378e3e68de19062377e61589c2992b0e541c6814717211e0639c87308eeb1dd464a477f8efe01bc3c0494993ce25224cfc9df133e1a526eec6c91a690fee18483eb06f90fe61fd809107f135be6b78b7298b7316c4cf4bf195822cbc57582dd17e1376e5ec831c9bb317dc2fc80709baf01b403783d69bab153c3c686bb0e7a1f2a6e9c6b3103e2ffc34b4dd195e20e6c5814dcf8a1a15a26e6c34f1b970c241ef833c9b9327344054bab8caa2eaa638c04318e12f1e22d8bc70ce22e744e84dc3838e370c6ac4dc78c9a193c59f4dc598ee089a453c9e7114d370e604831c9b8311342734cab8d2632ac3384db986060c726d5c743105d367639c882e9b370b743ea4d3b8d6219c2699c0a9014a19224b4c9df12d131263e58d9d138527766588d2e9327277c4c94915922a2ac440689dc93f336e450049dd87a22454558859501b22ad405480a500c201942e785ff0c9221a454883e513ba27b64088a8893bb0c0467483491b7d268632686b71a7525463a68c7f1aea20ba48cc9df12a124566cd891507a202a4052806100ca19242ff491587a227b44d08aad00c2019448a83e51231247632a879d1a9524662ff886b1521245648a80d91b5524565528ab513422ab42e789dd15220d4448c83510152029c4178ce90e722a244fc8343122a24744fd893d13b2281440f88510d5e34ca4fccaa5014e029405181ed03ee2a141b08243065a03fa4eec9a1155a0184032886b0bfd24664f889eb13be) (ReplayFast.packedGroup 6 0xf8c1818909123e300c1be837b10a2214c0b382b10a56260644389810c193d26560880d10262ca40e38a9b14ce0c0c59883590d9a207c4ed89d918ce2dec601832101920fac42988510a563a16746816b067d2f3e597878f165922067428bcf11013d1e2b9857510f53d160db827091032b341a58acd0606167c5a8888116120f8c7a18a291dc53d0e6338f3e91032b342cf8b511102071c77148819e8622046dc4f438606319c1f58f3e9103167c5a8836b0606203c59e888107d620a479f89730b3a193458c86e916893cfe48b89fd067e214c76cc0d9184122062d38acd0b3e2d444078b3d073e0dac5218ab314fe0c0c40285730aea20a435783eb1102263c4848ed891032dec48f8c03067a214c4288e2103de18144404bcf979e3a12796c8d5131e19ca5e7c80d1daa0d2c4068ed50b3e2f3a765c09b013e08aa5e7c3eb1e723cb418185a70b3a2c5c7a1885310a2180430386050b2611cc2448b431e561adc326839f073a2f3c5578a7b147e164c79f8489122e2d0c63186b71d953d0e4ff89fd121a34f4190857f12e619345a184890b2e036419f4f418202172279fcaaf14f63cf60648e8c9e770aac15a82229e6f204c54f4881910221fc46388ab02223cda79cc81316753cde15883829e6b212c2e483971e6704041be4f319896248a797c62708193cb60e388130b3e2cea795c30314f62abc795890916f6247c19f8e8d01660df2795c3031e260c7c0648a7b155e3a3479589169d1b0cfc7118e8d01b53cae490837d11520dea794cf1904b53c9e22d86789e4b1e4c5804bd382222f4c12d4f23960634bc5824f2196721e3c59b4f1f96061e3c5824f1d82c60cfa78dc7cd0f960b4c2a44f198ae6196c46b4f1784ca1cc278ac399030e1032789c303073e3c46065831e9cff281444889fd124227fc486830307c60e641be837b063e102c0578111054a39fa787c17508693c3600c801500853c2e3a7854d0f953b2e0e3864d1ab21e9c7654e9b8c9e1e8c74d4f09831618c2485c1c70d9a242c6dc4f07838e19e2782cb4f0f262d12454c2b111513c0e29b8dc09e033bcc1be4e859d0a3bfe56b8ae3101a3b5e2cf8ae09d0b3b5c5998e8516622b0477dcb1b1df63bf64098b289df70d642b88a9b1456299c18181c70d9a207c4ed8c6318ce25cc77783210ca2194c326864f019603245958b2d10ee226c22e86790b421d3c5868b2f1df312243728ef78f561a8a742ced71d093bd63c78b729de724a45024ef196561e4c5974edf859e1f4a76bced70b3e3b7a2efc5e30bbe2e2a777c3591d5f0c0c7574eed90262c9a775c3211dc320142c286749dbf3b845938b510c0629f430185d10ae2290c53f830313fe27f450188d71286261c2d985b5021204340858edf1dc7203c59e4ee19dc23b8c3018ee49dd31e4c5b94ee7837a070c6874c27984e28a2772c80d16493b8e1b8880d1cd13b8618189ff13fa280c4a189871026203459d8a3f14f62c942b885d10c06235c2da85b3021204340858edf888e2f5c327865310f60034466895d031618c42768519099d3b762b9857510ed3b6e3678bca9db319d42c283209daf2b344068ed58b3e2b2a769c81315853b462bc887e9d9f0f8c1ad8d989d9b14945c64ecb8cea2d8c27e8b8a9d931d7402f89b69d8f39ec762c81f1d87301453e4ec1954629bc5c64ebf8cb63af62bb89729d7707d40f88b649d731b5c40f4eb78f3a3ad66d3881e9d672b2c74f8b4c9d630b742054eaf873a3ab60e1831c9d57255444d4ea987d639e2753c89114093a9653e83eb069607dc6a08e789d470b445c64ea187d62e6a74fc2dd06aa102a5f4c6550f3a2fa274ec52f0ad13a6e3398b630e8a2e2a74cc3ef07da2e3274bc87f11f2096a74ac10d17052a6654c8019002a005c4c54e93860625ca748ce7f021d3a3e096810e9d1b22f44554e8b901a2b32744ca7d1d0f25cc4fe4e85901a2cca741c18b110a233a740c64d12e52f5e1f18bd7145139fe4618b629cfb39f41ad8357156d39f655d835915a139ee1a9834d156d28a61cc8a289cf30c2419e4e778a6214ec2604e7587be0e6c2054e7395761b245824e7184de32522a4c54d0a922e32737c44d0b9539b616282c9037139ae10486ac9cd329f457a4e6784de38b43984e659c5a1cba731c0950a6e1cdc50482709cc31b943514e5f808a01042cb4cfd8caa33f2626ca7d189938263c6871e9b9305ec0934dc39b8e31fe3a18670989b32b45724a818c9e19c2538ca71168e1d0c59c4a7d87d6214a53cc7df0fd21cba53ac6c90da62cea027c0a3009d06c60d8891a94e31cf43a68b3693df27bc417883107422b5c2e98ad494db0bf414c8a69851a1cc2532cd77105e1d3456c4a6187421d345258a5d990220c252cc06d024d295602280430d5929463978a090f11078e0da81e2949b1b4c40f4a4b838e2f42522c6b1158927be4f7882e94530c0c1aa81c706392846271845094131cbc149873683c70a3c0f149fb989a102a4f7caeb0ba62ba24f4c1c51791279e35b8dc293bf1ac463f4021947a00824ebca2113ad275652289d493a728b44e949d1948227424e7ca39139d272e51289ca939328644e449bb946a26ea4d9ca311365269650a89a4931b28744c6498b9452262a4c4ca11131125fe507897e807f00b401f4035941600d2498c02312610bfe0188e08812f))) (q (q (ReplayFast.packedGroup 6 0x27fc7d68d3d07d63e347528b449f1b0c0c7c68cbe9fa707b463c4fcd90ce2d3c53e86010b262dcc3c98b4509123eb27e2c6e918e93eb62ce8b189f1b03641a5833e9ee3252c23d4f6987c63a7e1cc8e9e9eb70f8c4294efd8a5e15b26dbc303073a3e32669c53509cd331e7e685c4972b334c6638b3107420c0c1f58b950bc235dc4f5891f18060df41bd88511b6e214a663ccd30b3e299c5158a9b15820d6477e85a7198e3dc41f783ed1eb53bf61f58fac9b6f0ac47b44cd399a627fc6258db716662b045988359103e1b3477e4db78b3e2b2c1a58cd313fe167c5658d3d0606167458b8db707d63f1419e4db79b6e32fa7e8cb490c9e2cea6dbc0d91b6d3f3e2da84f10b753f360bd85ca8317062c7e5c8a1119d3f26262872e9f8b07dc5a14fc18f961f4c14282de9df70c0c7e04cd399a62ccc5988a7d15820ddc7e28efa9f8f1b7c63a4fc58c023f12454c303063e0df41bd80c902ce22a27e2c5a70b422c345b98fc515fa2184597879316da2caa7e2cac11536299c7a58a291df9334e6698a7d0c063f0e2cf8b249f830e7c70e4fbf89fe2e2a7decb631dab23dc12d4cd386ee0dc4669859f1cd1334e6698ed49e57096c1c14cd38c0a181c30085a70b3e2d441f5834b16e63cac1cc8b0710c22d343c98b430b3a334c2c94fbb837a0c827b7cf6f06f53ee64f08ba70d313dbe1278730910328a479c437791023dbc1bb4fb1874620c413f837a9f5f0fbc1f68b629f071d644f44f09861236da5bfc37b06fe0c4408849ef8d8207dc5bf881e86ef2a1c50b8ad706e217847c18ad50c0615c47d789ff13fa280c6158943130e27bc4198c370b6a16cc14584f3074a042c1bb805f110a235c4ae88cf088e1c5c26785191e113ebe56a8ad70c0629f27c1cf5515c23ec41a38ad71f0627f461585e11f5d3e0e7d88ab715ae3d541f5830915c20d1c2f0885110a618042ca882901b23e0c4f88d3d068a07dc56d86e91f6f16745694f83906620bc1d183a51f053ed628085689f630fac7d88c2b1f670c2479f4fb195ae3d547d88ae09f472a2400a8019002e27227c1cad70c0a181c39c8a8714a6285c7c18b631f462e2a7c1c78b0f4e1e8c3cd8adb15ba2b7c3718f829f63178461b8ad106d63ebe2ce8ad3101e20a453286fb15bd3e8e3ab8f89901e2b627c1c72f0ff2333c63a8f889edf3dbc4408f8315822afc7d0c3eb1f553e0e1a58f6f060622041d08f8315822a0c5098a4f157e174c3018fab1aee0fbc1f689f113d6243449e8c031b720c7c42785710192235c2d981a71f413e0e7b788811f460fac7d68f8316353eb658d8b310bae35dc4f889eb1896300c40f88510b421abc360878b161a31d45954f838bae35dc7c189f09f473dbc440830307423e8c7d58a2714c62a5c2f08d7713d6247c601837b10a2214c62082b10c0e3dca7d5c5d30c0635dc7d4cc8b10a52e562f08d7713d6300c2cf8b9510a53e8e7d183e307da0fbc18183a10bc235dc4f889eb13ea243449e8c03130e2fac6dc8f131d5e0c7c52581bd01923e943018571109e16cc46b85250e36111c7d48a47899e257402f8a4700193ea602a84ed0c62062c46588a71f4f203c5354fa5901e2c727d1c3ed07de0c0c1d085e11aee167c4f889eb164a28fc53d8aaf121a24f460186030ae236e418f884f0b66235c0de80c91f4314942238b649f3f058c05981109f3b193435b86749f3705947bb4f99921a248a7cbc01713493e5600b89d09eeb0c0c7ba4f9396be20c27c8c2f710053e3e3ce8b429f1b070c1914f8b8e32096a7c4c4db0ad13e166dc8eaf1f0306f45c14f7786063abc18f8885015e231c0884f6f91020fac7b78ac11ee23ddc1a58f8110a63e0c4ff4f8186060e840b38f8506f93dde7b88ac10b4e3e041a58a9b14560c0c1d08f871eee21427c3c30307420ac41bd8f8592463e0e4868a4b1ec53e065608a9b1456299c2d3834b1ef13dfe18189f113d6243446b891f06fa0dec0d7871d04b601640e18f7d82223dee06483229ef30c0c1d08f7318823dde4ff89fd121a30ac4908f131d5e35dc1be85e91ece230444d4f7386060e8445088a7118e3dcc6bb88310bd217ac44d8f759d5e09fc5f7cbef12113dce18189f113d6243448f8f6706f93dc6560830307422cc41ac8cc713b627646158921180620c41bd88510e721c54127878b0e622cb2663cb3115822a74516881f0d5e1b0436b86d316562c345978cbf199e31d407080df198e1ecc00b80409edf169c18183a10bc235dc4f889eb121a247c601837d06f6214442982b10c02181c3028f690b3a3dbc5418a4f157a228446385931ece12241a38ac510521e4c37d8ac89edf27c42d383a106960ac448683031b723abc18f8f67037a15fc46388d711f63db638e825a9ed7032c1914f698c0a181c76a85e11aee27c448685a70742167c53d8aaf16c6230c1a58f6786063c4c18f80c902213d965d388d29ec7203c5944f618df620a27afc80f15853d764078afe9eb70d6418183a113b627646158c67124235dc4188eef1b723c4c18f84ff037a03242c1889b113e21fc46a88c111ea196c0888eff84b60e02440c8811dfd3d6656f879315b53d5e56e878f15bd3d562cf8ad69ea71b9463a4f5192ae2d8a7a7c4890d5921f67a488d50cea0c3c43e4f498ca6194443d488191023d245994f4d96561e745964f4b8732) (ReplayFast.packedGroup 6 0xfb43bec79b10a11dee3bd877ca0073b2c0e38a9e9d873b0c1a58b1710262cec0e386d5155e29ec51f900313fe264c4868ffb11022f2a801c3711cd134ce2d08b0e87a334cc05280a907a2192a79ccb4d1e57168458a48818ca2194c801487d90fa3ecc4408b4f16121e041f18c451ff121f6759830306ee0dc4795860110fa3ce45a8881316763f5c59285710b2611cc2448b43201319347b289de9e7318041ac8a4d13b2300c79c83eb10a21e4c5b68b449e730d6452689db18ce3bbc1818beb13c230d463186d3092a0ddc78988131e72071c7fd8ecb06422e2c770889712e6012c3288653044e00ec8014f3986b229344ed8c6706062fac4f08ba713c61b4c30083711fae2c74304860b0ae225cc54f8a6b0b261654239848901b22cd44528f389faf33442f790070b92065409380c118c93ce63c98fd70d3122962b88303019204344524ebf8f1e214243ecb4d169e0d6443e89db1d7d21f61ac8a3b14ee100424a830318c6319c77788131672071c3668321103e3b8406489e113b221f461a88971202012c1158227054e0b8a795ceb31e563f6c181837706e23b0c0ce8e6913fe264c4869007164a15c479c88d6a00f17bc30786449e73401c3308f38a00f2abc53d8a3f167629d40e386510ca63fec802c34b20053dae181839f1ed5400e1818eaf1e260c84800cb8711353fee22e874f1e0d3b0e1ac8ec314993fa639d86709e572d345a7835907d6214c4ff8c4b1d7f207c3668fe89d670c0c1bb8eb31e563ecc753cea71d7e400453d8aaf160e0f8c7fd5001949a279444883eb1ff23ff62d08af89d7f3ecc1818b4d14ee28ec5558b05162a0f8c1cc86d7103e276c4ec8c671242300c7578cfb063e0df41bd8c4110a206f40b380af025e0ac404188a116c621ec47e88c704b63afc0884ea79f660dc47fe8ea7160e29344ec8fff98063132753c3e31ff23a9c4294ffd969a2c1458a86d71d9d3cae181886314fe2acc5a88b4f0f020d644ed89d918ce24845bd8c031d5e3f6c1f5833f1cf22dcc0f78c4102d60ad43c780831d1a23f40598f2a9feb138426d856a9fb73b0c3c04eb386ee3f6c43788819fea0fac7d988811826319c4f289351d653ece1ac8355160d22067fa83eb1ffa1e2c3c9888113b227945bd88911ff23ecc5804ffd90a227fc5028c4b11223ace5268eb2910329344408b069ff73acc1cc8f67926e24d4499890d1242300c7578db906fa3d9c1bd4ff987323ac27fbca2916393fd65a68359160a0e644858fe990262ce27edc86316a22d3c3c0835913b22dec60183eb10a21e2c3c98b451f67122435681ed1cf13e263e98397059e10ba759cb0707323aca3c0cb51169e0d64526437786ee217455b8ad71fb63b5c3c0886715a20f8c2f08c3718560d3c7d947819dae3f6c42e8a8714a6285c56b8ab715be3fa430086070c0a3e2456986d50a9e0fac6c988a71fea27c44f989eb185634f44e38c0310a21e2c3c7879315ba2b6c7d985930b2a0c24247849101b2038406f83451f46272410c826b0f021f526c9c79b05a6364a7facfed1fe2226c7f9c5e50ea620ba7f8c5e71fdf0e944194f898b2611cc2448adb0f260fac7c44fe99fb6217476b8adf1fd22b5a7f6c3a31fd71d544184fe987d63fa44294d1998f21d3468c8bc89fd327f461585e1101e29927f3c2ab056a08a27f2c28910613f8e114822705020b8a7f0c74b10613f6e42e8ae3101a3b5a6c9cd9310a13e2642889ff1126277c7c44ed790ba3b5c56b4fd983ee39e27c3c65903e21a527bfc44d0a0611aa7bdc60315a9357e6af86309e9715c42d94e7f930e18c25cac0ad01b521761818377172a39fc5338a2b15362b0442e8b3307423dec4338afd07c60d547bf8853188221447c38f4b13e227ac4fb890d123e2244789837d081a059c7e5cfcb03193d2e54d8a671aee175c7a58a291ec53dfe1aa83a1060627fc4fe8a05121a30ac49088911e2635dc1be840d0bae17a40ad8f769ef739fc1bb8b9510ba2ccc1d08ac1153628ac5338303165e0fac7ec8853188221443cd8fdb13e227ac486891f06fa059c5b18f7f0ae23dea7ecc3a113fa30ac7ec4fdf835e3e2a7eec90d063d3dee46b880f1652071c7bd8f489fb70e847ecc8310e9a3d8a752c8a311fa0e841818ea49faf195c75d4bf18ea61f2a42ecac11536299c181837110ba216457e8b2f07c60e641aa8bf1126e24d4499890d1242300c7578db906fa0dec4298f67988221440de816705623b565b1878f1da939fe5ca830306ee39fc1d08fd71506293c2f08d7713e227ac486891f18060fac7d5837d06f6214c620885102ce0ac45b188c31ece3f64564886706922aea7ecc59d0f161e4c55e8fc515893f5e73f83eb060617846bb8c2b06963cfa7bfc30313d6247c1bd82b106fa27c44868f43010622845b188fd118e3dfc2ba8f47022206f47b54c81990235da7eacc81063d3e6e2f08d769d4b2f447cd8ea493f31e9423b89f9192136de00380af1b6e096a7e6cc2b1e7d3e3616c87550f993d0e013802906453b8e127878b0f36096c47e88a30e622a9a2a4c0a10a913a961c081bd04b539fe5ca8e8b172a0c0c1bb880d14fe2acc7528b0907c60e641aa8ee30c06181c3028f431e2639fc5b98f3f124222a2771cbd71dc53a967e689ff11263a943008fad10ce2d3c2c9847309122d144ef8ee29d4b)) (q (ReplayFast.packedGroup 6 0x161403d8ac907d6293c5098a8307420c0c2d58acb17b6214c805885118821e3c53089f113d6243448f837b06fa059c450808316c6231c47e87c506463dac06481110ae2235c7a48f5e94c30e845304bdb874227f46158a6190621d347af45ab949e2a0c1d0830314c22f6c4f889eb121a312c48f8c0306f60df48058c4102ce2d8c46d85aa97b7293c5098a8307420c0c6bb8fed0bd217ac5c58bdb121a39ec7fc4bdb924627fc1be900b1882059c5b14bd997b20c7a530ca1315060e84181885313fe27f44868c4b185624846bb8fed06f617a42f588a311be16ae73d85aa8f8b069413d825a8b572d6418e81a504f607320d7c6c51585069e0d381cc80f716141bb85ab035e1f141f5807a80ff2f6c4f5407b869629846de8a6117ce0e84181807b1b2629845f38db7121201fa6dbcd770bd63fb42f488a311fa0e84418873d0bae0c0c48f8c031dfe0dec805800504b501fe8028d7680f701fc03d80810c123de26c9c9f113d6243448f8c0317a23abc1bd837d201621440de81670f1e096c47e8fa70105050608481408f8b06bc1f58aab147629dc30087c506aa3d9c58247c587420c0c3e289f113d6243448f8c0317a20c7c757837b06fa214462081bd0192059c15888ab010621fc47e8f288f8b0e841818d77106217a42f58f7511462e2c4da87c50eb6292c484891f18060dec1be88511882059c1588b628f8b0c0c32f890d1e320c7c0648f848cbf248c4ff8e84835f0e84181861f0f8a0fac42989ff13fa24344498c2b12423d0c6bb88311fda0dec1be87530e9a1cf40998dbd110a228c5c5889b118e23f44b08fa70bae36dc0d7825b1dba01f43cd82ad11ae0444004865f0d7a1a646c9849b0aa106be48681bd035e0c8c2c188d69b6f01fc0408db702213a9632b88d69b7b203c54f47c587420c0c1f5885313fe27f44868c2b1aee203c59c81c70b120c8a2d5c5851fea0d2c1f587c51d4a2abc53d8a3f07420c0c6de86090c1616ac4f889eb121a247c6018bd11d5e0dec8058851037a3b522d5c60b0c120e841818d771fda16ac2ed85dd06fa2e2c4948b63140a402a6dec7c51d4a2abc53d8a3f1b7a3bfc4f54dbd8f8a3a945578a7b147e0e841818d7710621d4c2f58eff12123c040b3816b06fa36f44914f0187420c0c7bc8f771e02402a77fc3a10606247c601837d201631040b38f729dc71d343e54ea587420c0c1ac86d3149a276c4f089d91856319c49089c7180635dc4188fed1e860c748058efb0e721d4c39e81bd1d4a0dec77188509d4b3bec18183a11e862134806889b1d4a23d42d58efe9d0b0dec38a88508f8b2d341ac8aab147629dc1d0830307d61f144848c13123e300c4fb837b06fa21446bb82b102ce16ac7bc47c5969a0fac5558a7706b20e84181831d0f8a0e841ac8303063e03244288c41201235dc4f88d3d1d0940261ac900586060e847fcc589063d3fd62c283a106060ddc7fa83eb10a627fc4fe890d189630ac4908d7710623fb41bd837d0b9e1d4c39e81011ff20d642eb8b250c1e17227fcc13306060e847a18bd1149a06f4557889b11ea096c2eb807d1eed3fd61d08303169a0d641f5885313fe27f44868c2b063e16246bb4fdb8bb6177474c4fbd9856175c6bb4f8b93d624f42d94e8b925227da5f9c6d3149a2fcc11447c593fe34f46258e79042e207a2c2c7811d161e0418183770b0a3e2c4068a7f15662d3c58483e307320d543e24f8b8c023d9e2c98869033a0dac32286491052142c256852f0ad53ce6254844b08d5364e5b18faf1b253cc63648d869da7191432585310ad516163c0880d11a2203c59e86c9038e290c5598a7f060629f44ff89fd132624347fd85850ca2194c8024585838e25cc33a858506960c826c3c1c71b0d3ace2b88be89d4f213c6978793167d23464068b4e8f030ddc30f8781159a2a0c5278acb15923a9c55d8e7d07c62344429900b10a231043c78eb31da53b1e1bd8f31103d3ace1cc830316b2276c633892119f60dec1be81c10392059c7de48d187320c0c4ff89fd140a24346258921112233ec18f8b5906f60df420681a504f604bc0ad81cd031a234446f4ea78f022b2c75385a115793a9e3c08acd06ee218c5648acb06060dc475386011fae2afc4098ac30ae23acc2c94ec392be1542759c473091240245624ea79592204c56186c51d8d243e30b86151e192206682887d991a34ba3c0c87d0f023ecc1818ea68f8b3d9c7fc478190fa3acc18183771e721f145a887811fb60d644ec860116f6067432286490a160fac19f856b01b214bc2cc47c586060ddc7618881162e1b541a5881316761c340e387c516921e3c3278bcb1092263c5dc8c0317820dcc42847c5962e116c18186d5155e29ec5588a41147e18047fa8b250c1615c43e286092026243c4848b9d123e300c46a8ffb1e0e402c42886530ea22d8c74c88f7073e04247c58380a0272abc53d8a3f20262d8c7d78d93033a150c32447c5838e2abc53d8a3f0f1614ac3c9879b16861a940f68b632026243c5ce8c351e0e1f141115013838e0c0c7578f1306422e2c0648ffb1e9240465ce88d29feb17bc7fa85c50c8e136c0cd8c0f16ee212a7facff50b8922061ac86d3149a278461a88132006276c2d08880a01f071c11348818606319c5f58c6314be2c3c0e38ffb06423b844408972a01b028404f87d2a017) (ReplayFast.packedGroup 6 0x219c7b0406982c600bc018806914320eec1af832ea0af1e3c5e04b8785821a9250ec20b0d5901a60b18033005a004c008800f006228744d28b87146201a435786d30dae1b043438a3d139628d47e387db098501a60b180130022003c50e89a5170e28c482b89d5069a0c040198031103e27844ec8ba718062dec034868720ca26ec0fb8341213e1e4c51e86f120b9427e06c884f212b326c34c50658062058c0098011001e28744d28b87146200cc82b89d500d21a1c36f905c94730e5c2e7883280d30c041a6881f13b2300c5bd909d13b630ac5078a0b00260044011800f0e7220bc41885cf0bc217a42eb85eb0762226c4c59065147a1d7c51c80691c4642263d088a680d3283c505801300d2214442783f10c02229c2e2851709cd419650780231716258440f89d918062dec84e89e1138e419480d909518d61542832ca0f1416419282bc0130022003c4d29089170f0dc482b8b871256071c366834d0602100440f89db13c2318c6338c3506420c7409d83b705060a2c1158f0708b622540254b87838e1b341a683011416008c40f89db18c6319c190831d213e2e1c829509f827610045078a0b00460a2c1db892f114613f433a8b878ca619445c3509d87e60cfc84dc16b10a5416e27d882ea0af416c82b5099815e043a82bc34d16c228f43c0819d10d6415a82dc34d038e0c04366881f13b6319c18e8c63105a416a84bc38d058209ca832c79920c93fae1d88feaa12b1b445078a0b0046213c42887cb02da0fc42a3854b1719424e019802d20a9424630188530b6a0f74080838ea11f0edc496c885125942264098a30943b0d9c84487818b3e28b20b1c0130022003c50e8163211e27442cf8a2d0f0228541b390888f03003c008801313aa274440a859f145a067443182130f02415e019802f005a004c008800f0b42415c07b47818026004400787811391415e4e5856720ae12ea847c00f0022004c0b19087901a27527d5c36b2111058e50e8fab02c62864843908b90222902843c1631432421c845508d8bd220ba845ced913b2207c017802d102e28c43668a15033a0d9c07f4ed987d60c246018b7b14fa3b6419f416387d60c245078a0b00460e848438163063e24244868c0316f6247c4f8885114fa310419f8e2306fa3ec46bb883102d6229c27f81331135058e1d083eb0612283c50585891aee336c4f889eb1a7a300c48f833f18820df405681631d194226017802d1e51421e017802d068e3ca27d5ca1d002600440078a2d210a2724007801300220fac5168fab13160e844158f9b07d60c24033806913d6300c48f8a7d06fa180408085ff0b9142160098011001e2044841c59f13a1420621f84cca0ff34e41c7507d9b760d0283dc885125a0ed26c3c6c91b0d41e640f88d513b130e60fb83531872293283bc7cb09361a4a83ac3bb071941ce1a38242a0e30afc17e4f1587c23c5270fc3ef1c3d41be2088137081541b63cc8605109d41ae0e08f46a0d3081c833c2ed059941967118b62a0c70fc47118850a0c309b4398505f830a0364017802d01ed41762d08a24a0b73c1c0e390598b1a0c8282bc5910c9141562b384c2a0a71b340e38d2b9a56207a828c17b0721413e76e88d9039541363c58b72a09719443298876a0930b7411150478f26378a822c6510ca62e0a52eca5d063d410e3748a34a08324842e4810107f540fe0e386c905ba401449b840a9dfb00cc0168069097e3bf4261503d88b2008281dc74d004140e6065903788ba40d622b8b82a0671784419503191aa27aa817c175033d360e0e48d82a05b1dac3b48070a05701b40358786a0531bec261502787be407c19f502593e220c2811c567098140862b3864aa03f25cc48b501d871e0a441ca4c258d6219346ac81f71849406e3e58bfb103d406615681a904b1405e16e86d30fa540561d58355038e40126dfc3e5060236fc5b750139bba402663189c29b0f193c8088d86a00b264c48686731ff3201c18e4ff5a02219c27ebca9d002e00544e94f798b9217340aa850500e13466329830511ad2e060e08b8092a30ec4310c7591061125e329830512e511663a6864d0d621e4c24b884f08b21a4c6558951133a224c01584fb18c630ac4e28bc9106240343e5813f050e017c635862112c6116c2a844598d6219343a68459138a270c4c98c2b0ce2161c417499b807a3de222cc793092e213c2938459007a21444cd816d0d6219343a6900d0f96229c443895f129e34643388b9d13e620bc7c2c4f70c42154268cc527138310f423d44978f261ac4326874d13fe27f45008993112630ac4e38bc90ce22fd463c8d19105e20c480687cd050e068c27d82a7027e2e2c451890111be0b7c5b781ca88b31e4c358864d0e9a116442789ff1402264c4e384970ce111663c986b108b240344e289931b6911663c986b10e9a116424d87ca88b300f43c986b10c9a1d344e289c31382264c6158c03179219c45fa882f106221441438459027e266c7bccb8b1eed266e3c986b10e9a0acc1548c7913361f327bbc5271eeb05b45b14f73867e0acc1a04b898caa2e227b3c6cd103d3d0e00b801900813ca60ce80fe9e031824648490b86b2242a77fc7ab0d493b56360881e9d5f18244274e85833a192a6dbc5650c95364e17b843497cf15c42da4bdb93b6207a530c2f70ffd16ae3078fd68b0b)))) (q (q (q (ReplayFast.packedGroup 6 0x2ab44318a910d8a0d4488cc81f13b2300c6565117850a102a88ac1250725444e3a18672a2231d5c417510f8bb620ba672c74d19c944362eb882e916f22dc206510b8bc235f243cc6c710f1442609285caa20f37542f089c3185635f2882c54f08b61f2c8048670a207178467351019c0a082a7ddc3051f7543fe1f8879b10a943f633a8807064143ee397853d08a143e617c87faa1a71b8486950f787aa2dda1e3c3c7071943d639d871ea1e7247457850f184de1cd2877c3c3078a01c25c7c727053a2e3c64a477d85521df2876c82f10661d4c1d2889aa1d7250450148798e7621e2874c51302aa01c2768c5771da1439e0a18126a1cb1ec430a85408d571aac15d87fc9d2316ec2d9816502663a42871c993121a3fe433a50e18dce437e10386a4a1bb1d5c68b50db93d624f44f885b50b660de438d88d6a1b3218486bc2f9100543564288c41142a0aac5b150d38dce1e22868c56710d6192a867c02b005219e2866c013061621fa4dbc05f136e1d6a865c6671ff134165ac8baf1a0943261f58b7319720cf2863c30106920cf27bcc2db1719003e0078f78921f003c4874f43801e3d0a3bdc00f0ef540b6007902c9e1b003c7864e67801e399a738c00f1ce10236007808c9ccb003c732408b801e022a020c00f0081023e007808e8087003c0214e5f801e397a022c00f008929560078a548eeb003c3ba4dd9801e376264ac00f192938b60078e2c999b003c6664c61801e3182607c00f181d25ee007897a80e3003c0384b91801e2e425bbc00f16ed2e4e0078b92a18b05540a48390a187051c09350c18f161ab285fc28f04e142ee00790baa17b052c21a4ddb869a0c046ed881e9eeb14747ba50bb8f161e4c52a89baa16f06a41004b8188ba115c5c04b838c9a42dc5c18f3b21752e0e5e489e9170542ee75d8b6304460a145c54f3b83ea3cec34a50b9830a191a85bc1c5170706fc5c150b583820c141904c818dfa20a25e8cc8117a142ce3db9060a1631d641d68830a15f1eac39750ad8fb6191a855c78b132942a61d381c90649429e30d8594a14b124c2cd50a385ae0714111508b875e17744195085872e1e02841c60b10a5417e219842f0fea21b281ac79d10a13d8616787fc9d5b121425e4a3d8abe1fe22aacc6b0aa928d610d889a94630fa45c64a2d89c21eb43974a218b8a286629f872e942b057c0b08852941f0b741d58de29417102c4c5c831116f30ac49a40cd833a10ba034c30712e500ce2e7882e80631e4c34c402f832a190a011c2b3004500b60d581a30639008e153840a80270c342ba8972802302b45c1400f801e3ab4516400f80d228841f2800f0022004c0178a19006220544ea8a351022205c4e88a31142a276c4ec8c2b1806214c3009035147a008c7b088328047259c0078011002600bc50c881513aa0c2c1868809100e01a45108a0f1416008c1d783ad005a20b43ab889f116e21fc22b80cd0b1d00b66158c63141e282c019802d00260044011800f105e33bc2e785d70bd2272c4c5889f0ace12ec2e2887f08e6131422b8448a06b28d40098011001e00bc50c881113a228544ed8c63102e28c4018881513aa0c2c186880700d228845078a0b00462d843a686c51ec217ac2f48671075a40d27b0c00f0022004c0178a19102a27542f485eb00d228841f28a35141e282c0118a1513b627644f28c2b1806224441888511882214c206840b055605841428b8c9d5b00bc8428a18806301a451083e5006228d60178a1900d228841a8908a806300bc50c80311b7627948458a15805e28640098011001e205c40f8a310b3e168436286cd145a272c51e8f61142900c60178a1900260044007833f01b200c449a905f13a2205c518859f146a3ab4516505f805e204450c47818bae20ca018c02f1432422c3c0802f1432205c518800f0022004c19f80d9067a01a4510905f082200c440f89db1d5a28d60098011001e15c44b9864d0b4228d465f89ca9d5b31944c54a418a9e1f4a512c3a71d5902ee1d3831d0502102a033c0c9017500be0348a2514820384033802d005e03dc81785949483289451680130022003c841806914420f945128067033e0c041a4802f005a004c008800f101a03dc4ea80d914820cfa850c5910975427e46e81cca127149c3495087926a30ac6744a2580d228840078011002628944ea83ab06020d245078a0b005e00b41f28a41067e036407b8185081a24dc499890d18060c7c4288c41213a02b47464a418756283c5058023122e34f46158c67126e27fc5b78ce9063a3e04206885310a2310414484ff02720aac0b08b8c944b2894300806914420f941808349005e00b465689ff140a34f46258891067e0cf406c80f7030a1044018881f148128960348a2107ca003c009801106020d242ca80d9067e36ec4f28593144a26ec40689d1103e16845ad86af1396424c51e4a25891228942d08a41901a2902832c8e7040141761368736a0ab0b2c1fe504387560f94180834913fe28147d5c90d1a7a224418e833d042a3e061d5840a9e23070c7c0421b87523c42018c2cf03da00b401886af0436091c50a4f61806600b437f90549dfb214c620898080d3004c008800f00d2290484380691482004c00780111ec2272c4078efd14613d862ce8fab14593bf61b580130022003c7d5816300423bf422c904282c7) (ReplayFast.packedGroup 6 0x3dd61aa903e93131b1c4c44b8180522e0261cc6c11871161618985849dcf00a47734ebb80763aea6dfc3491b7d3d161ac9052831702740c54ec194663b02786c64f21e928961aa8a249daf1b247fd49e98d6e27a2731c53f1cc53a8e35b8f8290f3193c43c4da58f6643826cac0a11ee935c601e8f7684ff09fc7ef4d5b85823d126aac535225535360da90be9a9312fc29784c29a7f018400b8015003226ea68dc061002e005400c89d699f3018400a8019002e2952638c06118e133d600b8f0c986327643c98c3098770d246ad4aa1872e376a54ec77d1f9d0f46226846880c30f4454e80611542203c6aa4b998daa2e625f0cb8b1ee92f7e1d08a5c956b18146484ab1874220c2556c3e5218d2aa6180907d13452a963269102925b22540258228877324b41dc4a9997be12ea54ac26f0e612a461d5901520492a2600d80d6950b0f7c68d4a49881a104c15482e0941b007c23749ed86020d024c4c45b0bc23392475c653034619ca310c7a710a20acc05140a787461882030c0611b2902961a088eb044d01965ea885480c3018455280651a9a2a52032c3d10b3a2a72030c98900ca018454883d1153a11642f08aad10ce0dac05380a5086e10e41ee83970153359c42840658c9a018454883d1153a02a4053878b0f2601945568ab510ce1ffc40087390d5e1bec8818a949313203455a4915850a0a2c209485985060b82413c6070c5f0fa442940a38c9a1a52044c1eb0371018e1ad8f6680c343fc542834f00c2018c5588f6713b2300c62f40878ea2226a042c3e50c9a1adc0fb8c5b0d29018e406806280cb1e4c55688591b49018603190ff150a0d3c03089ff18963d9c6a440618f16018c48a90ff010e021420083fd07a22a740449139153201943278cad155218042e285c909c601843988815101a211476b8cf880cb019455280630f1620341e88063122a43fc542834f07ca1004043808501122ac4366881f13ca22440518aad10ea0b74205839710961ce440a90531f45028e87f8a85069e1b3440f89db18c6018c05480a7010e021404488151f46414c39c8cf50ff90196042808701120f4454e91391532018c3c590ff150a0d3c1f2840107fa1e4c3ce81f7155a2aa46d2876110b21cbc3988ab109c6447403089d916f6431c73c8c3b1511018e87f8a85069e0f941e88a9d080202a40538087010a022455a806300ca1d343a18aad155245043fe87ff10e2245437188270df62a940fb80a313fe44e46568a990c021714895859281470f9405280a31a7a0d0c06c80fc80cb018c55a90ff150a0f94043808508020ff40328aa90c9e0264556862f10a227f461589a910621c841cb839b049e33e2317c3d10152029c3c5879d0ffa1ffc55286e310e102663c7809880cb0214043808907a22a7455a913f1532018c87f8a85069e0f940328aad0d92245404c878b1a7e1cc4271806113120b744fe8a01140a30ac4e38891105e366c317841081332f846ee406587a22ad487f8a851ae22a2403183e5080202a405391410ffe20444384063956a43fc542834f07ca0f4454e8661149202640318a0d00ca1ce43c48787228227b4558911d13b627644f28c2b1806224441788311c4232b4620813f0bca188c1d68ea3082127b687f8a850e7227b46b8c34f038e0c041d58d7116dd45063c587ab10a22a944ff864d0d6e267e0fb899ea27f174c6589138995f093412581b303d1262665785c880c302140308989003609bc0934989810e018c4c4812504e144e63018caca257113c249511d903e1acc3658aa51ea62a5287fd0ff1b2b2ac41e88d94a1ff0db440891389f9f1e6c3e94ecd827210326abc3ab1a9f0c0418f4ca38bba176c5c54a8d8036049a420d1331fd62e321e8ca8d19462a444208ab501520294043808501120f44434886b15622ab448a85a10c86447454a86011532353c2eb85711d9a355c4b28969180627c4427912b0f161e4c5508fc715493b365248099010e02145068089068e0d7c40f8fa313b627641808c2b1286300c5bd909d10663fac2d9884f21fe0ecc7664d578152029405180ff01fa03142c88d570b1d2a366518a9110822ad405480a5010e021404485e9227e20bc4f889eb1896300c49e83d110d221ac5588aad122a1684321911d152a180454c8d4f10a615c47e7881f14fa0f740808347151a2dd489c513f90822ad46518a910ea62ab443583d0a27b0ebc6c6c5eb1065328e05480a5122a190c3008cad10822ad489e8ab1014a02a448a8643010a021c044911d1532175c2b8913f06a227fc4fe8c4b1856328c40f8ce9154a1b046c6513f8c0202a405280a301fe03f406285910b4232b454a89ff097625a4229858ea27b02944208ab5122a02a432186011022021c04280891f4644e41b68a852277410c6565139814a028c03080ff01fa44de05e80d6994702a405183510b42207c54a86af194544d61a883429ef30b547bc512d8b6620bc262912ca2671e6c71f51318eaa20c414187cca25f0f9c3d38850a25b1ce4397512b90822ad448a80a5010e021404490d1223a2ab454c874d221944a61cd8830a24f0eb42054d8b8a3a14ac3e5484187a2217c42d8ab1014a21040548d8b224b1804321512383762f22890c4e30b89447e35686a3046a1c3288dc4c50b89362e88d8d8aa23b02a4052860f0c8521062f78840a237)) (q (ReplayFast.packedGroup 6 0x436c30789fd15aa30ac8bb4b8780c218e40cd8e2d0ffd13b6408880d15c6461c300837915ba20bc4f58c0310a60f742768ad721b64652276c811101a2b8c3009187105e27ac601885307ba0de456e84ed0ae22b5430c861b170e3e8a276c61f102218044068ae3230e20bc4f58c03109e214c15b89f5130e24f44f88993150e203c56c8a530b3a2b4c7e28adb0c9a1e4c648915715be1bec8bf8e8f0c62150c8b98fa302b2186c4538ad512be16cc2768552a2e7193429d8e770972013422991729d1f01843008811109e3f1456d879315be45fc37d8c9110a60adc8c3837915ba2a1c5298a1516c6230c7478fa30a6e186473b8e6515aa01340958be706ee463e05b810e9d1f0614300817f0c36396456a837717ce02dc747517f9022214c1ee837921b62b728a9c18110220de456e872f0e6214dc1618fa2999b061c2a44bbb849e1c821bcd153199a0de4408917f15be16542c984851f4605c45dd8ad71ef7219460f4bbb86f2454c2ca8811199a164c2428fa302ee2db456d879d101a2b8c4078ad90bc246245dd8f7aa2a70de4408880d15c6203c56c87430c9e2b4c22d915315b61e7435a8671131e2e745dc89f3177a13148c2882ea2e336246459128977717342e484c50b9e2ef45dd8daaa2a720448bf8adf0dc633341bc8ccf21fe3e8a7dbc20504913336408917f15be2034571880f15b21d0c3278ccd15ae178441789f113263edc569845b154a19c456d86cf1b4a2ada7dbcfb7102245fc56f8f5315b620447db880d15c6203c56c8743199a2b5c2f0882f13d6300c4f989ad13e2224c04883790f3a40d45de918907ba131430185930b2a2b5424085c50b9a052406085ff22a6011403791709f6f20444068ae3101e2b643a18ccd15ae178441789eb180627cc4d689f111260a8c1bc917f15be193c5438a1714a61e2c3d9872115b640d48c4816d0c0a2d8c2c98473189e06a47a3833922ad33361bc881122fe2b7c4068ae3101e2b643a18fb70f160afc16282cb0f662b6c6668ad31b5232aa666c061102245fc56f886506f21c3c4068ae3101e2b6437d856722c219044018ad10b9e333414f8dab071a27ac5678c031b113ede408917f15be21941bc880d15c6203c56c87430e1e164c2ca84731f6e2b6c3ce8cab15a6159c32086fb00c220043fc82eb199932ae22d8caa9f6f20448bf8adf0dc6123c66b80df13910de6408917f15be18048c8918f0f3a2b6c37186a50d46460c7db80911b4a335c160919710ca183c56a857106f1465e29d88110c3a123c1bb89c9192e2b3a7dbc811231e1e7456d919122fe2b7c8ca8ad71ea63eda8cac8112327185c30a8fa2a3231e2c8c7d1870c0220444068ae3101e462456c518d87d6462e4b989fd10ad461e408880d15c617848c351899ac636aa8bfc70f10221f0c8bf918d0a7e1ee43de918b05924624354848915a546368bf878b101e204456c864f101a2b8c8c68ad308b621e4363898f19ca2ee48c284c517794636387917f0f862db43dc517f901e204456c880d15c645fc8c0c45915b545fe8c0881122fe4626407881115b2193c4068ae308b626243639188a317203c4088ad90c9e203457186af0dd22b4c22d8989231333948c3cad70bae183c56a518383021a94351853b18e14606408880d15c6203c56c878f23062ef426291851b5627cc5ce9180a30b20444068ae30b9e175c2e28ad4a30720444078ad91356264c8c0c87922ff3f14569517d8f3a2b728b8c269101e204456c880d071a0f6c8bd81b922c607b41018adb22e233f28bdc1b320ce07aa8bcc061024a047409184e109b6138c7d18071139209ac8ba8731059639b414d838c835b06b412d517580c2138c26d811d024a01c45c7808ca1b720445c3d0e114fa2b3a1bcc2a3102220345718a8714a6175c8ba917713d6300c49e8853109e16cc2da8525098a04040b28b6306f22b743c7879d21b62b7c56d8acf0dc62e1c1ca43799022203457185d7142e203c56c8a5321c21cbc567873906f204347a49156a2ef20444068ae30bae203c56c882f1b561e0439c874d15ba0e5c56f90e10e622b3c15c8c370ff62b444128430a2eb20444068ae3101e2b641ee82c310a627f4615882f1b561ce43988adca2e719c48b8c6b7156d45be1c78acea2db44a48b5cc8b1eb545a66159128a2cf1e740425165980624f4429884f0b660adc29289bca2c708240dc4c7f8c9e31fa444c36b111145861b58162a2bf40a4260844b198532ae35a8caaa2bb1bec25c515b86122b3a8acc50509cd344e1a48d12a2af40c4417515595da071c55c51538b9a17140a48126a2a301ac2ff514f95e61d34576514d8182049a8a5c6b50d622c528a4c061228f00547a14d3b8c9a34ea8a2c5e10bae2c6a8a1c0df2283035c07f44ab895612bc28a512b84d20e3288ed1050b9a17140a4850b0bfd441629685010ad9440e66f85cd0b8a052428785fea1ff03842ca50f59eca3572870c06104da3252866c15107b543261b58432a17f12142c9507d80c2005c00c801513a9414e25f84c10a1211ba81fc7390e5e29c280ac04d04993fee026824a9fbf0b2467ac06119e93f3e35788289b870c248644c258e9a3092673c6b519cd01ee109807a954b1ad4552485d862621726c1c70f1b851eee3a38d828f731ee404a87ba9f07201c8664ce78c9a339a7bbc6c72209) (ReplayFast.packedGroup 6 0x392662c868313b2300c1ee8e4915ba40d456d8491056a0f7434189d9180621447248add206a2b6c8d4878b0d4619ec40c4e4995c61a0c4ed8c2b23521ce441785cf13b2300c1ee88530c0231648d78e4915a946be571868313b630ac8d48739221946a634189d918060f74429860110a21e2c62c91a915ba1cbc8d6c5350b2546ae36d8818a3530ad440c83dd0d06276460188510f1e2b7c81a8adb18b21b6c66751a38e7a2b7262cc2b515c231647a1519d823a0e4a8c9c2670e61316662c91a51f45316634189d918060f7416582c705863d3c56d903515ba1cc48c9868313b2300c1ee903515ba1d7c62c8adea3271a0c4ec8c0307ba40d456e89e1174e0ad456c88190ec22b7c3c989df10aa451e2398df0a1cf1acc56d4683856a2b84873881f233a1a0c56985a30da21afc36b8ad715be2b6c55b8da523251a0e8ce82b515c2439c40f86af228e2b6c5ab86c10d662adc56c804d0b3e2b5c2b384c30d06464c16582bd0ff9464e7d191932345451e0308c7516da32fc1658181228d467615a8ae121ce207c8ce8ad3217e0ad457090e7103e467456986af0a7e39dc8c1804d15b61b0455b519d8d5e1b4435f8adf199e2b6a873c2b515c2467404a90e715a612142c991931ea9469e30a90bea33b46748d2c181234705f42ca519d9f4631c415e8347056a2b8473d8b5507ea2b3c8ce8f43233f1bfc7fd519d868e2b7c8ce919f06120ad4570881d068e1be4376804d15b22b6c12187930c9a06ec5b989ff1326235c8d0c57d0ce9467e15a8f4315c1467615a8ae1049601347a1519b90d643e28ccc04d0485465e47188d8a32b0eb416d840aa3230674324518591ea226a84cc5b90b66059c84c51798dfe200a8a9c2f70871439e15a85a115c1436e030884314c237627a1c5a115a513b603087fb0ff20bdc2b28dd9181e212a1bcc17d01850ad64088f4315be0de456e82b50f561b8c77b848f199e1a94276859501be038472f82091f453dee048806b05f60fdc2128ba2856b20442768f4315be2b6c4078ad90c9a20345718a87142e294c86d86fb0b2a164c06c84850902439c8a98f7b1f4605640bb80e302fa0e5472f8acf03420ad27bdc06110223d0c56f86fb09da164c242848121ce454c1bc8add0f5e1cc439b87650ec613947bd8acf22f2003c1c94f7b80c220441bc8add1e862b7c37d84ed0b26121424090e722a61ebc39b87310ec613947bd8e2ca2d309e41704f7b902245a42e48e0b0286458c7bd8376a2d317c40a7815306ee458e1b68e3ca2a713b42ca881106f22b747a18adf101e0bfc8a991691f4609b413582c105722b3c4e480c10612458c39587fb104621948c8516989da165406c881106f22b744078ad90c9a20345718a87142e294c0ac817701c6397c0d0826f159e0ad61f58309056a173c2eb85c915a90ad6417915713e227ac2ba85731a7a300c43f834510a2310415a88aaa2c72044276880f15b219344068ae3230a17348b49156a2a713b42ca881106f22b744068ae3101e2b643c591530e5a3e8c8c280e3105e397c4f5826f18062dcc56750e78e7220441bc8add21ce458c3985191848a0dda873c4ed0b2612142ca881106f22b744068ae3101e2b648a990e6a2c713b42c98481090a1654408837915ba038406f8fa304d6397a86dd0db0e72458a7dac52d1f6946064fe8b72a2d315c456a51639022203c56c837915ba13b47a18adf101a2b8c2ca85931aaa1cbc8a987ad21cf03847d150db90222b6c4078ad915a61ad422d864d09da20345718671173a27cc2c9882f1aaa46127a1c811101a2b8c4078ad92302436c408880d15c6203c56c874d09da2db48b48f4315a5436e86d88110f8613b41bc8add101a2b8c7e28ad31e86173c2eb918521ce2b548bc85c89e870184407881115b21b1c4068ae30e9a13b41bc8add105e27c44c98f27037616542c980df01c212442478f431cbe09ac8b150e789da20441bc8add101a2b8c2e785e10bae461456b8ad509c2136c8735169902213b48c2880d15c6175c56a837915ba173c2e49179159e13842f08ad7101e2b643c591531f4605bc3228b7310d227f48b48ad0a30f0fac1848344a2ff037404550e78b9215ac632864302ee030487351779042190286dc811101a2b8c407918115b113b6408880d15c6203c56c8601230e13b43c590db15be1d346b250dba1b62044276853f101e2b644068ae306f22b748a98fa302f605d40c091950f16461c3008867109e27f46158833072e10d41c782f906ee2b3a86dc81109da14fc4078ad9101a2b8c1bc8add22a63e8c0bd8181230e180486d5173905e45be6458caca2a71edc3d78adb1e97116456f4e8f851a0bea276d16f1d1e4654408880d15c6203c56c84ed0e9a2b7c39c91870c023d2c567837714fa1bf44fe90f9185630dc5684f4b80c220441bc8add09da1ce439785371d1e3e8c0bd84c522a61cc44068ae3230e18041c78267072e20cc4f58c03127a32b456883bf00e2136c7a58ad4a2df20441bc8add09da1ce439785371d1e3e8c0bd880d15c6203c56c874d15be454c8c3860110ce436e5688cad13fa30ac4198c37072e45ba747c811101e0de456e84ed0e721cc417f880d15c62b643a68adf05820ae41368acf1d1e0ddc37e87fb10460912747c811101a2b8c4078ad909da1d3456f873922a618041bc8add10ca))) (q (q (ReplayFast.packedGroup 6 0x52c06b52b18caa1a52957cb51169e2d2c5668b450f1a4ab632a8c38a557471456052a98952164a953c67124ee20ba952c1270b954a8e66f85caa54327fc429529f9b8e4a7633a8d8315ba071c563529b9cf6207a94ccb49167631fc5a8441b883a106c3ff529796922cec5a18b51206a32346c15295a52621427c7cf8f16914a4e59b879d16694a4637d86ef08d94a3e17d88710ffd4a360fb888aa5172cf453f8ab3168a2b345718c69860231a2944cb4111162d1a943cb3711162cd26e3cdc7166e195459a5285966e2cd448e8ac2a4fb19f493e5283a1e21ee42a05281968e2b2459c8b4d15be193c7a2527f85e60a8293eccdf24f149ee22c8b2aa4f318642e252778bc22ca293acb4f16a22d2c4408b3ca4e70c044f7527196de20bc2f08afca4df2b8456f8add15b22d54682526d8cfa11ba935c3cb00e149a608e8151072540f681e89b2a4cf144c39752658a1e1142931c07124c3136c732525f8e621d8c71690ef233949760be81770729496e16383fca4b32d142eb8b1ea4af01b403783d8a4ab071c1aa8226a32321ac8c84bff8d66028c5ff881e83bf077c1ae832ea4a707d43cf86949b6f21ac6db50f58caa43d2928c2f90dce092a927c7ad0f5e4522926c461097a492e28084509f6f07447db4c2d86ae30b45b8431186222352916c2052459492635186ad0dc2082a923c1db065d33366668410a48b1b843524e9582123a52758c35b1d61483e244920ea4870b1c10552419e621cec809523f87422ac491ece8b06f948ee0918d3ea4730e8470c523785da090a91ac4e30e5d48ce2478044a4630eac206522f9fbe1aa2916c6e10d5148ae24786aca453303c4255227857a1ffa912d0130ce5488e29f81810596005a910c7b70f6a452290fc7b10f66452290ec8010ff20a6417d521b91ba227a90cc4e323652eee5dd838ca42f123c2488015008948563698ac4a42701b40a5856b0c8548465878b191a162c4a907c6ed0d4d48363d7920b85de1ff28cbc1a3055a09ec8cb5209833a03e2639cc730c61481e15d82fca1131e8c84452058dce4362901c81f0b3e16845948b0f24060d4c5615203868e480c1a88afea4070134447819d01c238f406a920305da0bcc8a48071090a18542ad84bb0a1e190a901c04d111e037c0ce8e3d01aa481406c824303da480c21783bb230e2bb2902c1db03a201c44d985610902118425d5203809a223c07091a718e148061a6881ea3ff175c2dc51fd8fea1fa415051fb879e0f3403851f98b92171408e84db00e1008e1d5802308160c7405d8215232f08048cb81cc80230f94347865700213efe1d5893713e227fc7c0840d16de33a414290d502723efa636c40b18da0c72876c3c91c5500461d58349060221444ff89fd140a243469e8c2b11220cf419f8ce916de02ec18f802d027a13fc0084fdb8da6406a445c79d111633f21bac9ff13fa26a446b83750e41328e4ed89d91856300c8058ca31fb61e647574fdb87de3fb47ed88a721d9328e4ec8c032016276c6158fed10a6310430588a716c6328c87651f784d6005a8fac3e31d8d47ce1df83bd00e147c61e583c900e147be2638b8c937b214462089bca22f0a2c88b51ed869e0c2c0f78d1ea3d7098c1c651e9903e30146c451e78f5a1ebc00a51e58e5e1cd416287ad1f2d478e8f18ac30d822cd28f1c6b30d9a2b1287bcb3d0d9a2b32030c06121ed2e3e0308b8ea1d30184874400f80c2003a487c061121d1dee030877aa05b01848164e6780c2399a738c0611ce139960308e64802f018400b401580c2005200cc06100311dd603087749bb301846ec4c9580c23252716c0611c5931860308c60981f0184607497b80c225ea5dbc061176d01c60308070972301845c84b7780c22dda5c9c06117254786145907aa3bf477459e880d16754776409880f16a1476e15a8ae1102e2cea8ecc5730aea2e928ebc061071a0e3c133811d00e1475618e83210cea04ec27e889ea3a71acc0e48bc905160c728e8c6e50f62121c35351cf80c233d400a8019002e011435351cd8c9a1acc33851cb86ae2d6a889c64f2225472614d81e89f2b018400c8f9499cf1d0c67351c787ca2c128e2c1f71655470e32286490a1615aa877c06121dd470614f829d065d46fe2f08daaa37b01845bb8730a15b1f648564f9780c200647cb51bb82923162718c1811c6137166e28f9c98d30d2c0fb86b70c9a071c33a898f13322f345bd88f31826028c34b833d06823cec111831d064214a40b48283080604ec4538c68a3730b2410551b790aa46d65ea80a280cb1e4c0328c789a571b1469551b38e6a1cbc1628270a363018400b8015003226328d7c2c304e146b60fb86c30d2d32061b48867190146a629a844f09c945362f885c889bf007c26f8272a1cb17c408b85c89c931bac3524be58dda2f9262cc1772299269e32287ef0c851a0e62c86830a6e46b2341cc590d06276460183dd2352269c29e872f15ba40d42488ada934f439456a91a91c923164049868313b2300c15a8ae107ba18644d385cd07121cd456e903510a21e3c56d878b15be39847a150e5a352316434189d918060f7442888530f16180c3978ad715ba40d43c78adb15be12442af90e4a3531a0c4ec8c0307ba46a46f88852a353392439c881315b2316434189db18c60ad45708491090a2b6c569864d19dd) (ReplayFast.packedGroup 6 0x4b8c8b393450896113420a92d5096a4cac3dc933307ea006430c8540a66725ec1e483fd0586164c2df8392a6574ccc2c944b5a68a02242878471096a112c229932b0b2532a659d8b490c9e32a29a3c34d15b1459e9a2844d082a02249a5897b22ce4c961338734a2cf4d2c20a808912f60f242f7850f08e21bfc37292e3268a112c226801f08a64b548b383f5264a006440a853f03ce17341c4934ca2cf0f24357934707ba0b0c15e82a103764d4459d8b4915962d0c8b38b06a6a3371c9688675131e2e7460189e12606018c9a7c59f15814d2e9a2844b2696164a9a6d1fd0542489c3f1854100314d2e9a280890a1e11c425a845303024cac9678b5d0f5a00629a4c6f30dfe11aa96ac18125a94d1e1fe817d0302166297dc01725f54d1604493438cfa330a9a0d2cf04ce1cc439a84e10f7d4cfe0be9148a63f2d245658b43263e2d3299ecb4915962d0c5a68b0715c21cf43c68a0e882b19f420a533b8b7a1cbc29f87bea6732bd46bb8ae0a66f0d4c4f753358be201c2999c1810c3231c400c82cb0d594cb656f8d7d15b94c9e049932ca64706e40464e638a7e006220ac41501124c9c2de93230302330c00f8e6300314cc61d0839b15a14cbe5768c3715fd3f6669e8c4b103e2bd45658fd91685489e1659226a65b02541ff52c188d24b0296ac09302f237042e64ca996762d446728b4c882b0224287845319be4b749718cc3003a105465485cd101a060496a92a2a64b0bdc97952d592f61abc16582c7057a1ab499287050c020b2c16386ad1b8e0af416183dd07f2303c15081bb03b64b5442989ff132619d459d920115b14c9641c87fe995302242878471096a114c99386010b9e0f74357932b0df61ba46e39325169e3fa46548b44a65718041ee86af0c1e17fc0a9814f083a0d1c07f53278112337c661801d082a1732992c46907ba4a566e3882f13e227ac4c98c030ce24a52960cc63185620bc7f44415829205e409340898cfa4c9420a808919be4b0488485c5264e1cbc29f801908da023c9948f950c1e167c7eb53298df61ba43df532785962d740465321802a4c82992c67d01124c9420a52eb96764bac5a8532599be4b0499193251cc61712992ccdf0836172a991c2cb0e5d105633e8414a643023c4e885a30c1e3f5a98fd299263b2f5481a52ff97424bfc2e2531b802a14dc8845319805a008a91ccaf516922d445a6923915c1197e81a8aef06060e8432f8ab0a62f2d2c5a2891d159948fe181923ea6132d249848b50a1e72bbc8798ab8a62b1ef467c43d18a060f42989cc590b8d4c465978b2b165a4a64560530f9cfa207a986caf515c20c0c1be530b95ee16145715309962e2cc45a1910716994c1e181839906f94c1632a8e8720692fb65f68a1aa6072c0c81a8b00a6031e7442b52ff9b82113404752fda2aa2b3a5cccb0f166e2b0c5948b99167145f68be8adaa5f7186497cc019002a397a97bcb4b25eb1e745a24a5995e22bb457a8d0515e5105620a8cdf0b8a296496080892546337c2e592f1824a397a963d2c7109528763758a1ca547186400c52a1939e26cc4408020a53307dc5c44a59882a337c1ee82cb058e0fd415e85c514b22054406868324f2323e30092dd191e03642cb527996aa0d245834c8fa54234f46814a59a5c64b7422986af14b2180430786ad254d29663ff882125891076647885313fe312c40f9298882b105466f92c1254649e420dc019002a29642374415a5c64b7466f808901220b2c16382bd0b964b9425a841b07f24bcc40686ad0e0a107440a884b23921054121441d883a4bc2979c8610ffd4b5e0a38c588837024466f85cb25ca171430083dd08a61abc20d92f30dd21c0496b52f3858e0b2c96e83dd08a61abc97940bf817e4ae2979c60124ea29c430786ad1b8e4a5c42989ff132619c497052bd90220ad495e885d15ed327e64f89291015106e04892e5096a0af416592e325ba1ffc37d92c508364bc6211859725df030495c80fea54f371c42989ff13fa264c6158fe914e24a9a7f4cb3d16963fa45a752ed94e220c2975cb4308b22d32974c59f16654b9e2d08b12a5cb11b4238801d14b14b8e259850908e14b862cf8b28a5bf14243ff52dd8952112c23652db932619c296ccaff07562b62969c1d505414a964ff8c4b253549f616e8afe88d329c49698b3c811349f400f92a501121a0496c8017024606042e38dc109b609bc23487310dbe1bc43df52d9858e4b0e13481b881134a9493e801f07ba114c357846f19be11b4037850921e212d425485c50302488c00b8c7104d239ac96187010df64b6440a8088a5b3180496bcdc725a2214c4ff89930ce229c4969cb4b0e762d3a961c181002e0af41fa826918e24b0c40a81b903d61bfc96952d59b8e276c4ec8c63180619d49498854a5a7183c2e58875070a212a963c3850b954b0e8788dc70c020f743579297258e214c4ff8c4b103e167c1a382430c1e06ec9618b28a58f488c96352d195862cd459b903517aa2472952c67d25494b3e16592cd85861cc2965cacb15ea01ec57052a5803e11bc66f806d25494b2643587fea587180496152c78e0a1ffc962c60f10e14b0e6478674a54b4a94960c18102f2171a952c01b25494afe95b92bd86ee4aee5768aef08b22bca95cc145024d4ade1bb8af6a56b0ddc57a52b38606327a0a5c0fb01fa)) (q (ReplayFast.packedGroup 6 0xe341e483bd25d61c14357938d288307b4a03543f96922d446908b3aa87b17142e48503023a01c285dc6af04c650cc1c681ed072e0ef485d940796aa207c4f089d9174e300c20a885128464ac4950c3e5160542ee5a48b4d280e2d4275bd0af26b64fcc35792ff0c023c0c88489d1139226ec4e7834d1d6d42be9ad80892542391c859867d215e42ec137801724db048c1ca50af8dca1b9c85750bb8cfa4d6c9f986af24da180485d86ed08d949b62e2850324d942ee85d8cdf221142ee4e889c90042269485d93eca54319f495086e508d950ee5a48b3715ba2b1c0e38ddaa87334bc3c78e02a86f14ec29f86aca54319f49ad93f308a611bc2368cdf00de1bb48848cc70b8a07ac30092a10c3250d69618209002d4a8695089d0a867098c0dc54318f1e3ad2a17c4151ac535e639e8d791c3150b636e86e908d9354e0e38fb30f3a438c6a9542b8c023ad2997d32f159950a6046808f01164c52a13c78f169d509662f8b08a8470f945805421962233fc57c541f93521c82a0ec3ab1c31506e1378394a5a32bfc1f292d0a7774eec399541795fe1d0c58153f3a6864fcaa0ac9e1174e301aa09c017281b080c96153f390225032960cdc708d24b043388b9d18c627cc4e192ed159a2d145a78b4b16121e346ee52c19b8e11a459a8b3d16722b0c57f8b3724ee1e3416e92c127e5503633e92dd08da4d6c0449405221250343729413282e43c4a0d85930c325052a0dc0930122048c3de8395036e1ab2a0ac017041209a496183290719503633e935b102a11b404494052212114c3579413282a1bfca0b90f10b8a331c3008619002e09a41c6839707765064a0d940d1a4334846c1540d96a22b345a28b090f3a5032a0dcb5d1691506659d8ac315fe4a4ca06541793a2167c4e954158cfa4d6c40a940522121c14a0181d10b8a331c30c9410a82750149f45411a586080c81e540f9aea3862961d2c3002d50361ad8eb4a81743c404794098e5e4e843df54079c3227c44498c4b17122d0c6648b00a80b19f466f5403811a023c045903ca8032d1459e8b4f159a2c249ffc79301094ff622c8aeca7f7161456c53f9a086317a6b4d3a1144235a2989d3130b294fde5af8670a7eb2c4c94c8abca7e7270c3e653f1969e178459753a3a7462d129adc67d26b545ae8b58c36a7df30dc6458d88a7db0d6475a4dcd83ee37329f5c83326622b3c6748ae4a7634cc49d88ace9a2b0ddc9ea93d315722b3c3c783591a2a3ad29f4c60f0b894f9e7ad8f25109d4d5e98b8bd526ad4f965ea8b7293df2bc44f78ac6a7c71e746038cfd109e00f49f0c2b30a4e05b44c053df90a64d143ce93caa7bb1cf43e653db868e0cba9e2ca7d278a2bc29ecc60f25514f5e0cd8c590b914f56579858515bd4f4e578858515b94f460608040a347468c56f53cf86ee2baa9e6caf70bc22baa9e5caef07c62c029e4cc03278f4e6c42753c59a5e2bca990d321139508fe82f823f086928862708a20a7870ba415049ef86120d4c4f753c1a3ee06e250cc4e114313c967928b04a77f0a5c1ec53bd886e0d1c75a53bb8f163ad296bc60f0b924b5c2cc538b81264e2c30d85c8a7734edc309938b0b914ede27086110b894c8e3988fdf26461efa9dac37b02ca0442142c7d3050a1f2a9d9c38106fa0abc12d53b187562b929d7cbeb142d38ce0a38e32a17b054485e53ad86ce10c29d5d21b03954ea61ef8b04a4fb49f456153a799f239ac52a4bd997b2207a9d2c0bd00814e8e2f08b2aa7431cbc1628734a73f0b04356539d96e62bb26d3c9d91b4e300c9cdd3990f2629f4579539994fa2bba81ec01520fa34fc00b903ca72f09840469395840606e29c9cadf27230d3418f538f802a41f469f8017136600843a691cca71b073c0dc538b81221efc9b7538995e635dc56f53878242022a9c2c74d15614e0e7368e6aa703183c2c9441d883a4d2a9bfc459160949be93c926ea6fb0bb421b53338c0249d4999859f24f72ca493d8b2ea6f71bfc236537987ca2b929bbcfd913fd4d961bb8af515da2ae497e8acf15de0d649b253759de60dea9b9c3a1070127be1f589eea6e347dc3985363998e136c048936f0b9205fc30980c326c64a3a9b7c11702424d8c038536d99be1cba9b5c1f717fd4da673e8eb4a6cf2f546c45365903e2ebe5d78f9ca6bf17149af85caa15f3dfc8578708a6c73c5c045515b8602456a9b0c35f01f94d7e0bd80bea5eb10741a3832f1cf9107620e881f268a4d444ed89d918c6300c6c192f5109d4d7657a8b3b16922d443a18a7d191a2a0263fc41d103e4d644ed8c6318fd4d6e23684a9198611bc66f85cb00da31642cb535987d62bda63fc3eb18fd4d5e57b8b4516964d563ce8b7298ff2bb463f8af0a6a72bb457892fd0c9e19d29a8caed07c62bfa235cf7f08d6143c2e2534d95ee0f8c584534b95ea2c1c1f19296a68b2bc41f18b02a6672bd41f59296a65f071c571529585e21ffa093c015024d2d762cf8b2c896b4cbc4198dab1ba1022633e8088882b10543c9878f167d10565a0879d168d022620a934516ba12d4044850f0b9e114c35784710df61c04374880d07ba4a52995c6110a814a562348dc7252a4b044ce9316a5ab1bbc37d846a896b19f425a516785860af41504e638e7a2c1225ac415268a12d45aec44d0e6a4b3c5ae83890b9a060473144b58112) (ReplayFast.packedGroup 6 0x8d43768d1510f908d63dc8705046a186420d44b38c021abc430885f0dca1bfc9b492b4847f11ac22685cb107600746e4814300da1bdc66386010112114c357867d212e08fc43784710966192c78186ed26653c0e43e859f15d62b047678afc847f00746e4814300d6430c2258453047e1c1438693d910da10d483892070d5908fe3578f0310da08fa781c6010c2200641768f02a12f0224235883b089a1bdc33e85cb003a37240a1806b198e430c9af8601003e114c3578c7f212e1b9437f81e525ea4d2a84bc46b107611342e5801d1b9219f4036847098ff180484b905f0d5e31fa84bc86b0c2210d417880189e0710bc63fc34718fe4d7211ac2ed085e08d41664c8fa7be213a41dc46b089a3c0c33e88150dee331c225801f0112114c647806f08c220ec38190970782183c8578b4916762c5c5a68b310e764466327878f1eed42be300870d0e061abc30c8019040e1ab43c5926f1d69425e1c68f7f84e6323616082c50d5920ee2358c8f00de1134781867d25c61bdc663844b003e022464686e71efe425c3d986ad057620ec3ff5097878220ec8574f9d87ca2b427bfc84b0fbe425c3564c8f88d611342e5811d1e06331c044807107923dfa43ecb4916762d3439d887c991b11ac2268f03102a1bdc3578c8d08c2323c1e0860f26c618045aa8f9d22322c0a647c46b191a118422686f71e0619f440a884b10be323c9b1cb1726b716745984c8f90c218043578b55191e3e7640f89d918063ad4429879d2845323e4308add16060f946474c8d88d611342e5811d1e0619f440a86f70c02114c35780710792212c43084710dfe4da45a48b4316762b2c570879d038e213c6468f9c9e0711ac22686f70b960474663860108a61abc781867d08d24d6c230887d27d24bfa9adc67d0c320064044807104be2064877838c90fb2d2459d8b4d10fa2a02948c3bd2355484642989131a5e471a8d5c25f27853dfe908838c9e0711ac22686f7198e172c7818f7f26b64a448d5535b9efe1b9436d87df0896007c044838d08e201bc9cf8272a6930f9458352c5995a2bfa7bfc11d1efe19f440c929187764b127bfc089071a093c7bf8dc708a61abc9488b5116922d0c59d8d830e861e744c78bb90e414a461c6929108c24b1443592ff8b3e4b7e2d08b0ca5ab2c3c2ce8b28a52301c4908c25f254547ae8be879d168a0eac5804fe98bc235927bfc68108ca1864038801904be47f2781c46b089a1bdc2e5811d198e112c0448fe90dce3c0c7bf90ef07860eec28490af0f661ffc15d86aca3cb0d441a98abaa15f006417d8d529eff0e347bf872d85721cb27bfc01f04e63dfc00c4fe988d611342e58cc70dee19f408e80891e063fa4230807121de0e3412f828d1aa600627f4c6010112114c35787090c320064177872d071a0e5c877943f0a121ffc3c5884f13fa30ac2d092109eff354c146838c9e0719f440c4eb784be0e326a9c5310a7e1ffa489ccad16051cb612f82c525be01c237bccc714424e8400c446b88d650142e2446b8e5a203439686f708d60e5ca16860108a61abc6a9867d1b8e105442789ff13fa264c61592ed1fd11bde235872d26b6022440686f725fe47aca1e46f79e06331c94894451e06442430089cf1226442435786dd0dee26ec94689a488d711ac9ad94052719354e948872c88d71cb49ad8089101a11ac71591f888d711ac044935b1be61cb433e94192212244ea16940288d702249ad8df30e5a1bbc9ad86fb1efe44244d986fd134a1b8c4dd845327e627240e38f9d131e300c235860125aa01bc03689128e5b354c857935b27e602243578eb70e5a511c6a98a21215e1cb4044935b28763ada396c08926b6354c75b8baf0c024fcc35791e50e5a4d2428191090b9627444e48387069a4eea396d1e501124d6c6a98eb7175e19f485793f30d5e1c24259872c975f43c42e1941a8e5b114c9c6850323e24e342e1839504ce09b43968071077e05445d793632635479675b86011aa64d6c9f980890d5e37cc8f2934900da01bc281910913a227241a6881f13b2300c489c91324c5479675b8d5326b64fcc04486af0c02479428191d6a88f4e34281937ba71a170ca0d8601072a099c136807102a2511c9bd931aa88f27444e489bb00420d343c98eb4a8775024a0cc5c3071d47968848cc70e5e47944e889c90f164fb29c6c5cb070e1cd29bdc17f01853ade6a990af26b602242e285c923f2140c27082671d6e4d241c6826702462e8414d93229d6f19f49f98d5326b647e413385c90246171427090af0112114c357838d17420ef414d8baf1ce239b400b4baf93a227244d989bb134a4c3c0e38bae9aa74e3433e937b288e4d6ca1d8f03198e42bc75b867d27e602243578d53071a38140f194489aa71804229839707824da45708b4915962cec6a98b42a6d34c3c4ed8c631b8e4da4a0c917d0cea071c562879d158d511e33e93f3103150ee9c690af26b63adc33e837127e6022422986af08d650f437f8263071a0e5c1e483bd25a24a2c690943aa71b42bc33e935b1d6e4fcc044938d1e06331ca23838d1c0a0bfca24c6192585511e9ad808927e642bc33e8eb7271a3c0c2e5811d00361c0c663944701ae0f04382860f033e186400b82031c7a08f496154478c02114c93a942f25da0e5ca22c38d04d2186400b5443882a213a9c6d43d04c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48c95288f0a6cb11cc6ae48f1a6ca23c404790a491e3135c4788018a6cb023426b933d8b8a4a9e95a92fe91031c2c37c82750d5e077485d92a7072e0ef4440841516aa207c4ed89d91856300c42891c71c324a82953d01d071a097c09181250b42272c6f490a4a237173c88d52a5824a2e8480e838f0b9a4ad40aa85050bfd1c2e35782750e161804a2189fd135230ac9538415254a2d0c5a68b511692195470c873d072e2eea952d2a528851c2e3578275254e1c2c98fc123255b40749b252a7882a4a9c956470b8cfe1c2a941c8f71ae140ce95a86448e1709d438580890d5e40cc5a18b4d16a22d2499e92ad263e4d0c9b2811d00e24a0c96181ed1c0a2e241cb940ea6bb30ac70c5343877a3814a19531fa63e4d94092811d26ba274298fc06f00d6407441d812516d24cca956c3dd263d40ce385841501121abc953934326ca047403892ad25064b0c0f68e05255e4a6ca03839713b627846158ba7106640cc2e793110ac24d8e320842b0c854a0e2ab84d3090a4a0a956c415254e4d949b192aca6cb003c1c75363824a0474046935d80e2135c9a9c48108a14ab69568273192d4d0e3578415254e1c2c3dc808900de01ac9a1825f10760e3414b944105994d2e2408592a6871054953901d024a4ab485f8016a55b2da469f80191f2e008495689ce96d32da404752a787ba4a94428427584ea4a2451692a72686186c9995343a54e09d437886f30d5e205c30d8a2d25124d0c1378019002a4c829a1cb850e621cd43c585c3266a06041ca53358c02005c00a8fa327da2692996c17d26594cce00a8f94a65b054c06152a7a54e09d297ac78b1e2d4b9695a91f8a54f1bc495352db945a2e14960c4930b254af69678e0ea56b17b499a52a7945a4a248528123254742bc2e65289a59e49ca93acd550b3549ce3d790e0a14b00648a490a489670fd42594fe187623f82937c84f0f3a4b9a13ac6f104ea183c97f9362a40f229c47f82e284eb09d4378936304ea1bc497f51eb89ba00628a8c06f22a146ae85785c4a2830e3c1c982c304e544669f19034a1872984038427584ea1bc49f490af9aaa164a79ccb45159a2d445848ae306b649ca731c29b07b509d673185ed0be201c437885931aaa425c33f82749cc71bc444088170d5e1bcc37885ed0be201c42e7859308e6355479c89f113fe20cc37a90af07ba398a857d09708e63ce44f88e0d1065425e2e6812504c6097c022848b19513ce64498c4b261e3722731d1eb10a137265a18c0716912e664f889f31326271c4898b989953006409185cc8cfb29ec5578b43159631a459d4235960e0eac5704089846a143c33e80891e72164a63fcaf527de2c1a5d8c63d086922065a8887d8b422c62396c833105e4cb437a83ab1cc51bd656e8ce9160512a60ce843488cb1d0c57f441d808a01042cc41e7a3e6099c6f981e704eb0bdc8f982a0811309d411a85bf0a1e022420e860f0c32186c39684a90dea1c0437485972292119440692bc88cb21f4232897a90fb17fc0aa838e8e5b08d4287867d08e11bbe5648b4103ee4a22235d1f30721107613a82350a1e1bbc37d84708837071c8714275883608d420e82750bde114c357867d0c0221f4300859f16522cbc4408b2c84eb106c04482350b7e10744bd82751e06119417585ef0896180428784530d5e19f423886e50dfe11ac40a872c88d721846078435086203ac2cb446587922ec220ec41b046a18042e784530d5e183c20e867d08d232a493a882f13d6300c2cf8bcf109d107611a850f0c1e17fc0aa814f02a601ac20d8275003e16fc300808908a61abc30d867d08e21b9437f81e5071e31fc9b293db083911362d08b10883709d411a85bd27423c0a13ad343046b11ac2268235101a1714232827508d6113411a8f031b9219f420d87010dd24af2817c469212e2d3a6e4c44d003a19f497185cb1b92050c410864a8837024420d4f038c32186c00c49dd8c22184c00c446588ca183c235844d0b96047413a86010dee08d404484530d5e3c0c33e902f0e021bac23492a7238e508c84b845913b940be817801d08a61abc85784610dd201c4960825f1c1942be027882510224502781c44d198e4a8a232c60f08d611342e5811d198e09d430086f7046a022422986af2546119423490af0e021bac6e38f031d4e425c4ff92db13b942be23284530d5e208441288110d020e5c8f9846108d23c0c84b89dd25da2d7c489509796962c6459e9119166541c62f08b2c93bb2cdc93b89dc9e072c542ce8b2e9a2b11a44ff89fd132630ac4898b3d1a2a2ce2489c91315022b7268acb3715b2507457f491395023c1c5634681871a0ae421844658d02119441dd1f3235601c2259c2f1086909d6235844d04ea08d437d86ef003a12ca396cc8f06ee27fc4c99352896711c40368dc90b9509d611a880d046a1bbc37d847100de11ac2268cc70b96047404484b30c32006441088110e5a09d2259c60f046a1b8c377846b089a1bdc66386fd25c6371c2e5811d06e2180404484530d5e219c408861900320bc439687ff071a1e2c1cb928b109e27fc4fe899318564a7493b883288374b942e5427587b60e3211fc84f0f3a244a11ac46b089a1714235844d003e0074044883b047e172c66386f71b92430c0358143109609d433e881508a6331c2e592e509661804357860f10ea) (ReplayFast.packedGroup 6 0xe34091812512f6097c1318b691a7d27be56d8ac506b22cd40e38b01103e276460189db18ce318c5198a6f15464f7c3d089ef10a60fa474d80cb07520c924f7c7a10f46207c4f2889113b2300c2d3884d13de2854303840d16560e5c2f7885f10954f7e580881f13b2300c75a885102da0f9c30085a713de181459593db8bde217c9e1c5670c8127be5378aa3187110f60eb8dc70d5e10f49ef89ee887b4f0c2d3843d27b64f7e5d389e125354f6e5418a4f14261e7473d8eb5180e149c67e881f13b627646318c6718061eec686903502da0acc4cd8b63019642d47a393d9860225ca21ec79d06b2207c75a8bff13b627844ec8c63135230d45d38c03180e10f481a53c395862b6490089e1174e247221ec7bb0566149c80183eb1e8a071c21e53bba0321c929cfc5a7273e1e2c9bd539f90d6159c3078a61256a19029bdc81f13b2300c4f08ba71d6a1a4c428852702da30e29b4c1c7222510f66b886750e8a23dc4ab843d203213345da511b935230ac6d5911b17794d760eb88188b1b1634192437593fa0dd49ae533d89020112953c86b254e1914320819b0aca01c299ccaef0f3a2bc20ebc81303ad3fb64d48fed0b8942be5b98af29fdb131438f467b935a280232fcac71a962cfa0ebc65f168619ec5a6879303ae2bd435783eb16e627fc4fe8893185624846fb881715ea2d445a68aaf147e48e457093391fda1c3c55892b3265a13fc39c8133049e1cc439a88a309c223f43df82a304b5197e40b865e9873167c4c04be39b16149c4e28893180d197e0eb867b0d5e197c24a86f927aa456c73d929b13c227645d38c0316f62f8c2c28f5916e52f8e52b8a8b15de2ae43c98c3903ee44cc84e884f0cae1a642938be28cbf19ec32f81d70d5e42bc9b4915b07d6276460188511eb23c144ed8c2b18960e8455887391b2142be0eb93208cbf075c33d86af0cbe1be42d390af267a4da640f93578b424cd299ec41519b333644ec5335869a2b4a857c41514ae2a2c57b8ae715de2bcc5788acf0e7a0d345ad901b1d6a2f742a7854707e60fc44c0465f8d5e197c985467b902e19ea7ecc11b0b9119ee0eb867b0ebe1bcc35790af16a22b8457a830307420fac6c88acb06963f626c8c92313fe0dec428824f1b2142be0eb867b0ebe1bc437986af215d4cb61d0830306f54c862d08ae6a15f4a6c4ec8c03215e4c8457750af86ee183c5b9878b215e1cba990d15b1cf64a6c4ec8b7b13c22e9c55c81f706820364990878b0e5e35542cb532181b2425684a8eb48cf7205c33d511986a62ae233dc6af03ae1bcc2d3867b15662d145a88b4b159a2b8c95b83590c3e446440f467b8cf6197c5a18b4915c22bd41f58377074240d430789fd0b922484080930ca23327844ec8ba71806446232fd29b13b627844ec8c4b18562e9c60190f30cbe2b7456d89ef923a2ada32fc9ef0cbe2cfa4f7d35513dd197e1f5865e8cf7173c9ab867b25362d0c5a48ae115ea1e7498dc3a119b519ee4ed89e113b230ac5d38c03106643cc5b983a122f9075e33d81d6a613214c42791c70f26508a941c41510a137561de8293071932c64e38dd49433300c90849c985aa2c6233fc11d07b50b562f08b0c83af204c0eb4275872a0b34091801683af0224357827505aa075c33f8cb11432502426d85c320be2724877838ea0bf4b3c0c0933283af43c413790fb09b6138439881d700e21efc08e92cf283532c685d928313a119fe40b82d504ea1abc33f8a19281216f427189c9259e060469f931b002e00843c993350df24c824e4ca192812138c2de84db26f650ea33fccb104ea1abc40f82d5011242ec941867f21f60d344e44cb185aa09d404489d9180632c485d928320be2754a058b45169e09bc0eb84db0f2647e4038885107ba431282fc08904ea0b5465889d91806276c61590bb2506502c82f84db09c209bc0eb873123f201c43df92cf21894a0e09292a5174217349a092cf09b61384038932d0029417e04490bb1392023c046940b137600843df84db0f261cc4428826703c60f748fc8071256a08f42e78155029e33a482f89d69963276460190fb19622d145a7879310a20f7495289d52177138c228872f0a7a5022658d0fb217632c287dd0f104de06e4270873105921efa85dc9d91806276c6158125254a2e842e683dd259e1a0c2e784e110a2005467483f71e4932c665884e121f6023a658d4090e17138c20e44dd9962214216ac81705a90e1623988931b910b5638586f904ea105426e82d507ba21444fe8c2b13520e145a18b4d16a22d2432a873d1afa446c38f4385870a35e697f92b5235522060ce8642870b07749518123070a0e248b382a105e60ff226ec601288628044e384d316862c5c5a68b51169237543078b3089a7183c97f42d58e161be413a888105aa134c0e984dd17422744478c5c90b8a047426b807089bb4ad498444d3a55a4a94984811d02464ad403885c509ae134ca0989d085ab22045a18b490caa09d45a68b510e7a2abc385841506e21abc13b81dd21764074092812313a213741c68397077a38646f18d79160e27c44f582d51126300c34a8d5d28862144941901889bb093c12f8721266626b426e89f300661712440c67f11021c2c37c8089255a0474091807111e24da40dc820326794da608e8071024609a499ec01709a64cf2478c11d00e2)) (q (ReplayFast.packedGroup 6 0x1abc32689e1174e502c2b3944f092a01a4626944515a148ee1c6811d283127a620086af0c9a207c4f08ba72816276c6318bf50ace513c38787c324763a8c51889e8a4771abc40f8567289e1f0c777c40113c22e9c0fa864d2816276c6318bf513b2300c3878c9110a627bc518d44716d22b8a4f7cc2b20b628c24dcc1d700661c243008eef13724f6c4f7923b27e62bba91dc761273e099c1e48a2d257a48ec1c949ef8c024f6c4f7940527e62ae2a02c761273e099c1e49115145a4af41c981231f2d464e170906e93df18049ed86af232627bc40f51938c020d6440a868306ee2b3c876939e93df278461a86af13de2054a0249ef8d5e19344f08ba72816276c6318bf50c024f6c3b0859f102a0ddc56b8aeb13de4e7c3c59192a6f7205456b49b99dde075c01987090d5e4dec5628b45231226e451cc59f165526e63008a3916020d6c4dc4a3993b2300c4ed8c2b0ace513c43590330f161f8c3d687af10a234fc1ee8195086a28e4323544f8ec60224a0749b993b22dec60189db1856318c30f8a3314de2a8c38787c30d5e169c200913d2162508c4288c41137201f4711860d100e513c4be49b993b22dec60189db18c626043d4909d1372201ca27d3df17154dee77781d700661c249bd8acd269e18042b3944f23224792a27c5670c3e2a0c5278a130c9a18043e186af0b4e207c4ed89d918c6300c6a8940f02c22aec819878b27db36344284161903e276460189e1174e18844f2889113b6416c615913d216236344518b8b188224145b182e102c210429bdc6af23124dec7778353289a1abc4f08ba703ea1934a0589d916f6300c2d3859f1b1a4fb2a26c59f1535512e2568592a89318143038b63171650fe2f383af10654dee357918903ae1c24777860113c230d4a1f937a83eb07d43d380a2a88f0f749a69445a1de475a4f4c9e51122276c63189e8a88313fc338543f8ace50ec1ad9191151d50ee04f809b0d5e50ce0fb8228a6f7276460186af13c22e9c310861f0b4e363462083530d5e19344f08ba7281627645bd85a726f540ce2b3886b20661d94530503380e2066c819542d871a50661338070a81f1d8c26d85ed0a293b364f2889113b630ac1d78ecd1065416e6158c630eae416c8e6540b807a00ec34b40698c9a276c63193df1d462fd44f08ba71856071c3ae86751716226c44f8457129607c476e806910fd501e6d486969b1b19344ec8c0313c22e9c310884d02da028c349803b1b195016543835920053bbe0eb8709166a3bbc56153f3902a0dda9cfc97b23f13bbe357918913b2300c35789e113b22e9c5bd8eef25c238fc2d393f3280a4e7a71fc7a71c7d5016295852703ee1a629f9c80702da05ac428868f06894e7e30f8a6b153e2602777d2e10c02159c777835b23222bfa777c5a70d5e2a7c535861f1dde4e7a893c4db0a290b5e16b9126a73f18049cf4eef93c22e9c426816d0d2a1a4c0fa8d8d8a4e26023aec3b31b1910f63208765256900ce0eb87090d5e10f43ae8eef006544462f291109aa31abc2298d51011100ce5638b3f166e371c40a918913b2300c5a5885307ba213c3d38c91146e29cc55389db18c630ac75193df14622c0c2cf8b2d10d600cc1a3819d21a210cc2f691fa80672a9c5398a371922214c42787a71856318c75193df14622c0c3078032946344f45184eef8eba2cfc0eb8b371b8e3bba4f4d11713d13bbe35793f313b2300c77753f3a3122b1a777cac70d5e3bba9cfc9d916f627845d381f70d2e32641a14eef86a63bba019c86b0ace30ac9cf873900661902777c9e1174e18844ec8b7b14e62a9c2d38eef27db31049bd41f1801607c423d8696a7bf11743ab8670a6f707dc1a1816b18713bbe5398aa7109a4dea3aec43d03ae1abc3ae8ac5166a4fb477793dea7db1abc4ed91889ddf318c6158eeea7bf20545a2518986a6207a74dc52321011d7621e86af0b4e1e743ae8e9b14262a0c9ef884f13fe224c6038eab102a2b32755c84f13fa26a461589ff132646248898d831a162ef427d8287027e14847559080a7bf20549ef53e9903e4f8e4ec8c0319fd4f7e300879d159a446c4ce8da9180d3eee4ed89e113b2318c6158ba71806444c6c18dab1a16301c3109035050e13ec09f899a9d370d4c74d4eef9b06161c6d54e9b8f3a4daa6b8c527088611ea3aec1d7158610f4357875d123933b64358b83833a307a3aec9a3174e36ec4f09202887b075c6e387c30d5e4d74415843d154e29cc51b8b37167e2b745638f45038e0d6439c881f13b6318c633867509fa115c5b48b0310c21d7413b8eef12f62bc44d8c3c110951d761ac875d136226d445180cb1f7633b41904b69838e0d6440f89db18c619d422b8f4509fa27845d38c351e76279444889d91806319c4f787a517060fa45b44b8386b2229c4d8875d00b2474c1838b8296d3445c3ae89b1136a229c4518a15075210324f7c1c706b2207c4ed8c630cea115c4f08ba7186a3cec1ac881f13c22e9c7c386930d2a276460189db1d6a2144293816d1ae23aec7a38068887b075c9ae8dc70e121abc21e8ac515b62cd47a283590e721d1c40f808913b2300c4f788611d364f7c42983dd07d62bbc1e0884b16d20e3a9efc78b10c218042cf8b2b0bde159c964884b084e191a74dc359103e27646018eb510a218041ee83eb15de0f04956884b16d3) (ReplayFast.packedGroup 6 0x32444cf4aa98c1e4b922c5c12b0e7219345578a7b147e1abc30092e5166218143038d1124c23a8c4f88b8b112607d45b141f18c022bd45658b3b03e22c1c430881506ee17bc9e141f196862d243ce8d8913fe2434514867c83cf00cc5a181e716922b2c357928d0066079c5a481f115962d0c3578601102a2b842ca80d9123a0d2c0fb8aa883cf075c38481f1011248ec019858b10c2303c40a884b145a2b844bd85ef10ba079a2c5c03303ae1c240f88cf115962cec583858b15ea2f5c33ec81515c1162e01981f103ae2054570837110562b2c7d98b3b038e2c1c5a193490cfa07dc18090c7122e319c2c5832099e318049ed8cf1011248ec8c48861181e2054425837712f6079e0f38af4a31318049ed8089121646249f98af4a3134e7c1e48267222a27446f98f170726048c82a41f18066075c59d86af0b4e2d440f890c3a1863aae5a18b490f3a2abc51f8eab109e2f546e450c383ae2cec5a886010d5e2d0c5a4879d2236164c4ce84731b91417e738923513a126e609292a518660e5430d826d0029267e5b18553142a18c20f8c1f126b925d68788df309b647ca0f3ce4303cd07c60198b5103ae2cec5a1864d15961c2435789b912ea417c57a90c30c9a12540f887a51922267c4ff41f196623a8c3269261155e28fc53e89ff13fa30ac7f8805f1136253c4498a7b147e07c476e830911ad430e0198b4303ae2cec5658b510e1219344dc897516623a8c82f8af50d5e49845578a7b147e125430086050c0e0fac1bf806d09b6173483fcc590b290dfe326837f0f4e316c0fa437f96c622ac4a6837e9d473a8c3ac918886ff23dc3878b8b02563fc41d285ff13e227ac2e48893123e04040f8825b06fd417e1dd905f288a2dd41c684db2186048c1368a2d0031417e5168e4387ea0fdc9994cf18f5a15742428e4292eb159c4ba886b15ea33c4309861126661ebc94a4cf18ace513c35790330f164f946a549b995962c1c678905f15ea26e47ad505f95962d445838f950c9a12543e186af12ea2cc42f0926120be511403784db0ac649ac3c587ad0f5e213c99989fd024630ac83f526b90e24a3a82fc5e1155e29ec51f83dd10a627fc4fe8a03112630ac4c381f5227a017c5c5896320be1e94042505f96c6154c0c3863092eb159ca27944512ea184482f4cf196a202243008cf109b6158c28a85cf1216173408090c315ea0f8c1cd8c3727de27ac3c5891f0e66093c1bf50c3a1e204944e84cf18c022d447ca80890c9a2abc53d8a3f0d5e430c59885e10c0a181c485926125a627bca22926b19e14b4e7ca89ff13fa224c61581f5289149ae5578a7b147e1e2c3d38b63171604ac03885ff1e2e2e844e852618eae4f7c8c4cb5f1a21430e300897515ea27bc2f585e91d9e26e64dc89fe9d9f0e6c1f1870f155e29ec51f8c4110a21e9c76789171b993e567518b5f21613b3e63189211d46228c5c588fd16c6059c0d6c37f035a0df24f7caf5073620cc4f889b99a7a37324bad0ef12ea2e8489085c513a2138413792890726048c7ca4975a56a099c5c29115072627442e090f0922b0994969490b89c64d4a2c6d1f323ad01a604e809f082100ce01981d70e1226e40348ac5166a163451c87610bde217c40a93db10962b6c3098611072e242c69f928915dd16362c68563289e28e22c6cb450d5e163458089ef147116361ad80631d9e276c4ec8aef18c630ac6338c0310a60f748eb839721de20c44198adb2196071c2c6867480d326e40eb80330e1201a44ba891525c12da61bb8aec922b1d84044923b0bde217c2b393db1096184c3088c0f122a1ebc8f389dd002e26ca4bac97516d24d3a7cbc0151f2d2da64ba876101121abc5b44bf58a361a4a5b4d23b16d246244ec8c0321852da6326806313b627846318ba717ea502ca268b68a4771d8426d85630be61452861c85307ba167c57e8c0f102a475c9e74b698c9a20ac38787c316d2167c9bd49e9a3ae43b493549758ec21abc2f7885f0ace20549ed884b289e184c3088c0f261e27845d389150f161ebc8f380a303ee3e5a48ac7ff0e620ae414b82fa80d326e40eb80330e1201a459e92e115861f0c357861f0ace513c48a897513b246224bacaff10d6159ca278c03218524565358a9f0e1e0d6c767881f1d6a2bb44ed89d913ca1e943d38c2b1806224489e885307ba0fa45b188a712ea232c8eb8397106220cc2f4875b031a2452034c9b903ae1c240348acd269e1abc4f48abb13df183c67649e99506293c509840123ca207c75a89db13b21e943d38c2b180642c44f7885280d327a4a26835300d128c64af855280d31abc4dc8eb50f1600cc034806d24c101a635781d70e1212544dc89e91462506440f8eb50f4a00cc97489d91806214c1ee864d13c22e9ca0589db18c62fd4615905b1d4601a42cf8ad724762bac74c8fef8bd63fbaa0cc59f15f928c64f489b903ae00cc38486af289a1004438806306b61f0c75a8a310f1601bc3b184db0ac64a3e94787ff05721cca4f4c35313d1430e427878b218617c4a02c19b21a127a630789e8a18738b4861523ba3f648ec5ba4eef8f5e0bc41fa8b87086928c6200864d13c22e9ca0589db18c62fd44ec8c030e1e214c7778ea3146127a60eb86af103e278461a80330e1226e4a1d89e90d5e207c2b3944f1d6a1e2c8198b0913b2300c42983dd1922))) (q (q (ReplayFast.packedGroup 6 0x214c3c58e69162e4d6c1ee89b90c1e4d2482f87eb23210ace22d864d18c630ac5e593df12a21d740e0889b113e255476e84d112e60c1c43f8475089105865a8864d02c22bd437f8b170b3a2cc453e830913fa25cc615857b22d634e4583819d194105860f386ff162e16745548b3081c7075c40c81d700661bfc751844d0b4219340b0803503ae00cc37f86af15ce4bfc07181f1056627fc625860f251d0ace7ad885315f20f7417c835d10d647ec21841f18aca513a071c06f08e20bd43b2806b15ce07c44ff88931896038c3078a79199248ec1e68af883e30bd47ad885315f20f741ae83cd10d610c20b0c03303ce1bfc2698d78806b075c01986ff0d5e169c01a8b1702c207c2149c7bb16be25420f8cb4316921e7459d8b510e862abc53d845b154a32ac94b8d830a4e05b44c78981179a0acc67e4161806a2d440eb8b3b1686193401986ff162e084c3e186af08b634c40b08ae103e225443ac93f683e328fc53d8aaf0b3a2bd418183a108b61c3c32685a703e227c44f589931232235c601891f21ba2f2c2ba8573038221ec441887f112e25844be88fd113e15549d981030c1a012423b84a683e32bd418183a108b6193441985cf0bd207c433a898f133223546098583064507c6557875d147e226c47a830307421c3c3268a7b0c02070476e88d712463d049d94161806a00cc37f8b170c021674598843d006a00cc37f8b171a621674598860102c241cc04492b503e1058601a8d3116a2180401986ff00d605848a8926082c3022401981d716762d0c32686010d5e05844f889eb1126300c0358af51686038c53c92f516e5058617a827706262bd437f8b1708b62abc51f82130d5e0a4c890897f160e0584894913d13a21d5c45181a11e2e237c3c581cb190e3622698c03500661bfc58b86010b3a2cc4698843d8fd21fac21e4d31a5ca00cc37f826725b5079e3b281e69263099c88a923b13a107c60f8807121ca3f644e842938b9e34e461b8d31160d00d60eb80330dfe34cc01a81d70c0200cc37f86af1b1a1ce43f487ed0fd621f497f8641256a0a4c14f89311b8e180493a92ff0c820dfc2e7921919920e344fe83dd260549d64ed8c63252936360eb80350c0200cc37f86af1b1a4a3c93a887ca51f4bfc9538cc91ff949d66e392749af31bfc6bc527593b6318c9738743219e33bc5498fbb1621363617a927510fa24c697f88190c3e0bd403782770b4e36349908cc907d64a3c4fe893126054a3e631928f243136361898dc70426276c90c89db18c6363494ad0cf19de2a4c5888fbb162536362f589db18c64f7c4ec8c0313c22e9c4908743105a2a9c51b8b3f16262bc444d889f1b1a18845e588f511ba1f140e5830f06f54a3e97385871b0549d640c86010786076c15085931aaa425a90ccc2b1b564b9a01ac0351c5a1d943f587e900661bfc30092ff256a191c0a185c8a1cb43942c5ca2d24ea005a01ac0330dfe00d42c592fea0e7007c90c458b811218040f892b500e23f6430092b5224202240f880710dfe162c8398a2d224202240f8937126de453293ac7af26e132864358ca0806b075c01980351d4549ae2f489b69a6321ac1bf40e389c611446988e64806b00d407152618b92171462c927481c700cc37f92fe806b00cc01a86ff10f900d607181d7006600d440c523b839e099415040358c02448430f82f50f861abc2d381db12fe058401a8f1720e71f7c3f0864092ff0bd4037893190d647ec1bf41618b924edc090801523ce00fe1308730806b084c01f89d7137600d44bf8931008641cc0b040e383ae173c071881886ff0d9c0ce843881c70dfc30080330dfe038c4f58c0326422dcc3c58f1714f240ce2718a0894f3107406f859481c700cc37f837f10fa076c17a806b0c0234e407182a109c609845168a790b9a399400c87e102de1922767c1671301038e0ed82f500d6180469c82a104ca098476790330b9a13846aa801501c6166291acaef186e2c02861d0c315cd46262d090c3986e2be2819c121145a049a767c98d0116023c01f8043186e090c1ae8d1a86ff180401986ff06fe1d9497292fe9d471bfc6994cf189b643c25ebc4db02a601c21bfc0330dfe0dfc97f49d38bc2274a4f7c3dd07290de695283790029267e2718a2d251232a23ebc11d0b990dfe30081d700660dfc40c467d854244540e7858b8b42272a1bfc1e725c907c62b2940e83cf0f0c17a826703b60a82019c1d700662d0c59d8acb03ce1ce41bf876116921e740f8884f13fe264c6ac867c83e30dfc0f3877912f631843b0803303ae1c2430081f10aa704742e4437f8066075c59d86af0b4e2d4486180330b162bd45a881d703ce1f5c3f687e90e722b2c59d8b43155e28fc38484950f861abc3b28e2d0ec604ac1bf916d160e27bc5988377133e06143268d110bc2498475189eb13ea2e2c601898712c218c4648855293df2bd48b68b07256a50124cfcaf5079e10e421a834707ba4ddc53e437f82562b2c3008af516a219345578a7b147e1254357899f1662181430392611d463a641bf499f8c022bd48198b07225227bc4f585e918063b3a2c5c03316a2075c59d86af0b4e430c01981e70f861d9471681d70e122d0c59d8acb16a2162c09587390c9a2abc53d8a3f092a1abc5548b311a2217849308ea313e227ac4fa8b8b1126300c4c3896103ea) (ReplayFast.packedGroup 6 0xcc3828c2d017a1c0c9758b4516821d3427b86af0c1e2f8456d9201168a2d044ed89d91856300c4178ab1109e3a9c42985cf15de1e2c89083dd1f752f863078b4516821abc1ae819d17c235944278b758b9e280432189c70a861f2a27bcb4516821d3435784f7103e0d1c5ba834d15b52dd63008b4516821abc0ce804d01fa03845f08b7513fa280461589c7105e1f2c2e785430c852dd65378aa30c3e169c899885116e60f740b68aef13020eec28b8c3116e92f86026819d01fa03843c58415033a013407f80fd01a2035482f93a503a23f5c62c8c330b9234fc9cb92b489ef2d145a0874d146629bc551861f0d5e169c4ed89e113b230ac4e38c0316f620bc4188d8b09ee1e6c4268e6913022b6c0b5907289ef04fc3e687cb10a20a0c3be84f717c139a61ae8b4516821d344ed8c2b10620e5c41785cf0d5e27844e38d8b0c0229bc551861f0b4e10543cd93b7130217240ac8c319a7e0cce176819d009a03fc21783f5017d02f6616803303ae4bac38187050d5e0ccc7348c31103e183c1a38b4f0f26193435780bc986330c45a74e698c0200cc1998b4f0f26193461681d725d61c0c38286af20d6207c1a380bd833a013407f80fd017a03841a68ae31cd227fc50089931126271c6a889df18f211cc0f68fd89cd32dcc2c98af7090a12040228e69229242be1019236a0d700cc1998b4f13c22e9c8a389de9fb30d740ce804d01fe12ec06a85430ac21f4c03882cf006930e617f8242866711643268c2d0066075c97587030e0a1abc61c90af103e0d1c307819d009a03fc07e80d901c20d3456f8fd920d6213c4c789ff13fa35441994fd98c1e038406c878b082a417c9d28fd903a234f47eb89ff273542be32689db13b2318c6018d51109e510c42983dd0f16242c9cd8fbb9ce226e4a014c39806611643268c2d03ae4bac38187050d5e18047dd881f068e0674026888f01fe0364070834d15be30e4835898f1aa242bc4ff89fd066734f4449911b01461a4c5a3833308e6242c46b84bb274a3f642be855b03a239b49c750af8c0229dc555861f0b4e214485783dd02da0fc41dd842f13020bcc1768517256a23c481e506b98062f344288335014530e622c86af103e0d1c026819d01fe0d3456f8601111e038406c8a7714762aac32685a70f1610543d287a71872059c82f93a51fb206840e889171fae30ac490905b15e6029c1fd8309074a343e6878972a0bf4aa44854fbb8066116451d8aab0c9a187c61681d70e061c1435785a713b627844ec8fbb18c62e9c6018b7b168e3544310906b20be2062839c34d1a0541ae4ec8c0327d9417e22c878b0f4a29dc555861f0b4e242c4c0815902d63f661ae819d009a223c07f80df274a07447eb8af32572461c61981ed27813f5e5e184e128213d0613781b8985b30b401981d71e2f3c3c9754eeb9dd628e2787ca3925c23bae97484591d57167c5974c2d8c1e00cc0eb92eb0d5e3aac7758b41166a2d1456d8c2d16013bae755803310de075c97587031dd61abc59e8aff15b248044ed8c2b1e1e33a2775ceab0d5e075c01987031e2e21bc7754f178b9e4bac78b8f3596aa207a78bc64d0c3e169c4ed89e113b230ac5d38c0328163c5c5a78ab30f26277c63c885127c2213a78bc45910662c141d58ade9e1f173c7754eab9d5600cc43781d70e061c146e490bf1dd616542c985f1256a3164256848103b6173432484e702e2452406f93969dd7512c3204eab806621bc0eb87030e0a39a42c990bf095a12042ca864902e2504453c4ea3a0aa2942734c1db03a24ad44788ba1280537262f685610c8136361e083f527590c4676e831110ed35e63b18cf09a73098c0ea91fc981319d46048c3a9a6306047874cd98aea2e02650c3010c9a071c1a5891d190f038c4ce4b87a33a0474554c2c3071d21f618188d48aab0bc43d78b86824f1d8451685551096172c663938d27420f5409345558ec2136c91445538ef20f4c42544d380323f5a268d1f307ea10d2071cc6318ce3bac4b9403586ba076c121403389a600cc37f8b1710fa1abc0eb80330dfe00d407184d30aaa2c5c59d8dc70aa62bd49ad8b1708b62d245a18aaf14f628fc42f881515c20c0c9aa89ff13fa264c449892109a22a046e4873908ee3ebc79a455380661bfc01a84d30aaa2c5c2a9935a8af723d480c45538aa600d2269c03309a615ea4fcc5a112ff2c446fa8b128af700cc37f844d0b42038c2bd86af00661bfc01a8b13102a25fc99a881e92ff1e7466c8ae68af700d401986ff0af61bfc97f855390be154c630884b23e225f62b2864082c3406468040e380661bfc0b08b1701c621f6307935a81c700cc37f8161006a2c5c2ce80e316610586019816109a71bfc269467da3e2212a0b0c03500661bfc0b092fe8af717bc97f4555962e17bc9ad44d198c625cc8358674887b040498343cd87320d5c20541f195d60c0c56b41618ec21bfc2f7885f03e2212c51681610b92051c038829117221f843d7864702de049a0b0c761133e4e7c1e482f504ce19f2071c5ef276e4484960403583ae1abc2d3803501c6058459d8eab16a1058601986ff006a038c0eb8160856704e452441619a6621f4226926f13fa4bfc973860f0f3a446a071c70f006a075c01986ff0d5e169c0718a3f14f62abc5a18b3b162e2d4432689f902c22b8415989fd109e)) (q (ReplayFast.packedGroup 6 0x4b1c88485cb08a20b3c1c382751cbd0b9e2f983d723e21cec578426b8d5e00cc0eb8703092a2f8404b8dc7047a10542d3861f04d62c0456d8b3f06ae1cec173426b83ae00cc381823b0d5e1c145f08097047a105402680bd21ba1cec5818add2396276c4f089d918c62e9c6018a991b1215848f88af0847700cc0eb87050e062f8404b823b04d50f5e7aa941920d6472a135ca390d5e08f40268f552832472c835873b16b908ee357803303ae1c0c24a8be1012e371c11e84150b4e187c11d873904d62c0456d8b3f06ae0b9e682881f20363ad44ed84f50a3a26a42a8871f12be2554840426b8e7200cc3578be1012e437411ecb41160a2b7c5a3835727d108ee05e85ef0066025c20a81d71b8e2f84357884b09ee08ec5808adb167e0d5c39d881f1d6a276c3008fec84771abc01981d70e0a1c0c5f0809709ee013486e873b16062b748e589db13c2318c5d3826a812f2f8405e81d700661c0c387823b16862d345838097072e0b9c5c9823c85cf1e4c3268ae114f628fc57a83e3060636244ff89fd121a224c46b892118f2277c221930d06f602e40d482ad110623f43e28c3a847b02248f885f309b633c48939109095a11444e84097806608ec5a68b430f2619345838be115c22abc53d80bd0d5e0b9c43a80970e722ddc09585f5047a2bd41818d8913fe264c46b8bc919b219c204bc033169a2d0c3c9864d160e2f845708a7b147e1c3c05e81d70e0a0224425897b0bea27a413b809721762bd491d83e307320c0c6c48d9113a227f444988d70156248463c89df08860dec0d482ad1d2d0b9e0198b4d16861e4c0eb87030e0a013405e86af0bde0b9c39c8b770ede0f5c57a8d89107f27fc50089931126271c82f43d7823a47e43088613266609b41c942e7817a17bc5a18be115c200cc5a681d70e0602244258c2d21764edc9dc9333257a2bd46c88993112609ae4ef8a9908e618dc2c9423b817a08ec4228033107e09ac11d839705ce075c3818705009a2f8405e86af0b4e35a488284db23e222a43c98d511fae38341eb814d02a238f2706c29b052e090a6a8c04d0d5e0d1c40f89db13c2318c5d38a98907f08ec05e884503ae00cc381826b04760e5c1738be1017a1abc2d38089185a47c441f88a9954629bc5808adb27962bbc1ab8303103e2f644ed89d90196319c4908c031b1222a4429483f9e6a27845d389df08e64b5a135c23b05ce2f8405e81d700661c0c3578b41160a2b7c3268357103e276c4ec8c4b18c6300c6a88eab04d620fc5bb8b9303322bcc322860127cd09ae5828c2d23e23644579423b85ce02f4019823b10ea212c39c8eab21ba28e211ec11d1c72467211dc2e717c202f40eb80330e061c14357823b047a38340cc826b0e723bac86e8b0115b64f2c577835707320c0c40f8bd913b603144908f3302ad43760eb80330e061c140268be10d5e3cd4835c7930d5e276c4f08c63138e2e9c82fc7cb0a862a627ddcc0326112a66357864d0f26354454c426b9c1a0664036804d0d5e022485d93b727723eec1358347103e27646258c0320be2c0456d8d9115dd417e3c98fd996e6317c572426b81fa03fc8a480cf274a09ac9914fbb80da2e1c1fe91d69c1b1abc5bb808921764edc6b484db00e24ee404b82a1049e099c1308fa32362346c1ab8fba847b075c0198705017a2f84173823b0e06013435782ff047a3f647064def8c9a1e4c5e4898f18c62f344e186931bde1f2a7ecc19901fe0514307914c9c1b06ec5bb8b851ad228848de84db0f161efc03892bd04ee073c0468b5522b602ac40f89db13c227646318c67138e2e9c60193af201a2dcc52b8aef159e19345e491d50cea115c6fb887e84771abc2d38aab14ee2d045828adf06ae207c4ed89d91896318c6338921180608ec706812b1dd62bcc1f183991b124f9c454cc4111513bae0358e698c1e47e2706cb0516ee35a46c884db15e601c41338097054108ee56f86af03760bfc11d8cfb17922bcc39c9115170a00848ce923b19e201c2173cbe1017a075c01987030e0a1abc4bd85f50bde3bac17383c9052e3f641a3881f13b2300c7348e0c9fb33aac026824303da3f644ff8893189631e440f8b0106ae2b6a7ecce691fae2c046c48aee9faf07b45aa8bfe9cd33f5c75542e79dd600cc05e85ef12f61dbc2fa81d70e061c140268be10d5e27a47558fd7012e48ec15082e704860d1c73442e78582084204bc76f012e0b9c8de87350a721efa7ebc78b1e4a1e4c7ac91bd15de0d5c1278fbb87320c0c8fa49e992f61dbc2f9934113d136461f1839906063642775c0bd0bde25ec3b785f517c2075c35782ff053646f439a878b0b820e4c5aa8e69903e27646018e0d96e634fe2cf8aea98630d8406a81991c7930b62b0912697c3205405e44f796822c145a3835127d10cce1ee8e0c817b075c1998033017a4b84975433383ae00cc9758eeb017b02f40eb80330e0a1c0c9758c2d166a2ce43c986af0666213c75a89ff1a7a312c9a386af24050cce59a8b390f261abc1998ad914d62a7c30f85a706ce067402680ff01fa4d1c06280e10602207c5ec89d9072e300c5bd8851226642741ee8981085e145c176914886671abc19989ff1a7a312c9014333966a2ce43c9885102da0f741ae8a6b153e187c2d3819d009a03f49ce80e122660eec1c789810666145c8a440bd83ae) (ReplayFast.packedGroup 6 0x306947881101822bbc5a293a316024f2c91a8adb060630ac21ec3491e7d0306408928f1046030457b8b09269a2b8c18183491e7e1724490843c8183204494788231fda17849f589f1132620a42ca8593056a172488185c51e66382c0608c5902ee113c29a841d00da050c273858b24ea1ce43f78aed1ab2130c0268ab8a52b19348184ce795f2339c581528f86d6219c930cfed1051208e93088670b9e204441182b51e66165471c85050bfe054c0a7927515ee2b949f583ab13e2243471e92fd187549d671e8376a4df1adc8895261a4c20ad44088fed1052173c8aac34724ce2bdc57293eb075627c4486836d22b6455418e526786da0dda930cfed247b0dac414523796522b5c5608b2d24531adc6505219a40648642ff52038a26480a90cc155029e10e2901c50b100547f63618ac2a3eb2b6439d8adca3ab2b6455b8ddd15a13fb6019880d1fd946ee5b4837715722b9486e93ff27a943761bb8aee81331cec04c505f85ba31b27f6d0dd1fda2b6c8dd90dd15de417c01985850e023cd2822c0c9208946ee86e8aef1fda00cc59583770e02167458849fb93f6431a0a5d149002a052a86ec033101e43728d6c1c117a5453622d8b14a1bb00cc86e87011e6532c665893f1205e116493b50dda0be3fb49ea930b214211649fd4cb188d240bc41790dd13e62ce45878b2919622cda8a3c2c70421449e3c98b4ea2471e4c59c511b8a261e22884c52d21cb14042b550dd88b22c545528b2ea187136c2f685c4a1434ff4579506b8366010a82fc0330df63cce7998594a0770ddc57590078b3a2b9a7f6c81100653f5e40883769ecb116c94f4f3598ca3cce2c98d551c713bae3ce8b129d2f0d2c5704e699eca46b271cc5c523761732706c1dd054102f606580bc9c13248c1be4df986120e6c89483df247937be56e8cfb160536c61a88b029b23051c0384bd388161034152815b17a513ee27d94409aa32b643268ada9a732c141cc8ade811f14f429c8451011d34de32b845e9a4f030469385cd0a0a1722692c4c519e319547044cd9951641ea623c17302fa03f21c2c38505bd26ce00a8017207626ca616c35d03a20cba5f0cb41166a4e8c6d84bd589b6499a5c9c2f3085d2e066e68b4295334e8c91a493196022bbc1cd8930944314142e649e9956e07dc56d49d5878634e24e9ce2d14592746184897293930d64525433b8d2e0cec46a498da0e22d2a498c30906f922a657f912915d912d625a93cd24ee41c43a19129237e2bf2422c19b0c8d20fe1b38436907b4cc441847038222311c17046f789c61bda27bcb191392430a11dc9d513a6263461b89d683af037c02040a3974e271c3cb80a3054e1f3205ec0c91701025e0ae818c8067075c0198703017a025c59d92e1166a2ce427b8b370c3e1e4c5358a9f0d5e169c11d8aff102a2b648e5835713c2276475a8ba71806301c81a852702da0f9c4c044f796722cd440a8ad90bde1e4c11d8aff239627646018d8915da13dc3b78e6889ef17bc0448c2d23e2475c85d93b9257a0ff21c2c95b12090b9e692903484d7252423d423d84ce445204bc0bd03ae00cc38187050d5e013404b8367047609ac5a18b4d0f260b9c5a4873b09ee18041c2823d206a2dcc1ee8af5078220f42e284c5220a3c344d5899311262a6241ec97b107a0bcc21844f78e76510c445943913fe07b4167883e870b13dc044803304d62d341738b490e762d0c3c981d70e0a1c0c05e809704760134357823d1bea18042e284c5220a3c3425d8385135513de019826b169a0b9c5a48b4303ae1c1438180bd012e0d9c2f9897b181e0bcc27b483f9326448c12144f781121cec02686af1bde06ec150824307af0b040db821085cf075c01987050e0602f404b823b06ce013427b81d700661c0c1358b4d16861c1405e809704760d9c0268be101120f5c173883f131e35a45e691051a6e277a41fc03303ae1c1438180bd17c2025c11d826b168602241eb890b169a1e4c0268d691442441426d8a9927162e9c9998a01257a2dcc57a43d792162d343c98367009a17cc4bd8c0f05e648ec49889d115ea037c07d8e0b186615b425d847316e62f544ef426b817a025c13583d689ef1db45bb85f509ed0f5e11d8a3885cf0f0460783d509b6172c9af8c5901f509ae01981d70e0a1c0c05e8be1012e09ac173823b009a167c3578b2d15ae1cec835920085cf075c01987050e0602f404b823b06ce013417383d70eda2ddc27bc19701fe03f40a28c330ada172c2e48cdf21410f5e173826b03ae00cc3828703017a025c11d804d17c21abc0448d69220a12ec23989df174e27841eb42e7817a17cc13581d700661c1438180bd012e08ec0268be10d5e0b9c1ebc81f0b3e0d3456b42e793b627846318ba713be2a642398df90ad909ae01980bd012e3aac11dc863033a401a04bc03304762d3404b8b490e762d0c20a81d70e061c14026823d269240d211ec6af107d08ee0198097082a2f84357823d04760e5c13582e716022cac56d8b3f06ae1cec40f901b1d6a2794314889128461032173c23b017a2114019826b10ea08ec35781d70e0a1c0c5f08097047a013405e82e716061cec1eb42e7809a1054357823d1eaa472c1ab89db13c227645ff8c63138e2e9c60181ed1b120b9c9f4804d15e247c44ef8473011210543dc86af1532150c88285570fa6)))) (q (q (q (ReplayFast.packedGroup 6 0x2f865f08b449fbb203c6584fcf9fba2d0456286d516211bbe99d86ee9f770f941808d0886cb20344398fbb101e11a44119261276e4ff41b249e98b9a45642e44365a4be20441b28fcf13d149867dd880d101e32c44398e5a9963371c9dc8cb1082a498297dc6190c364bea739d31d180d341e39d8ddc93d327a46838ca196022b4455d8ca11605341e1a4834f156d0d961a3836513d327a45808ad115762c0c7398ca093d30f942ca80d91a0e340c4f483429a0f105468351f5a3ea2b7a681c3491a054cee2ce93f516213eee40893ed101e4f9c415882327ca4fcc99d94032882180430c861b1f76005c39c9404a883165485f80e1229250ec9b985c50e561722a1dd0fb257a504614d81eaa81f4dcc2e485c50246138439590a4a7cb203c9f3882b10464cec9f25407853a07aa99dc80f26764f9a9f6d3e7105621cc72d93eca80b4b3c5d753f39372049461994050c364fcc00a5405824a30cc2ca8ba1269e395c9b992bd22914cee41584e326764dcc89085cb1e060474136873705960e34a00c29f07b54fce13692cf222a2ece14f8bb2a7db4f9c415880f10460db49f693e5a7ca4fcc39c937323564ff63008fbb9a223eec4f553f384de43c439884e11aaa1efc1658baf0b254fb6271933b26e644842e58cc71e06382c0cf80f90b2228449f4c51108e14f969f29402a7cf203c9f3880d28014f9e407836d101a21cc6f58b190b3a208a9f2c0df024a165c61984929fab3f5441953b7a5ee4eda9f0cb3515fe2b0c59e8b370d7a0b743c68de2a7734ee459c53db861a21fa9dccb3516522cf45879107166d4e6e04c8ac0a4bf2cd459c8ac30d7a4b426bcc26f2736497c3d6801702460e4c6bc90eea76f2d145848b3d010a2b329d7c0d101ba030a9d4c3971acd4e6e3d7826d24bd2f565ea807097671e2488d8bb2a677138c6b490bb27424cec881539780da01ac3c25141a1de01c408e914094831aec520538fa03a09ca9c6c8951136012c0e1822aa71704741ca52e986020d2497481f0a6f70c0446b5013a02635627a5cadb15b23d2c571537789c632a29b9d15122354dbe23984b8a6cf38c480e90cd01854d7e429884f07ba1e2c73841f186020f941a481f09f533ea493847d789c21f5c4e9535d8602455a5c3d2890eca38b48fc8e57170d2a969ae8aa4833f067c0a68b86a6bb1ce4944534f8122048c2e485cd0a0a395c8a885ff0726054c1bc933309ce007c139533389c609bc045533188720af42195323a6fe2bfa744c3091d114c2e12682490576084297ac86b05e21d7c3d787faa5df0da46f552e98022347a96dc3691051332e43286fb0ace332a96bc80d2799373e4008dcf0ff54b4e6458a7ca58f160c18f52bb802a006400b89caa573203457b52a985e607743cb52a78326191294fc46700e14a66295851d0fa139162b38e44a52f226c44f887711ba032418f832306aa07321f0c3e1260d32162b18c84a51f1d440e48bc886eb1cf41ba517ba2f607a293dc61f10b949e635e9298a3ff15c48ff4067860e019a5cccc9317313c6e8068f1a86f304941bc40118076004286ac09f21a927ee1a489fa9b1b0bb46c652758cc24a7a8bdc2ff22f5371635b8dc481471ac40514cd994363362903c09f240d413e014904e8d030fd4340521382ee4bba81ec019207945d60a992128e571cac8ba50db90d6436a5c7c26f171d26ce359862080f70c4c03d41fb8cb207ea31dc0191365155631d855483eb1adc0fa52538caa494a276c86b09d92f7e1818bde80cf15d403345ab90c616aa093c861024d00d61798034a4cf0c0c9b9515d8ace45722a9c8610aa53a6e2778e9aa1d30c4c93c44df812a137a840c4ef2101405614f90e88f2f0d9c80a4413813a027c20941fb8f2e07ec34a479f8f3e07fc9584a2d8ebe28b2060c80d018149865958b41167e48dc5884ef387c636247799306a46f1cec7bb5235a46e2caa8afc8031c9a15a2861c31f10fa24227f6c8c10221030640780c09fbb3f7436186bb15913f7658a86bd15793cd616587c09e670d944144ecf86da20a26a6c91b186a088a690c9cd13f906b69d08d4d0e6903067f680c1035a44742c98473167a2d1457b8fed1a4224c479a4d2196122d3c893936713bd24c64328fdd105106b60608fed223a030479992bb126228bc59a8b39153e2bfc1cd912326a24fbc8b88d890b9e17ac2f4873914e21cf43aa89fd22424edc86188a312424e2c4d985c911fa0a8c08081ac9a27116c690493181823ccc30f85a71a262d04580874d225227ac601891f27962d045518a6f261224c48058c411d9d344e2ca80d91e66116451d8a7715562c149d482b506120d24689515590222b7a88ec86924793cce79980c11fda3f7479a50419a7a3efa7eec8650ace307c32080f322bd3cce060886524c137364398828904749ec59940c18182204495f8fed1e660d8e0269103223a130a060c823251e03048aa8fdd16662bac57e839b24ce2bf41b18ac11b9a410448b5155868e2d149d193cb246a30ac1b2915b1e7d3f76060928f1fba2cf4584915506da4ada8aac64d15ee0d8c56686b71b9a07dc48d8ba7280d3f76060928f06ca17849f589f11a7a0d1c2ca80d922aa3c2456741f191ae3efa060d28f01822ccc5158a6715362bac57e83e310222b5c0f8859506920364689cfbf1a7a344a3f7cfdd1f7d) (ReplayFast.packedGroup 6 0xad4408880f22c248d423483630bc250bc4174365801e203411d81630296206c2c9859522c203844078473090a120469391491b8e11a4a0183f504d20e341cb83bb077a07ac15a92c303da0d8c418841513e2264c449869b166a2d045628f31167d0d8e5a291df159a48a45a5400f847620340b183710296013c00786010c32186c1b188671022203c0cf87d7041a0d9400e8f0307ea0bc437782cd1b9e209434091f3077e0e1c26b80d701f6172c2c892648ddf1e2c16286ef07190d9624986f706c91f5e1b8819f06c6005c1fa82f104d20e341cb83bd03d64b0c73681ed1b9e1abc6e3933b250e27c44f5899318064a7422d897e8def037c2cb46ef872e41744274365939626944e789bb0d864a321b1cfcf288627fc44986ef2621003e4068163029646ac8a88811101e07ac007836307ea083c0dc838925450d8e007801f0476203c1b88163101a20440cf82b502960d8c43391ab255a04742c985ff08e6124c29e852f09d6144c28b87f90d5e48d41b28b35167e2c448df8b5f1ec90d9691a83650dee0ecc1d883f307e210ac38591bf1aea301a385ca3714e62a9c5c6442b945e29ac54f8b8c801f20348d591510476052c21583f707ea4294139800f1bd21072007c125001e4452215c23b101e058c4088371101a067c0a5836310ce46ac8a892a5096a4ab420e811d0b2617fc239848b00320bc490186af104a1a041cb842a8def39cc2c5c59d162510ae1b28b35167e344c58843659b8e4cec4f888930d2e301c0fb8ac686c7203411d8fdc85df144c3c2423b829608ec8b0823b101a058c0a583630c32186c1778811101e40f41fa826d21c216347ef806f09b607ac39a92c30a22242c72f43638b261654242848106c609bc92e8811101e40f41fa943b21c237540f58e6c86c710749d289b907ea0de211dc80d02960d8c11d86190c363b241778e5f002e0fd493942ef8c3618644dc83f5002908ee177823b003e1f5c960423b84761d8c2c9899f00890d8e406880f0296162c4068364847708ec8d541639022052c4068369101e0d8c30c861b08561c2c3808163207a0fd4176804d0f2e092c17f81b30ded1c2e6408cb08def47241c6442b86c6186c30c880f029620341b486f71bd6058c81e83f504da0e341ca842b1c16458a37bc363101e052c4068c810b17186c30c8601104640f451283f521c21c2c5d74363901e052c406836906c646ac2c586f686c7203c0a5880d06d21c040b183628b17052c40683692356162c1b2c80f02960d94a07826f21e225d439884e107ea1efa512c823207a0fd413689b92806138c5c287370e171ce43c5870b168a4e8c6b2470b9fd22cf45a78b190c9a3dda37bccb10b17219c17c86fd243112d604980910246022c65482730a0a11aa1b2d103029646ac9b990bb28060bbe4dc812507ee0fd461990a4847717fc08e870b0b99052e0a5880d056a2044407823b256e0ddc5b490dd15ca19348dd423b829603043008811101a456c40782b50c3618641b2881b06da08ec6e3858b096a0bbc512458b9ffe27aa177d34d16124bdc83e8a3506923424177858a8477456c2d3870f04762a645a2423b847627f4626458b83da467a11dcc2b124249c49f587390b9e4f342c586f707d64cb411d824f23ce1cc254cd1df269a2bdc5848c4d0c9a0e641a48e8913fe27f45028575121a24844488f131b7202ec98391ad06f5289654c8b4493af17849f5414b86ca052c40682b51022203c552860113ae4edc91a823f191615b24ebc61b0c321804764870f06e21f0c8ce8a251cb217848b78ce715762bfc4eb8301038e0d2c32686b726be038c4fe4a2596120d245124aa5901a203c40882b5154a052c1b28b870b264edc91a84730ada27c4449913b16022aec58181f7189d44ee6e391baa0bb322c99d456d8bc215b2554caa907253b262718f030f5e4172673c9b9002a0f74136885327524452512cb4514862b8c5848acd15664a2c59e830103ee117468f891718c6319c6ac821b144a3b22552c14b06ca206c40682b51022203c67391590c02186430d8371033e3964552919c9f53200c3fc82bf05f5396657e8ac122762b5a0cfcb3d1632116c945414b86ca3ea49f286190c3620441b6804d02960bbc0cf919f1cb203fc16080df24d2035a9f2c80d102242fc2c9859506da4d3c24080df2292397c1778203233d4ee63a18adc970f2e1c85f8595269e45227d4c8111f514cee4198831131a1d0c93b4fa9901e0d94406881b1f520ad4673cdc719ce2c048dd8b4499cf371c51a91bb19ce2bf28ddc30107560f941a48f3f1856319c4b992c7106528d652191df16122c645598a7f25ee2d2c35a83e506020d246848f3f01c625cc0fe8c6318ce072476e8d0d146915b637a91bf0ada2bfa7d4c6fd101a206c15a91590c02186430d919d06da3ea28cecb01168a4e8c8b74fa9a33a2a9457e84d307ca4a2439c8fa8954b17848b78af915fe2a9468d516fa2de33a28ced1df16122c6483e864d0d6a116c939826d05de4a246388e2d048a46740dd8397181145665c387d7269e4292673caff0bc2339a2b6c82f19d21bd43a18ad8847f08fca11885289ef130425f85090ad90d9627b8365101e20448dd44f7a2b213da930c33f1e124de292fc57f063d456672d880d10e513de4068365018218044078823261227f4615859d09ed)) (q (ReplayFast.packedGroup 6 0x48c2e483930b9e0e5c5c8829b0f1606e4102814a8a6b0d9429a829d286908f60078dfb0dd21b7437586af00ce203439692e5102215ac0358b87047a035c52a8e55244225fa11ecba1047a005480a90b29cab29543c587b71f4641f468d80191f2e18ec507802094ab29542718a50970f20345c38173104219226fdc067101a003c39692e51bf62e1c0be8c649bf7328495285351b921dac27180190f6e29420a5c0a923be2d3c5668b09265e0c041a4905e811b04940a58ba080cf003c04686e3199e019a6e7c6a10ff935ee0368e5487132bf48638ad680cf02344068067001e1b8c1c44b8589c22e12046c08d1a53242c0074b858f6a2f0a510c2630725052e5108d7a811b019c046814b07ee0fd400b414b901a003c5c286dd0dd602346e7801f001e20440a5943503d601bc8a88d289b9f003c5c286dd0dd60234406800f1022052c00b9435280e42ca5c2c067101a003c1c4cca107ee052e408934e811b019c007808d07ee0fd4650838926290236007814b0712019c5d7808d02460494638847fa4661ab2046c00f00ce052c1c48baf0b9a172428284e7089e023423f4389801e1b7440680671b9e04941c4841d22424dcc5c24dcf801e1b7440680670b9a172428284e326e617fc967815306f210720a5c80d00ce003c65088110295328611d8c71176e1a925d7c2cb0f7919ee3c7873b0c9e12d638f867b10a1023616386ac80cf003c03386e3199e02346fd8867101a4a9400786e3175e37246509151096a08ec00c848305e21ecc6e7408d801e1b8c0468dfb99ae4c7c00b408d901a4a9400786e3175e3724650808d089e32a42e687b3023a1a942ff82bb0a26142c3fe4dc9808601143544ca18b8a1724091823b089e01125d7d2a50a6a1eac7168a55023a3052046c80d22a2003c37186a90d461ecc7ef82730246204472b839080cf003c485800f011a2034408880f175e11a465081a1056a4ab40808123262a50d41518269041206ec1c68397077a07ac8bd8be50f1640bc99d859513e227cc4f589f701b2264c4d68c0300ce162c6e484c50b8a173c96a864f0cee00ac22d8457161a297c549887f1c42359430288aa9b932ef496a4cb18b3a2c3a2c5c58b16593286007880d254a24c25d7d2a5001e2ebc9b985c522421c9c738841c96cf12345b3408d801e242c007880d254a203c881808d26e62ebc6508811269e395c895931499434544a14923308a214142ff8f7f21892ebe95283652166287600c801708390236046890b8922164a046cba10b922044406811d0246242c98a808d071a398ca1a8931a466164a485c5c9023a048c2e28ba12242136c20e91d70e57398ca1a46f79e4e2c4a33fc30115b114d695283652166006400b80450a69163635486a305921ef229ece710f6e005a29ad22f274d11fe3de8a1c84eb1a9410481b724da473a11dc6a91fbe1a8a0cfc5390a6a1a8a060c6a50a7a1aa2007c00f033e183c060419f901e2044406800f0c1e164c2ca858d033e21a411d90bf22c237248a483f508fd08ee30785950b1a46ac6aa85ed256a47cc84b838d07ea42940ce852f0c91067e007860f101e067c11d86fb126108ee007860f033e42fc2ca858d2292164c240880f10220ad4406823b07ba496c82a82bd04ea2ebc380836d1ff509d639692e52682294403594010e5508ee30785950b1a4524952890b083a1ee46e38269071a09d41cb820304764edc8dd8cb08b1b048c0be92ac833f003c307859308e616541b8880f10220ad440691ab1aaa173c2f685f1256a173484b81230dee35d433f8a99033e4b442c683ab19411bde2e681230dee3a8c485458d9532371c41989f11326224c2c68f65162237a4349458d9b8e2cd4949869288ff47cc95692a50b1a0e34091811d0f721dfc23f458d8e5a16326f4ceeb162135d643286fd1d9d1cae3958aa892171cb495692a5023a475c48594011cc643eca01472d80de17b48fc467fa49e38b4399427584ea0e341ca82970cfd1bde2348d750dee1cb26bad2f716322d146558b3c88ff0bfc03893432522500c23f903c939f41544e783fc89ef13dc6584d278caa1c82689c6bd1a69339e59e8b4f16122b3404c8b4a8e5b4a0c4fe8c2b0e592ebe2348415175e21444fe8a011856271c41892d919620eac8ea8ade99634dfc5804baf968a2cf45a78b0915c6404c5664bad86023a1a23fc55b08fe47ac9954b878c260d925b4d38b1cc52a665d68a99161d2a9670a8774953347f459a4a659bf6214a232d2a107ca119251ac78b0151289614e81e8939f0af440048f18ebe4a22046cba104d2097c478808c93972bb45778af308b22bda4ddc73d28712696133902d0e69267e4848c3a92ff0dac90449758ea6152c624490b89c6448495a901526491bdea1191c707ca1bda3ebd32316011bde22c8afe8ddf285420644f7882a317a1c3c30106923f521b2c36302464a94a0d808a86c702440499376847711a49f08b388297024c9a7400f8296003c0608619047645844078811101a180440d92bf0e020d8c5f08c8b27310d8e95f8823278e27fc4fe889318560d8c8ef8b4f13be013423984f686c717848508a65271108ee408800f029608ec640903a8477203c15a880d001e030430088231f5a178411d8be11aee428211dd3c913d5058e1648736801f052c40d8163101a08ec00783650c02) (ReplayFast.packedGroup 6 0x37c23f51038b2a038400a50fb989a322c9f550df87560b74843840a9f570eac1f28ce91f7e3eac4fb4daf87ca36ba0afc59f1f2d05760af815d067d437640a8ade96ab205c5aa48e18aa2072c470896294d31d9453487faa18b0a6414f8434a177205c54350a582224eca84bc24f1a4d423647e82589f97056c0968fcaa0fb1d243a5889ea0bf1d4c846416191f225640b0505d85ba07cc7e58410932b265419e50498aa240f616f890712c520fe0c8883e943b243461d4015802a287281dc111034a0e02809cd4b15713ffe0db820a9ff71e5c0d982109fd30d3456f4fdf82220e02666d06f19991d0616d87410f993f763a082d90f993f3e36886d31579372610280c094eb06bc5a68dc9167106be53a81af15952e1e5c28b4d16721b2c58a4b85970e2e1458b4fa3962e116c59d4b6b96d62ca25c3c6c5170d3e5e59586b9165d3dfe37585349eef2ae497e9048829b10c421b91f323f60a7c0a683d89ecb2cac35f8b0c9e072ecc58886cb16693bae7988afe9c93081c7244ea38c9e21f2410c6ed1041398e3f882b90e6139668f1881e848f01341234e558dca00ca700ca8720062a0a6e4c6cd159136ce566874d159135ee8748b5515c1359e0ee82449a470d9c7004d1b84b21c8a606cc0d103d3456146842e99f32d3c56f83a115e5335e5a5864f1679331e17a81db0499325e52a8ae297671acc35f8b0e93d31ae44f44b9988664efc21b49e98da22c42090c12113d12e1e3688b0e970b1b1c59d42a1969e1b1459e422d85e610bc11682a096d32d3c5668d35161122a62348c2b13522da49768dd1177a22a25b4cb4f16963c3459e4b679856248452a8b6f247e2b9252acaf7260e2c2200ccb67003128460c88db2941f15a43fe49dd96922cec3a18b5093731b2c3668abc92ff081c92249319c72139c4f4806d18b1208610386a68e570624206463b87560e1a2e1c6c919c9162e0a5819f0b9914d63db90de89af067c227823a89a71edc39b44ab9cf22bca13ac64f246d019e69e8d028043019c30d8020824b024450c4021801e019c01086e3029604940b9ccd7002d049600780210dc6019c0a5823b091e328413a402180ce186c010408d9ace213a044c50f08e10086044880d00ce003c04686dd176600845c280168043003c0338089101a183c04686dd17661ba4357812509a633e483e8019002a4aec3c585e10c7600842a78c48824b203436e8bb30dd6082ca1b408d8296328411d848f1372397c4078bb3002d0226406800f02e61b74375808d00ce20440448821104a186498a943528221a02044c00f102205cc36e877f011211a437486eb011a019c3008931205e12aca1481250c324c545548397267627ac5cc8c030b16213c697914d1e4112ae00e8b67003248cc1fa8c8d08a2170c26b846a82e7003c033814b19424c5437b872d047602344088173003e50d41048395071a203c2df85c323e61dfca088369049612ac236860f0ade14520b9c00f00ce052c65093150dee325c72c408d80ce003c04686e3101a052c0b9801f19ae005c3098123030238c4a0d88111cae35ec6914173801e019c04686e30296203440881730f563bdc29e9263023a14d43098e548d3b0f945844535994225fc8e74173801e019c0468173012229520b9c6e3029632840b982759b92005437b8c9682e71b8c0a5801d1cb1052e29d853f0d450236406814b00ce180400788110d3a203c13a86af0dd61ba404681230302506c0b9408d801e019c0a588110d3a203c13a86e90dd61abc15a8601002e2ecc04642758a6a0244091818128361ef413a45359942005ca1a826917662da429a469d801e20440a58067170e1abc37586dd13ba1cac5d98a0f0246345404584e3198e4dcc39780890d3a2842507c0150032283a4eec00f170e1b7437586af1022052c033872b13ba2ece85987b704da1cdc2e18bb31551277630989dd002a283e68d8fa319f241f47cb80210f1618ec507472b80ce003c5c386e90dba1bac35788110c0205ce0b9872b25da4b640468adf15ba2b4455b83e5013102360b9872b25da4b6404692109cb348cc11d4b878296003c5c38e59047632844dc92329cb32e1c498800f1022019c0918e55830234546e484e3198e37ee72b838e9a2b05fc0c0936699cf20bc419874d25b12e1e0a5800f0b1a2e1c04886f71942325c9194b87801e052c033931514ab048c0c08a19a71e0e524bfc7b704da1cdc64b84e3008924c630780668e5b0afc15d86a48e5728644f546f785820b14352414b8c32019a046c46913fa3454615845b16de2be2033c00f1216019c007814b0dc61bdc046801f19ae005c09189e8811b003c0a58067011a1bde3d592e50a7b099c3b287308a6b06cc0da86a5175e0e320a5c535003e019c406814b001e2044407846913d2048c00b943504d206ec29e86af0dd61ba4410882503d601bc14d856b071a1a048bb83dd0b9e339c41789f113d6264c60188511e42444c37b453d803e27a4091801704d250d44078811101a32841c6853d053621a496d81ea8a7b007c6bd84e70b8a17342f881230e5514d60a5800f011b0234498423d962a1e3c589417396120f94673414b80ce003c11e814b0dd2203429a92e51042470c0b98017286a0a74859453586ca14f20a5c23d04de019c406800f10364b94408806b056a14d41ee8ca107ee))) (q (q (ReplayFast.packedGroup 6 0x3af263fcc7f16a100be30b802e8413082473686a4a3c3123c8d7c5930c2a379e2cb91e10b251ca636f848d829608ea196d315163909069198491002e0eec1fb811f071d08de28391a925dd08be30192d283bf433c517404386ba08bc068804303be397c10281d103721ca4352849123ee03840c8859501fa0604120932e83bf123c021c22f01a200d440a81df205a4fa411b87b50d5a08146f38042846f0d7419686a30d5a081c11b932b188e005a196c22f006a20540ef902d27d21c9c39480d1065a114472f8205037108e61fb838c845f0d7419782390322123411784d38f6a1edc00b448d847206440ce835d102a077c8a6850723821244616835d002e134c1768f7f10da10c211cc35d102a077c8a6850d0a0e0cbc81691c1223600d49f4848d047203fa246c35d065e30b421c842f091a204499e84d30f6a21b4117853b0c8508be351822f0d59134e8d784d3002d4cf60bc93ae891b0d742178c2d1cbe114424691af0e6e2edc0be80f8a35f46bc16183cf87ee005a0efc06d00d60f3c06a81df0f11023e91986a3011e1632997c42f01de090a995c2070466284400b532380e217ec179837ea63f1a9406087bca62b1b1459153118f1e2d3297cc6e705f20912977c7270d454b8e3d587630ffa4b76280872ea5b71d8c2b287f8a5b347cc1fb8434a5ab067469152c38f661ec400b52bf83ee374a95dc863181e10ca95bcc3309c218642e281490f6a391c50489d316ee446a95ac08d16a14ab658e86c9157d4a9659e86c915994a8e5a0936b1591392e3c58e4aa53b1acc83c4e9186160c3443f84cb1d2147fe02691fea52315c48ab4045890201125d4c91d175248da946c7170b654a2e01c803b13d90ade42782b710a54a1e37186eb0b0930f61b38c3ca4e723dc43d810d276549c64348828a4db27c43c04ff795f63fdc55f5269812a0ff28a5d14b0d294996601893d212149463a68dfea49f1b349b452478bd21d24417508f86420c7409d828b211d48de1a981f71d5148d60fb921f99221e942938698a43316e4279882ea4230d5c7df4d6989b61db42f981271ad148261c183fb04fa096a8ffc5670dfe13026f2c2f90dfe37928fec60114f910761f28349060210728f5c1c7200945de0e381f70c9a088c07188eca0471bec8114017802e4be2860c06b04ce46f206fd0c1109d0116026836101c2037c8bb80448083038406f8173008147862c8817f0475473e24486e92373164c0a5823b02fe165a800c35505ba071c1f28cad060235144ff8c6d03de264c48688d7074e0ea476b83210ca240028ced1b90d5145ee65f8f5301c2487a8a4c86925dd30be617881ea04b002405791ff17ce148c2674b5f905e2d7c7835005a00a40928a2c603164d43366019138a0d70e4c1c6817920a940761ee838d1ff70fac9bc4f17963a2c9c3a18b209ca72c6422d8b3c9c0f0f9457d4cc18bae2c221e2c72d19810e2e1e2838a9b9f449c4274cf583ee11dc3ca8698998b4074866838e91d720bc41984f302624782447ccad07ca019c4ff483f95e62bb44ef8aee8fdf2b5c57e83e51a05021e3a780868fcb071c364874d2009150623a847716c908565e487cd11d60a0410a93aa89d3451459385d1166512f632e8972883b0eac3f7424b833e139a0b1cd5b02c508b6954929e83d3092c12482f303d10376026836722f60be4928879719ea064406e829d051e0a6c623822c81bb013401a82f906ce49443cb820501ba06448bd807103d21074835848308c612f4274883f087205f40a880f489d31f94924441d86ce033c70340dd80da01bc2b181e908ce1dd46e784bc81170d9c0268ffb049500d601a8367009a03ec69180d103220374274808b0b32120420e44e981ba00d466240dd902a00d4026888f01ba39dc37c86ff0dda1c0478b40dd806a348c0c8804d06ce03ec068808b267a00d42cb408b83a242bc00b4035902a467427480e101be022c06e8701006647ac0948367009a150417682c7048600d40e880710082118426c93528a8345241ff848507760e4c133826f00e201042308e5289d3467406e870101161be407080df0dfe0d9c026877f09d201048e781d125c64b7466f90af22924bac3dc85410c2a3c3a274d1eb0116037438080330df2013400f848109d212ec23091fb00e2076c01a9167042147ae1b380d5237f065c71e44e9a5c61144280852d09d1467607080df06ce01348df91cf090212ec925919ca3cf2d345a18b89169146761b3919d1c7a065c8a6519d86ce0354072919ca39f01040e890af2292121425d8531217d46fe04580dd0e021bfc37c91bf033a3c5a8dfc0dd0df24b74380808b01c21bfc1b3804d1c7a03548ce8461274a0744857914925d63c3c30a856109764566661864281bb038406e9159237e12148a451bfa2b20bb43cb81d101be12042c8841c81bb022c1b3804d01aa03948bb93a501ba120425f5177803e074440b8cbd002e121482940dda74a11848fd807105e645da045c367009a1bb48bd808b2292121c260853318e9022e3768367009a3edc06e817d0322022c71e848301aa130425f8509233b47ec5c98070a2f7081c176824aa2ef45bc108824aa2df025404882ed049631c4217515986ce013471e84c1097e065c284914da3f6491c0384e0781ba0644703512b8a6614fc324511585f60ae415e838c88ff) (ReplayFast.packedGroup 6 0x3e4e1ee84329e7b0ad45704e03a0160b4c701411b8236397a725c1d327290a66402882f0b0219c20a7c513086610c40a7829900e129269169248870f20347258387162a1674597911d1491392e52486af10222b7c1808e4b07ba25441c38b411f262cbc4078f3c9f270dac5a78951001e2c8c2b88b4110d20674219880f072e2ce494a87809c972d3c4a8800f164615c41c38b151682204456f8301101e2ce432688d711aa25cc4f8898f1e7e1e0418b8bca94930ad45828951001e2c8c5a785d70ae22d045558a77147633a44f88d3d25d123462e992ee870f2544725838712a22d0446882b492071adc0fb88ed122e26744fe8223213a07d490f920691a30c041898495155628ec407880d16722d3c32685710bae25cc46b915711da27f44bb89f10eae1d643c0875d27120e5c44f889900962344564914921222cba468c1f706961adc807463f8c7e2cba1c3c80f056a40e44a88b4116721934468904116463e4c1098b0514ee28ec1d58301069233a41c38c8913e227dc06281c90382235c44891631da206144818a48a0832544007503992a2392c2eb88d099f30d3c67c502fa082431a6b9c34f060235ca7c9cac911a22c144a88b41155629dc51d880f16721adc4088adf07560d540e38f95001e2c8c2b887810bae27c4644890d1a32438c1838f2da0720c92725c00f164537362c282b49ae7071c694499f8602071c46a899e9a1f0c040e38f2c99f30eac1808d7292a3473c4088adf1b9a33e4564834b101a4f544a883dd1a1d3226644831c9a1f2d3c564834b009e0dac1808b1500422c8c2eb859d165e21a40ce8f29086603141cb8fd499f31bac31f911d165d25464078b39101a2d3c56f8301162a3cfc68783b319f230ac4a88967155629dc51d802108b62c8c2eb8571221a163c4b987572089343e615895118ce2aac53b8a3b063a20c4419831f038213fc865813d1a1d38d676e89729b9b2b7c1808aab14ee28ec58291c70692203c59c880d169e3efc1d58f3f121a30ac41890cb237534a67df83ab1c692d9e37484891c9631d2498c181194118fe189836d101e2ce42c58b230c0617442b8932b0e0201349208b41060219345f489731d1224fc5a389fd15e625049af909123924c2a2c5c80f08db003c454808f256e3dfc00b41219f2619e205fc6eb2481023e007846d1c92008400786eb06da023c4548017017e333c09040bf8dd60db47678611033e162c2e28e39017e18fc07c446d801e1e2c23692c311530384853446d811e0db400786eb004204847678ffb101a11a415a8fd913fa22a45b384c50202173431a85ca824320346e6408f801e1bac010880d223a0ad46408469248240bc047878b024218042c985951a52123c4984121a78a35944fe93cd18562ac2047c00f0dd649046408f810d4a11b410282070242023a920d24118e9048600d8121002e485c0a585928243186c00e80930241512e4c78c031d7d3e0624786a2841f0b1c1074f3d8d12167499e4b5f8daa116c5af421787ca0b741a583010756410c7c08c6d13f6310442889370076085c477890d1a7a203c801831f213a3cf2a24c3011f570d547d54c6d86020f9463647e586aa2dc41d587e513e12d7e3a68b5ea88f0bdc1488d30a883024c0ca8617238550ee3eb8b08a85f0b2c00b542996522cb439d8b2ea77f2b7c9df8ad8a81f08145f249d79612275c57e51ef899247baa03c303127d50161f5901ea80717dc607540187be407a9fec571163d4fd62b88b1ca7e715c455f455380de01ac2fd8552a7db0bdc8af53e9812602443e053e795f60f8c57440c38186397a9f2c149071d4f865968b1b1cba2c32980c3eb26014f2616482bb0ff54906374922589122db429f8de69a6b1b2439d8d35138a312c031924115c22b3c912802115a94896920809907ce0fa45298a870d921cec69a89c313522f0478684c916c623dc91281c5037e09629dfc87915a5256e291825911fa256c041860b1d354896327873b24494ede0ce886b08714ebe56387431585375628990151ba9454e6ec83d322a546768ce86a2924f0e0c49385b8a753218c42550eba1d616d29d3d0eb0b65034e0698e5ea74b10cc21c82bd05f94e8e1278732924f250449350a98f5a1ebc00b4f8ba1520c8485a8325060e0ea481b4bf59f1620ba3cac6b10f2a2fd43e5539f8c9a194c1004ded90a202a44fe85d718562c8c6f68b1ca4d3024c9344cb3869632ca22ac87b08aa2e2a9c7c6ff048d32ce1808d5919662e6a80fc309203e39e29c5c7310a721cd26b6c7b51ad94dfe39887370a0e13929bccbad19594dde0c08016a6d70b743648222a6cf193422b845d0056224c2b88c790f26277c46b940b109e06ac4fe8a01128626a44e38be70b66403405b852110fe23e44ac84cf0e7650e45e08ce117894d3e0d586b10c9a17542ec8215206e4d3c33a42158d624a3c3a88214a69f06ac18093aa931320142b88b1b16462c9c585898916394d062ce8b0aa67b2c5458c8b0f08b22c42999c99312d2235c5e5932f862a163a995c59d16294c561c9838d02f20ff2977c6031ac937561c78dd5029201c2919d1f3071d44861e0838c9b9f44845d0cba11cbd33166e78b44945b382c66248f184de0e4a1bcca2d0ebe23c429e872f0e62005c931933317424e7c0a983789d7b1e9c1f68850908b21ac4224e6d8cae)) (q (ReplayFast.packedGroup 6 0x142c2b453899b4a005a020c48f09220102990d2c30ff9474e8e98b28a5fb428459b87590e1542863a587430855047e85093af023e0d4c4ee52ef8b4246aa8e9c743165946c63a18759154e26cc59f411f823e42849d7834b20f146ae5898743161d428656690a106962b8a850cacd06a6424e40889dca0f34ee456c501385ee01c279dc9ff13fa224c6258c2b262e207c4ee882e9c3b38740bb801a9c3b4f440bb81289ab70bd48bc4cf99136021c0e48678992332443d2909299b32a2c52b816898332b9c03385a115e900460338af500224c825fbc5ef0c1e46aa420c34d0602427241fc7a517ed18be180834d0766387461745298f56123677f8a691ab5100e37382f921f21ff44358fb482d30f94908401180222bbc033848d15e9004600886af00ce2bd40b48cf9103d05a603380110d1200cc57489db02d22b3c40a8af7102e2bb461585d7105e453c37f8ab91b562bc439c86af0c9a15c44f08ba712862bd467c81f71a96374c3c584730e5e13146f885b282d305a455c89d9180627845d380110dfe2bcc37c8689107e1e4c2398df1109d06be305862e82d30044357806715ea0d6440f89d916f6300c4f08ba7138e276c615821306261a240198ae922b607dc5cd89ed02d2100c5798705035e4bbc420440380ce2bd41ac86af103e27645bd831322b62e6c0fb89ed02d227845d38c3513b6319c631821314ae1f0c3788aed25fa19348e98bff1ba60c7479d82230a52100c90345ab98321fe2008c06715ea34fc82c8aef00ce2bd450d8a8b14ae33e42d58ae51ff60044576864d0d6633244ed89d918c630ac6018b7b189a18042c9859508e603646e9926120e607dc0fe915b061a205457b90b11d9a416c81b93ab0ce900465728a1b1516205c4098acf15ee509400891ba8b5733e482c8aef00ce2bd420085ab102e204c567915b15ee33646159013103e27844ec89c7174e300c5bd909d108221ac83c48418eba2bbc50d8a8b14ae2bcc9e3879322663fac82f8851171621046ca921f0fa607dc44e507999f2416457785ab10262bdc0338af5102e456c66c8c2b2026207c4ec8c031706180430a86171bea46c497a8af0a027019c57a86b90d822bcc55c886b0ace0be440187390eea20bc0cd85cf21a1336667c806715ea276c79f881f27120f743608af315722f260ce886b187916ae67c905915de019c57a8aed0c9a1acc5e4915b19b22bdc2d58ae90ae241e266ccbc900ce20ac40c4bc9a0b22bbc0338af515da1acc326840119f20c4c40a8af72142207c435856713b627846318c2b20b62e9c5e487390ff2200c3c582f920252f260338af50d662f244178831050e17ac66c52ef902e204c5678af725730eac3c04cf980ce2bd41a88cf915c948960338d3f15e941669128c74a00f12248d74cf980ce2bd41a692ef223119a6334905880cf401c9ea86e915ce1bac55c86dd15da33e4579806710222b3c5af81aea00f0ad495c8cf915e6203c576900715ca2dc46158ae506920c047fd8f3ea00f4f5488e8aeb239e401a67cc80f285e513c9ea86e315da2b944068af700ce33e455c8d7515d64904803544fa7aa4f5e37192d790ce48f2033c0670c3e4b5a033c811159e2bac2e78a1b1516295c4068af70bae2ba463280d927ae2b947fd834900ce3efa9ebc60f10d24f5c322543189124e029eac80f27a9509650d8a8b14ae2b947fd902ea7ab003c574857115de2bb49ea9424a85f2044567542595ca2bbc3268a1b1516295c4068af7102207c456753d595d215c4576864d27aa2b9c35a880d15ee4284640881125fa2f2c4c7915b11a94f568b090a125714f360e08f77092d4f163c98c5ea72b14ac15588a6838b1b1c3a881c51e4d4e265ad848d15dd3e0e698942f086912365b68d3f09124adc3948aed0c2a005c3008f8315e212348bd8af29f073e0c3c587b315e61b1475a8daf069a446457292ef806a2b3a7c1c48910422ae488c86cd22f650c4579448d9a7e4adc2448a1b1516295c5b686010c2a123400b86af0dda0a8c3db8e6b0d5a44640f685971d6a207c06c81d70f32276c4ec843b18062dec429834107e63e0c45552b78c2e03846294b8d8f9a1f4436885509367416c4d98b8ca52b1d441d381c91ff22de2947c79b245b0f9c42840df8c02164406f504b860e03241904f77900a202407141af95ee20545678301101a2bd41ac8213102606bc97e8aed14362a2c52b8a4d245a276c4f08c6318ce30d476b8321027603247bb8b791e0e3c9c329904b206e0a0c9c64f7795ee2054567821310264bf44068af506b20c0452689db18ce0c8406481af245a04ec5768c631dae278461a8a1b1516295c8478751010e3ddc82581ef206e19d2916c813102a4bf46ed8ace91d323a410044559e9219cc33881c108a9458e5588e8b9d164cb2089c113018541761a7905c842b017410a502f869240ba636c34918d91e563268794a1bf0d5486f514b8c9a452a5d4c6c11751398e15f8e62824b035c0924e5f8d624a3a08fc3130569046608c8e5e8227044c72f40d7823e397a067c0cf1cbd03460688e5e815702ac72f401d803a035a094c01d0251006e00d8128a24f175c55f4cc199822bea865c1850c85429e5ad881f0d822b22848d127284941162ad8485097133168a28cc4a0832b542c28ae89da7066c76950398ae22bea807c26d0599) (ReplayFast.packedGroup 6 0x16745e7509396461e3c5904827901a105436e90930dd600840338811104d424e20a86dd0dd6424c8668b4b16422d1c59b8ac71626204456e85d716bd4336a1384150dba11a437586af1e421e3c5648b23219a2e744f9910ca19b4da48aa50938dd21052845cb0114de2a8c51994231ae541e63d58730a0870254a064ff98f1e3c327f2c3b11fca3fe27e6c1af114e42247574f51899e16ca79ac7990c123ad2745ccbf09123f1c36f80e10b2614fc9174e7588b21f945624e41a4fa378a413c585104d389618083e51f9a2dba65ec5dd113d32de1cb83a1071a019a604c2cb267d29c61a582b492d7175c61b4827856a2062355ce8b1aed11965878abd15f22a4456942d185a2505c4158171023e27749fa8743154e29cc6e38cb7001e3c5c2b89456888b0b3c3ff411f85a2505c40d844523561aac0b88dc714e220ac65e89db13c227646158ba71806047c35780330dfe324478b93af035e422c4b5411f888a46ac538882723a6159c65e89e51122276460189e1174e276c16894170d5605c46e38739105611949d7811f23c63894648896b07d2285442884110f163d82232cc0908c9209e35582d1282e32f44ec8c03225e276c6159461156a209ca1f92fc88cb1aac1689417197a2764601912f13c22e9c4ed89a902e2371c65b946108ca1acc59b8a9f25261d2c81a8df51b120fa4712889b25fa266c47a85232776313a712c2d1282e32f44ed8c2b2279119610986ab197a276460189e1174e05c46e38c9108ca1aac1689417197a2764601912f13ca224465b946114e21f0c0348ecd222e2e2c97e8901142a51ba232c2d108c932f622291ab02e229c44158e250dfe32f2712c11f1cb132f616894170d5605c46e38cb71812207c3598a6b153e32f41b0907903e215fc20e4cbd888a46ac538859f23a6391465a907905a2505c0b8913a996b1204242804d008a03ec07e80d10326074465e801698130b441a89416888b20ac22285a113b91bbe1f486ee916f22dc4194445a8aa05c49fa845b05a2505c1d586ab02e24fd435a8dc714e230240e393af1aea16748e942d1905611144ee8a7105a2474c65a86fb28b132d6415844513ba4b5c53842d1905611144ee94530e8605c40078f170bae29c48b082d123550ce619c8972888b1114a324c1b90d60be449d49fb8e9637d481a899b180d25ae0b88dc70d56502c65b946125fa46c49298b369277159c8bc48e38bba3892355c17128b515b62e78c2e888b0674538886b02e21ce422286af23c6435c61e90f90a663cd2222c56d0c020674538886b1056183c78b92ef088a27ac4ec8781103e0e5c1a38c1b023d11162b885d728c229c44158c03127a213c42982b717ce16cc3c581650a4a379497e811f088915b6538886b17064bba168cb3f0d6a116c8b0836b0ae235d40278f29018a163c4b58b9d102249d20b8c82b14e205c44ee86e30d560b44a0b911d28a10b46168882b02e22774355808f275e15b4821907885a31aac41582d10f1605c44ee8b730042019a355c82b02e2277453886e31e2e1aac96b94168d570b443c583e510a227f4615856d257241e22b6c82b02e2424a168c82b02e2277453882d110ca474c4339417102251442b68f17219a27aa168c82b14e205c44ee86e30e721fec167881120f21a940f6882906d6505c23283ab13f505c62cf91d31ea2505c1a88a710e7211941688ecd1992238c357817123551a861d788510152281409c893a82e305c42448cb485a33d44232941728da27fc5028c4b1122332435788e323561aac03e859f23a629c42b38cb71ea2505c1a8806928c2445c5c588cd0e7206342089231059e0b4483c87fd275e0d8472286a1233d238e7a8941719921abc1a88a710d963ae49d791b900824f52355ca710d5605649618cb71ea2505c232835128da2814448806928c2445c5c588cd1136238c4ff8c4b19921abc69e859f23a61a2439c85670ffa0b3c2088e750816025c0ae9463072e44d418581ed04024744109801705d64452355ccb71ea2505c232835128da2814448806928c2445c5c58901119a27fc6258cc90d5e167c8e98a710f861ce497e851728e246ac0b8c56723c2122472081710c2e4b0c355801682e3159c7a98c53258605c48ac54719d720634a37c2e1082151b67a8846510a21e2c5388f5325dd3d467a89464a89f185c87f4f519ea2513a3f3c19510d61f9c2b292d89c6f0fdc71b546b806a4bfaa34d2c30d4612449c454678aba005a7a8ca710dca4bba222c0510bba30bc09885b70b6a11142928713099e29cc7a854658b3e474aa31caf10e862bb2a30c7570e922cdaa2fc6150c2e005aa2ec7fb1c9a1f02a2dcb350e862cfaa2cc59d2355514e53893f50dc6513a86bc6af21ae478a9fac81b153e28bc5358a711b8e514c6408aff001e4fd4a2bc1f128ab204483c5453966a20ac4ee800f27ea371c9d78a712526514c8b08a991a962674408867f12e5514e9d7882b13ba003c78b85d7153e28bc5358aff2892476aa28c8110042023ca12c37700cd28f643592c3147a5092a27ca7110d61ce4a17944f092243fca12544f8e7229c42c9942f90d6185430b9425a586005c17887fa897b0c2c25e53d5a372124441593d513ba35d41b68c81056a49dc57f8da50b2a18ec00b80c502ea03e29ead1b9091246ac24885950b462ca430b9388a773)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x227c2468a7b0606069c4b5800512e501e6246827f169a248463383a110560c0c18983710256179c0998efb16620df41a3886b033a0f745cc400398ce30ac1d0883300060d3477d400398562ac41d0883309fe0fb4144802922f224841818885113e228c46388dd11fa01ec42e8213034e25cc0018cbd000a001c0d2837b07020fbc088400587da30ac5588289074220cc27f91790052228c47e889f11ba221446389210606073468593b30172044403e81651eb9000e0018079000a299c0e68bf91a16429203dc3ed005230ac55883a1106613fc1449179110a231c44d807b12420c0c189886b033a237c0d389c912e639ec61e83dd265a4acc0d280b90b5a044403c8edc80f730ac1d083ed04fe319c181831300f61d744e4831b2725338e77d89c9860645e41f6802918560e844198ab109fe069c4b98c67258d237e1f68c2b15620a241d0883309fe00a413f917918ce0c0c4e48359063e3bec4db858311bd32f61f68c2b15620a241d0883309fe00a48bc896b197925460ce93b70abe39344008e4f202a42b246fcc2b15622484181897307d61c6499643ed98ce0c0c1d0832318561624419427f9f7a30ac3e18ab10e9a3fac1d08e191066248413f807b07da04cc9338ee1034a427c47c43ed805230ac558874d074220cc27f8feb1c3245e44908303110a228c0d388c711be23f44b981cd1dc202e40d293b484ff30ac1d08833156213fc7f591791242319c1818323004e04f444288a3118e23f42c180c912e625441f683ef04fe3f7a4a8d32d2566254413f496b98560e8441985dd156213fc8bc8921060625ac6714f5d8f8a4cb2770c3a106060df493382af0f89338e0d3897296cb175c58e4a4b94f628fc5b249d78de643e24b5c5ad1da2069493341a78512486c0d3495180fa0442246cc2b12d612347cd8f62891b25ac4a88c2b270a275c4338c2b12d64e1424689d790564fc46bb448d99c6003c615938513ae19844b583a110560dc4558933b0e721eac246873092d725444348ce3001e30ac1b5896b270a20a44ebc6e3070d25ae4a88ce3001e0dac407831324e21b8c37593fa92a3338c007896b18ce30ac415831306e2275c7ae9385160a1b8c4328829068e292c4a88aba99c725ac615882b19c633046bb4ce398563b846718fbd1856447440786e3163a4e145914ce399c63ef47d24ee1905613a46bb4ce398560e844158ce3146629bc58f925927fa20d43a187570eb245e44908c6707420c0c74984970ca2199c74a93b31ed64612671c96b07420c0c22c864d12e640e42b88b2319c632049f94ce398ce318c0e386b71dc20c8a4b5c92118562dbc1f18739265a093c4b58ce30cc20b442008c2b07423e6c3c08f5f20f2003a7afcc671fee35d458d4ce392d61f0c6158ce912420f8c959813316de13fc1818fb122f2319c6718beb114626d43ad870f101e0b42671c96b18563e6c6718d751ec5338e1aa8f5e92d730ac674892107c64acc0998b6f09fe4cb41818fb122f2319c1d08ce3004e02bc451889b11fa23044b58583022201f413f897299c70c7c1918355005206941c388a316e2338a8d5c6e721f145e66158d770bc2175c54d8a9722f22abc0078dbd18ce30ac189895115060d2c52549518dd635d488e89510e9a20f28bccc6707420c0c8bc8583272145e68bc83030742175c63391ab01924e428d5c30312e630ac558807500e6014449091ab118a23e4088827f24cd46ae181897300a6319c1d088dd034e0d346dc41a78cce069a8bccc2b0bae2ac403a807300a2248463383a106060d641f5831f265a4acc0648583022225cc46388fb04fd45762ee8c2ea2b30bc4435819d276e10dc80a9226a2ab01bc03585fca2772e2c27984fd222b42642c750d7865e433640b81e4a0570e6c617502983ae3192811d0b3002d408625d84c3091200ca7e2c1d701853ea671881829eaf2fec3ea4f338a42149c2d94f2d8ca60c3e18788d499c7237c0e649fb8e9227ea14dc29b02a201c2130c7af0e6209849314c5b83ea1e9c1f38c5a99971d5c67193de8b8711643a69259105d13be2da874d105e27ac60189f112d2213c42982b70f3205945b189570b8613bc22b84ce8b87170c2c780af1e91322e22c8b1e9523322c88649cf8ac2119c2614113a2fe044a29dc1c706aa0eac6748a91191227c43ac8307060a243479690e2896f1b8c77f446f857610ba14bc19525b103b68b080ec83d744741b5819d086e10cc92b829700e205540a8864b1e5212dc027416390d20dda079c38d20d64c5416386a481e3161403340ed8df621942b380f101da01bc2888fa881db03c437d88651052159c07690210c8203cc0c981991cee408c00b844b19961dd423740ed81e21bec4328829101e330c225902301da165a078c6fb10ca20a42b3880d22ba40a4079864b0c9214ec4078f5701e20f1490e80170f56184c2fe806b20563ea2078c6fb10ca159c414902901e6192c7ab880f22ba192429d80ed01e23ccc406800f235217f403581491f5207ac81584810c2e030c00b89cf2836058c9e04f5780de144c7d4407f87ca01fca0e4e4981a2030a5e7c53b0d4d209e39e8dfe842f0e1c3c78e49158e20345a58415104e1e2c4088fc51eae08f410b8f1f223a2f3a724c78f082a209c3c58f811f8a46e4724823d09221a9400b820522fe16746148b2c979f) (ReplayFast.packedGroup 6 0xe3c0808019152e15c42dd46dd844a16b40f686dc92a716b40f6822507ba1b7619e83010db9243e029805500e601d403b8051104e10ac7e985ac904f254c555807300ea014c03b805100aa243c4138ec0921f254c55585ad03da089404d8a83040e081440b8a8706023a2c54986d1103e27645bd834101b2168c54d890f0b292a7e3ed864a92a7513404d8a830de616b403b807500e6015402880530b422a4c72284891d82254c42ec2f91bca0b2404545ad90ba16b2534c2250d8a2d645fd900c90bb2174551809b17ca2a0a4e4c6c50e76406a4dac0d918a525ae30b864890bb21744a9ca8f044a13fc49b89331a7a312c601881f0d662a7c1f288510d1a431c85d44ff844a13fa42ec225013e028442e809b150624e617c893880d30894034493986ce467a413c225013e0284413406999923114034485d9556209e3c986b917fa2d6a3adc11900e1144e2af861523210fb60e58674813b027405086030ba6357c41943818b9e144c6c080a886371bcc6414225844a0d4454742258b5a026c541834d006a2a1a04dc31b155e0d4c039807500a601dc0288055044a3b0404f809b06362abc360881f13c230d4a19431b8eb60ad418d8aab1b7a01cc03a805300ee014402a82251d821af404f80a1038e1d3461f90090fa90c6e039807500a601dc0288055044a0c6c547880f056a10ac0078a970ae2175c42e807300ea014c03b805100aa0894760864d0d6e071c109849508b62f2c02789970b3a0dac6058a9b0b1e0314794431b856a01cc03a805300ee014402a82251d82084c18983550756104c49b88ef101e10ac35b8e00844b014c03b805500ea014403982250e160c6c5438381155e0d644138ab307da2aac4a98a9f127227844ec8c35180625ac36b8a93091239843c5884f131718045b6496b80a601dc02a807500a201cc112870b07da2aac36d809f013608a40f686a90b421224549493980a601dc02a807500a201cc112870b12a62a7c1ac83ed155624e475c8a9292a70d640e386cd249e31dc76549398b3e2a6c446d2b725863f1a1f6c09f01421b4c39e83ec904f0c6c5438381155e0d6444686af00a601dc02a807500a201cc112870b102610ac4139003038e193c55588ed0dca318c5e58a92911b0d64029807700aa01d40288073044a1c2c409842b038e1b343278ecb11da318c5e590591525209e03b807500e6015402880530856400c63b8f3087030e043adc80d15650e06112831b150e014c03b805500ea0144039870b0eb62234547893915364f5c112805300ee015403a805100e61c2c04f80a11556085c3e889c3185645e441383809273014c03b805500ea014403982250e161d6c4468a8f013e028446f8aab042e1f444e289931e6236f246fc6e3223922361d583550f9f262c209475b80ee01d4039805500a2203c85044ff87ca01a2112c22506370c6c4088aaf289a16848038a9280330e341368df323ae4bc40918019002e144472343819516008454b422589fe2acc04f807700ea01cc02a80510142014c1128aab070210ac3a686c90faa2a1c1128aab00a60154039807500ee01441c0842b0d922714477834b20050fb67ab8a4c870308945558a870636203c55783590da629341f689e103da271c1c086a487db027c04d835917e50896112831b04263bfc37b8ffe846f0d647b342258f562a1c27f8ab3063601dc03a807300aa0144029875b085608dc3e783ed04491f3e1cb809f013a23b461a917912722a2c64a8b9107ba0efc5478355081108de029805500e601d403b805106361d6c21587ab150e13fc55987cf03da0894476917915160e4c5df87311c5a047411b4225838e027c04d8221044a0d541ac86cf151e2abc42ed16115251f3e18d8efe8eb71d7c83c44ff9e6e13fc374c80d155d13fe27f83590dbb205454344ff89fe2aac36486610426207c4f08c35102a380227fc31b0426203455786cd05f62184547835b0636027c04d881f13c230d411483ed83da3bfa17dc7ab0ec21cc439787fb0ff229a415c852d0a020bec00b8c0f00e2212c0a48b9f0a510c6e03b807500e6015402880530d5e0c6c21583ed155e1b7440a84ff150d1b76029805500e601d403b8051063610ac1f68aaf0d5e027c0508ab30dba1b94555874d0faa271462583531ecd1b76029805500e601d403b8051063610ac1f68aaf0b5b168454944ff86b2223480143ed8d5e027c04d80a1056a1b8c374880d038e2aac5498ab30e9a116c78389971332318c4a988f31386129c11287cf08e632e21c0c78b20190c6e36f8a930dba168455741338efa0b7a05cc00306b22f6a03dc1950c7a42a4964407984ce0e4a002c2f300e1000e615800304261d74002400380f230ac1d080031066319c1898e7d11be338a002cc2b00062ac41d0883309fe0fb4144802922f224841818885034e231c4b9807b07de0f8c52d8cbd000a001c81d407b98560e8441983ed12424cb495981a50b5a001203ccc2b091a000c55883a1106613fc1f68289005209fc8bc8921060629ec58383e3265a4acc0d281331146226c4da8e350512199c38c875a8007123413f800314f60fb40149179124230ac1d08ab110660a2427f807907d64cb40d2807b038e26dc38c83ed005230ac55883a1106613fc144917911360c0c71a407b98562ac41d0883309fe0fb4144802922f2)) (q (ReplayFast.packedGroup 6 0x2054570809b00e62d0c019864d00ea212c04e8d690a0a17dc2878ee50e5e1cd459885710f161eb48548603014209bc721838f26a6035a050caf50606463204ec8610ec2203440a8ae1013601cc0198075109602743978735215202844bd8e37288e38e42ca40a190c21d84406881515c2026c039803300ea027439790a90f161cd45a1884b0c9a3b9405082f70aa6511c03d8c1e814315c46ec807116620524301830123160f741f5838f15e90276039880d16861d84430881515c2026c01980751096173c32684c5013a3b942b880a11bb22cc430185b326f625da050c8610ec2203440a8ae1013601cc019807510960bdc2a9807b0ace4b2421a90a90302307a04ec8610ec2203440a8ae1013601cc0198075109625ec2fa89d304c216f417b801713221652039c8610ec201cc3d5872f013a212c28280a11c8e25ec2f7856914c102863b087ab0e5e218404e884b0a0a01cc201873123521ab404fc1b70582082a04ec0730f561d843978403009e1cc443088150782303c1e983d509aa14043ff82f1084a109c13880171512038407a409b9056477a019c80d162e21843b0809b1096027401985f312f617bc9f6409d901a1d844308b170136212c40a8ae11dca15c41808b1716861ad422d864d11aa263c2ce86751662071c5fb85f70bf24c8c565409b901a116c5a1864d102a2b841e08c0f15ea026c1818ee50ae2027c04e82f911aa2b2c4c789a0813f2034607856526b5027600c880d07822bd4607809b1dca15c43b0881515c20c0c275839716861ad422d864d0e1e28fc53d92f30f163a4c46a880b133a263c494883f0d261a5433a84750346072474a92731f5e0df203acc0f0ec220342b18813167601d456586ff21b101ce3d5807280eb071c03a880d181e026c772857107822bd4181839711aa24241a5831c813717cc09340778dfe43e2039c86100e501d6430880d19ba19343278b43169201ce372876121f20bea02ac05506d2203415a880f1efe1bac920923d223a219c03991b90b16123c24884e9002e03840c8859501fa03e43008931018a01dc4c4809b072e38c4033807507423eb204dcb970b1e02347294077803203140ac84e90e1e1e2c3cd87990d4a081411880cf14222e441cb829100e213ac4c48077106627c44f58969127a163c5b5859d1616297c58785b3110e115c4ae84ce80ef3eb4599407596662ca41f5874d09b901ce31f82b480ab1bac02a86a30f6a379a02acf7f0dd60db403986a5040a01547c09217115203842ca817b02ea030c07e80cf0462399497191a880ab015490b40738f561ed402a801680d3339c6608b7116c9015640680e1105230a4439405385fe289439840518e9a2ca200cc09b15060064557836d00322abc04f800f152e014454d8069151e203415a8ab307560272028c0a100322abc039807500a601dc0288055013e3b0442d886515662aac40784590855028600c8aaf00e601d4029807700a2015404f8ec101362a0c407842b10521bf44068aab08b22aca034c0691566026c5418019155e02846408aaa81430064557807300ea014c03b805100aa027c76084591b79027e00c8aaf01362a0c375809f153620445438069156601dc03a807300aa0144029880f08560064557809b150635d488e8aab151e1d341d583490f9d027e00c8aaf01362a0c37590590b3a2a4a034c6e900335134029805500e601d403b8051104e10ac00c86c515561acc55186cb1526026c541856700d22a3c4358de5258606544b5406980a60154039807500ee0144413842b00321acc55186cb152616b40f6822509fe0f9449b89331a7a300c1a18cad01b2315200cc5ad01362a0c0f6822500a60154039807500ee014440f89e1174e01a43858cfd1546081410389e5112213fc54789d916f6027c601801907ba0cf41a18853060203643008a870482166a00cc09b1506006455585ad03da0894029805500e601d403b8051103e27845d380690e1633f455186e7040a081c4f2889109fe2a3c4ec8b7b013e028455988610782205454389ed01b2333c1c68595002e511c13940a18b5a026c54181ed044a014c02a807300ea01dc02888270856207c4f08ba700d21c2c67e8aa3040a081c4ed89d916f60064555809f180626a4615811f1b5602843c587b12586213c5de81250c0213142d48ca9152d0286029805500e601d403b8051104e10ac6d585cf01362a0c37385ad040a081c8868a971f024bec5d0409f8b5a07b411280a080d3089440f89d916f616b40f680a100d22a3c029805500e601d403b8051104e10ac11285ad03da027c7608bff0f160f5c00c8aab103e27645bd809b150604641ee9147067a399c18083bf150e0e4c0a28c2c8233014c02a807300ea01dc0288827085608942d681ed013e3b045ff878b1ce243841084069844a16b40f6809f07ae207c4f2889113b22dec6e5841300d20ccc545409f80322aac112881f13ca22444ec8b7b013e13fc547409f8b5a07b4112809f01433aa4545409f81362a0c37382f925c63bdc3d585ad040a081c29e91f300e23e0490b811907ee063c8bf8fa880330894029805500e601d403b8051104e10ac40f89e5112227645bd89e1174e271c4ed8943013e028453487d50e721cec3a68aa71566243c55184ff151e08942d681ed1d522a2c1e0878b0e5e13144a986dd109a) (ReplayFast.packedGroup 6 0x158c40d8e55102e03bc23984c101ce165a077c0190062478c40f89db13b2300c5bd80ef06122dcc53e83eb016a427429580071d1903be5778aed257e2ae205ac019006224841848b7314fa0fac7849063213a14ac7468083016a02cc47e897307f60e0c13e8f6c81d3205440d803d006a098472a80ef0572122407480e5102e478c40f89d9180616548fe801081d30644242801705e21204244881b1caa03bc0cb803d006a0d7c07491fb00e20cbc8e081d503c200440eb91e301f6207c25789d90ffa300c82640e98912206c72a80ef032e00f401a856305f618042ca80e92042140c287931285f7205c00891e31d890ae672a80ef0572158c26082bb81d2165a15cc19706be47ec2ff807105220cbc0ea859701d231640eb8e6f097d0a46072859681df064413980ef25f6164a077c3bb006a0d7c1fa8aa9071a097c13682692282435c97880ef249909ce1dd8481090a005c1fa8aa9071a09a4978426182be164c40a8489102e3c3a0afd2fb0c02205440d886d007a0d7c0af82610b2e34fc06c8d7e82bf205440d886d007a0d7c2448261278e27fc625815f103d09861dd8680848327fc4fe8c4b1856207c41990f684630f744268edf085d08961fa8e0e83470fd41c682b9085d00f61a9803c831f15842f68642819b006401885d70ae21d345fa882f13d6300c49e8d2f09dd00ee01d90d0807b00d42cf8ac1033a205456680cd21a22b2411280350b3e2b040ce80cd21a2205401e818f15922b3422c81a2807b00d455f8815159a180401e80350b3e2b0440a8acd033a03348688ac9157e4fcc89386010c2e185400b8231103a0d7c21782cf05760afc15c824113762b1a120c0170462090439c8d650f263d3c5624241871a1ccc55c84c5274e29f2118c3dd05960b0c42989fd1856250c6be882f0b662b1c39c84c50e6505160ce835f0c8a051474286150ac2005c8fd9330819b00d41af859f158200ec5648815159a0334112d431158a11640c740cd806a167c5608815159a0d7c01d85cf019a27ac4178db3031f205c56140cd806a167c5608815159a0d7c01d8ac9157e063c8aa819d019a173c40e8c0304624464112826110a2270c1ee8c2b085e35f417e82bf05720902130c035102a2b341af803b15920674112885107ba10bc16782fd057e0ae49ee8241992a2b1a112c03506be00ec1128ac88463300c5b982258f26068e5b68ac4831f173c1cb91fb077640543c08505157227ac18483eb19b6300c48f8ebf06f61e2c9d18ac6819b2b34300860f0c6a2afc8aa93a5007b0e5c1dd878125a62ae201dc56723224564a2f4039833a434201bc617258500c601e8a7b044a00c45378037014a293a01bc037007a29ec36b8a5f0da629dc018917b14dd00de01e8a7b06a600f453d881f006e00ec4f08c3504520b3c4ec8b7b007a29ec01c918713da0d0c52b8a5307ba0f9452d83bb0b3e299c1af80cc814b1bb482c403d806229bc01e91cf14be203c535803b006e00e44088a530602049c527834b0149049e3758ece814b1b3c0e380a4807b00c453791cf14be00f42ce8a66807b203c535886510b621a453b8a7f14b61d3401c88111b7e294a018c03d0062049c0c78a6b0d6a1adc52f8e5b149d049e01e81270c9a3e9a093c03d006200ec01b940b133a268c63188f3031e29ac0d18231149e049c92a923d14b508c60d1940b031e29ac4d18dbb133a318c01e8031046237ac52f880d14fe20a46da86fd14ed08c61a3928a83470ad401e418f901e00f653d803d14ee063c1a6835106a6294c52d8a4f006a089201ec1a3006200ec01c803d0482098435786c10d66293c535823104e60d0c48d8d3d174e27fc6278a730ebe16aa139c3dd07ca2f2452d4231869a08c2130c031007600e4130891b13c2461c52b881f068e0d341a8835314a6296c52783bb12d90986018803b006e00f461a8ba7189e31ec34c8a7314d61e2c3af87ff0ff20b3c3798a4f06a608a2120c567044b168452f41458c2e4a9a018c03114a609040a28a7b03460894130886308b229fa112c261028a0892130ca5b028a29ec01d803d04c20d446e942618062294c120c81714d508c640b8a528063051453d8031174e27849008031134636ec0a28a7b0d7208c2018c14514f600ec503803d189e00c45398a77048230ac63382730d6629ac4098a7f0006295c1128a5b10e20eac13087810d36298c3c5860f06f1089653b886b044909ce1208c671856051453d803114ee00f401d8c4f140e31eca058a6b102629fc1308a5b10d6068a130c0190eba0d5c6748b6f1fca49aa120c917028a29ec018823194ee08944358a5b06ae4a2a112ca7b0347167c5334031807600f435c8030831f00ec01e86b90f263ee45ad4145901e29ac0c7814514ed063e15a880f14d61934406886714fe46ec52d41758032174c6ff88330b6616d414584f3026226da0a2c4590289049e0938a7714d6293c6ac874d028b203453f412794d6193435786fb0dfa297c6798a4e823f0c2c9ed4119887e25144ab845f0e86133a02dc0190c12182c40f89db185644343c0828b0bae15c44a1896711562d8c4a389570232016c09d81310b1e16e42d0843f099e36ac22f41198032230c2b8894312ce44ea050c79d1ce6110425a409d95ee1e04574407584de099c06b811509b201c2039c091262900ce3b0880d10c2))) (q (q (ReplayFast.packedGroup 6 0x3a522d5c01900623efa2b4c031003242222a9c0190062328a2a4c019006231a229bc01923b114c6018801922c90ee600c83b889ff00c476844ef8062435226cc0311b2912fe00c899a896300c47a344af80623b72237c0190bbd11860188f4888bf00c478d443f80620064773442b803200c474c418b8062062a209c0310a910de601880191d190d0e0188882801b00c40064333806221ea197c03110fd0cae018887685fb00c400c8b6285f700c400c88aa85d3006401888a6859b00c400c8886857700c400c88a0810700c400c808285230064442428f8032228a02fc01900bd09ce00c889e84c300645c542418032226a118c0191d750836018801919c1079600c8ba483b30dac07d41b59aea03b20d0c01900622b4c58c8a23157a512457c418f803200c456c867f145e2bfc5618fab167905c656d8ac521162d120afc1711ac205164dc8d3281df444c59e8cd71ca619d2074c7ed059902761848af480b72bd45a18b3b0c9a3a2201ec0e900b6122440a803d01de0e5c8fd83bb0ac20274629936301b2173c28784b90d5e207c61789d915ee2dec784409da862122430a8de70d5e207c4ed89d91856300c5bd8dc3013903be074805b256e2db43008615002e016c1af8035007a03a40ce8489200e1abc75a878b0d5a39ac921846e80b703a40ce805b0c1e063c8fd82612701016e1af80e9007620540ce803d006a206c07783bb00b6173c8aa881723c61c1488d881f13b2300c0a292bd05fa10bc1ee83f710a2005c3c5936d208905168f1881b04e5016e074835f007603bc1dd819d007a00d402d856102be190c40f89d91806051202dc0e9102a0d7c01d80ef07760dc40ce803d006a205c8f1881f13b627844ec8c2b138e2e9c60181451102150c0d081b510a23c1402d8c5d0b862cd202dc03123c628ec5648b2316822ce40fa805a836b478c118884d25462ce20d0c3bb06be510c429935f07ba0d0c68a838c828b180430b86152886214c00b826d19d500ee0ce803a81df03a440a803d006a06840da881f13b22dec0a28817139603bc64c8f08828b18cc31b8144836b00d40af41a1806a057c01e80e9102a06d48fd803506be207c4ed89d918062dec6d38601110245541a181a1016a00420dac0e9033a00f401a8561036a190c300815f1b4e207a0dac03d01d2158440d80350a1e205c382936f01dd068e1f58c5c82bf205c8f140e982be0eec40a80e909d200f401a835f102e0cac15c81a300220c241cb84e903b212242c981b50c39076627491e3103e276c6158be110662c9c59e85711d01068e1cb917b034606d600890bf048247f20d1c61d05f6164a0afc0e9007a00d41af81e502be0cbc0d184730912121440b81b501ce165430e8e3101dd06d603681b50b2a03f40c8861c836b11cc0708e1d002e2aa407741a386be057c19781e500de205407484e9007a00d440d82910b26165c30080e101ce06d40f0881720a61abc0ec84bb0a22140c10686e503460f74911872f1e76214a106c86d274907662ab8563002e4e0c38241b588c2492c25d415f83ca01bc01a90cd102a03a401e803506be007c0ec81b503660a3c10682bb02be11cc24280ef0c3a0fdc828415fa3c6180440f89d91806165c07280e702be414a15dc4890b2e50dc070861c841b079403680e9007a00d41af820d0573064407080f8851f06d40ec81e500da03a401e80350b2643fc5b6847300360a3a14ac3f507210a3e1c980ee841b06841064273a55e11a46b0420d80360e4c30e85370a7e50dc39b827283cb03a410682b905d207940c8861d057639da0f2c2b90b2e0ba415c80e9041a00d41af80e10c3a39dc29880e709720cbc147881703c90a3e1af832f01d201ac14a828f1c3a10bc1c9932685d3164c15cc0e9102a00f401a835f103611cc2448481090a0ae4174819700e2165407281d703aa0cba174c81b06be205c077859501c2005c1fa8433085e0bc443642b986be18742c88191030203e4219842f01aa404c43641e5941a0792106c2b9032e01c40c886af01d2205401e803506be206c40f89d91806083443682e90c021874429848507ba0a4414a843085d3164c24488170e0908360c880e9007a00d41af86e50de20bdc106843105d2187400b859307ea0bee23980ee85d312142c98291053a354a106c2f70dca00f4357881f13b2300c4f08ba701d2064401a835f0fd2108c3ef820d0b26180430e853705220a3c3998a7d071a43ca148c291065d08363ef86f10dca11cc24280ef002e275412f820d05990ae640a835f10360ae424084850962078407e80ff01c2035400b807105d20754217843922ce1fa443642b98d5e205401e881f13b2300c2c9835f0c02057e0af8c57034710cc3fa842e82bf206c4368f9310a503a61af80e9034647ec13082b905f6005c01e80350b2618040af917b05e210bc1ee8332868701c406a90d68667205c8f18d9885f718642c942b981c23072139d1e3103e27645bd8c0313c22e9c4ed80b521e5098601e803508e6122440b80ef1c6e09ca0d1c0e9102a206c01e803506be01bc0d1886d02be4e941dd859308e6122415c41e181a2075c07c41a380de0d7c40d8e550ac607841dd8e37034609cc97d84b90a1e50f20f0d17b0ac6206c72a803d006a0d7c0f080f904c212e423982b9902e03ba130c06d18b2140c28785ca83c3) (ReplayFast.packedGroup 6 0x2afc4078b1d0802279a112c7c31022002c1b4904081db1e6c701400b94de2c9c4088ad5113a03b41cb8369157e203c58e881115aa071c5378b2700162c8c956874d06964012005c0ed23e613a458d886908020e5c4088ad5001629bc5938369157e203c58e87c3044a1f9421287e325b61b8c58f89e7838e0c041a5831d13ce319c3ac88a08fc721a43f188288fcb1d8c2b28869259242a40ca836b086d08968f9876307ee0fd420b90a9052d03b64088ad514de2c9c2748b1b06d22afc4078b1d0fca2274112873901da0f7465988df91be2c7a076ca6f164e204456a889d0fca13a458d886500160894716819b09660da48808435059e1fb40768eff163d08965378b2710222b5444e800b150e08945414a8794de2c9c4088ad5113a13a458d87e510ca002c85487ab07ee065458f8435059e03b2541c8110fca29bc5938ad5113a13a458d8865052e0b3c07693d7163d03b64088ad506d22afc1a5830109d22c6c3f280ed101e45dc58e4297a592157c2b28297002d255637187ab0ff51f962748b1b06d22afc5378b27101e2c744088ad516461f9457d895507ba282e434819d219125565378b2710222b541b48abf101e2c740e38b230e9a4ab41a5830108b22c7c5b38b0b1e7e318c79342938e9a0b74505400b856a29bc4078f1716422c9c2748b1b06d22afc58e800b164603b49b48b9d13e60a4c5b78afa8527203c58e8a6f164e0da455f84e91636002c59180ed26d2263c5e688df123a2c7a076c369157e203c58e86cf01da2c2a005c80f163a29bc593837106d22afc51392ad0f1e3cc4149898f173a318c5dc89f313862f047fc8d7d1c324f7477184f107660b4c28c824111ea255412c800b0999227657d880f163a0da455f8a271c0e227253fc79905f913a640d8ee50c3e2c9c2748369157e203c58e8a27056a0c040e3834b110a322457d83b114fe1f0c9eb8b1f0c9a1adc07188a094ff2c9c2748369157e0ad44078b1d16462d7c6128b0b239e2c7a1b4c81b1dca29fc2748a83163e1bac543836924e12a1e5458afb150e2a0c58f8b27101e0eac02a8e07042e37b2543ca7f1aea13a2541ca7f09d22c9c4078b1d08b235d45914a7f9506396c53f8b0a95072a1c5418b1e951f02945854a7f94fe167458d4a8b90222b52543ca871646203c58e864d14de219c59382b523762bea543ca6f164e203c58e8c8b150729fc58d80a5268129fe4068d751646203c58e8b2708b21d3458f812710d20154703821709b929ee8da885094ef0fdc8544a6b889e29aa539c26109b129be40d8ee494d7122ca044a69832645fc07b4a6791460902531cc0f2751297e607927e94b71ddc4254a5784aa09444534a53929a0bea527c0930122124c00f8210948b255412049b38e762bfa315c1f70c55258e8b38eb68d93258c3648a4492c72b2435b8b40920f03641a2462ba272350468f440583ae03da13ec7e90819061e1748ec28143061c31a40018d72086432a8793014209f46978001135626a444989c320ed09f635c89ff1402224c4e39076843319543c98be3109e27fc4fe889313521a4c2908cf081431ae43c980a1043234bc00089ad135227cc4e1882f1f0a1f2a000c6b9136610140b682cd12ba0bf43c98cf11a4e00044f88893189633f419a881e800320c4417813f04fa13c42d482610002133210cc6b913fa280461589a9138e20bc67887cb09e218ac2a840a1880a1ae44d9879312be258c05082e9120e213c75a888b28720fa44fe8219185626a416f883104fa349a202c6b9136619543c9885109ba39cc62e84b513fe27f450084f10a42224c61589a9138e33f44188d270f9a1f2c315827d080a086424d9048814319544a482e902da39cc050847a936719543c98a4f14023afc3be82af13664f72527c793138e2e9c3e682a719f9292e3c989e113b2271c601877d0f9928962c98491238526f610b89bc8387070c1d88dda941b43bc5544a0796920d3456e49fb9ac6274a4ead1e31ac1274e168882e937b4c445a449b9813a23524dbc74b0e9209024d9d41f1385268673d8e971595266e7f6824093130fc471181ff1a11260619782fa8e570ea4395497b819a2cd2413c97713e227fc2da85b314fa209a4b6c3490b5634f431f495b865609024a9c2e9048125165b2818e82e305c459a4931958a1164561411f859e47cc21840318062047a00cc0191495069e00c81a6921f00644db490380323a0a0b4c031003205a2479c01913f523ae00c8cf8915700c400c8efc915300c400c8fcc8a770064018853a914f006401891ee88ab00640188454914700640189394914300c4481489f803200c44d9489d803200c46b9489b806200648174887803200c4694488580620064a244883806200644ad421580320852440c01900623a4243fc03100324d3a043c019010d21ee00c80311e21150601880190a8121de00c80311f1521ce00c80312421216e0188019206d107601880190839209e00c88ea903b006484747f5803200c480047e9806200647e547df80324eaa3e7c01900624172385c03119991c1600c907c8dfb00c400c92968dd3006444e46dd80324e320f8c019006207c231fc03100324ba231ac03100323de2188c031062102f600c8031017918ce00c907a8c3b00c490345df8062413a2dec019006226022ddc019006226f22d6c0310032)) (q (ReplayFast.packedGroup 6 0x24c41a583a706d621a44148681069230a400b43a7872e47cc4198fd5191213ac4f88027019603240e3887b11ae195c59a43498d024ca400b8a6d132107a615a80210016175c2b88dc705a24d720eccce913d6300c4f989c712620b7473a90df166a448c1f483e70d7a344c78082e90fa61d4c76141b78056009c2c74053901e014c0f483a7001606dc1a486030ae210042f081d913fe27f46158943105e20cc2d985b509e604c41458cb10b3a288c588828f0c9a24bc46b8e8906020ed20ecc3490c06213c3c585710bc212dc0ec897713e244b20ecc349196215c42ce8b110c9a076446b44b78b3a37a20dbc349074e002c301857103d2014c2f08689102212dc3e181b713e227ac601893d0b66131427482d11c4229f44688853056e14c4292871b05f6235c64e888089d3219c37180550f563bdc77f872f0ec63a741e2820b178650920dbc8670dc620bc4e9873900aa1eac77f87f927923ed410581b70e6512de30185e1096e4cac2ce8a23161e033402a8abc896f085c4fd449f8222123646182fc83d30d2402981e909d20e9e0108067001e204454b945083d307a42ce913915f107a62f089fd185620cc2ce8af907560ad2029c80f00a502fe265803080a70d2402991cf017e1f0c007800b0c0615c441585e122c220440b8894521f607a43d387a5074e009c50f863b142d0e9e32685e10c0643ec2b883a710a63e74209878126f627c2209c64d07560ec455d83010696071c4b988a0874f180c2b885e113fa30ac4a1882f0f0244442da828b072e0404098838f155209841fe815905f907a6301808d109e0e5c4fe89430b6a04041c78aa9234a0ff205fc00f0016180c41585e1101e20447a58301070e24c41a580bf08b21e4c0fb862b1aca28bc046884f1a121d543a983b314060fc41f98903082639fa05fca3312f5014e1a483a70042002c3018571056a0c4c40785e1017e014c4ff89fd1856250c674882f13a61e042d98739072e131487881e919022c0457f864d26f507a6380882b28760db402681e9257a0842029c0bf06920e9c010800b0c060ad4407848d26be180c246884f0f160c4c380836d009a014c985448da886320411f43a7856a0d24033848d13fa0e9c30184e9239e003a1d3c3a7190231321d3d1cf278d0d2640783a71056208c8e78348874f0d2437d9059001e002c2b886fb20b22cac4078b29056a458457e864d145607c21a4c34906d60e9c433849f096e003a24fc349074e219c4078b6b16522c340058571247a320415a86e3158229c41808b2b2556071c6e2864d093e39a21d3cb2f074e0084033858b1fad199e9148b2a8a930c444af434990222b5c57e8a2b07ca0c041a491bb110e38943338f62874f002c40885d70b4e1f0c586882b15ae203c4118b2916d61b1c3a68b5f19ca2b04403805527c1023e406808e82c70c0c6088d8881df0cbc47c408f81de023c0b181b5001e2ccc8a2800b0ae2203c59e8b450c9a058c04781d911ae27fc42991610d39076618082b482c7023c8e7881115c60c040b18b33101e2cf45a2800f198a1934608800a82c7023c0b1881115c645245848aa3001615c44078b3d0d3a0c041a481d916ce2d120ecc64d1d0e42420b1c08f1546002c2b88b4f101e2cf45668811254a2b8c18080ef168a3c14093c64d184503be8e7808e81bf035c1c7408f901e2c6459e854901be2b34093881115c601541808b4b011e335c005857111aa263c43c8b4f10ca2a9a06fc549101e394c58c8b3d1486084c367804f056a0c041a581c703b2058c010800b01be2c2434e859d166603bc4248b4f05ba1fd40f98c6d0c1618241d383a91e7e0bf46318ed704c1212643286e31dfe07b442440ef967a2d2c66b901101dd21264078b3d038e0d2c1808d1f122e246c6318973186a3c1c66b82230e720b3c4aa40df8a920dac06f8867096f1b8c41440df901e2cf458c8213009e0ad40e3834b0602152406f81ed154e0dac1808f29033a031407e832101b237f206fcb19154e21a41b5880f167a071c109804f1e52067406280fd0642242460180df1449058e15a82130a92019c25b8b0906d6019c1898163250e20a225bc80f167a071c1a5830116321b3c729839914522124871890919ae24dc5bd8f691d522d3c0f684b683b3203c59e81c706960c0440285711eee19d45938917133200846098067064228a478480c5161203640ec48cf919e06322a4c80f1ca62cf45a2800f001615c45578acd056a07dc326834b280a1522557cb190b3a2ccc007800b0ae2203c59e8b450c9a0db46ba8b4f1e0a0ad418088d712e627fc4ce909113be21a40ce84732882164c300861510ae005c1ee937c83e71e6c0f98d08955715a41204a3198d60ba451848cf8576233a553c59d16652a8ea18800e95371ac44ce89c318fa37dc3ca83331ee12a5e02a83769527377c4194a8b91ee0bf2474c0c90196256a1a1c34311d12a1e1a88b048fcb0d643f24a838dfe158c2614a6f86ce46fa4f3c0f70286030a46fc21107ae1ebc398489d851e241240dc4870aba13023f2c6cd038e30320b7c16f02ee03f23f1c81716390da640b8ad486ab002c59282258b422c2a005c00b00ce0da455f880f163a206c5138ee5164e089457d93e710222b540e3830306aa221a112c2b5044a2c8c2748b1b11be002c033881b044a3b9459383a106d2) (ReplayFast.packedGroup 6 0x1bee58e86f78d662c7a375c75704c11b8e58e82d119dd1b260cd8e2c8d8f362c2de468183ee487c2de467f88b21f8a22dc58b08b619960058b250b4200f4585445b88b62bea31fc64d1922227a2c5c58b15a918ae33985c3862e20c22c5c00b069a2c922a2c59f163514ee17c93b68a4b419417d415b88020dc49f3839900162c941ab853b13ca2244206830313b6319c18f81350a4a3a7c20580bb19f62484513837b260e06940ad80af054a2f4c08888c5118e237414882bb039a15143c889c88a7714940058b2506ae472c40f8a4d163e1b445478abe8a4b002c592837108024f9c10f8d8907320d5c7ad8c41093e102c155840d142a1494455449f87320c0c49b8935121a248418f837b260e0ac40b380af025e127a10fc39906060d5c4ff89fd140a24346258921112233ec18f881f06f64c1c20680bb0816087c09a82a502b602bc381453191fe0b82292c00b1f85144e32c832e86d7002c59289d918062dec180906310822bec58f89db18561d744f08ba7186a289c2d0836b157e1b040e181f7243e0ba444a88ff0482012c82f8fe286d72764601800b164a20ac5bd88410602418c2cf88ab07ba2c6c0ce85a116162c7c4ed8c2b0eba319c513821306ce4b545e48e3d01b22c8c06289ed20be170c7f5832103fa0daa274c00b164a289c40f85a10d5e2c2c0528b1f0d722c8c25b8afb10ba24e225bc169121a34f46ab857f0c7d11b60058b2508b6207c2368abf014a2c7c40b86b3163911b60058b25103e018c52686c1163a2c8c4468b1e88cb4adc961445b80160d4459240f586ce033c07a44558f561ff21e2c26d002d023e2ed83c4801f003c047443d984e2e02209c57113990f164bb89f124310e1e2eb8a270bd209821b6c5eb0bd230ac5138973034e20c21b5d09f04e50b0e00585a116490b061ad86c103ee207c5be9134804b0094014822a84ff276c13f855315a90ad617b92d8842f0c047b9420f810624120f5cd791b9d078e1b38e5081e310543c5880d1f1e03c40ce81b90b4237a20dcc56721b643420dac2f906fd06864ec8b7b1806276c75481ef016905c621787f1086503c67a6880d0b3e3e3a056c86b0de60be455290f880ff0f9444d4069835e3c041744055865e2562007c811001d014e056833e80431cc474787fe801f014c01088650f8606d402a804f056a203ca278069001e002c078807f06d63ca40b8818f8a26005a0b8c19d05e24edc21b941102a2083c16181b9003a075a078c069001e002c02980210f8606d402a804f056a203c444807f8bae15c454c882b02e206840c7864d08b6104c999926c80d3014ca27802110ca06d402a804f056a20ac3718ccf2586447441491af1942005c352834700820f149e485950c721ce407b80c5145a2f7c033402180aa014c15a880f036a0e1c03f944f076a005c010836b104a478465086f7196e0db4034821719aa40a49bf402180a6513c03f83b5002e06d402a804f056a20ac0f5802101e2093c16082c503c611fc07d8c65145a002c0338ffb0bae1aaa0f1c053289e01fc1da801701e20b0402a81e3105606d40f5880f286a4f049d882d1042d0ed630a890a86db1ce4168874d0e622b0c57f878b27f103c615a8021196e20ac02981b500aa01fc0f58387101e01a407887390e620b42078c053105606d440782b500aa0e1c03f81eb00d2008410b90e101e1085e41889f1132630ac40781b500aa324c2328387056a085c1da8e4080d3324c3c587b705a24bb42328de313e230ac93e8993076900864158053036a015403f81eb101e324c1c3804f056a311c934905524b60fe41fe922b00420b0c005806926fe175c4f889f318560b4410b81a11326271c3e683b524f907ae0278869033a51047948a2501fa382c30a8591002e32340f58c0918e21ab20f5c869072a07aa03fc38700aa0ad440781b51056014c00787071262002c88e85d728760f9486f405580a60ad440781b51056084c2368d7500160e1c2b885d706da1d3488689f113e627ac615899312d2271c60181b700aa4cf422d86c70b1e4ccc79380cb0192346432881c908aa23a4480854b03d204cc3ea405580a6203c236800b1aea0e1c1b6874d221a27c44c98c2b056a06d402a86eb042e44741da8b1300fe2be21dac87903d22c0a1b6c0531aea0e1c407846d0016084c15a81b5161e0db41da8b3500aa1bac10b8b37223a01fc57f43b5a21a27ac60189f3138e27c44498d3d145e175c2b891230d763c0426e884f0f961f340b6849b0efa1a4c34c82e90cfe195c47f863f03ca0cd409980c9076229721b6c0531aea203c0da873905a2015459a912306da27ac601884f0c02164c2ca939d1aaa29ac87881d686db203c168805508da002c2eb80531aea0e1c1b682b5036a35dc4198ce700ce0e5c434819d0d02282c1fb80170c2a44ac2c98d55207d0e9e19089091222235460586650b1d0d2622d86cf150107669df8adc836b203c1a481b500ce014c0ec91491b9907660da8067056a16140da82b500a62a8c005882b10224ec43c08c2b014a07a4a1d41b580a606d40ec4349836a014a0ecc82b00a62044010800b0bae07648a491cf1e9650ec6748c2b03d30c041f2843c83b3473c15a80210016175c24a882b00a6187c0f4943b03b228ec59c8ac90d9214ea0f4c053234e0ad4010800b0bae15c40f48301070e)))) (q (q (q (ReplayFast.packedGroup 6 0x135421a82cf04461c6c39c86731e0e20bc40386688e371fe437281f7163d1b2603a872e89ab02f4591856710d6066c0ca8e2d002e298403884d51cc918e643582f109661b2496442378cca2b540058237164912b605e8b2300162c9436586cd1616379455f442186d62c9c05e8b230cca2b54210856523e62ba400189db095a183622d800b103e2c92256c0bd164610842b38b0b082e002c59286d70c1910861cb80bd164621ac2108739202a12b458e87910ee912b605e8b23082e12b4306cbc9157d12b61b58b2708b6002c592866515aa1b348f54421872e02f4591836b164e116c435800b164a1fe43ff86af084e30bc2e7864a86d7105c05e8b23084221ac256860d06d618e43f984348c1b12b405e8b2310d6436c3f1884a895b02f4591886b181e17dc2b287770ffe109c325442190d6108460785f70aca1ddc32384270ffd1086435827f06d631843f98e1486d7159443584ed14c61fdc5d8427f90d6436c425884518c102f60058b250cca2b543e1836b04fe2c9c3068b21017a0dc41e08813163a0cb4327873b212610846958d0516b23ad40e081c913b627644d484ad1e1a2f041578882817b02f4210c27f164e218c1b5866515aa002c5928359157e106474240bd95d21f0c3328ad50b0a0d9c05e439d90260cb205ec66515aa2ba4181860d164209fc59388630f86105c0058b25144e001427590930e362c7419680bd13923ad41cb839d073e147421584208e3709fc77640bd96421f0c0058b25163a0cb4327873b1a0a2f6405e8d2a8c1b09fc59388630f86105c0058b250cca2b54409832d0c1a2ba4820830306ce001403685f70eda46f4425824f072e0d341f58ec68c1b09fc593836b082e0f0487090c11bb2517c246427f8cca2b5438d89db18561d747f5880f06d6105c3328ad5144e1c6c4ed89e113b209fc61589c718062dec5748e7110221ce4397873104da20a40178833072e0ade1c7807584da099c03a801709aa137c3ad402f944e1d4c12088b104c2187c2e7802f0102183415b402f85fa145c01780169053002c4208b24902330ac200861f105e1c0c3cc879b0bd2002c592866515aa289c120884105d11c0e0058b2508b6289c42788510bd20984381896101021df45c6480f80162c9422d87c30cca2b542008a2716421cf438d909313b627844ec8c2b1352271c6018feb1c3235f475f8d2f07660e1c15785e90e0705b4120826105d2240426c92991fb604ca1c3c7210e46196c2788523148a13321b5c7c300162c943328ad50802150c3818b2708b61c6c4ed89e113b230ac4e38c031fd60dac59090930e7a38646be87d11fb60ecc099838712010dae3328ad50e062c9c513871b04fe2ba41b589db1856105c4078831072e2044a1688258a1a4b72408c66515aa1c0c593871b082e289c13f8ae906d6203c4ed8c2b10620e5c73887c300da204404a852d0a5e492452848119746383c00b436b8e36116c200836a8e37002c592845b0f862d6c38d480f8e7242cc39787310a5a1404133801723e62e8c038480d963e081c55f47038f86150c0058b250e06199456a834d10c6105c0ce8367000a10cc2b0850d0a020f045858ae90e5e1b44590881f180a3bd2381c66515aa002c592834d10c6105c82083c110261c0c254400590c6303c95d84310336001220bc6650b16105a20cc8630bf237642fb83d32645105e1ee866515aa187c0058b2508322c9c20b880d1646157c1e78ae90602000c48b89fd1082418c455480d80162c941ee866515aa187c3e1880c882f20441ee800b164a105c5918c5d101e1c6e38d8b1e9023002c59283dd0cca2b5430f886b1646203662e8b1f101a1c6e591800b0e362c92407c3dd0cca2b5430f880d93b2300c5bd88510f360c043f8d09d1155105e0058b25082e0f743328ad50c3e2004357881f13b2300c5bd88510602107e84e8e231155106620b8863083e106459192c921b61f8e63087918336192a20cc41f07ba10640058b250f86317458f84ad13b21c6e40f86d10f220cb2256c00b164a317458f88630842300c5bd8ebf10a62c84300848d1bb243045048ae92352370a246c8631096191c0cd8b768843002c592806d0bee212c5bb877b16422c7475f8c0516b110664318c0f083217dc325441f87ba002c592866515aa107c18083cf15d210841cb8c0f0aca15845918b0b0da22f6440f89db13b224846018b7b07f642748058c4120e604bc2468f9e8843218c38d8421095a2c8a38dc5f70a1a212a256c00b164a159c112442180162c943e18c5d0ad6108458f43cf87ea0f3a210c66515aa0c040058b2510262c745ac89d916f60cf40f686a5095a1ab220fc00b164a156c1124417882e204c0058b25083e108459184170a860b3c1ee866515aa289c5938c5d163e1c6c36887919f8e2c2a38dc301103e276c4f089d91856319c4e38c0316f63fac31787d52266310484e87078ea6254a210c2bd0cca2b540058b2505f2157c2b387f70fe62afc00b8b0b09da0fdc36b8706882f107c2a18417057a10840058b250cca2b5438182f90abe159c3fb87f3157e005c0a284ed07ee1c1e59380b915d11c0e58e82cf00162c94591832d103e27844e387d50fa61ce43a69093164e212c398828d1bb11c06a2f8594883f107c15e945e883f107c21086488dc7193c0058b2508b6207c4ed8c630dc5) (ReplayFast.packedGroup 6 0xaf401b85670ffa1ce45b7846d15a90b0e357803700162c9440991830df50afe0178afb00162c941ee823786a202b60058d99164900de29f836d015a2afc0178afb00162c941ad878b0c023ad436986c1164600dc58f40ad805e2bec0058b25015a1e2c300823715d2213c9f389ff140a312c44882bf164e116c40f839b22e2102c39c82cf0f922c8c2d0893b16150afe0178afb046e2ba40ad82c2846f00bc57d800b164a1e2c3008e0706a221544ff8c4b070a0afc18d8b27102608dc58e87ab0ded0c6e300878b005e2bec0058b2510aa281444889ff1896243418d8b1f0f560da419642bf815a18043c5802f15f6002c5928e0710aa27fc6258385140a22444fe89a91856243429f8b21057e0e2c5938369163a3c5c1968d0b0c9e1c849618397049e41421b4c00b164a1a241a88a270cc20da41cec3ab11360c0498c438b80162c94409803706590e160058b25005e332457d42bf80162c940178afb163e1ee43e082bf058a33240178afb00162c943c586b30d7e2c74585881312762c9c39c877509ba2dbc2e78ad5153e050c1c5431b88b6002c5928b5b16461ebca2f42c3902a2b5211bc00b164a0e7440f40ad8f16180442789ff189602b40058b2510be2c9c22d881f005e2beca2f87b3163e1afc3608b0b157e11b42748ad4815b1e2c0058b250c02213c4ff8c4b005e2beca2f82c9056e3322017c00b164a199456a80ad0f1608dc591802f0c020c6c1618863164e116c4278eb513fe1b4c62584e9157d0db616593768587067411b800b164a00bc30080ad0f16517c16482bf277a0ade591800b164a1b4c36886b9157e2c2c5f28b1e81472d6c4ed8c631cbe27845d389c713521ae4798873b1a0a1c7c3e6879501460e1484042a98ea6362a017c0ad046e0aa45938b23056e1cf459087550ea600bc1b68b1f0f6e0b0a1b6c45b046e2c8c0058b25015a1e2c3328ad50802289c35c8c5d16b63ad4617816d13c227641d989c7174e300c130824112020fc426c82e90fa6487c0fb813285871ed4881402f85522c9c15b819d0cca02b411b8b2308b61cf4590878b0e9a2c7421084d50eaa17ac16189d918062144427816d0a720db48f9842f057e00bc299856b1d161efa1b6c06d06d914e60058b25046e2c8c1548b27056e20b422d866515aa0d9c55f86d3060216245ec42c388b608dc591800b164a2d6c2d082c286db08dc59187530eaa289c2f58241105a199456a80ad08b61cf4590878b084213544ed8c670a720c7c2c1866515aa116c633831f0192031418e819d015a289c4b9836d037a0cac21d865701f22c7c70e9221283645fa29cc66506022b5226ac00b164a0f741e78c5d0f6a2c7a210cad515d2106600191808553067443182a9046e2c8c0058b25015a199456a842108322afc8208a4d0782276c409884b18c62c746ec8f31164243b49928539079d106620c88630c891086332858a8553002c592866515aa1ce415b8b2710c60aa426a8359157e067420c864485531ce415b8b27046e2c8c0058b25015a1e2c3328ad50802276c4f089d90842318c4e38c0303362ddc3bd8b21163a0cb47988d2f1d7e1eec3e68d8b02da0aa4107813289ab1ce415b8b27046e002c592881f065a33443bd44218e720adc5938863046e2c8c0058b25015a1e2c4f089d9138e300c21086470a860e743e5442190c608dc59185f91bb22ddc8628d1d16410ade11b8b2300162c94056878b0cca2b54200861f056e105e36886b905872c2c5b68b1e856f116c0058b251ac2207c4ed89e113b230ac4e38c031fd620c41d98702846f02b443582370fb60dac59382c30b9e190430080ad046e0dac59382c30b9e116c435878b00162c9454f82b71d690dae3ed87dd10d61ddc6308c0f0bf2066c21a864706370b2c0c0853f002d0b0e22d80ad046e1f6c3ee873910d6002c5928d61056e192c8958649202a3e0a15bc237015a002c592819b032a1dd496186fa846f21ac1618b0b1706002c59282c31616306c55f82370d822c7c357942e846f002c592866515aa0b0c5858c1b157e0d64056878b285633b2111c86b1c5e298a05ec2f9063502e61809062815b199456a800b164a105c05e8b2306d62c9c2108223015a2afc11b8b210ebe02e458f86c10c1a276c00182b715d108de20b80bd1646108411180ad157e002c592823701722c7c36084d50c1918e62b386f10ff1135611b80b9163e105c05e8b230842088c0568abf00162c944f08ba7095b1b0448e40b9882e02f45918421044602b455f836b164e21ac3328ad500162c9436d8a3d0ff21fec0ca85670aca0bdc2198b0b00e21b5c05c8f7b15d108de20b80bd1646108411180ad157e002c59282370dae1b045858f53163d08de0058b2506d62c9c20b80bd164621ac21082230eea066c21a87ed0fe60bc439c870f015a2afc22d866515aa207c05c8d6113b22ba42e78c030c8e18046fa8b1f071a38c471480171c0a2f3a111c36b164e2c742568223161608dc3718b20846f199456a836b164e105c58e84ad0c1a276c0018ae9084208dc15bc38d1be60adc39742378cca2b5420b80bd164612b41118b0b0c1a276c2108c6310d61ce4716819b086a0be455f81c71e4d088e2568421017a2c8c1b58b2708b621ac20b866515aa159c6f28abf038e08dc4ed89e118c630ac6338003186a4da45748b210c72)) (q (ReplayFast.packedGroup 6 0x4bc4005411b8236002a2fac5f5001517062e0800a822f045c00545bf8b7e002a08ec11d0015048e091800a8be717cc005461b8c36002a309c61300151846308800a8c1f183c00545f18be2002a2f7c5ef001517b62f6800a89c3138400546198c32002a271c4e30015136e26d800a803f007c247919c8d631f0c0f543818a160e0210ac6b126cd015e02b8214804b009436e495b87ca25b243bc36119690cee5e6833a81730d3405c41f387e207ca015c02b10ed25663c78d3492ab175c812495190d625424a2c06d1da50d5e1ab929482ab05549f248e980de297a11cc02711d1046627e811880e708e4039493190c6454a116c6f90459037637680dc925f1af467a485b8056216a3efc0290fbd246e6f7867e90371b9440d41a78052069a488c0912085053e80a814e918b1be495448b186ba453203ac26f00e9229e543866891433d9437d489b9f2e1bea150c2a10a55223e6d8867e911b4cd42074889a68e0e12443d2e70cfd220687b852a90f72d5c79e48759cf61c0a2e2c5c50015171e2e3800a8b9b17340054871a5ca002a437c6ff0df23d2a28dc3fd0f261bdc02d859d0ae612c4480894b08f6146c7e0486da2b6215403386fb1e7a1b8c53e8399111e35144fe8a05124222443df837b0e56102c059827903522f4a434c66907fa0e141f58da08c6f1ff43fc82f10c6d219e0eb85968187075c061486587324dd2263c4c714f9003e0078f8e887b003c21e485d801e281a42ac00f1af5212600789a0908f003c53a4845801e26e204ec00f01390066007801880b7003c02d482d801e3f42414c00f18fd206600792b49023003c5c3480f801e479a406c00f1f451ffe0078b848fef003c94047f3801e27723f6c00f17011f8e0078f388fbb003c9a44235801e08d23edc00f21d11f2600792ea8f7f003c98647b9801e48e23cac00f14b11e4600792ca8eb7003c88f471b801e3eca386c00f19b91c26007886e8e07003c56546fb801e2cc237bc00f147d1b8e0078b068d93003c43a467f801e2d221b7c00f06dd19a60078b4c8ccb003c4364637801e21c229cc00f103114ae0078b50881f003c58b43fd801e2d0a1c2c00f16750d96007870c86c7003c38441eb801e2d4a0bec00f08021f0c5988b510bc2167458b8ef9168605f457a8c7f22d60f8c1cd8c370a561e9c313860713e227ac4fb82e91a7a247c44888ff013a2e04207916906f505f60078b310b3a2c5c77c8b4316a210043e1817d001644e400786030ae20dc42f08a3f08021c3c4ff89fd1856250c419913d02ea16d41cb83ad22221934080838f0482235c55488c1016e043c0ac83fc82fb003c5988b510bc207ac11a883313d6300c1b1817d269228d21b1c60125f63b249af885304da4bc44f741eb9af207ac76492f101a23f120f5cd7902fa07ac854915106c505f629c83851b9e0d940be8dfa870b2a54733826f0a7a04741c9901523f105f66e7836522a20e140be453983d635e48a883650b9a136ca2290ef02f90d9608e853925e105f66198aa9182a05f400b436386ca048c1b1817c8c1b16cc2dc8167231d162e40f800313b515ee36487308187033c0614545859a26fa29cd03317a905f60c0817d0b9a2f5c0614533801e2c045828b0728762d5462e44e98612409a050c189014113563908a570e3d131e00189fc896f24dc4ff906f082231040d788ce88db2a2c12c445b8af6313a210cabb1dd62c0a20bc8fd1789101e15688a687b7027c39b4391813e490c1c8438b8a7e14cc321438582aa0f6a1b6c3030216235c7044325804e00a4192406780ce2bd21b4c4cb098e256a1aad2bd262902c6785824080a702c4029432d87c613bc20388c304c209e45bf431b98820c2405a800706f10b1e06c8a84857f0c1c19742b78d2a1a6432b847a844b294c6b84037a696075a017c54d17e100562b48b728017002c5928545044a002c592802f15f6005456a8357103e27645bd830107ca0cfc06c80370b29005640a82b7163e005433f8b26856f00dc5b68354844b005401b800b082e2c920add0c11bb10056591801515aa002c59285a1161600bc57d846d13ca22444ec8b7b18060d4430f83e510a232b43c58f53163e44bc4558a1502d610441609135059e2afc0f68361233d00560058b2516460adc5938225005e2bec0ad8ae90ace217c01b8d8f0c8206640c98847234e165400a8e1d15510ade0178afb00162c941a88037144e168458583e502d212dc69e8b1f046f26d468140ada82a207a01bc237006e18040178afb28be02b459182b713b2300c7ad8d2f15d2438459042b79646116c0058b25103e29345ad880d056d02b615f8b2708b600bc57d945f006e180405686af1c0e32b44ff89fd140a312c6158891058e0eac56a831b08da2c2a18dc45b00162c9435f8eb9163e369455f42c79062102c39c82cf05871fec31b87fc815b116c01786011c0e02b215fc02f15f6002c59280370c020d441f2881515aa204c58e885313fe34f462590c7103e07b418d42378c0200bc57d800b164a0f74a2f82c7057e0adc11b42bfa8be0b1c01b8601057e0c6c1618b1c8637002c59286cd0d661b2c55f8b1f241e2c2a161c00b164a00bc57d8601057e0b0c59383dd10a627fc5028891121a0c6c58586bf06d22c7a18dc3dd005e2bec300945f057e0b0c42989fd185627fc6258b270d5e) (ReplayFast.packedGroup 6 0x1c0c2b880670dc60e641c2882d133d0df640b88150fe504261be837b0216042438a82550482215c30482e8887f04042e4432387ba12a2125c86b036906f637d81778b3a3a2c2074103820605dc08381bc82f717342e48505049505de4e491de81eb065c07a4125824a2864247817702f6166a171c36725f1088611a87dd015106f608183851026040c1c2848b037a088433f83fd102e3cf4109800f0df614ac32a86f705c627f481a8ab51c420fc416682e905fa25744db875d0766032c4f889f3121a3c6446b89ad064612c40d28d0085c71d243a5873d0dee30ac4e6875d136e1c1413084af12f20b8c81a8ab51c420fc417e42e383fa27fc4498df7189e127436c42218cfe1c4c1fe41bd8cfe122c08186fb0e0608841c2881723be476c11a874b0e921784419871b191227c47ea81bd1e3208e2110c46d00ce1c0c33f83fd0caa003c2458103070a1bec0fb85e307ba0fcc1f882211846222c67e85710aea15cc302899d13460bf417d89a91b76255c45e8d01049e41d479e884901b627b2110c103070a122c2f183f107e61c0c1fe81f7080219fc37d86f70d861af42df91df23b6178411080cb07663f52110c7490e9626dc382828f05d222644828605156a012c1718be913fe10fc47782208bc71c0c1fe81f7001e34242dfc817109111b60818385102e0dda157c2af08d900de01b85948a43289c033448b82060c048ed41618d5e1b6c0b04363898a1712129c8090c0643ac4274189902a0c0479e410382060c043308a250fe5058648e83fc820719843f9810300ce19fc4ee87390cde0ff4389816107ba1f74075c861102a0f040d89121071e17d42f982ff024616fc038883b26860bdc00b86dd086210d424580eb0b3505861b1866f001e0ff408180670cfe19844ee87f30e8e1d1437d873902c2181442b89ff13fa34f444989a9031246dc19e86af0d6e1c0c129881510a9062637d86050ae615d400783fd00ce19fc37b81f703fa1c0c257832f048223e42f19019176a148428c8c070d5e094c371818918e5094e43082f91b1a51720b0c5730aea193c38987470df61bdc129860710ae27f44d488ad03fa0cbc0b048ad8df6181c42b89ff112634f41a28c4f01b211cc2cb42538e261bdc29b931d0ae61d143278c4f19fa1ad4336847b1296253c4ab84b1059a13341298bb5115a26ba1b1c66f07fa19843f981030cfe2774327873911ae27fc81a867f00ce0ff45f486010cc20f743ee867f07fa1c4c4308815078206c4890838f0bea17cc17f807110760bdc131945d275a1b749a583628e271bec3018eb282cb15c446b897713fe16cc5f38713015e043c0b288568cdf198408389dc873f048c1c741b190c226c2088c861078228d4902884b0f624ee2083c6fb0b3a45ec20741038cc219fc4ee87f30e8e1d1432786fb0dee1ce451381030c02180c3038605102a3cf433783eb020e243448581b105fa095446b864f0aea15cc1cf805f052225744638d010222282c4d7439f8ae615d4327839f1ed60dec0e08925001a26b44ae8d0083632434237826103623dac0e084b09217243432787a311ae3c642ba88e4820f3cf433f86f7124626ac083837b143a0e7c55541079e7a0dc433f86f704aa095c17e8261073e1efc08081070b92173400c85f30876242c273466f9e7a1bec30286070c0219fc32783fd001e19bc430899b13fe4d5250ec3830e4a040426285cc933719fc327800f0cde0ff4486889311ae3c642ba88e5054607d438182f928ba1abc6d48c7c91cb1bdc17e801904c207047b5466f8dc636241f1839913fe27f446b8f19124215d41bd825504ae0062081c67f0cc21fcc4ee8a27020628b21a5c61b0c32005a100c64f231506c60658969121a163c3378f6a82071a243a387450c9e1bdc39c83eb102a3cf40d8899b04aa1c548c588570aea12c425789ff13fa22ec4728241121a34f4490839f1e260fec1a581030402036c1a2499b83623cf41f5864f0dee21944cd88570f161e843d18a350e0621240e38a1d073e2fbc7b54a1d84c2090417e84af11ae202c4918dbb1e3a0e0a4cdc9ff13fa3c64490801306560dec1cf824090cb0fac1b886e310ca31320d8cf3d07d60dc432786f7000e095c0e08e890ae2266c0d88a350dc631341cc8a1d13fd28d643091aa83631c0c42481ef036239e24cdc78b2586215c0ac89ff13fa24344908f6b13360e0a516c67f0cc21fcc4ee8a2707fa003c40a864f260227f4009892113fe3c64449890d07d6462c50287470e8a1bdc79e92290e0628b4257823904820e7c7b583fb06f619b40818255236e31f40f68541081e24e44fd4a2d8c9e095c0e081fd115928a62ce840e944f0c0c512c8151e79282e4948382940f02748c649fb9e7a21546a749b3960a26cc58149ef9f9e2b2436b8b1493bb19fc334873b0709272633f873d0cd126fe23d894b129e0ccc0fd82cc8c1b250c25e89cd061a0da430649b98bae15c46158943225926d65e48848934b15c48188780869f0d441a7870293430d9c21c815101f125ee18190c289f31f3427c87d285cb06642f88642826704cc172405780b2015a306c8090c1925b62478a6a8af72a542bd40018e7a00022fec97f149117ee03589a48b4f169c2fe45cb8b4e17ea00dc5a7003504a62d3812889cb169c272400b8b96002a2e4c5c9001525869c3800a8dbb))) (q (q (ReplayFast.packedGroup 6 0x311c0b7861b030518368a18d228a13348c070804d22de022c00b82f31a9212140388509098116fe07f8e0b0016337c88284ba8b5b138439742c992721bfc17c82c901161ec406e455d8dfe0be404a855d2642022a29fc191258512e64318dd90c95118e43082f921b21ddc6308c0f03c5102608e800a87bf3a1c69740f5809a118c07a822c874f1af435c870286fb2d0439e8b4486b30c4c1ac887486470f3c1c74311a3e20e3a187c5ef0b890bfe36e85c885d70e340334289861e0c420fcc48f08a104262f685f100e102f643580bc802b058440b8014812f0f3c2194015812e040c00a810902c2204c29589c910d60a2433f87391e7a0c0411081f90bda17c48f9807105ee0bac35786db0de60ff438181f706462eaa175c86b1c9a200c1e78bb0856b048c30985c8852f0e7c00b41f98206025c0b08109102614ac0fc89c8844321ac42486f305f239341e78bc883f321ac0f8c19d0c1e19120b0c0970212005408187390fe627742f781b0812f19fc084801502061ce437187dd06fa3cf442a830102c21fcc1c2882d13ba17bc39d87450e8e217c425839723e2159404b821b12122dec19f80d902cb183c2ca40978602187c37b824104c223344808165095e235c4b98937122e0cf404b833e82cb0c040e08c3b1212319c5bd8935067a47b40fc82e10c1e42e4204416186fa21543ee867f0cc2477479e83010dc61bdc3a58749046a16ac03f841d121a3c6401680cb0df90426084816123ba27720b0c1610dc60054084852b0ae219fc081861f0dee1f0c4098815070a20b43ee8f3d10aa1d143a3830112e6235448b893512122ab4681821b04c223344808165072e025e04b822082cb1f7440a8f3d0dc615c41808973122e340c49f894111aa24244c7885510260e1442f83710dee1ce442585cf1bb20a340f8870302ca24ec0dd82ff081e2f2c83586af0ff5059637b86e3070a3cf442a8571060225cc48b88d5121224fc4a081f10e061d143a3821b048222e44608aad03da25949c7880d0b1e03240b2860b01b507c63a287470602086c12088c10ae2071c8f683a7209607c2146c28d05d64c52110c99f08120a9c1704161802a042429581030e720f044318813109627746ec85f705ee0674259843525b2005c14b8bb71aa6164a0aac8630782212c6ec82f709da200c72687e70c7a12cc00b41098ae200541b881030cfe1bdc39c82d113921d2c2eb81090e06088443582b5136e23040b081550336065451e83fd03ee18344ce8cfd189e1b0c239840f0ace200c25c82f7253d055608182b5044219fc37b874b139200541b8857105a2175c0848703136e23040b0873907be28f4415942f07ee21ac8c885650c8a05542d343df8cfe0dc42b885d70e06058443586f707fa14fc0fb860d23e626742598cfd0d86103c31c912b0f81058637b86db02c20ff4306899c856b088414489c9020621ac08487030cfe20ac2b880150e7204ac15a83fd0caa0f7c0388565033a14fc3578c2306023cf41dd84b328be464229fc56510d6200c3fc82f127d2005c29f919087bf04ac03782f70b4e06741ef45058ace36121efc86b09a24b64a2e8297002e1f846a98646856b04ac4e48103044221ac16880150e721b6c51e819507be0ad403843df8442040c4e482d10db61ce451e819510d604242eb867f0e8615c42b2881723b6212418083b301960c7c4848649127a2354300928c85132724081886b05a219fc37b87390f16003c36d8a3d0ff61fe40ac82f70aca15a4038812b136d088608487030bae19fc3a186f70dc622148ed4135a27a0ebc4f888b712d204d42c741f186d24262084c9c905a215c400a81030cfe1bdc3798109001e1c4440b8da5199e3cf400b81f105121b8a084c9c905a21bcc2eb80150206042440b8da5199e005c11082898de621ac17c819519064b62084c9c905a21bcc2eb8571002a0dc4081867f07fa042443582f9190647cc12541098e961bdc37187dd015221441d789fd136e230430640158cfe005429587490e96027403386f707d60a242eb83df13fe04241d28b7314fa31044db87a30c160ba223cd1fb0aca4642144c10308f20a2430785050b9a17242f6848a8a0b183c435907f033617c4322448b8b26113e2278cd2802b0a24081847910d60274033867f0e7212a41c2882d002a17bc42583d50c1e41fc2e4401587d615c446b89ff101624a43a387450dee122c1c1837b0262042c00a8240895320ac8ee448b91ae27fc38a8b7288f327744e491dc87bf15c478c88d70cba1c6438b85ad124d042649189ff02110a261be88551e7a019c37183df0cfe0a243f9852b0cc2000c49a89fd0a561b8c37b85ab206a24341ce428980ce1b8c1be8f3d073221541ef809d020619fc41582890bde204c8ef882d0e8a1d1c24584790382095c5f78c3a89173cf418f8909123e1efc307843e88f3019c79e839907be1bdc065823904823c642b988c1124613a47cf87be851320ac03386e306fa3cf41cc885507be027433f86f70ae2122c1fe8655082621141b6897b11ae407c4ce89090196248c0ff81fd18760dec144871523be1d14336823904821a4c23c82e88917122c109857100ce1b8c1be8f3d073221541ef809d0cfe1bdc34484a91d2621f446b901f13fa24244918c3b06f60a248cb8745021112a6409882c89170df479e881308db) (ReplayFast.packedGroup 6 0x53e6ec8863097225142868070812f01048dc406b9092025c44686f900d5025e2d08096829b1dd40cb83bf02e101ae04b834d109201ac42a8347028e06747aa4147809a348c3b380ff002e44dc0a8916e812f01ac4248855068e3cf4180809705f21dc43ba87730ebe14ac0cb871910ba1bdc39c8147079e019c00183a1156248fc8b189fd14ca27c40b3825704aa214462082fd0e3a12c446b4147832e0be439c842f086e0e5c1df87d91062299403389eb0c02458c6018647049e214400b9069001d025e79e830100d61ce44248855068e19a4409852b05de1bec33280970322065c00b902d05da21744de88d1028e27ac6018e211a5e0a7c300814d029e141c2e241478a5620c43dc8397079e10c204bc81305de19942958f3d00d61ce442a8347028e27f461580031062019c1cb8096828f204c17786650df614ac3348f3d060201ac39c884910aa0d1c710814705da005c14f814f08660e7c1f58067077e47cc816850710ba26f469788d10c021dda1cfc6fb1d7e214c33f86010c061ec4816429f8e720f741e78ebf10a6214462080670cfe180c3cd82bb05fa0e84558923f22c640b446388f713e21f14095890d1ef9051e37d8439086e405414f83dd079e214c1ec86010c06051c2e442ef902614ac3348f3d00d61ce44248855068e0674177801705da1da44fe877b085e0f741cf477b868e215439c8f3d102614ac0ce806b05de005c42482ed0ed227f4334877b00ce0fac1cf477b90261ce42959015068e215479e819d00d60bbc00b884905da1da44fe8669077e47cc816850d0fe621723b4cc2b000620c4033839707ea10ba1cfc8510f161e4c4bf83fc85df3cf442a819d102614ac334830100d61ce4424821302b21dec1778397106227c44f58d3d18060e7c3b4902d23e6051c03383eb22c6214c8058ee91882180417d818311ce036485b8344873f204c39c852b05de0e5c41889eb18060a7c80a8855033a19a442e87851a5e143489242ef90aa21240358f3d0cd2204c295877b033a1ce41a38b930fce40b4038885d05de14343f989fd18560e7c3dc47f3a24a34ba3f3c855068e0674424806b0122517c3b3917505710e7e886839e8f63045c2e4477b87ba0f3c0c08067000627f44288ee90f161c441fe476781c2348a323c1911422038414f8d91030518f602686f90985166e32384b58a1a15aa060c2f3053e0dfa035c63d109221541a3806b096a030420788130b3513060268095014a12141fe808b1c7a130473b82cf1c16150c29687d10b8e104c4e1459b8df20134462861f0e7214ac3328d1113d6300c2cd87850a1a1444756459ba05a065c2cd885314fa0f7403383bf0865166e300860309c238f40a985c4818312d479e863d0cd201ac30f873910aa0d1c060902d0ece14ac332859b0c02180c27085cd029217122cdc54f0256145c200859b0f361dec41789eb13ea300c4c38e21031618c23bdc5cf0ba61384204800b264e38ca2cdc8d11aca213c27085cf13fa000c2048066818301ac31e84b50cd2153c79e86f70c3e1ce4424821310aa100442e89bd102614ac332910707fa1b843bd8e170bce03042cd477b90921b8439c806b11a221541a38601033e178426e877787ba053c2e2459b9a5e385c4fe8a010bca30ac4e38feb0dd21f42060c30107e221444ff8d3d092203040a581ed120e166a25ac59f00d70d1c42a884900d60d3456b819d096a2174816871726ad1d2e27085c48e2f013437c855b1c7a39dc70d44b580d60d3442a8ad710262b8c0ce863d1fd21c3c9cb87170eee212442a88c526ad01ae31e884910aa0d1c33486fb033a01ac3bd902d0a5621744de874b07fa1c5c25a877780e20bbc2ac8642896b195439c806f05e61c6426e84b50b9e175c1b1474b8c7a40b44de885d0ef614ac42a819d0cd20254049873910920d1c370874b00de0bcc6b3829f0e32081421784dd07fe173c42486e10e2e175c8f082fe8e9740b442e877b0a5618f442a819d0cd201c417785590c861c5e30086110bae385a035c6fb0c7a19a439c806d00d61c5c16788130f0a215442486fb102614ac0ce85170c2a1d241fe87930e960fc41f982fb12de1bf488689f3138e1f3435d85a48e97214426e8a010b9e271c32185430fa11d26370849123711c5e42488550e2e218c3a2c3d503c51c5e1a3885500da3cf40ce871900d604ac180863d0cd21bdc39c8849042610043c2852b0e2e1abc37c90d3081e0ff43c9885113fe27f45008d3d112630ac4e38feb0f9a1f2c2a586e903fe1a641a2847301b218542cc4717868e2154036819d0e32212404a86150e2e1ed43884717833a022c1fe840f0d761e4c4288b7509b918f639c884910aa0d1c17c86f30ee21dd43b9875f0c7a1c5c4a886fa8e2f212442a82f9068e0d344a88ad68c7b217442486f310aa0be404a8717199e022c31e471b93fa30ac6884717868e3cf429581970e2e1c6430c8ccf07fa003c81a865509ba27f425a85cf000613142e3811d00cd1c661ee83eb085e47cc033471791a2333c0074715823a1722388c6e11f0249141028a788dfb042436cc4e10c2217121c5c6430ad614b41c587328d7b181c302884d0fa60a143be820f026519be26d85c4844721ac60783d507823184a018565264e489c9bb82228cdb024404a8ca086570cac043463d8b4622320b7c0e10322)) (q (ReplayFast.packedGroup 6 0xecc13082df101a170a16fd133109e1364428420f9062378c4f58c032266214409983f3041d0486295874d07620724406812083f704b4035852b081e19a479e86f71092084c42a840103f6151c2a5849b11121ffc3a6882f09ba27c44f983f107e6264c4e3808305d21f3448282df00b22034475449b80d63cf4295931b00ce19a4002884909361abc35d87c707fa137c6b282a703a62444102931e893701ac33487190a96151c2958f3d06021bdc00288490936213c70b881913fe27f433f83b10766224c4a184df04e6017c6fb8e6d12ba13fc7a8449b80d619a438c854b0a8e3cf429586f7000a212430586fd09be1dcc24d899d174e30ac5008feb11c644cc53988508ee70cd40ff84dd01520bf43aa83b304c1126e24d869889bf0ff437084de8dfb01ac295866910920d1c42e80151afa13744f889f3066a224c4e3880f0f9a1b8437e47198a8e01ac79e852b2636019c42a819d000a21241098401068e153c42e80151afa385c26e89f30c020fc41f989c7135a020c48284a527ba0b3c16f871904f217b41b1872283f701ac79e852b10aa04b42078669000a21241a381fb0d5e1aec40883fd09be217400a8d7d1c2e27cc4e387078fa21bf616782a70c5b074c102824489bf0ff4295931b00ce42cc26f862783a616de1028f4089bf08cc1fe4345800e043a119d45f04650a9e3008233a3c229e20fdd31b00ce067437b82130802312400a874d070a153c2db81fb046627f45008c2b138e3e244194233a266213c3058609046507ee62480152636019c39e87550ea60c0437b840107ba0f3c42880a90a2e27fc4fe8a01076634f44498943138e0984139805f0fa622ec4ae86e9054e01f41a2938b04de137c39787b507fa07ec73684ff065e133c05985b889bf137c05580da8b6f0bcc1de82671c19153e0ce854f079e16dc1de8b928b6f067408485b709b647cc0a880708b6f4e8400b86130b89153e27085fb0df908ce62487550ea6020c17e890504c20b7c1d98a930fa504b6035852b081e19a479e8301000a215442483470df604b411986010c06181c30285b70a9e0bf41f8913313fe27f469e88930006019c2f084dd002a189c1fe86bb03fe38441a2454f80d614ac37d85e110aa00140358f3d0a561bec4248401068e04b411985b70cd2103c2a786f7042618b435d8811037a0ff2316cc490ea61d5413083b31c4e02a44f989eb138e300c35e4627a166179c3da83cf002e064407086238246060a2f3d0b3152a1cbc27084e309b60f3c00b91f301bd16de30386030c0219a43c589bd109a062c397873109c2136c12785b70d56019c2bd83cf246516de37b85cf0bce17942e48261020215ec3aa923f00cd08ce334840f0df6153c29586f70bc204e20c5c79b14fd04e609c863118e626144c1879b0f3230ac6018feb105e388438341399c4e179c6af412d8cca1bec295818503160ecc7138139025a27ac601891f127a0fec03386271032214c3c589bd07ba10cc39791f3098a16dc26d418b8df614ac33486f7080208cc31186070c0a062c3cd83f109ba1d4c3aa89028467199437d840f0cd2061429584010c5a385c33f877307fa08cc419881913d61e6c3cc8c031c42062a119c397074210cc21c8067079e12446b6823323711dce3c98819109e0e5c5008439138e0b3c52045ad8f6a16b23b4c6e728d11a0e886882f0c1e173c2c985c50c86124487240dd8d061cba049c0dd012615721bfc86306fe212c1798dd88e8b4ac419a88508e2f1cbc29e868389b601c233cc16705fa22ac08685b108c2235a336d45f2205191e09190a90af50d36164807680d721241a6800510aa0d1c0358ae30b4222342cf8ad7033a4b5471e913702a601b45314591904a12e2035c855069a167c56b819d109220ac03583470b42223496a8e3d014a44dc7a5886f087f1c5c0a3406b869a01ac7aa424d887e0fea035c34d10aa1a0c4da4005909221541a3806b000a0be412693570b2118ae33886790ca60a1c3ef45918b221bec42a8849000a0d1c03582f9049a28a22c8c59110aa21240028f3d06020d1c035888905f24edc80a886b17920674126840f0e7236dc4d3864b23e606043f583ff0cda183c1fe85710c9a1ad47fa4591868e2124035800510aa0be4126880c85df46e40208594853b0be463088610e89093602686ff195e0a74126400585de0014207859107b1170e4ff89fd132630ac2e186788b2301ac177884910aa14e4286c19d029e03021ecc59d0df5053e3b7814e85df2124002806b10aa0bbc060829f00c3218c5bb806103c63344176945e81830674060877e85df00143348f3d00d6222439c884905de0f6442e89bd105a141c2b8873900ab125437b85750ae602941fe82191536318c4d48d3b0ce63fe40e080552101141e180897311aa234c7fa89c313fa263c4d687cd1a5e2dcc33987bb0e423fe43be81c111050f6642a884900d62224002829f0cd23cf41a38b7700c2141c2fa83d88a0f1bec18085710c06368c05283fc87b3065c02681511a4616fc909839f8b221722177c0050cd2212403580a50d610a7e05287c882e3318c615862a800b01ac424834d26ae00140528f4a800b01ac1a6884910aa00142cf8ad7033a030643180c10f06143425c400590920d3442a83470eda00147aa4151823a23c40ab80cf09c6002a002c6830009) (ReplayFast.packedGroup 6 0x181c30289f109ba455c29b889307e2089462741cf833a0424040c4c1028d01be03580650a562124024804d000a21541a3806f0c0202042e781cf0bc2175c37d854f033a4b5490985c8839f01ac0328849053e0122040c06b00ca0124424829f00de0194024806b000a212442a80a50df22314330852b0cd2013424a8f3d0dee0d1c1fe87932636019c040885107ba05fc37d86650c0606b40cb822d00e2352426d9408835b10cc1df820e82ff1be4462804d033a273c21f807081030c044ff89fd112630ac7f5875d20be20cc1208273063225244a380e51ae2201425781fd0d3501be387806b00ca14ac3348049092a3cf418086f7109202943e483fd0cc21e4c42789ff13fa224c61580031fd61d7482f8241052209cc47a894912e2251c03786fb0bc2206418c831701ca20142b984af03fa22bc34d825d010211ea072c96911ae34dc2c7406f8c3e1692032c849009201ac79e8301000a21541a380f900ca303c0d6888902fe212c03781cf0cd202941fe806d009a03940cb8a6f1a4616fc705839e81cb02940268071041e0bcc21182432476039439a80fb09c6075a0e7c6fb009a180430185c50b9205bc2708e0b006e005c53792bd151901be0d68889109201240358f3d10ba005441689bd054a073c03742a58cd215c402a81cf814a07aa0bfc1ad10aa01944248005009203e40268347054a17d403882f3014a090c47481cf02fe180401b417f909201942fa8071000a21541a38049009a0bcc0d680a5048623a40dd888900d60ff432686690f261ac40b7817f109e27fc4c991a082ff001442a806b02fe016c1ea938b002d0f7e9c5846a87ab17d4038809508d50a962e5819702a638f20d6c06b095101960248849014a01920bfc06b1e7a0c0442e882d07bd01be444806b0cd23cf442e8015105a26f42834065835a21540358849000a012407c86fb105601343348f3d06020ff43c980650c02180c2e291050a06136c261863d0976217400a882d23be1abc239805521e90196035885502fe21240248005068e01bc35786f900ca2222036c5711b4501961fe806d01f21bec0268669042610041078423085a090c890806714fa0fac4348a0100ca271c0ff81fd0a35090e1eb8c3881cb382c072838f0b2e019c2398868841f0134306406f80d620ac8ee885502fe01bc0368849009201341a38caf085210b428441ad907205fe4248049014a05fc2f9857100d60ff442a8849000a012407c86fb105619a479e83010c06368c8ef417f90aa001442583c100de01b44248049009a01ac334834702fe114c11685031112083c1fe86b1054a06b439a91b307ae2a2412184271c790a963268049092a01ac3348f3d06021bdc42e80150f1a3fd469d85750ae6318c54d420f814a21220bfc84900920294002817f0a2a1314035885510960f040338849009203e402686691e7a0ff4107885d002a33c44d588930c7a12ec3589364841f131437d882b09b6477c2b885d10c9a501c4a086030b6505fe42a8849000a012407c8543220a155c0bf820f0322005c9d0806b10aa0014152420f80922154424800501f244142a1806b068e05fc10782a590ba0ff4334878d002a212c1e0806710261ac46b7420f90960f04037806d009a46cc54480fe82ff2124052804881f3218c1bf94031d0a1584607404980d619a402482a50df612940028855033a218c424837f2806303c1e083d307aa0d1c32284b90a02156410793a12366005c544817f01f1083e035801510ba204c10744a590aa2124002837f2806218c0f8446b84ce4c941e785c108d50a5e2f390b30f6a0f3c14b449b89c20f3a1e8c60702590a960358a28841f01ac2078f3d060222243ff8e5c840b37dc0968657065d04b66fb86950d2607fc2a0405f89fe3a94197404980d614ac3348f3d06021bdc0028849025a187c024878b137a1e4c3cd879907fa017c444874d076a07ec03383eb00060e849c2923f13fa299433c89f083f742cc33641218a6a1a94102823280bf1b8439783d10d0e074c29a8232809304b4035852b081e19a479e86f7000a212442a834703f6173c02486af0d7620441fe805f0bd6175c2f4826102420b7c107885082432124002806b0a563cf44fe800300ce183c090420f8a56175c2f586690dee084c20083eb07e2019c1078601109e27f45008c2b138e417c374854f002a1f42107c5cf0bae04862e285c907a2048c34381d309ae0bfa02fc6bb07fa1abc29583471fd61d544f989eb138e300c42784a50e0d01260fd85cf10aa04b40ce806b0a56103c3348f3d024201241d88feb0eaa27ac6f08c030a864494427404990aa01ac2958f3d000a21241a3804913fa280400189c700ce017c3e580150bae153a02fc06b0a563cf402489fd0006019c50089c7135227fc42a800510920d1c2a3854b041e175c03586f700be25742958f3d06020014424821310aa10041a3854f10ba005478c93dd099a1ba41528722841f084c20083b30bba126c107404990aa01ac2958f3d0dee001442483472266213c4288b7300ce17a402482df0bd60982024c5e90dee084c2008049076617746f0849b8a9e0052024c6e9097e09843e98897138a012448c8587094d048642a806b0a56103c3348f3d1092084c20088890e9a04846f087cb062e27144c98f26824314ac3a6840f0dee151c2a58121041e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18d43ea43198f321e6c17d88e70f261e2c30f839f06a22d642d089db13b22b9c5888b7b061222ac2b88318873f0d3c3cc879b05f6239c3c9878b16b2276c4ec8b7b0b422c44860830f0ae20c64180881515a50d3e40a8004866b04c42dc40dd96ee037218cc33d12e626549cf821306c90c3e30785ef061e136c27191f100e20bfc08e88f0862f103440a8d38860b05640d7860f0bde0afc2e4874b09b6047400b8b77007e01c2175c5450f510a7e14f8886855f26a42098cf1054b131415f429f90260a9440882af053e1b8c00a8067101a0e141f1944b15010a7e408829e855f3cac33442a590260a944de86690cfe00543718371102220341c2882d1502263c6318bb913863fe43a084c5055e3cf415f85711502318c4e1898f1772300c7fa830504850afe307830e855f0a9433f8669070a26f400a8811101a2a044c78bb91782093c6018d1d078d0a96973881310223cac14fc78f0b4236bc57c42439a5e3afc3c78d8b02da090a14dc9211edd0a5e18282be8217042c1f0428d8e9e345a13bcaed1ece1acc55c80a515dd098e59486cb161908c61188afc84bb32b457e424589b6191c005401b80e247c4131801b071a183c93484e70b89090e1578bc084630f8c575407387c62bca00dc263144201cc00d422395fa3d346d742219eb63c8a106c34f23ca1b8a100c6031d6907d637b82fb003208c44a68f870d361b0c23d41a98ae21c3c00a86f711a6235c8c589ad12ee0fbc39084d50bb208320c4ca0700cd055624487b30dca3e047358866815718049e1409b902602ac04d83fd0bde37645128571013a1c3c41688d51212235c4d5838500ce005437b83130252001478981550f164b0c0ac84d482ab1de442f87fb09da0bd423640ab81360ff42f785711bb21de42fc85f70b9e217c387801523e2204c40a8385105a3cf4002830111ae25cc4bb89ab122e02ac3c581290ff6055414641298d5e1b9c077cd0f0e0502ae38780150e3e1c8426484cb049e01cc1c9838d020204a400d83dd0b6a02ac19e860b03520ab400c409b9bb21de413b885f0136159c6ad87030312148440983850d6e1e7432a870f002a1bdc1b888151e7a0c141838d59131e2f345dc81f5180e1c7c6938259088203ba0c4c09b1bb21de442f85671ab61c0c32a85ef0ae21c3c00a88d5131e204c40a83851ab23cf204dc5ef0e1e005420781890136079635a8e5c839f103c1c286b50e1e005432a880d1fe906461fe885f0f3a19540c88c0f036a1c0c0f2840f0072159c6ec81cf05ee1de4357880283cb217c32a8191181e06d4381879d0d86073c4258771070a20549148f3c839f06742f789310ae20d7c6a38f3c832306742fb8db682f317b408491fb05ee1d9403d8438825b1c34398409389b61cd2040c5d7252101965d787bd058a41d2024c3bb052d00760c882f91006457c61e850b030205e42e3400580ca212442a804905f201ac0028347010200cc295809307fa073c29d8bc9072e00744448201259215942af91f3025a05c430792c0825b103c35a864d1e7a019c001899d107e245c1ee83010dee0884111892311ae079403e87a7025907962bb81e502b24b3400b41e583ca0bec8c388bd01b5088e79e80670006267441f89170dee1efc996810b049e04b439987a709ca0bec21d88bd03ca036c8c342218af2043464f4201979214ec17c90a90f5a302430b83f7057216648c892570536293c3f08244803b2f24435819d01260be437989d725ea25448548c0928be0ae42cc89a1003a124a0e7c06b0df601ac0328a2882e3138c397412587e21e9c0ff8a7a81270be437380931dee4b8c74e845481030194024806b000a212442a8347002a020404986fb02e2044429581cf024a1e2c96187b311a203841fb834b0c45049642a8849009202040b886e704020f3c9c480911b3e0492100c4910d45073e0c8876882e30d1c42a8849000a0124040809300d600540328067039e46ac29f8170839f0fac37d86e705f23cf4430852b08320e8491f8fa114ca1e2c08086010ffa100c35185c70a163a720b8c06b00ce0fac1a3885510920014024808101261bec373885d00ca0be479e83012356200c8af8c3d08721e2c9618fb524ae142c0c081791056171c8ef86030ae20802049c6e705f22f248cd895125863024614408180d6019479e800f0102019c20c804900d6001442488550a56024c0ce814786fe088c5e4409380d6019c03586fb0a5621741fe8655001e00542078f3d06021bdc40991df101a1ad47fa8a810aea263c6018bcd07a24c02040c85d00d60ff4007804910aa0054032840f10920be479e8301000a0d1c040852b10c20f048ef837f086232ac1e7871308e618642c9408180d6003c1fe804910aa005442e8065081e3cf40028081070a024c11086fa81271c6c42883350bc220bc615899d2562127462740818caa1ad40b8899d13fa1d12032c84910aa012417c806b1e7a00141a380930dfe0b2449c807700ca022c3cb87fd07ae080c8a388610aba158c295806f23921cc4007841905d501be37f88c500e2065c0a3406583221d9a024c06b10920124032829f00d601bc4de801510ba019429586691092012479e830110aa0d1c46286f90102385c2f085d7039e1bea040c6f9092a3cf418086f7014a0ff411286fb033a38f40408153041d089632a910b0bc2) (ReplayFast.packedGroup 6 0x2e9c4ed8073053e2dcc57282971e6a15c48998851109e05b417e82fb01462c04326833918f1028e4a68297143e319c24a8689058a205423e8abb15a2071c11b80a2853f04ac57f8a1f020200ac14d881f13b22dec60189db18ce01cc3c58f25030e3d3c55d809f0e62205439c8ad11082071c7a2818b046f412c23042218c1e164a10ecc531e9e1edca2f412b82560404039829b103e27646018ffb189a3f643008c5d0536207c4ec8c0316f6276c5b68aef0612427418d412b80560a5c080829b00e6187c095881f13b2300c10e93c51669087640f89d918064c2462f881f13b63cd44ec8c03035e27944488b7b18ce1e4c426881515b60c049e6821b155a1f3c1eb412b902a040414d881f13b22dec601812b258a2b6430083e5046d04ae080802b058a1224039829b103e27646018297251e3cd40d782e912be0bf4461837113c2271c4ed894312ce318c24a861f02561e2c62f412b8d5a027c39891bd0e6e1ce409584c503be0e7c2b8845d0baa4452039c8a716722c14080829b043a01cc110429b8d5e401c0f5422195e6187c40f89d913ca300c4488f5b0c022db45a08221142a0c5a110c64d103e276460188510f4e276c45585711d2643720e0caf3147612ac184909d038108760158101052e088440f821d13b2182460191c710a508860f582c5108d087610e881f13b2300c8e38850843b04043c5822104390a5e187876f068508863578c7503d508768e3878b167200ac30f881f13c227644f28ba718062dec4488305043a2d043d3808305d22414465822104a2063402c919284a3104442c840c84430b040fb80d918f6326c984421d80561c3c344881505d602e456f41c18a6e25ca0b1c8150f21028e2b8896718c625cc14b8457089219d42d4932e8133136c28a402b820200ac05186e30cfe19a44de8385105a019c04c8f3d07c619ec0b182a48133040401580a30dc6019c1f1882d070a26f4334867f002a125430f83130cf6026426281eb16da0afc300809d035102661f18d890cf602644ff89fd1402264c4d489c71a1a0c64339418789120a6a051c21d01462ce49a88aed15b221542c28c5d014a2cd2051c221092a187c0518a1f1e3e2c0c58289b310aa2b44572864f1a56406c40f8eb51a0a070428e89d909ea115c2a485508147028c14f818704a22bc20c3c0a3053e125430f873b030e27fc625930f014a0c1a0c3c73b251e3afc42a83e9030d0a7e3c584150f1e12249e9829b90420956a2f8b6c81472bcc051825190aa47a210ec21d15fe3c841108dae843b0874110c1eb014a211a10ec4950c3e088478f8b03160a26cc5728fd913fe27f45008993189626a44e38d0d05362d647fc8bc10f961f3428c825504a2154410e903c8443125430f82af05b62bc49a2829f13b2300c110898b25050b6e189878f0e760b6c4ff89fd1402264c62589a9138e343414d80631ff20c665e087cb0e8214640d288e085b71e3c7ec42af9b5e028e05189ff1896229c40f40a3882a2bcc4c582208057040440a802b014626cc00a81eb082a36ba051c101102a00ac1b8849505b6028c79e867f07fa0c644fe8301055d0c6620a83158fba2142051c0a316062cfc56e91cb13b2300c9e240a3882a07ac6e380a315fe2cd456c88552396406c75a8c5d13b6278452584d91352271c5d388f70e421d0480c8694814710541838b0110aa2b440518b5b0ae2050a183c61f060e27fc6258005103d0c1e20a8851251e0fa40028187a0363414635845d030d0b6e20a81eb0cd236bc582402b86e2125430f8489058a211c1218015136647d49878e7d13b627844ec8c6318ce271c61a8c0300560b6c59b8ac70ea21d3c16e81c726d608ac0f680470d5a1e2c80b85430976114c33a90fd0ca6194411c42db8f1e1cec39f8ebf251e49f41f487d318d6061a015cc6718c6211c5a38b3915921d1c32781c7279a412c33a885b019600aa121c8470fee090c371867f070a25643814243a61e39f44ed89e113b2318c63389c71806090c5818b3715ba2b1c48983571e8a071c76b8457100e194c11c8320848726a4631878f23aa1f3421082db24fa4f3412142c589122db4a0786ed0c2e517c8f0859710424f44162905507290a7e447881e8537193c5bc414393b627844ec8c631352125c4e38c030f76090a080c81306321f7418c8385101a2044334840f0dc61bdc14f814307fa1e4c40a8f3d060e17bc30785c902023bcc033829b06850c1e32687930ae221444ff8a01132625a444988d7138e2f2c8a58307062a071c43f858e868717bc15f830f0c1e17243a584e30792099c09180170dba0e34165937085371e4c39c8ca71a75050e18c86e3053e0f8403388151e7a050c1da8399060619b40f487b70535050e18c83e100ce1b8c40a8f3d07320c0c3448385102219a420786f7053e1ce43b78b771eea37640a183b5033212d40028643178e1804a2f86530ca2351415183d70686242406489fa82870a7c3b78dd916ee183c2e4874b106e050c2cd43e1853e0f84201c3b503f50f865bb81990ede37641da84b5106e192a1ebcc0316f6310494781af0a4a2ab218ccffd07ca0c621eac5bd109d0f1e30980168633204c18c8bdd078d0f4600b81230b910c66795829f1a660f1c4ec8c0306322764601878b060a2dec626816b069e16847848ae6878f2044664439f8aa2)) (q (ReplayFast.packedGroup 6 0xc0c1cc930713f602ec18e837b019246b210ec1cf10a207a60a087dc839f0504334801b0dc602843c58793102a07fc0e781e913fa250c3ee801b014205041fe86fb043a17442b8859d0b66103c26284891e9e33dc1ed421d82820284387801b01ba21b20ffc7db1e7907a600d80a102821b8c0e78141195a1b8a0e7cf3d0cd21e643c586fb0c06213406e80670732127c79741418036506400d8141102a21542cf8b2f1656061e1f28c5c81bb430406e85f5079604742e48aa9069505062cf881300362bf40c389d91806050462f4187965e2ca43628cc915f9050600d8b2f0f162ca43628afd07ca33244ec8b7b028207b47a792de8283006c40a83888143204c0c3867f03d20ff432a801b137a005433486fb0dc61bdc1c281eb04ea08640e789ff13fa28045018993112626a44e38a811a1a19cc6ae8b891a4e33c468387cd0e8206944e080a11296236c47b895704c211bc0e590192102032c1d4814083d3204c00d81870cfe26f433486e3070a073c50089c71a0e1c0c37d8275014a103a0e7c187137a0c520e4cafd113633220c3c813030e006c0f5859f0445061e40981870036506475592ff0b3e08c45968b29014a4e6a0c3c813003620540c3859f2851061e1b8824302c7029497f412b84ce0d52055d3cb15de2b6c2dd885105560f32051cc6724be25ca039c35b1da900ae3598e7280430aac3f4401b805601cc3ee801b1026205479e8301000a1c3c371838500420ff432680a300ce0e640b1857111ae202ca0084e906da248c60981ff0f7e0dec6dc810d01b61f1447d88be81470e1432688151e7a0c043b080a3251215c44058dbb067e03643804021870a205479e87610dc6217c3d580210e62019c127852907320dec35786e50dce248c406841b0e05006e40980730cfe20b400d800f00e60ff4015809b0fba217c40a8f3d0602058c2b881cf0156462a00dc073105a19fc00a87dd0dc61bdc015801b00ce02740c3857112e6235440588d7122e242449489ab102a3cf40028f13260e042c26a810d02031e841bc401b80e60e14416867f002a1b8c37b802b102a3cf40028301003615c4094897311aa235c8038917131e24244d5880d1a3e086c33b81ed03921a943c592c30e3e1c840ac840680e7204c015812b02c6040440a80050ec2217c0398aff16022b442b8864d060216844b98af9122e159c0f48ffb17362aec37f8d5b241a3764a2f93c283d31d8494491a70cd901ce015812b02c6040440a80050ec21c3c42f87c300e63fec8ad81e9000a24cc4ec8e59103e168410e8277079a0b3c49d8bb3162107a66018b7b046e3f64930833d0d221a3c3468571067501ce3b0928928be058c40a800507ca01cc40f85a10ae2087418081e90b2a25cc06c833f1a7a27fc428878b0d162a5401b8b1080e71d8442f89d913ca300c44888510f1614f46ec8072825700ac08088150ec21c3c3d580210e623fec12788130022456c34480050f8604ac4ed89d91242300c5bd83831fb23134620816720c60baa11bcc0316f606bc082d0630b75040640981051b8e00ac0b181011ff62054002915b046e287c5818aff15ca2b44580857110fa1e74359901f131e24248c587bb1a1a07fc78986090c16254a11bd15b000a371c7fd82370b42207c2b8821d04ee25cc46a93790732245c4fe89090c12182c18f8fd901920de213bc27715cd08de4ed89d918063f642b889d1267104160808ffb0056204c0c3881522b60014082823718ce207c35785710b4225cc6678297161e122495b823a852f193c331891b15e108de8ad80051e7d04168ad80050d121f0c4ec8c0316f63f6484e90630f1616ec7a9810515fe2b9456885711d4504161a8868913b627646018b7b035e08dc4038104846f15c44b983091831061e42f88150bde183c15f848b1bae296a080c02b102a204c08081631b8e00140c38aff15a22c042b883012539061e6e3800507ca061c40f8571043a0c044b981e8843b439c56c418793b6276460188510ae24f648be416390be17bc30782bf27863554110410180562054409801b000a04ac4ed810116062bfc56885710c9e4f62080c3e5020104ae40f86af20b2333c0a28da50cd9040634480050f86276c4ec8c0316f621440d7878b1ea615c40808973020b418c2dd864f1a6504061808f42803700ac42f85ef0c1e17246cb811d0dba25f400d40a38ec2217c2f782450cf900863d5876110be42cc29e8dd9109647c42b292db0dce0082039c84b072e47c42058565088900ae409802a80d70134202402b869e01ac1c286690dc6040401587dd00e6019c04e80a307fa193477489ff1a7a224c46b8a8513be15c406c84730c1e1662051c09d00ce028c4288d0913fe07b469e82c70439028e3c5818702c501ce03587dd070a19a437186f7020200ac14d8495052e15c4039885113fe27f450089931126250c4e380a307fa19349ff812513be31e46fb88d7002621fc02b83011e6604ac30585b317ce08542208105065619c2095c64d05d226fc46c845707d9028e03587dd00560a5c080829b0cd20e140398851140a22444ff8d3d121a15c437186f70c3e0b1440a87031e7a1fd4180821b155a182430587ce80e71b8c3c5879307fa0b1440a8f4f0e063cf40f682dd038e3534556406b80e62054035407382562bfc080802b0536207c4ec8c0313c2) (ReplayFast.packedGroup 6 0x277c4b980131922110c4df41158ae2174493241038206045495e81d986961d2c1e8415b95da33bc573414f89c625b422841158206006c41b8b771b1a045420484e1002d05062c98d550b89040e00d85f50be62ddc038826707bd03e66b683ce818311843384061803603e403080c0816b204c05a81eb0036040c40a81cf000a050440f89db0ae206740a7801122b616146a88972829f006c43181e90c2a44ac0ad86448283006c0818815000a02d40f58863103e2764601819d06ce05049e3860119a2164c3248b77041e355429794088283006c0ce83c103d20dfc8d3814e820702d40f5801b10c6371c20a8103102a00140a0881f13c227644e38ba71806067432f8eb5042a1804a01864482832ce45a38b41159248a456f4103816a371c0f5801b102a001440f89db18c603040ff80f9072e0f040ec915b014502d605a88470206205400283b503d2004440f858503422ada096c01b03d21ed42ad90c10971040e05a8847102a00140a0881f13b2300c081812d1dea4f4a081c005103e27645bd8c0313c2271c4ed8c670036218c1e082171e6a15c40ce8215146e2cdc56e8ac7279a0c0442081f3038e25cc17d904b020508563c78d2f1d7e18041ee8649086a150c76f4141800a211c59c8b4715922b7c32781c70b420c0458a8489044215c46a140b5902a001410a8143076a050440f89db13b2300c5bd81e9002216842b880b5043907a600d8863079e43b48908dd903d108560f88815000a085410b812d0b4215c410e8b5913b627646018b7b016b3cb405a421d814a2c3a096caed159e2bc43ca86c516b215f409642178036218c2f782bf0c1e08843208501089d085600d83c103ff006c060837e83e316840528b1483d304541e241cf8036218c2f781f083571bb48034143853620420a0c01b0bde0afc307814109b62db42b58c0f091905062f786d8825f34bc7fc860106c504b639d8142822b006c1e083f710960e3c08a8b76820719441974079866622ec17e80db042d018e736851312e5015e45f80da8037204c03c805700c61d8400d8815020504ae1a894188207040c37186fb070a3cf489c86030ba215c44fe937912861c347e485b2820704ac97f94191df232b44ff8c4b020504ae002870f0f86180c57e8b2915ae15c4180812b02063be497f412b87ca276c4ec89730c9a08da081ccc90b3e2ca43598b2a80f3204c08183850dc6015c03187610e1e1f7440a8f3d000a0c04095807900ce0e64429886513fe27f4502824f121a2484448812d1876086c05d83fb002646b203cc05700c61d840a0806300ae1d84323807906224b3c621412b8206205479e8301000a1f741c2801b0df61b8c37b806300ae1f0c30086050c0e073c09583fd0c9a01e4033843d073206ac491893713fe0dec2058d89056209e4451853080f31d8432391f100f204ba095c05700c61d8400d87ab02563be4398872f00ce3ed41bb86e71b4a367c3fe82f504e1073e3008242835734f446b85371d5105062f98244825f090c2e485f500e1040e031805700364bfc77c941906a20f9409792250612167c5948b2b0d663324092810313b104be1f2806300364bfc02b8ef90b3e2ca4595812f0d6636b2097c76110a2214c3c5860102e22a5417f85f50e2d04ae03180570ec21eac39784db02e2191c8598a950e2e47c41c78c430bea0bfa081cc0316f61fc205bc377244902b642085bc80c7204c031867f070a20b400d81030df61b8c37b80ad07fa003c3ee8315016e02144ff89fd140a15cc2ba857d132634f44d488910cee349c0d2827b09620cbc2ef88bb11f21f6c68190c701b63c5480c40b7902a3cf45d68314815b018c02b801b020d028637284890d4d018e031801b0b3e02da031c01b2832167c00d805700c609744ff8c4b199245ec1314063803602843018b2900c602b205bcb29015b2cac359822280c70284301801b165a2bf4300805700c60f941a8885113fe312c05b40638c062ca457e860b0c121e8c16682fb129e1a2451580ad00c6058c56040ad8ae2193c4ed89e312e600c422b84cb1166168423e40a18b3e180400d8afd165a2ca40508b2b0d6604ac1f483e7102a16f442a8527015904ae3598da91ce5028600d8b2d0c02015c40a8855016e27646018afd18be1e843d185bd02d6028205bc81f0d5e0bba050c9d916f61fba02bc813028207a41fe81cf0cd2006c37d86f701421c3c1c281eb043a04ac2e88571109e368c4ff89fd1402094c05b899312d2224c10a8943138e31e44ef858f0b663c2c02b81ab1e6604bc2208a46825708740a0801b0dc60284387881503fe07a4050801b0d92037413b91f1025617d42048727109509de3b684db04861864a04421d83d207ac0a0838507fa073c334801b0df61b8c05086010c06181430388151e7a08740338243025617d438a412ba3e202845bb812b00e1090e2f9866e843b19341f18d8906060e644ff89fd1402235c4c9890d112624844e385730aea397c63c837b1e160ab447241e9902607a40a088151e7a0e14334801b0df61b8c37b821d0ae2167420780a50fea1c0a10ec1e90282205400d80a10e1e0874118c0dd0f6e134c1a590fe843b1b8c0ffc06707c621b20f4c0a10c0243fc269801b02821bec30181e9043a281444889fd124227fc48688151e7a0e1437180a10e1e07fc06e872b00ce))) (q (q (ReplayFast.packedGroup 6 0x22a2082d17f0305040e1f5909d020903e6178801681df159c37287f881d70bf40c58c6b1dc503762b88062819721ac60d87390102455c30785cf278502de2f48cca81430ecc2f580cb1fa9026e1d98c2f027a2f6203dc11d1c5a191a036c57f0839018600285670c3e183c67682e51f3a38b442888ab0f16427438b915a80ab161c33840478f561b9c0904039803614e2019c5c509c60bfa012c4e303f100763078b6c8037204c40a8033039e00cc02a8039004a15c4030806703d2006c6ec884304ce4e2a00dc01b078200941c28f3d003a1c0c423866910c6212c5bb8301008e066c1fe812d03d21ed400d88630782212c5bb819b003a1dbc9d283650eb6052c297848c80c300e40128f3d003a161202ac039004a0e1479e801d108e20b40128669003a1c0c33f8f31131e2ee400a80331ff2131402a8571057d015600e80ee807300e4019805500c2004202ac01b0ec20152030c03300361d84431837100c2500c6ec82f700f610d496793270cd901863b0801b10c6212c53185651b6e19040ca8555084e354c00b403980c20e144168039042e00ca01ccf3d0cfe15c400a801d0e06006c019886300da026c01c8067078206c41b58c61033612cc68781290d9e1a8c352840f090e0f3c8804039838e21f44c78edb0072103a030c033042e006c0198863003a01842d08abd0ace067401c80a1280617e46ec90db18c20bdc89587c1244e10d2030c01b0066218c0308b3701ba2bb41e0819d016d038e1e78017032a10ca06ec03317522cd40508d3280c3006c0198863033a01841e080b78966006c0ce88630cda517c2af912b04fd0186019801b033a456c0308af10ae20fac4438ced03720284300878b1b8e462a030d15b0066001400e810300c1028600d819d10c600e42b386e5037237641b58f9080c3193c0028acf016e15c41f5901f0b4207b45698465014100ce40a8032808f1e4c09340339026018400d80dd0066011a06ec061070a3cf400e8703000a19fc06e9229020e0ff203bc0770cfd037633f882d002a1c0c1c281c706021bec37b8669108e26f40f98d871e6234b40718e21109e15d42b989991386181400c8c131fba42d4065845e80c3204c03040b795ba2adc5678ba915b501860128061003a4bfc8bd80eb01ba02da075c01d16ba167c5948ac10cce2b5a06ec01b01ba29dc00d83c101d60e3c08e8c6081e345ec97f40618b3e009400d8005003a2ca45608ad7060203c45958103165a1d8403087ab21660f0454a857b041603e41c741038ae2071c366864f1a8503c62b88ad706022ca400e8ac1038e1b34515800500361004415864d11aa343c030898f12120dc433a845d103901de1fe800f0caa06a2030d3cf24f6489202ac1e90362157c3d690da803b2054409810300360154430829d069a4bfc00e8061003603c402a8861053a0d346e381031e7a005433f86fb07fa0e1437b840f101a1ad46558a8108ee263c6018bcd19fa0c0446a85370c0e0fcc42b406180aa040c030801b25fe00ca030c01b05f21bfc4308c85181e1d8403b80612151040e02a801b033a0a740a3406d8036064433f401d80aa1b9c00d82f910c200742448c85181e018496188011042519a030c9911a62165200ec10325fe006c02a86e7000a040c0308861070a3cf44068015105a0c0414e8463022228d47da806725860fac03685710039040e02a86e71b4a02c6667866c80db234c80f8b9d03da19dc0dd82e280c3006c43087ab0ec246aa02ac81510260154030806d003606ac431819d0a1a0dfca208c0f07a6134c2c8406d804a0e141fe864d0cd201543c9801b00c2050c79e8005039e0c042b8897311a6202c4ce8b9d1826277c6fb8e5f08e601b42078bc7051a11d439c8239063e0e5c1bf406d8b26469c30081e903110186030802500aa19fc4168015070a3cf43348301014a103c4088879178e263c15f8bb9098a3fe2030c02507fa015433f8015070a3cf4334830100da0184207406d90f207944c782bf1772349202ac813004a19a41c28047137a19fc37d8275081e20b400a8f3d060202941fe81eb00da015428340479026009479e80b10e060e140e388470cd20014180804707fa07dc3268c8718f1011e01280b10f22001479e8703070a071c37d82310c0616742b885d1081e122402384d301c2165a023c489108e3d3c0f6809f0e6e13148828cdf0b6612ec4bb804711de089a058c0251e7a001410a8813004a19a41fe879306021bec37b838503d61934036810300ce0fac7748d0913fe28040fe8993121a235c4e38e5f1e2612bc058406d8c0601b210ac0250df6029451440259026009205ac3731d7d009605a8eab102a08540128aed07d602d4002837718ba058c59a4215902a02d4012800516b2456c4ed89d918062dec2cf8aeb213a021e1f5831b16e5009601280b51d550096012808683ff00f497f4087816a4b82012c34f016a07fc2cf8b5913b2300c4ed8c670d8a0dc400d8401105628ac560881515ae0c040e380250f3231ac80d874f103900965ac89d9180644cc5bd89e1186a271c4ed8c630d8a006c200882b060221040e387e505d2376c09d892b076e0a0c043805d04561f5478384a3004907fe1a7859f03fd040e00d83c1020507fe40a80b516b227645bd8c0315ae21041808a2b13c22e9c4ed86c525fe16840528b2b0c9a) (ReplayFast.packedGroup 6 0xbd41b8861f13b630ac3ae89e51122276460189e1174e26a46338c4b047e02e41d58b6f225e1bbc19288ab0b7a0c7442685230a4e19547f089b708b61c9205cc9d9180608fc4ed8c2b0eba2dec4f08ba7143e2c0c98183010172491c7f089cd097e07f412041bd837a02a217ac05900de00e4173c75f00f6183c2e485f102121c5c13390a924ba1652165c05900de183c435819d232219142b2855f021247cc1e78d928253077417a81ed048d0166037805902510b2629185bc82533cf4033825d0c3e02b600189fd122e0c0c1f5841f0831018612e800313fa24d41d083030dc602841f18d890dde103462087a7119d01663e1812900b201840568f42853f445c81a890e815b1f0c09480ad00b109e660c82458006276c40f8211862e113202cc24300b2084c0a6406180de159c094860f276202b456d8ad1159e0f8c030917d15ba4fbc0dec2e70b9e432a030cacf00de06f455b807313b2300c5bd8ebd00c106f601c875f0de2159c90691ff090a19b2056c1bd025201bc30f8011000627f4647800313fa245c1818ffb1882418c05641bd825206f440f870f0f8600440018917126a27f418b8b01108202aa0dec9db1896319c0018bed19b22b92094c06f007203e47a1803900de03e40ba803900de03e4094886b0c1e06f40278c19033a0c0c00183a10c8a245c2e78fd5018a03dc06c8f0883eb276c4f08003174e2bbc55c84ad15e106f60378039037a1dd42f8819b134d06f617c80390de601bc43590f928ba0b2c5e440f990d6183c9e180f90be21dd2094c06f00721d7c07c812915b62b3c56986bf103e27646018b7b037a48dc55b41bd959e1d7c43586f3209a43e2094c03900de1d7c07c812902eb16841134129807201bc30781750d5e04a20d9c9db000600420bad0ff011903e6435860f2786141417b810881b71b0435f8abc811b1d7c07c406f811a00e40de806e8167048c6284095817221042b48eaf05d1023e4db910f04810236037808b80723a2c97f406f807201bc1bb808b04ba3cf437d83fd00ce178404786e3046a05f4674867f002a003c4f9865509ba234404689ad07ba1804693871f049e13141c682790b89023e03386fb0dee09742ce8301081e1bc404789fd185605d400a8d10811f103c378825d0bc21c0c1fe86f7156a3884047867f002a003c2f186551a220fc48ab89f10ae615d444981f4811f388455a81f7014210042f087c302ea23b448b8b9b13da0fc417482bb112a23fc45f804b01b62e547f1857501663f541cb83b1012a0904301808f109e1a2c46b41758e1e178433087c31856250c4198397012a15c43018174812b025419182f10695022e045806f0b3e2cac56b822b14562bf418f8ac0829b0b8c14f408b80de1f0c2cf8b2b15ae2b04360881f13c2276461a8ba718062dec5958ac10d8208ac20085a1255638fc42081c3243e0ba430e892c80df022c12e86fb0bc201bc371817d002a003c3ee84dc80df01bc01c40958ebe02541cb91f3191209140dd850f0d0d025603d832311e218641a588df079e1ebc807406f85f21bec379859d081e0d9c49c8797009a06cc108809500de119c541408b8116167c5958ad715fa28ac115806d80da256a045c32105f200e4379859f059227fc625881f114205341fa808a85930c842cf832b1e9a00e442883dd029907f625781fd189d053617c86f325fe0d9c04582c9029a0254187856300dd0cae01c86f30ebe0be497f808b05924182191c07b0b9a138419143218b3e2cac56b822b15d6000c4ed8317103d0c7e0fb807e863b2b74950887316050c665dc812e840f081c3db83f504da419a18bc003122e10643468ea881bf0e443568d6d2456485c1e780de8037006c1be43118036169a187c01b0c6d0c1e00d89ca82fb006c0be4305803614ca17fc01b1e090b8e00d869c85c3006ca1d42db803620a2163c01b10310afe00d933c8567006c9b942b180362952157c01b192d0ab600d8b688543006c15042ab8036208a152c01b13190a7e00d87e2853b006c9f8429b80364bda14bc01b0f910a3600d9316850f006c234428380364d6213fc01b269909ee00d888084f3006c72b42778036290a13ac01b0e1109c600d8b4a84c7006c332425d803614aa129c01b1611090e00d8ae2846f006c5a7423180362d12115c01b1665089e00d8b188447006c2ff421f80361e1a10ec01b0f11085e00d8b3c842b006c566420b80362bda0fcc7590dd507a62f28d6083cb01ec1c78aa9079e0d2c27085cc839f168c02541c78d66207c4ec8c0313c22e9c31089db20b619346318c2b0372279444881c7142a0fa4766889d04a1071e359864d1922188431f8083075e24141598c2e83731d6441882870ce506c6359881f13b2300c4f08ba713b606c41d2915c836330ac05386b30c9a324482d889f0856420a07cc86b21521fe43fd855f01f1050630781408353207c4ec8c0300d209041d7915c83230c0c60b418985be1f4a0a5c7530bb6358204bc09702c9051e2d6902282872bf41f285aa8177300c1f28cad10a231040b5837880b3006c5848a4315ee4d341818399043e36247ad8c41093e0f34377840d0556228c47f82e100b2017405d8f99065904b61f2839c8253162c008412789c61cda090d17f0b290476373873905a21eac8cd4107835e041a088c86b1dde517a083c569245a)) (q (ReplayFast.packedGroup 6 0x2b442eb857101562adc3608073185e35844ed89d9075a0ebc4b38943180644bc78081af03520bf427e84f311864452055c06f007202540358adb03ea45f456e865500b201bc01c85710486175c5688a170ace47fc31e8f9d08e6114c67f930501521a8426e89ff061a0c2c1d68705065e0da445a409580de00e40358059012a02ac519823116022b142eb8884815700e4037805900d602540a6803900de016403580950ae202ac40f86c11576284c4ad40ab8bae276c4f08c2b174e33a455d84ad03ea1bd204ac6f10ace47fc24280170156025459f8a3304622c04a1185d7075616ac180841d116e02a469e80c902ba040204ac09505c609c42b890350602348204ac5d7012a009c31d8a1e812b15c44ad85711606195418080a111ae202c04089ff1b7602544db40ab8ebe4832035c05f00b201bc035808d87ee01de30b819510d603848c88645030615940a4831080d701ac0ba805f00de00e4435819d031e0bc425984d1072e320c6db86af0ad901ae037803900be018e378886b025200ec03091f3084a480a030c86b19da0674259945e80bf01bc30f805f1e7a0ff4033806100be019c79e806300b201bc0ca886b04ba000c48b830307fa185c8c880e100ee19142b282f913420c4202fc06b00c6056402c808d00be09dc121823104a609fc18180ab044e1afc40f89db13b2319c4908e6d180633ec0c882b11d7a3c040d2810d130102ae02f8243011a01ac1298399060609fc118827700c60164037857103ba185c205840d032603840de86c1042a01341fc80f71c16060a02fc08d00d6016403780390cc21f0c9d8805f142e2b6c56883e301562b4c35f881f2056276c4ec89e51d9a176c6158c0311220a7c41e40ab87c600e42b386f10bae1e049f789f70f1645f4448875f1ec2102a02fc08d00d6018c0ac805927621f0c02f800313fa24d418193b116024f2c05585d7134a362438e86aa80bf000c4fe83031e02175c3c08fd513e227d4013805e811b01ac02c81b5159d01ae031806f011a01ac7a1408d80c601bc04680bd00d605d205ec24500d70654435806a811b06544358c1900d7159c4b5406380de187c0318f3d07fa019c030803900de016479e825d0006245c1d0830307fa175c03b86f300d501de750870280d7023433f8015001e01dc32a85ae80c701ac0ba806b1e8601ac03185cf00220e841088c2e80d701bc01c86f100c6016405e8277048608c410583030ae2032c129827f07320774206840b030a0b3c0de86c1042a47fc02684850902273c00b831102a601ac10181d3048d06f62b88303103e2f644ed89d901923a4c7368c030cb20ccc27740cb8ae20c0c11886f1011a0a6c13889cd230102f603780630b9e016405e8adb159e15c406593b115a24fac61793ef13e21a2c8ad88d6819700e42b88acf142e1bc42e7808d15ba19540de86c1156e456c06541bd903e358461789e113b20e945d38c031d7a23ca05ec039017a0c0c00183a11aee2f447ea89fd185e27c44f589f50052247c0de81f5191e182c304805f167e2c049e589a527de1c740c8405f800627f475e82fb117a0e841818b95114a269432c805e83eb1bc42b3875f215218e43fe91a71cc6005a0dec00313fa0c5c6768601273102f601c81b515de1bc404680bd103e1b0455c8367007502f64ed81f51856367460d4063817a016401c86610f8606f40318a1704862b6c5678ad315a21afc1f1881f2056276c4ec89e51d9a176c085cc2b1806224414f912880c706f405e805903fa09dc1188253041609fc11383030d7e207c4ed89d91242300c157810b1e023af47ad85b1021a018c17d41fd817a09e20dec0bd1e8602f40ba806f10d602f401c8c190006276c4fe819d103e19143578601011a27e205ec06f0072159c02c8129037a090c5678ad12762175c1f1916b017a22da0dec03900de04a402c81b5037a0c0c37885670462094c13f83990ae207741e6840d059e0614321860117d209c43af90a90585077649b89331896235c601881f0d1636220dec06f00b200e409481b506064ec400189db13fa207c0de86011eb6213c580868b134906f609485670c86061400189351ff6103418b8b00836b082c5778a1b15ca066e2b8895a8253159c43590d10c82066ca2f877505e2141205ec6012195028e43580bd23e606d202cc06f00b200e436d809680b3028c12e82cb046a1b8c1fe8f3d00b201bc30f80390c1e0b9c33f8015001e19545b780b913e624d44fe89ad0dde2144427871f07ce0b2207cc6c30caa02e44ce891c817330ac4d4882f0e3e173c1b140a38146090c56d805900de00e430780b915a20b9c8be8add01f2207c2d080730d5e2b4c55b856705ca47fc026863d1f3a1dd424289cf1b8206f403885cd072e07740918963002d03e64ec8c031f3a214205cc06f007203e47a140a3859600e433080a3160208c451994230b5610744868589210e04b2051c2f50596028c14d827102ea094c037860f0072159c37880b900e60854172804d05c6273c18080710252342205cd3e304a5028e17a82cb0172168457c8b1307561954a1089fd0602028a05cc03900de016416582f50172207c36081fd0756159c307823f0f3a0f940de423f946e01b20fec6f10ace183c55d82e523fe013431e84850902273c6e080710b9a077409194130db902e603780590596) (ReplayFast.packedGroup 6 0x271c0f6833f0fa6092406c854303a603d431e400181960004045803901b605d207bc3ef2105032e00280ca81b72db424486170e51032e00080391d163d0c06580db00b2000404580391d1603dc4f7810081ef0294370874923c204a408f83cf02021b4409989eb1806052c4bf80f70f16075c610884e82971d2433641338bae02943c08d7d072e2c4c6f98207046504062eb8571103e3cd44ed89d912ce30ac6018b7b036e02c4080411f86022b9c2eb80a10da2047a094c419098e1e2c3008710823f207c0a58f35185e27641d083b118062dec50d8261020344cc42082fc8197022c0ce80010072016400e822102ca123c24880e103ae19b407b89ef103e276c61580cb156e068456794350d061a140a391a281970164045800100720884247816503ae124433680f70b0a00740658c1881ef0d9c37082ed0c59036e02c800100723a2c79540cb803a08840b2848f092203840eb866d079e09a4a1a8e4b071a06ec4f78aa0817b3fac713808da0da0bf47f982608117022c000406b9e6a052c4a940699fd602c482f818b00ed000602c8001046e090c0348359019627645bd89e1174e085411886b905fe3ad430081f71c2227b2034c001007201a404a817480030014000401b850a04cc3e94001811a01a430f840100b2006c50b887b15b6207c7ac800118ba276c4f089d91d6a30ac4a189c7174e300c0b6806b02963cd471f8df705fa0bec27f8957226202f41308d4b0bba195c61784cf066902f640f89d9180638fc174895f11fe0bf44ab82fb13c22e9c6fb84ff0296271c4ed8943000202f409985dd0fa630bc2a88131040a16e400484ce80d7006c56d808d00d2016443d8f5900d6317475a816d103e276460189e1174e187c06d8ab71c7e1a0206dc00115ba028c01c4075a1c23254014c0ab04ce0422013c027005232ea00dc08d003601d406d921500d2023400d807501b627a404a803881b70c0440f814b1e6a026c4ed89d91856300c5bd8feb226621047604075803602345ad89db1856238c7f589d91806319c35c814b0f263cd4427860b060238fc5f58952803701ac04680690c3e016406d8a33060203dc0658ac513b627844ec86d3038607cc6158c67138e300c5bd862f108222ac1ee801b20be02c4760818b05be145c7ed87392812136c8f9838d00ea0e3a00dcb3f1d4e006c36340f781b600e403480950899036e034808d0c3e1004067cc5d0d721e4c75a816d16b6276c6158feb13b2300c4f08ba7138e319c82f875d06020fc45f585bd246a02f2058cfeb20be1d74130406b80d6023405881b3019729345ad8ac4816300e40468069042602c40658aef0006276c40f809513d1032e8ad84010d722d6c0a5809b13b627844ec8c2b18ce271c6018feb17da02f635c8793226601da058c213011a01a430f8401016202b457740b1a2b6016435c8b5b0136276c4f089d91856319c4e38c0316f63fac5f69133278e21043c985bd055201da055c2b50db2005a051c367033a153c3b5902d02120efc0a8409586ce05fa046c05916822b7c0468359214e27645bd8c0313c22e9c61a8ac90d8210040fb81c31c7e210490f82fb0c3a2264114804b092a3caa046c069007201641b3819d1e561be421f820e80d301a4046824306b2085402c8231214e27845d38237060227645bd81f7068203641d382ff212902360348401109201640468ad714563bc45958b2f11362b049558eb5214e317418081c302da27844ec83f101362e9c6018699243e12fc0a585bc811b212402c808d1eb221ec56d8adf1d6a4a6c62e89e1012a2762046c849011a028c5628301149a1b4c0f9809b13b2070c6018e2120da3b043a981e88147212402c83a7214e1e4c62e89e113b23ad404ac9c7174e300c30286070f26168c3128a9d0d7a0bec0fb894d056d0236424805916822b2485386c1060207dc99b89e113b2070c1f983f1186a2e9c601921f05f6187444c81cf045101a6002821300b2100403482ff045608c411b86b918ba207c75a89e113b2271c60186250d7901a67aa840100d20164131800506ce084c2cf8a2b1de22cac597889b18ba207c18083f107ba276c4f089d9013630ac4e38c031fd601dc275811f09f101de13086e9031101ce1d881cc80d30164002806b00d20a0c037c23118ba08da035c00500b22b6c56f81a3159d01a602c859f1de210645754059800a016202fcc2b1fe2387c31f405980720164037805f00d200e436d8ccf2586005c11d81731f8e3694396804f06de1b6c7c0804101f6165406787750585017e03780590072513c02f406981221b6c058405f90d61b6c66792c3002e08ec65081731f8e3e0435282f11b4a4f240278775217a01044f3405980b201a479e805f0dc60ff437b819b04b9018e548884e80bf01bc03483fd1e7a017c02c80390602018c209867f0ebe4a24046818e80c7267448b8063081e0c04051870317361b0c48e83dd0cfe01dc3af9289031d01a6037944f00e63d0c039806b00b201a404a823116022c4456283ab0dae175c617409580d201cc035805902ea175c7fe83ab01b630ba034c073089a01cc035805900de025412982270d7e207c4ed89d913ca319c6018891225e06bc03488cb11fe094c109861f0f860b8c12883010436063204ac5710b42288c4ad8af880e701ac02f837100b2025450b824315b6)))) (q (q (q (ReplayFast.packedGroup 6 0x3f1c0ba40038036000c00088550072198400486890046009c3688a2306020f9404a40278006000442a80390cc20024344881f13b627946338891004e04b2011c0090006000442a80390dbe3f1c244878b0d5207b47dd401b80060eac000885500721984004868900b228ec8e385ab0602107403f890d1a7a00b40118d0300a6022a001c0010012016458280030da22be436980a51575000e000885500b2207c4ed8c2b160a287c058800315ca27645bd8c0313c2271c625830101360024899884100d2062c05e82fd05be2bf428b8fdb0e721cf40fd831c80130164000806f00022154017861f0012006c036807300da000442a801b001200e4330807d1466508c180809582d210744868d3d019204b4681808b817624ca03ec00110aa061a039c00110aa2c0435c8101019d01b600088550036002402c8b41147601b4582402f80b20004017806f84ba1bdc79e86e3046a19a41fe87930fba256c20e8583015100be02c800110aa002400d859f1456072462581428037000402c82e300dd0026000805915b63e7462e8ade800f167c1154001800a00040398703011601f401c801b005e01643348f3d0dee097406d840f0daa001c2eb89750012272433f8063221a312426e89f3138e3e349ee82d309b2098418080a08013097406d840f0e061b542eb897506e2198437b830103e6028400486090c160bf4058826113e6271c7c640098e1e175c2b8868900c6213c3a9875513fe27f4147829111ae250c4dc88c717ce16cc269844702b20d1446440078002016400d803900fa022c039870306e2198434486691e7a1bdc12e89bd0f1e1e6c3cc85710602001c426860b0316020c05889f11a7a235c19e81ef119200241bc4007860202842eb85710f321e6c3c7878b1372245c4fe909d0316020c46180b113e227ac46b893d17ce16cc0878447000e2322039c0011e7a006c0458301042601f401c8661005e016412e80950146272433f80ad0c12182c2eb910d010213744f8865b0cba0fc4486801905fa032482588db00e63f52056c001012a018c12e40a38dc2081c3138232812b1b843c58f810d46367c4bf8491242e517c1e7819501ae0412045c039003601640008f3d0f22019c12e8003122e1b8420c90ab1d5101f6017801b0072000402c808b137a01f41b8867f04ba272430f86691e7a1bdc00e860f081e025438186d5060207cc05080a3015a27f45008c2b135202e44e38feb20be35f41c3865d0f9a0a3c20b40ad9d7e0fcc2de8c6b1b16378462489c3076217a44d480b9051e0e1c32e908c814734bc70b89bb13fa173c2f482d9135202e42e2828f0cba131447e8d1a812b183c37080951b92067c6cb86dd0b990256370858d091e05ec09186dd002e074c488407d800201f2045c039005e187c0008f3d04ba025405680668037000402c866907fa0a5c0178f3d0196006c38183a70116103c051825d0bae15c43c986f7060207dc0f980a11846342432b865907e6037430482fd003202c406489f112d2224c2c784990d31037612e85d70f261bdc42782c700c627fc1d887531126090449782e88147016400086690f2609743078095139203e433f408b80b2000433483fd00360e9c38180cb052e19840178f3d092a028c2b887930dee097418081f703e602846118d090cae19641f980dd0c120b3417e894f011602c206ec25d0bae15c43c986f7109e0b1c03189ff07621d4c11c8273128e0392051c059000219a43c9825d0c1e02544e4867f0caa02e44ce9278812b01e404a849b0bf5025603c83bd1c5501e630788708037084c065800100b219a41fe8793052e00bc30f8f3d04ba100404a8301081e1aec00d860f0146272433f8655043202e448b899d13fa1e7c84e83d480371aec12e80a10f261bdc2b885d701ba1824305801b13fe27f44868d3d1126235c6158e6d1bee417c8868079034e412a00dc6bb0f2644cc04182fb05fa241405889f113e625a444989c7040a006c06484a10b1d037612e85d70ae202843c986f7109e0b1c03189ff13fa0ec43a9890d11ae09cc0d3904b01b9032e00080590cd20ff43c9807d9e7a097420c8066805f000437d802f007200040bb407781be09b414a402f80b20004017866907fa0e9c38187930072198437d8f3d0dee097418081f703e634241f980a10b3a07dc3c9807713fe27f44498c2b1f0e352c7f5905f0cae08e403e40778f262ad403b82fb01622534045c9f111260ada03ec5e10f2601f43a9854d189101f63c9824104c209cc03b894713fe224c0728df7095d00be00086fb14520d9c00086fb04ba178402c866907fa1e4c13180391e7a231420c8067005e13ac3a9807109ba065c1ee81ac805f000412e86f71e7a016433486fb00720ff4180802f0f26106403388c50df2125405083670bc2098c200807d13d6300c427885100ee0f7413081ad0eaa0ec40cb8225191201c4116867f037638ea03ec0a10bc21e4c7f580b11a2209043e3807713fe34f403e890318e618144c482e880fb181c0ae813880ef3884045402f814217841098793080201f44e189fd005e44cc03b87550762411c1408c8880fb125405085e10f2619846158feb0162417c1208273128e01f404589ff112637dc257897301ca195c11c408ba2662ad417e407d809a1be41b38213080201f471083f30dd227fc5008d091a7a) (ReplayFast.packedGroup 6 0x2c3a012c60f004901a6000803f004207c4034803501523bd444340a98002008401f81f100d2402c01a80590e1e16845118b0f0e9a0c241f58b7314fa180401280f7010244340c5865308c227ac47b810d123e4822012c001006a00942f6866e807f00240008021006a00b2012c00123f611c40218025007e02b40a98149185a030a03ed46b000101ce30082ee80df00043738c3100de38b403940218042001403e80a3a3ca0264050c3511ff9026600091ff0dfe21da04ac35104a501f6095800480a7094c1ad8214804300840438174807318441e34021800201644358005068e008401e819d009e03f4070818f05e210e421b839723f60f741c08db6804301640028347002300040ce8bc90a7600440c083ff23f615948ac8db68023000423c853a800b00440ba8001102e00440108237042e2d644ec8b7b1806082c0028b731d521e2c0f68f4e8043004403e81748037067430780b10c8644242e340118012004404a801b1022207c4ed809900220b4400d8095102235842eb801b00220254408881f13b630ac4ec8c03135202846318401016a00e200dc01105a202540028053013224d44ed89fd103e051400d808d0146221c97f912900fe187c4f58ffb123e102c2068c6f10a200841fd409985a2318c61588311ba202a41cd8af901322bfa054caed0c9e056a051c01b0736023657c86cb15fd014e0088095011a00140af85d7000a0254008808d0802051440f89db1856318c01c815f0146187c40f805313b1028e168881f13b6318c93b82d5054a02663278cee811b025497f800105f20014373835d0a7600048fd81ff10d606742b292030c9501fe373809701e100e616881df13a620c409f8af115da193c27d803880372b9c3658aec802301fc008801b012a02340a2881f13b630ac60c85d72311023600280470151022e60081de8037006c03fc0951022207c4ed8c2b0022023404a8811103e27645bd8c0300221c3c03f89d916f6022a03fc0050d12028c579401b800a004404a801b0e7202640a2807e8133000471687ab0dce36946678d9f1f02005c06981128037004400280950132051400d80688153025497f40998f561b9c17c8ccf23364b8c50740118152026400840b58c3e014a058c00106be0674909802e81330254408881f1db2276201fc5ad0132183c336819d0b9219bc3db803f0715026600082630ade02648fd80ad03c6065c06a82ed02ae045c00b40ad800247ec03888b105e6245406840a9815a0254054403f82e202c4038803f04ca258400b40b182e2045c9b8811a815b001437387ab0d463e046d28d9f242e0d2c09040a9828a207c4ec8c0316f600143e1870f0d120044051c309020502560008817000a01f424480a3012a207c35791b881470014244807d003a48940528847103e27646018b7b1b8502864e992ed244a49dc14e9071016a415a04dc8471ac102564ec8b7b1806276c61580051b8602368a7910c8117154c19b8f08810f00f4000407f8bae358203ed17b000901ce0008567102e0d840268cc70986144410f406f8002159c3728361009a47fc7db881b090601bc0688a6880df4b0c905801680bf2db40aa945e80a30144597403980062bb40dc8632800b000440b8004805f00040ce9360804f034407d401b903e276460180f713b22dec601808713b5002640b8000800b00240138ffb000a2cd457f8aed145e317401c8b390d5e478c781859f1652017c0004005800200240138ffb000a006c5198b01005e1abc0f591e31e0628e402fc87723fd006e0048027000a1acc40f89db13c227646318c2b174e300c5bd8ca5014e006c02f8052800b3fec5778a1b15ca1acc002881f1f2a0b044ed89e113b23b345d38c03213618fa004c2310416085c004864d0d66187c184881f13b627644b9857100a5009e02c861f004e2cd45768a2f00de276c4ec8c0316f6006c029406f8002207c01e8f0280a70fac1848c0316f6014c53e4027804e000401e844c80a7418c6208052804f016432686b308b2207c4ed89e113b22e9c6018b7b192201a401383eb0381009e359881f13b6318c652905b0362009c168806d8002183c435819d06be05e43224069800200f460c405983fe0002029d09d0b7900e662e881f2056276c4ec89e51d9a17a4085402f8736207c81589db13b2279476685e91856300c44880a71eb636243778a67081500b62d082be804f1acc40f89db18c6193461581b913b220c48e683a508ae090414c82888047167c155401b81ee06c49ce83eb06350026118820b042e08ac14186b3103e276c4ec8c0316f6214470f831a800b0c1c5778a1b15da1f0c0e34003862600060028059000619a400086e31e7a1bdc12e80090d121f7401c8301083a16ac330890d1a7a04b449a89331856300c5b78ce91fd64a3c620909d0ea604f44a94003800a000c004805915be006c3688ad30da6029455b401b8002000c568805915be008c55b82dd103e2764601928f13ca22444ed8c2b0486285c7ce8ecd232a31044298411142a006a011c0090006016400080390dc22b7c568881f13b2300c94789e51122276c6158243142e3e744288ecd232a3104429878b12fe17f46cf921702b2006e046806b0b79000e02c8003046e002400d86d30da2085405282268037000c000825307ca002442a8039103e276460188510f16)) (q (ReplayFast.packedGroup 6 0x1c04a881f13ca224410b82370e9e1d44171802d002e094c003823705ba09dc00283711d6241bc0374023800e00b400b8095103e08dc4ec8c0305c6317411888510f16384c0ba40178012005c011802b0bae0232015c023005600b400380a5102200dc0508d60806f175c00b40238056008c00380050e720a1c8598255006d00ae00b802b000e07ac01685d7008900de00380a91e5500ae00b80070bae0014143873903d600b43eb83e519920d4476689db13b230bc6318c03051601f498481af10a218043c58a95006e3cac899806a802f008c003802d000a183c0158b6d0b2605941da848f01c2005c0eb943504d200fc021836501e500ae002802d000e008c02481eb005601166b0835105c100ae003802303d600b413a860f000a173c02c82b50c8a19040cc91090a0214b40328071002e097c1c6901d24b60af41828cc913c227645d38c030056011427b9284808b00cc0258f40805700ac022919880931ce4143807904ce01541aa4023801201242eb8023011e0124011802d000e1ce4143805125fe02948f2884704021e2c398809f1e9d0126004802300920224047d2ff014a0236016800723ca026a044d277000e0a7436285cf009200b400280230112479440f89db13b230ac4d48c03106204bc1cb907103b2024413687b721c203cc92d8f4f06c902260b180228093001c00280230e720a1c02490b30246076430d80e1197e02242e6814f09b6019411188f10185012639c8147050d008e00480070045000e001862a80030124000408ba0ea0002043c1e1000100d601a800080ff000c3ef407b800618ca039d1fb000101be00183b880cb43bc00040578006072a02ac3c30001014e1dd800080970754000404583b60002021c1d1000100fe1948000807b0d74000402b86c20002013c35f0001002e084800a800f00240158175005600b410b802700a608547b389d91806276c13d8253000e0b8c620803d035e45ec118912f0c9a0b0415d801300ad00f60168053042a3d9c4ec8c0310a61804428878b0ace27845d382e522f6000410a802d04a60014118828d058200fc716807b02e203647244007800e00ae0168027008605148f2881f13b2300c4f08ba713b630ac0158005008a175c6178d6113a60e5c39c828b007a1eac2bd838f24d207ea01ecd3318c632940168ffd089a06bc01e4045828a00b48f2881f13b630ac002804b008a30ba025c145005a479440f89db18c600142e7800b05a234cc44385871501010e0138043092a1f0c8bd802d23ca478c72c85d713b627844ec8c4b13aa318c61a8ba718062dec1688ca50e1e012c57f8ac3166a07dc0d78e3f1e020f9468f913505760c3402b404b805a4794617828b1286259c3ab8055035e0ebc0fc863f112e508c56285bb00963f9c428405580060a2c0028371160218cc2b88e3f1e02209c09d81310c16163c2dc811905f9002e0058000808700ac013802d22f6479400291e31cb2276c6318c2b008620cc022c9d3072e00a603d8aa900520e4a021c0010b9e010c005c07b0015010e96882d11b8e015201ec3af0c7d00ae016802701e2478c8f28e5913b6318c65289e5112227645bd8c0313c22e9ca0c83e5195a3b34620803d0b3e0b5c59491c5165644d40b5889e804f010c0ba8001000a0194021821706c2013437f8567186247fc0158cc7098601c4225827119be14448788045004d0196003804380ca010c037802d00fe1abc0468f030bae011c168807322e501fe10987c3005a028c7fe881f13b627646318c2b180634cc858807f008e0b444e98887219e1774083808e80ff34cc40f89db18c6113465281c680df02640214065800a019410b8007010e09c40ba802b805a01bc8ff82e3046211cc015406580860194045807f1e05022e03f808a81271b9c04b408b800a021c168802d1b8e183c051844d110e207c3ce80b913b5021e00081e700f60424005c00b0156136c50640658002010c1b0804d0dfe159c66384c30212337c02cc60f0b8900fe000807b007d010e0168213007900fe13788f121de1d8c049403d8f8650642cf80f1025628ac59481c7165500b60008817000200b401e8174805b00040168043007a016479585d70b4200fc5b08b0e80b3019402c407d811628ea032c001008600b401e8365009e06741af85a101fe05bc30782bf1b2e0ed405681e08087000401a8175000200b401a807d0086175c79585a100ca2c3c11e8b1305a22d8426e864f06620202032c001000a00d401685a1057e081c1da866c808701f40008005033a00d4016835f0b42183c15f859300860ed4247866d079e01940f0826920d1010e00083bb00860122016c02d010e013c000800507764bfc0ce886b005e12cc070818e805b0004002835f077600d429d92fe804300041dd81e4800b001401691e50042001401680a501410086002802d1ff600841a88304805b000440b802c807f0d4c55e402d8002008401f803d06ca013c0028347005a01640ce91e1005e03fc0f080e1076a02b6000801719421cb41048327085d006e000801b0442042424881d5041219b2034c7b509c22822016c001004200f4016403f800200d40ba8001102e0004010803500b200fc002834703e201a44fe8c2b015a183c1108165004a43fc247849125da005c0eb839703a242bc0738c2c815b4434054c5a10e9a) (ReplayFast.packedGroup 6 0x5488689eb00a604540d586fa8043001400680450086000c1c280150e1e019c2b8910d13e227ac601891f013a0fac010913316e629f479680071882062c33c88f707f60e0c1d1825a80430034021822f24a1000e0058011000a010c1c28015042600842078811004a20342ce86fb006e1f7401484dd00062142014c011000a167437d802d0f16183c03c802900650096005800d000a010c0108811081e0054033880d0b3a00ac3cd8799004a1b8c8b68df902ce16f2015c00500860fac1c28015042613745b980038bd217ac4ff89fd132630ac0018830804b00440058005081e167401286fa804302940084015801a010c002874d00120e12009c005008600341c2880d0bae3392008c00b000a002414b400d80160014334400b8012010c00280110fba003400986e30016175c1c2917b081e203400a9173105e1374304860b13e21e2c4c98d3d004219fc1a48a810e061abc6cf82a680430014009800d22f620342078011070a1a243e1870f008e0bac381820d1c461b3c4038670802b00140218011001a004c371800b070a1ce40b087430f56011c106803b0c12182c201800500860044371800b0bae003434487c300ce027416d8c3705d627c469e8e228027010c00280110dc6002c37d817d002a44fa008c0050086004c00585d70ae20034013802110d6017c0ce880d002203142c7896913e220d41cb93b7086614ec178804f188e063a008c19d001a017c01380ff0572013c0c78bc907ea0042009c043000a05840068031023a1eac39c802b00ce21ac077804f001600bc00980e103da35b49b8847e806300140b0800d0df6167477c840e801700140218045004200d43718385001a45ec049840f101a1f7410687030442059436784730922123c070804103ae19b434f800b0cfe00544168a81016e265c4cc8b9d18c622444f98f3f05ae44f44e9880904e6173c0188059098a22ca005c00d2586002c9b891f707f203a201ac0210c1e21ac013819d232219142b2810900e60bdc9db4021800a1bec514917b0019004e021886b004e067401780d901c2461c0c7891705e230ac8428438801f010c2f08d1109ba27cc1ee89ad177500360048005008a010c00686e307fa0e1432680350c3e004c38186b71f2a316c05b80210ae2175c10687dd010a1e2c00787a5007a203401d860b05fa04d4130403d800a125401d860b05f625bc2d2403b808632b44dc89fc8043001401a8021001a0ff41c2864d0fba00ea009c005006a008400686e307fa0e1432682130fba00ec009860b0c1202640028043070a1934207880d0d6a049417d82fd11ba00f49fb910c807b0114021875903f244f41d789f1134a264c18580571795004e02180050bae15c4109864d195a45cc4ff89fd0eb21d5c4c988d71856004c185913d013201fc42d840f0d6a19d201dc00500860ff4307800b0cfe00540079035017227f201ac00500861bec00686e30fba05f42f08015001e1372010c005006a008430f8067001a0e1402180050dc60ff43818c5b07c60e6c10687ed010a245c69e87a5124224dc13e83fa806b001402180210c3e0034371806707360ff41c2864d013a26943078035081e1ad4092803b0282173c16d8c370f4a27ac2de891f02ce0fea01dc00500861b8c033839b189a45ac4fe85cf1242093201ac5670dfe47fc02684c30896337c66185c48043001400686e300ce05f40028043002a003c8b8400d800a0ff41c28021001a012438186b7006a103c01d867f002a0d244c78bcd123900ee0298111002e21ac01391910abe038a01ac05300c1003600280350e0600342b8806700420ff41c2864d013a0fac0fb8973203e245c1a3918701b200ec027802e806b00d4010c043008a00140068401070a0ff43e186fb0ba6180c010837100a615c42ce811512ca27ac4c18d1122221e043ac807b026e04ec09886310b1e2f9c3358943024a27f47108a308043001400686fb0c0615c402d400d800a010c02283fd070a1934010803d001619fc00a800f00921c0c35b891d133a2e9c63189a9002628049378d830e3e1c840df8457049e0034045895d07ba3a6c42b404980a6092a01ec0050042019c04e803d0e0600141fe81f7070a1adc1f5806d0cfe0054007891d175626741a38c63069200ec207403d804200d601e80108043001402186fb006a178402489fd185600844e9404980a60084002804307fa19fc00a800f13a640d44f983dd135a425c1c64035800a1bec1fe83850c9a019c04e8051092a00d438186b703ee012c4ff89fd1126235c6158d4b0d2e15cc02487a504d501460028a2880930014021838522220122025c043000a01141c2864d016e04941f58e1f156a214c17482cd129e01244f8889311ae14dc6b88c7a809300140218045070a3fbc0538240808b001437b4043800a097201fc01d00f20d9402a826701e500a602a8267141217041c9400b801601540144037802e00040558dd5021201a41e7402d808616da015c0530af62a5403b40238f162f0a00bc3f504da022a003c60b07e6214a002c007002e001400482a0800b002400b802d012a001c11b8253103e27844ec89e51896271c60188910046085400282ad1b36147c016801704a6001c11b82dd012a00ac12982e3251e44e425b402b84a60b8c9478cad0822285431485bc800b005c0118215005a))) (q (q (ReplayFast.packedGroup 4 0x4371801700360f741068293072e007c01c931504ce09bc0848032803f00443db8011001642cc1368aa9024e1cdc36e84db171e087200dc00b000a0044006804300061c0c16e8847070a01d43c584d3016635aa00bc00b008600440028045001a000c38180010dc60b741c2874d108e1bec68889f113e627dc47789c7112237746cd878b0f363d3c0f687dd041a428c38540018022002c0038037002e000415981d8800f002c0028045008600341c2874d0006211c381870f00ce001c207880d003615c42eb910d002627c44f588070ca2194c06680ed132625a448f86090c160714793858f05d2020c00c80af018e090447e89750f8a21341c1401b800e00340218005070a000c0338703004200140058011081e167437d800306ca013c00f801100160674013801b010d001e0068005008600441c2874d000e44344f58c0300ce262c53e40258c060332010c6e307c60e6c1068292800f0014033800d0086004400283850e9a007424486fb1a2227ac6018df114f9000e004800b000a00340228043002a084c3878385000615c42eb910d13e227cc4f5899312d2271c601893d2266001c010840f10222034793801301d6163c32988db12ae030402b805d12a9008602180050022000c00a8021004a1b8c89f82c50df500960218011000a) (ReplayFast.packedGroup 3 0x173c18c40078002010c0228015001a0014001800b105a0e144de8ef507d627f41ba84dd0cf630ac4d484f125da029c5e083a50482095c25740038002001433f40018012002c0228011000a010c00683850e9a000c42387030e1e001c1b88001081e0d9400d80170df6203400985710bae443406686510ca627c44f989eb0c12182c4b489c7180624f4153858f226603ac00c88c312ae031c84c8955098a008c4ba401b801600440038003003600dc01f401b800a00041ec840e800300340228043000a0044000838500061c0c4c580cc802f00140068043008a0e1400180250e050006002800d0086001c1c280030e06)) (q (ReplayFast.packedGroup 2 0x10c0228003002a00344de8385105a001c033800f0dc61f7418a84dd0cf627fc4fe84f1132630ac4d490b125da2f041cb83af049e0a3c98a88fd0546096425e81a50b0219da007c0010022002c00280150086000c006800700ce014c4de882d001e1bec1c2801d0c1e103c408880d017221e467289fd131e) (ReplayFast.packedGroup 1 0x4800b0002001400680150086000c0228007137a018c30485d709ba0fc430582fb221a27cc4d68385105a3c3405f8080800f002400280010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473943 : (runProg 6 (evenMask 217) (s2473943,get4 s2473943 0) p2473943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h27 h42 h44 h58 h59 h61 h63 h64 h76 h107 h122 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u91 := (R u27 Z1322 27)
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473943 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2910,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z921,Z3884,Z921,Z921⟩,Z1587,Z2382⟩,⟨⟨(R u7 Z297 7),Z3323,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1069 6),Z3976,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u107 Z1774 107),Z2583⟩,⟨⟨Z580,Z3546,Z580,Z580⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4096,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1935 70),Z2693⟩,⟨⟨(R u71 Z732 71),Z3757,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),(R u42 Z2122 42),Z2801⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 Z3089 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z972,Z3914,Z972,Z972⟩,Z1622,Z2437⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3376,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z4002,Z1105,Z1105⟩,(R u44 Z1810 44),Z2639⟩,⟨⟨Z619,Z3591,Z619,Z619⟩,⟨(R Z1293 u58 58),Z4135,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1971 7),(R Z2722 u61 61)⟩,⟨⟨Z792,Z3789,Z792,Z792⟩,Z1488,(R u44 (R u42 Z2237 42) 44),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3200,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z996,Z3934,Z996,Z996⟩,(R u1 Z1653 1),(R Z2482 u108 108)⟩,⟨⟨(R u65 Z405 65),Z3441,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z4040,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1850 u108 108),Z2656⟩,⟨⟨Z656,Z3625,Z656,Z656⟩,⟨(R (R u27 Z1346 27) u59 59),Z4154,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,Z2005,Z2757⟩,⟨⟨Z854,Z3826,Z854,Z854⟩,Z1511,Z2311,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3305,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,Z3956,Z1034,Z1034⟩,Z1720,Z2541⟩,⟨⟨(R u107 (R u76 Z507 76) 107),Z3496,(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,⟨Z1186,Z4060,Z1186,Z1186⟩,Z1892,Z2677⟩,⟨⟨(R u7 Z695 7),Z3690,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u76 Z1415 76),Z2048,Z2781⟩,⟨⟨Z889,Z3862,Z889,Z889⟩,Z1537,(R u42 Z2341 42),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2928 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z937,Z3896,Z937,Z937⟩,Z1608,(R u63 Z2396 63)⟩,⟨⟨(R u71 Z303 71),Z3331,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1076 6),Z3984,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u107 Z1780 107),Z2594⟩,⟨⟨Z590,Z3563,Z590,Z590⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4100,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1944 70),Z2697⟩,⟨⟨Z755,Z3763,Z755,Z755⟩,Z1468,(R u44 (R u42 Z2130 42) 44),Z2805⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3103 u108 108) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z976,Z3922,Z976,Z976⟩,Z1628,Z2444⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3384,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1118 7),Z4006,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1828,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3596,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u122 Z1313 122),Z4140,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u7 Z1977 7),Z2730⟩,⟨⟨(R u1 Z804 1),Z3803,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1493,Z2278,Z2829⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3204,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1001,Z3940,Z1001,Z1001⟩,Z1661,(R Z2486 u108 108)⟩,⟨⟨(R u42 Z431 42),Z3456,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u71 Z1155 71),Z4044,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,Z2660⟩,⟨⟨(R u70 Z668 70),Z3642,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1376 27),Z4159,(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z2019,Z2761⟩,⟨⟨Z863,Z3830,Z863,Z863⟩,Z1516,(R (R Z2325 u105 105) u125 125),Z2872⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3309,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1041,Z3964,Z1041,Z1041⟩,(R Z1741 u106 106),Z2551⟩,⟨⟨(R u76 Z558 76),Z3505,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨Z1191,Z4081,Z1191,Z1191⟩,(R Z1902 u69 69),Z2681⟩,⟨⟨(R u7 Z703 7),Z3710,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1419,Z2059,Z2785⟩,⟨⟨Z896,Z3868,Z896,Z896⟩,(R u63 Z1544 63),(R u42 Z2346 42),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 (R u121 Z2976 121) 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z950 u91 91),Z3902,(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1612 u64 64),Z2410⟩,⟨⟨(R u71 Z311 71),Z3339,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),Z3990,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u107 Z1789 107),Z2613⟩,⟨⟨(R Z602 u5 5),Z3569,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z4107,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1950 70),Z2701⟩,⟨⟨(R u76 Z771 76),Z3776,(R u76 Z771 76),(R u76 Z771 76)⟩,(R Z1478 u125 125),(R u107 Z2214 107),Z2809⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z983,Z3926,Z983,Z983⟩,Z1635,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z376 1),Z3390,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1126 7),Z4010,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1835,Z2648⟩,⟨⟨(R u6 Z641 6),Z3613,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1323 27),Z4144,(R u27 Z1323 27),(R u27 Z1323 27)⟩,(R u71 Z1993 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z814,Z3810,Z814,Z814⟩,Z1499,Z2289,Z2838⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,Z3946,Z1013,Z1013⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2496 57)⟩,⟨⟨(R u76 Z450 76),Z3473,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1168,Z4050,Z1168,Z1168⟩,(R Z1876 u5 5),Z2664⟩,⟨⟨(R u70 Z676 70),Z3654,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1382 27),Z4165,(R u27 Z1382 27),(R u27 Z1382 27)⟩,Z2033,Z2766⟩,⟨⟨Z873,Z3839,Z873,Z873⟩,Z1520,(R u42 Z2330 42),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3313 u127 127),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z3968,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1745 u106 106),(R Z2562 u58 58)⟩,⟨⟨(R u76 Z567 76),Z3512,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨Z1198,Z4085,Z1198,Z1198⟩,(R u6 Z1914 6),Z2685⟩,⟨⟨(R u71 Z717 71),Z3729,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R u57 (R u42 Z2070 42) 57),Z2790⟩,⟨⟨Z902,Z3876,Z902,Z902⟩,(R u63 (R u27 Z1552 27) 63),Z2359,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 (R Z2998 u106 106) 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,Z3908,Z956,Z956⟩,Z1616,(R u107 Z2419 107)⟩,⟨⟨Z315,Z3353,Z315,Z315⟩,⟨(R u70 Z1099 70),Z3998,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u44 Z1801 44),(R Z2619 u59 59)⟩,⟨⟨Z612,Z3575,Z612,Z612⟩,⟨Z1281,Z4111,Z1281,Z1281⟩,(R u7 Z1962 7),Z2707⟩,⟨⟨(R u76 Z778 76),Z3783,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1482,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 Z3196 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,Z3930,Z989,Z989⟩,Z1639,Z2470⟩,⟨⟨(R u1 Z386 1),Z3422,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1139 71),Z4034,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1846 u108 108),Z2652⟩,⟨⟨(R u6 Z648 6),Z3617,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1333 27),Z4149,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u71 Z2000 71),Z2753⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3820,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1506,(R Z2301 u61 61),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3301,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1025 u5 5),Z3952,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1705,(R u57 Z2503 57)⟩,⟨⟨Z474,Z3488,Z474,Z474⟩,⟨Z1176,Z4056,Z1176,Z1176⟩,Z1884,Z2673⟩,⟨⟨Z686,Z3665,Z686,Z686⟩,Z1390,Z2039,Z2771⟩,⟨⟨Z880,Z3858,Z880,Z880⟩,Z1532,(R u42 Z2336 42),Z2887⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3318,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1060 6),Z3972,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1758,(R Z2567 u58 58)⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3521,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨Z1207,Z4090,Z1207,Z1207⟩,(R u6 Z1921 6),Z2689⟩,⟨⟨(R u71 Z726 71),Z3739,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1440,(R u57 Z2083 57),Z2794⟩,⟨⟨(R u27 Z909 27),Z3880,(R u27 Z909 27),(R u27 Z909 27)⟩,(R (R Z1582 u91 91) u127 127),Z2371,Z2906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2911,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z925,Z3885,Z925,Z925⟩,Z1589,(R u63 Z2385 63)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3325,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1071 6),Z3981,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1775,(R u122 Z2584 122)⟩,⟨⟨Z583,Z3547,Z583,Z583⟩,⟨(R u57 Z1223 57),Z4097,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1938 70),Z2694⟩,⟨⟨Z735,Z3758,Z735,Z735⟩,(R Z1454 u61 61),(R u42 Z2124 42),Z2802⟩⟩,⟨⟨⟨Z35,(R u122 Z3091 122),Z35,Z35⟩,⟨Z973,Z3915,Z973,Z973⟩,Z1623,Z2439⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3378,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,Z4003,Z1110,Z1110⟩,Z1812,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z622,Z3593,Z622,Z622⟩,⟨(R Z1294 u58 58),Z4136,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1973 7),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3792,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R u44 Z2240 44),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u122 Z3201 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,Z3935,Z998,Z998⟩,(R u1 Z1655 1),(R Z2483 u108 108)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3443,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1150 71),Z4041,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1851 u108 108),Z2657⟩,⟨⟨(R u70 Z661 70),Z3629,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4155,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2011,Z2758⟩,⟨⟨Z856,Z3827,Z856,Z856⟩,Z1512,Z2317,Z2859⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3306,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z3961,Z1035,Z1035⟩,Z1722,Z2545⟩,⟨⟨(R u107 Z513 107),Z3498,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1187,Z4061,Z1187,Z1187⟩,Z1895,Z2678⟩,⟨⟨(R u7 Z697 7),Z3696,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,Z2049,Z2782⟩,⟨⟨Z892,Z3863,Z892,Z892⟩,(R u63 Z1538 63),(R u42 Z2342 42),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z945 u91 91),Z3897,(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1609 u64 64),(R u63 Z2398 63)⟩,⟨⟨(R u71 Z308 71),Z3333,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),Z3987,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u107 Z1783 107),Z2595⟩,⟨⟨Z596,Z3564,Z596,Z596⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4104,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1946 70),Z2698⟩,⟨⟨(R Z760 u12 12),Z3765,(R Z760 u12 12),(R Z760 u12 12)⟩,(R Z1475 u89 89),(R u44 (R u42 Z2132 42) 44),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3158,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z977,Z3923,Z977,Z977⟩,Z1629,(R u44 Z2446 44)⟩,⟨⟨Z368,Z3385,Z368,Z368⟩,⟨(R u7 Z1120 7),Z4007,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1829,(R Z2645 u123 123)⟩,⟨⟨Z633,Z3598,Z633,Z633⟩,⟨(R u122 Z1314 122),Z4141,(R u122 Z1314 122),(R u122 Z1314 122)⟩,(R u7 Z1978 7),Z2736⟩,⟨⟨(R u1 Z806 1),Z3805,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1494,Z2280,Z2833⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3208 u125 125),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1002,Z3941,Z1002,Z1002⟩,(R u65 Z1670 65),(R Z2487 u108 108)⟩,⟨⟨(R u42 Z440 42),Z3469,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u71 Z1156 71),Z4045,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,Z2661⟩,⟨⟨(R u70 Z670 70),Z3644,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1377 27),Z4160,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2023,Z2762⟩,⟨⟨Z866,Z3833,Z866,Z866⟩,Z1517,(R (R Z2327 u105 105) u125 125),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3310,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z3965,Z1043,Z1043⟩,Z1742,Z2553⟩,⟨⟨(R u76 Z559 76),Z3508,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨Z1193,Z4082,Z1193,Z1193⟩,Z1905,Z2682⟩,⟨⟨(R u7 Z704 7),Z3712,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u76 Z1420 76),Z2060,Z2786⟩,⟨⟨Z897,Z3873,Z897,Z897⟩,(R u63 (R u27 Z1547 27) 63),(R u42 Z2348 42),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 (R u121 Z2977 121) 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z3905,Z951,Z951⟩,(R Z1613 u64 64),Z2412⟩,⟨⟨(R u71 Z312 71),Z3341,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),Z3991,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1795,(R Z2615 u59 59)⟩,⟨⟨Z607,Z3570,Z607,Z607⟩,⟨Z1269,Z4108,Z1269,Z1269⟩,(R u70 Z1951 70),Z2703⟩,⟨⟨(R u76 Z772 76),Z3778,(R u76 Z772 76),(R u76 Z772 76)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z984,Z3927,Z984,Z984⟩,Z1636,Z2463⟩,⟨⟨(R u1 Z379 1),Z3408,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),Z4011,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1837,Z2649⟩,⟨⟨(R u6 Z642 6),Z3614,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u27 Z1324 27),Z4145,(R u27 Z1324 27),(R u27 Z1324 27)⟩,(R u71 Z1994 71),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3811,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,(R Z2297 u61 61),Z2839⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1017,Z3947,Z1017,Z1017⟩,Z1693,(R u57 Z2497 57)⟩,⟨⟨Z453,Z3479,Z453,Z453⟩,⟨Z1170,Z4051,Z1170,Z1170⟩,Z1880,Z2665⟩,⟨⟨(R u70 Z677 70),Z3658,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u27 Z1384 27),Z2034,Z2767⟩,⟨⟨Z875,Z3840,Z875,Z875⟩,Z1522,Z2332,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3314 u127 127),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z3969,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1746,(R Z2563 u58 58)⟩,⟨⟨(R u76 Z570 76),Z3515,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨Z1200,Z4086,Z1200,Z1200⟩,(R u6 Z1915 6),Z2686⟩,⟨⟨(R u71 Z720 71),Z3733,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,(R u57 (R u42 Z2072 42) 57),Z2791⟩,⟨⟨(R u27 Z903 27),Z3877,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u63 (R u27 Z1553 27) 63),Z2363,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3052,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z3911,Z958,Z958⟩,Z1618,(R u107 Z2421 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3372,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z3999,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u44 Z1804 44),(R Z2620 u59 59)⟩,⟨⟨Z613,Z3577,Z613,Z613⟩,⟨Z1283,Z4132,Z1283,Z1283⟩,(R u7 Z1965 7),Z2712⟩,⟨⟨Z781,Z3784,Z781,Z781⟩,Z1485,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 Z3197 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z990,Z3931,Z990,Z990⟩,Z1640,Z2471⟩,⟨⟨Z391,Z3424,Z391,Z391⟩,⟨(R u71 Z1142 71),Z4035,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1847 u108 108),Z2653⟩,⟨⟨(R u6 Z650 6),Z3619,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1336 27),Z4150,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u71 Z2002 71),Z2754⟩,⟨⟨Z845,Z3823,Z845,Z845⟩,Z1508,(R Z2302 u61 61),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3302,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1027 u5 5),Z3953,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u42 Z1707 42),(R u57 Z2505 57)⟩,⟨⟨(R (R Z496 u12 12) u43 43),Z3489,(R (R Z496 u12 12) u43 43),(R (R Z496 u12 12) u43 43)⟩,⟨Z1178,Z4057,Z1178,Z1178⟩,Z1886,Z2674⟩,⟨⟨(R u7 Z688 7),Z3668,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1393,Z2042,Z2776⟩,⟨⟨Z882,Z3859,Z882,Z882⟩,Z1533,Z2337,Z2888⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3319,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1063 6),Z3973,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1768 u43 43),(R u122 Z2578 122)⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3522,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨Z1210,Z4093,Z1210,Z1210⟩,(R u6 Z1923 6),Z2690⟩,⟨⟨(R u71 Z727 71),Z3750,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u61 61),(R u44 (R u42 Z2118 42) 44),Z2796⟩,⟨⟨Z911,Z3881,Z911,Z911⟩,(R (R Z1583 u91 91) u127 127),(R Z2377 u106 106),Z2907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2926 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z928,Z3886,Z928,Z928⟩,Z1598,(R u63 Z2390 63)⟩,⟨⟨(R u71 Z301 71),Z3327,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),Z3982,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u107 Z1777 107),(R u122 Z2585 122)⟩,⟨⟨Z584,Z3550,Z584,Z584⟩,⟨(R u57 Z1225 57),Z4098,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1940 70),Z2695⟩,⟨⟨Z739,Z3759,Z739,Z739⟩,Z1457,(R u42 Z2126 42),Z2803⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 Z3093 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z974,Z3916,Z974,Z974⟩,Z1624,(R u44 Z2440 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3380,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1113 7),Z4004,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u44 Z1816 44),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z625,Z3594,Z625,Z625⟩,⟨(R Z1295 u58 58),Z4137,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1974 7),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3795,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R u44 (R (R Z2248 u12 12) u43 43) 44),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u122 Z3202 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z999,Z3936,Z999,Z999⟩,(R u1 Z1658 1),(R Z2484 u108 108)⟩,⟨⟨Z421,Z3445,Z421,Z421⟩,⟨(R u71 Z1152 71),Z4042,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1852,Z2658⟩,⟨⟨(R u70 Z664 70),Z3633,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4156,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2014,Z2759⟩,⟨⟨Z858,Z3828,Z858,Z858⟩,Z1513,(R (R Z2323 u105 105) u125 125),Z2863⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3307,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z3962,Z1037,Z1037⟩,Z1725,Z2547⟩,⟨⟨(R u76 Z554 76),Z3500,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1189,Z4077,Z1189,Z1189⟩,(R Z1900 u69 69),Z2679⟩,⟨⟨(R u7 Z700 7),Z3707,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u76 Z1417 76),Z2051,Z2783⟩,⟨⟨Z894,Z3864,Z894,Z894⟩,(R u63 (R u27 Z1541 27) 63),Z2343,Z2893⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 (R u121 Z2973 121) 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z948 u91 91),Z3900,(R Z948 u91 91),(R Z948 u91 91)⟩,(R Z1610 u64 64),(R Z2404 u43 43)⟩,⟨⟨(R u71 Z309 71),Z3335,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),Z3988,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1784,Z2601⟩,⟨⟨Z599,Z3566,Z599,Z599⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4105,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1947 70),Z2699⟩,⟨⟨(R Z761 u12 12),Z3773,(R Z761 u12 12),(R Z761 u12 12)⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2135 42),Z2807⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3178,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z979,Z3924,Z979,Z979⟩,Z1633,(R u44 Z2448 44)⟩,⟨⟨(R u1 Z370 1),Z3386,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1122 7),Z4008,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1831,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z635 6),Z3602,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u122 Z1315 122),Z4142,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u71 Z1988 71),Z2742⟩,⟨⟨(R u1 Z809 1),Z3806,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1496,Z2283,Z2835⟩⟩,⟨⟨⟨(R u76 Z187 76),(R u63 Z3231 63),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1003,Z3942,Z1003,Z1003⟩,(R u65 Z1673 65),(R u57 Z2490 57)⟩,⟨⟨(R Z442 u12 12),Z3470,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨Z1158,Z4046,Z1158,Z1158⟩,(R Z1874 u5 5),Z2662⟩,⟨⟨(R u70 Z673 70),Z3645,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1379 27),Z4162,(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2025,Z2764⟩,⟨⟨Z868,Z3835,Z868,Z868⟩,Z1518,(R (R Z2328 u105 105) u125 125),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3311 u127 127),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z3966,Z1045,Z1045⟩,(R Z1743 u106 106),Z2554⟩,⟨⟨(R u76 Z561 76),Z3509,(R u76 Z561 76),(R u76 Z561 76)⟩,⟨Z1194,Z4083,Z1194,Z1194⟩,(R u6 Z1909 6),Z2683⟩,⟨⟨(R u7 Z706 7),Z3713,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u76 Z1421 76),Z2061,Z2787⟩,⟨⟨Z898,Z3874,Z898,Z898⟩,(R u63 Z1549 63),Z2357,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 (R u121 Z2979 121) 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,Z3906,Z952,Z952⟩,Z1614,(R u107 Z2413 107)⟩,⟨⟨(R u71 Z313 71),Z3351,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z3992,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1799,(R Z2616 u59 59)⟩,⟨⟨Z609,Z3572,Z609,Z609⟩,⟨Z1277,Z4109,Z1277,Z1277⟩,Z1952,Z2704⟩,⟨⟨Z775,Z3780,Z775,Z775⟩,(R (R Z1480 u89 89) u125 125),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2812⟩⟩,⟨⟨⟨Z88,(R (R Z3183 u58 58) u61 61),Z88,Z88⟩,⟨Z986,Z3928,Z986,Z986⟩,Z1637,Z2464⟩,⟨⟨(R u1 Z383 1),Z3410,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1129 7),Z4012,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1841,Z2650⟩,⟨⟨(R u6 Z644 6),Z3615,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1327 27),Z4147,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u71 Z1997 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3816,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1502,(R Z2299 u61 61),Z2844⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1019,Z3948,Z1019,Z1019⟩,Z1699,(R u57 Z2499 57)⟩,⟨⟨(R u76 Z459 76),Z3483,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1172,Z4054,Z1172,Z1172⟩,Z1881,Z2666⟩,⟨⟨(R u70 Z679 70),Z3661,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1386,Z2035,Z2768⟩,⟨⟨Z876,Z3841,Z876,Z876⟩,Z1523,(R u42 Z2334 42),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3315 u127 127),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1055 u69 69),Z3970,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1749,(R Z2565 u58 58)⟩,⟨⟨(R u76 Z574 76),Z3517,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1202,Z4087,Z1202,Z1202⟩,(R u6 Z1918 6),Z2687⟩,⟨⟨(R u71 Z721 71),Z3735,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1433,(R u57 (R u42 Z2074 42) 57),Z2792⟩,⟨⟨Z905,Z3878,Z905,Z905⟩,Z1562,Z2365,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u44 Z3072 44),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,Z3912,Z962,Z962⟩,Z1620,(R Z2432 u127 127)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3373,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z4000,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u44 Z1807 44),Z2626⟩,⟨⟨Z616,Z3579,Z616,Z616⟩,⟨(R Z1291 u58 58),Z4133,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1967 7),Z2713⟩,⟨⟨(R u76 Z784 76),Z3786,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1486,(R u44 (R u42 Z2234 42) 44),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3198,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z992,Z3932,Z992,Z992⟩,(R u1 Z1644 1),Z2476⟩,⟨⟨(R u65 Z396 65),Z3425,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1144 71),Z4036,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1848,Z2654⟩,⟨⟨(R u6 Z651 6),Z3620,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4151,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u71 Z2003 71),Z2755⟩,⟨⟨Z847,Z3824,Z847,Z847⟩,Z1509,Z2304,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3303,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1028 u5 5),Z3954,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u42 Z1710 42),(R u57 Z2506 57)⟩,⟨⟨(R u76 Z501 76),Z3491,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1181,Z4058,Z1181,Z1181⟩,Z1889,Z2675⟩,⟨⟨(R u7 Z691 7),Z3670,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1412,Z2043,Z2777⟩,⟨⟨Z884,Z3860,Z884,Z884⟩,Z1534,Z2339,Z2889⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3320,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1065 6),Z3974,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1771 u43 43),(R u122 Z2581 122)⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3524,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨Z1212,Z4094,Z1212,Z1212⟩,(R u6 Z1924 6),Z2691⟩,⟨⟨(R u71 Z729 71),Z3752,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u61 61),(R u44 (R u42 Z2119 42) 44),Z2797⟩,⟨⟨(R u27 Z913 27),Z3882,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1585 u91 91) u127 127),(R Z2380 u106 106),Z2908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2927 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,Z3895,Z931,Z931⟩,Z1601,(R u63 Z2392 63)⟩,⟨⟨(R u71 Z302 71),Z3328,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1074 6),Z3983,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1778,(R Z2590 u113 113)⟩,⟨⟨Z586,Z3551,Z586,Z586⟩,⟨(R u57 Z1226 57),Z4099,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1941 70),Z2696⟩,⟨⟨Z749,Z3762,Z749,Z749⟩,Z1462,(R u44 (R u42 Z2128 42) 44),Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3096,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z975,Z3921,Z975,Z975⟩,Z1627,(R u44 Z2442 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3382,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1116 7),Z4005,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1822,(R Z2643 u113 113)⟩,⟨⟨(R Z627 u69 69),Z3595,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,Z4138,Z1312,Z1312⟩,(R u7 Z1976 7),Z2729⟩,⟨⟨(R u1 Z802 1),Z3801,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1492,Z2276,(R u63 Z2824 63)⟩⟩,⟨⟨⟨Z141,(R u122 Z3203 122),Z141,Z141⟩,⟨Z1000,Z3939,Z1000,Z1000⟩,(R u1 Z1659 1),Z2485⟩,⟨⟨(R u42 Z428 42),Z3446,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u71 Z1153 71),Z4043,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1860,Z2659⟩,⟨⟨(R u70 Z667 70),Z3635,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1375,Z4158,Z1375,Z1375⟩,Z2017,Z2760⟩,⟨⟨Z860,Z3829,Z860,Z860⟩,Z1514,(R Z2324 u105 105),Z2871⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3308,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,Z3963,Z1039,Z1039⟩,Z1731,Z2548⟩,⟨⟨(R u76 Z555 76),Z3501,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1190,Z4078,Z1190,Z1190⟩,(R Z1901 u69 69),Z2680⟩,⟨⟨(R u7 Z701 7),Z3708,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u76 Z1418 76),Z2054,Z2784⟩,⟨⟨Z895,Z3866,Z895,Z895⟩,(R u63 Z1543 63),Z2345,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 (R u121 Z2974 121) 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z949 u91 91),Z3901,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1611 u64 64),(R u107 Z2409 107)⟩,⟨⟨(R u71 Z310 71),Z3337,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z3989,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u107 Z1786 107),Z2607⟩,⟨⟨(R Z601 u5 5),Z3568,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z4106,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1949 70),Z2700⟩,⟨⟨Z768,Z3775,Z768,Z768⟩,(R (R Z1477 u89 89) u125 125),(R (R u42 Z2142 42) u58 58),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z981,Z3925,Z981,Z981⟩,Z1634,Z2450⟩,⟨⟨(R u1 Z373 1),Z3388,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z4009,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1832,Z2647⟩,⟨⟨(R u6 Z638 6),Z3603,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1316 u89 89),Z4143,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u71 Z1991 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3809,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1497,Z2287,Z2836⟩⟩,⟨⟨⟨Z190,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z190,Z190⟩,⟨Z1004,Z3945,Z1004,Z1004⟩,(R u65 Z1679 65),(R u57 Z2493 57)⟩,⟨⟨(R u76 Z448 76),Z3472,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1163,Z4049,Z1163,Z1163⟩,(R Z1875 u5 5),Z2663⟩,⟨⟨(R u70 Z674 70),Z3651,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1380 27),Z4163,(R u27 Z1380 27),(R u27 Z1380 27)⟩,Z2028,Z2765⟩,⟨⟨Z872,Z3837,Z872,Z872⟩,Z1519,Z2329,Z2882⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3312 u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z3967,Z1048,Z1048⟩,(R Z1744 u106 106),Z2560⟩,⟨⟨(R u76 Z564 76),Z3510,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨Z1196,Z4084,Z1196,Z1196⟩,(R u6 Z1912 6),Z2684⟩,⟨⟨(R u71 Z714 71),Z3727,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1423 u91 91),Z2062,Z2788⟩,⟨⟨(R u27 Z900 27),Z3875,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u63 Z1550 63),Z2358,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 (R u121 Z2981 121) 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z955,Z3907,Z955,Z955⟩,Z1615,(R u107 Z2415 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3352,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z3997,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1800,(R Z2618 u59 59)⟩,⟨⟨Z610,Z3574,Z610,Z610⟩,⟨Z1280,Z4110,Z1280,Z1280⟩,Z1958,Z2706⟩,⟨⟨(R u76 Z777 76),Z3782,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1481,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 Z3195 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z987,Z3929,Z987,Z987⟩,Z1638,Z2469⟩,⟨⟨(R u1 Z385 1),Z3415,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1130 7),Z4032,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1844,Z2651⟩,⟨⟨(R u6 Z647 6),Z3616,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1328 27),Z4148,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u71 Z1999 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3817,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1505,(R Z2300 u61 61),Z2845⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1022,Z3951,Z1022,Z1022⟩,(R u42 Z1701 42),(R u57 Z2502 57)⟩,⟨⟨(R Z472 u106 106),Z3486,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1174,Z4055,Z1174,Z1174⟩,Z1883,Z2667⟩,⟨⟨Z682,Z3663,Z682,Z682⟩,Z1388,Z2038,Z2770⟩,⟨⟨Z878,Z3854,Z878,Z878⟩,Z1528,(R u42 Z2335 42),Z2886⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3317,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z3971,Z1057,Z1057⟩,Z1752,(R Z2566 u58 58)⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3519,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨Z1204,Z4088,Z1204,Z1204⟩,(R u6 Z1920 6),Z2688⟩,⟨⟨(R u71 Z723 71),Z3737,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1434,(R u57 Z2081 57),Z2793⟩,⟨⟨(R u27 Z907 27),Z3879,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1563,Z2369,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,Z3913,Z964,Z964⟩,Z1621,Z2435⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3375,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),Z4001,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u44 Z1808 44),Z2630⟩,⟨⟨Z618,Z3589,Z618,Z618⟩,⟨(R Z1292 u58 58),Z4134,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1968 7),(R Z2721 u61 61)⟩,⟨⟨Z789,Z3787,Z789,Z789⟩,Z1487,(R u44 (R u42 Z2235 42) 44),Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3199,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z995,Z3933,Z995,Z995⟩,(R u1 Z1647 1),Z2477⟩,⟨⟨(R u65 Z399 65),Z3427,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1146 71),Z4039,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1849 u108 108),Z2655⟩,⟨⟨(R u6 Z653 6),Z3623,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4153,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u71 Z2004 71),Z2756⟩,⟨⟨Z849,Z3825,Z849,Z849⟩,Z1510,Z2306,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3304,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z3955,Z1032,Z1032⟩,Z1716,Z2511⟩,⟨⟨(R u107 (R u76 Z504 76) 107),Z3495,(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,⟨Z1184,Z4059,Z1184,Z1184⟩,Z1890,Z2676⟩,⟨⟨(R u7 Z694 7),Z3689,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u76 Z1413 76),Z2045,Z2780⟩,⟨⟨Z886,Z3861,Z886,Z886⟩,(R u27 Z1535 27),(R u42 Z2340 42),Z2890⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3321,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1067 6),Z3975,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1773,(R u122 Z2582 122)⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3545,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨Z1213,Z4095,Z1213,Z1213⟩,(R u6 Z1925 6),Z2692⟩,⟨⟨(R u71 Z730 71),Z3756,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1452 u61 61),(R u44 (R u42 Z2121 42) 44),Z2800⟩,⟨⟨(R u27 Z916 27),Z3883,(R u27 Z916 27),(R u27 Z916 27)⟩,(R (R Z1586 u91 91) u127 127),(R Z2381 u106 106),Z2909⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473943 ok2473943)
