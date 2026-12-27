import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389615725) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 10200743943) (lf 125906229436579) (lf 125906229436579)) (lf 106115691421873) (lf 52232909938767)) (node (node (lf 1433735) (lf 3326223) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 126454038577176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1035941177349128326) (lf 59930162520133)) (node (node (lf 5838725143) (lf 3375433) (lf 5838725143) (lf 5838725143)) (node (lf 846776247694688404) (lf 128657491050586) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040730831) (lf 61030076801067)) (node (node (lf 14832378013) (lf 3375481) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 9076798001593970114710) (lf 140203773485263))) (node (node (node (lf 172037) (lf 69826438225983) (lf 172037) (lf 172037)) (node (lf 12416589991) (lf 15301640199) (lf 12416589991) (lf 12416589991)) (lf 5570601027) (lf 17114587343)) (node (node (lf 1543675923) (lf 3244315) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 139650057355316) (lf 16040452267) (lf 16040452267)) (lf 58829979607107) (lf 1062977070778040516)) (node (node (lf 88520954929301) (lf 3408215) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825639449) (lf 138555109113976) (lf 3825639449) (lf 3825639449)) (lf 5704933395) (lf 1941613)) (node (node (lf 10671579287) (lf 3359103) (lf 10671579287) (lf 10671579287)) (lf 139100906021037) (lf 51133398278171) (lf 1071986469257216176))) (node (node (node (lf 1122313) (lf 211114689265728) (lf 1122313) (lf 1122313)) (node (lf 10994736874783114616866) (lf 12482723857) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530236715075) (lf 14832836817)) (node (node (lf 29138736029715) (lf 3162411) (lf 29138736029715) (lf 29138736029715)) (node (lf 434227) (lf 125357211287616) (lf 434227) (lf 434227)) (lf 1679437) (lf 131407277777095)) (node (node (lf 32437539397651) (lf 3375461) (lf 32437539397651) (lf 32437539397651)) (lf 16711688377) (lf 51132995624981) (lf 130307900350637)) (node (node (lf 106113677893785) (lf 10200743941) (lf 106113677893785) (lf 106113677893785)) (lf 4362592315) (lf 999920078253867162) (lf 1728691))) (node (node (node (lf 1417349) (lf 3383707) (lf 1417349) (lf 1417349)) (node (lf 4094009387) (lf 15704342545) (lf 4094009387) (lf 4094009387)) (lf 8412670172895966150788) (lf 6913024067)) (node (node (lf 117108525703317) (lf 3522871) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638579221) (lf 119860995244116) (lf 31339638579221) (lf 31339638579221)) (lf 14832738501) (lf 136904835916005)) (node (node (lf 981871590655615122) (lf 3539307) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276715) (lf 990910679573102740) (lf 69826438324271)) (node (node (lf 15235063971) (lf 15301640197) (lf 15235063971) (lf 15235063971)) (lf 140200686117039) (lf 16980353243) (lf 136905708339416)))) (node (node (node (node (lf 1204357) (lf 14020088513050138345532) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 12482723847) (lf 125906229502117) (lf 125906229502117)) (lf 106115691323553) (lf 69825364451359)) (node (node (lf 1695919) (lf 3277077) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 139648178307096) (lf 3154468903) (lf 3154468903)) (lf 57729259986953) (lf 59930162274341)) (node (node (lf 118208171532435) (lf 3162443) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825524759) (lf 126459138850916) (lf 3825524759) (lf 3825524759)) (lf 14966972615) (lf 109412288176133265261609002)) (node (node (lf 8117414157133615939732) (lf 3473785) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311925) (lf 16711885015) (lf 9372022478413690945710))) (node (node (node (lf 1220741) (lf 140204310257855) (lf 1220741) (lf 1220741)) (node (lf 15637880997) (lf 15704342535) (lf 15637880997) (lf 15637880997)) (lf 97322144410151951708749891) (lf 122610245099679)) (node (node (lf 1812127763) (lf 3178785) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 117660227125306) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416455883) (lf 1062977070777794724)) (node (node (lf 101715631349909) (lf 3539287) (lf 101715631349909) (lf 101715631349909)) (lf 8120639513) (lf 6107586627) (lf 68726792478797)) (node (node (lf 14966579351) (lf 3473791) (lf 14966579351) (lf 14966579351)) (lf 139101174472885) (lf 50033349713947) (lf 1007715))) (node (node (node (lf 237585) (lf 3195139) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 589841) (lf 129204227498147) (lf 129204227498147)) (lf 46734412161093) (lf 122060556402896)) (node (node (lf 46731190542357) (lf 3309867) (lf 46731190542357) (lf 46731190542357)) (node (lf 483379) (lf 138551351017536) (lf 483379) (lf 483379)) (lf 5436448837) (lf 9076870068535266394310)) (node (node (lf 10404224882845128286226) (lf 3506533) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1531963) (lf 1531270608053633044) (lf 15906676941)) (node (node (lf 7084274890716363292816) (lf 12482723845) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4362592287) (lf 1810525) (lf 16712130775))) (node (node (node (lf 1679533) (lf 3326217) (lf 1679533) (lf 1679533)) (node (lf 7315234853) (lf 16912449553) (lf 7315234853) (lf 7315234853)) (lf 56629748359235) (lf 15504023779)) (node (node (lf 7822122132367603810436) (lf 3506491) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11363464596172608782356) (lf 136353669906516) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1695823) (lf 16712016103)) (node (node (lf 6241361947) (lf 3342701) (lf 6241361947) (lf 6241361947)) (lf 855787295844221098) (lf 1540282755446358086) (lf 16040943847)) (node (node (lf 8338730055520019054755) (lf 15704342533) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 864796144299262110) (lf 121510733455517) (lf 136904768684216)))) (node (node (node (node (lf 1335431) (lf 16980345020) (lf 1335431) (lf 1335431)) (node (lf 6912598055) (lf 589831) (lf 6912598055) (lf 6912598055)) (lf 7121298999747529801888) (lf 12913288357382577569822)) (node (node (lf 270353) (lf 3277079) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 116560312827956) (lf 7449468967) (lf 7449468967)) (lf 99135754491495030974873608) (lf 13134568224772871192612)) (node (node (lf 963857191810515078) (lf 3342673) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228177943) (lf 139653278580836) (lf 4228177943) (lf 4228177943)) (lf 1712209) (lf 131407546245291)) (node (node (lf 4228112407) (lf 3219847) (lf 4228112407) (lf 4228112407)) (lf 68723570810909) (lf 14564368537) (lf 16040927441))) (node (node (node (lf 73735) (lf 140204243140798) (lf 73735) (lf 73735)) (node (lf 1044936279761125512) (lf 16912449543) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 15235326147) (lf 140202699579551)) (node (node (lf 10134659219) (lf 3195173) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 128655343566906) (lf 12953460911) (lf 12953460911)) (lf 129207314784459) (lf 56631493189671)) (node (node (lf 6789122479188201341064) (lf 3490139) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023577) (lf 14295916739) (lf 13429720636300764741676)) (node (node (lf 35736342749209) (lf 57349) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971869) (lf 104576584816600607743361050) (lf 811059))) (node (node (node (lf 368645) (lf 3293443) (lf 368645) (lf 368645)) (node (lf 129205167055019) (lf 14362001425) (lf 129205167055019) (lf 129205167055019)) (lf 97926681079912863791333380) (lf 122060287901856)) (node (node (lf 83418980732527781374738436) (lf 3473717) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959840787) (lf 14630469704) (lf 3959840787) (lf 3959840787)) (lf 7315628109) (lf 9076870068535266164902)) (node (node (lf 102814874558611) (lf 3424615) (lf 102814874558611) (lf 102814874558611)) (lf 94905178124558541550665754) (lf 121510599237781) (lf 139104127590605)) (node (node (lf 3422855203) (lf 589829) (lf 3422855203) (lf 3422855203)) (lf 8523341883) (lf 68725718605901) (lf 1144050661371723990))) (node (node (node (lf 647185) (lf 3260685) (lf 647185) (lf 647185)) (node (lf 12684992683) (lf 98966247473176) (lf 12684992683) (lf 12684992683)) (lf 56630151012419) (lf 15772475619)) (node (node (lf 1237015) (lf 3408193) (lf 1237015) (lf 1237015)) (node (lf 103916265447603) (lf 125358687682646) (lf 103916265447603) (lf 103916265447603)) (lf 6375989323) (lf 2040041)) (node (node (lf 6241624093) (lf 3482023) (lf 6241624093) (lf 6241624093)) (lf 855786745484361882) (lf 12617996332616565440534) (lf 17114718439)) (node (node (lf 55528894341157) (lf 16912449541) (lf 55528894341157) (lf 55528894341157)) (lf 1144019321196232862) (lf 16980353237) (lf 8389615675)))) (node (node (node (node (lf 1597603) (lf 2089087) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 14362001415) (lf 15503581351) (lf 15503581351)) (lf 869299194036617376) (lf 14967070879)) (node (node (lf 1319057) (lf 3490073) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 126455917625396) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 130307497681093)) (node (node (lf 10330428900450345598996) (lf 3473749) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1396149973103722518) (lf 139653412798566) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1728595) (lf 1071986469458690218)) (node (node (lf 10805829787) (lf 3441021) (lf 10805829787) (lf 10805829787)) (lf 139101174472891) (lf 1794139) (lf 15906513073))) (node (node (node (lf 1122439) (lf 8523849849) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 10200743953) (lf 58827831877675) (lf 58827831877675)) (lf 15235375299) (lf 14967087265)) (node (node (lf 12013723795) (lf 3162407) (lf 12013723795) (lf 12013723795)) (node (lf 1450157) (lf 12885491776) (lf 1450157) (lf 1450157)) (lf 129207314768067) (lf 108202919607636519910162470)) (node (node (lf 7969822190145161576584) (lf 3244383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416622745) (lf 14430134419) (lf 15906726093)) (node (node (lf 10805829789) (lf 139269) (lf 10805829789) (lf 10805829789)) (lf 9298023808194401632412) (lf 121510733373595) (lf 2023635))) (node (node (node (lf 1286289) (lf 3449251) (lf 1286289) (lf 1286289)) (node (lf 1053944579064422562) (lf 15301640209) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377247941) (lf 7181475939)) (node (node (lf 99516339626131) (lf 3408183) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 16643981384) (lf 12550824099) (lf 12550824099)) (lf 15906480331) (lf 57731273498697)) (node (node (lf 120407194820755) (lf 3359083) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559979) (lf 8117540287063797563540) (lf 69826438324327)) (node (node (lf 3422904355) (lf 14362001413) (lf 3422904355) (lf 3422904355)) (lf 8523341855) (lf 12839352759550854397980) (lf 136905775456473))) (node (node (node (lf 1302673) (lf 3211535) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 116558433779736) (lf 15906250925) (lf 15906250925)) (lf 127007486173379) (lf 15772442787)) (node (node (lf 47830836387863) (lf 3359043) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996881045) (lf 138552827412566) (lf 103915996881045) (lf 103915996881045)) (lf 7449862223) (lf 61030211084331)) (node (node (lf 12684861595) (lf 3473779) (lf 12684861595) (lf 12684861595)) (lf 35738222026781) (lf 8191327264458147414166) (lf 17114718383)) (node (node (lf 12148056227) (lf 139271) (lf 12148056227) (lf 12148056227)) (lf 4362592289) (lf 139103053717709) (lf 8255266907))))) (node (node (node (node (node (lf 286725) (lf 8389501021) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 10201653272) (lf 12148121765) (lf 12148121765)) (lf 106115691421857) (lf 69825364451415)) (node (node (lf 1695879) (lf 3490067) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 128653061865496) (lf 1433647) (lf 1433647)) (lf 1035945575395639430) (lf 59930162520101)) (node (node (lf 84023517438318590189256710) (lf 3408201) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846777897163456660) (lf 136354072559706) (lf 846777897163456660) (lf 846777897163456660)) (lf 13893198023) (lf 61030076604459)) (node (node (lf 12684861589) (lf 3408249) (lf 12684861589) (lf 12684861589)) (lf 68723570860077) (lf 14564384981) (lf 140203773485231))) (node (node (node (lf 303109) (lf 14093884496544365527102) (lf 303109) (lf 303109)) (node (lf 15637880999) (lf 15301927012) (lf 15637880999) (lf 15637880999)) (lf 6644342851) (lf 17114587295)) (node (node (lf 1812111379) (lf 3277083) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 105565599039546) (lf 12819226791) (lf 12819226791)) (lf 12175256455500821782594) (lf 1062977070778040484)) (node (node (lf 101715631349911) (lf 3424599) (lf 101715631349911) (lf 101715631349911)) (node (lf 8120639541) (lf 139654620758136) (lf 8120639541) (lf 8120639541)) (lf 6107619411) (lf 68726792478821)) (node (node (lf 12819095707) (lf 3383707) (lf 12819095707) (lf 12819095707)) (lf 139100906021021) (lf 51133398212635) (lf 130857723101360))) (node (node (node (lf 9739988966106397196292) (lf 211114689232960) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 12483436602) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 14832836769)) (node (node (lf 46730922074131) (lf 3195179) (lf 46730922074131) (lf 46730922074131)) (node (lf 3959857203) (lf 126456722931776) (lf 3959857203) (lf 3959857203)) (lf 5167996997) (lf 135805324288199)) (node (node (lf 50031738724379) (lf 3391845) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184537) (lf 46734814781461) (lf 139104127639757)) (node (node (lf 10805813401) (lf 10201636888) (lf 10805813401) (lf 10805813401)) (lf 35738356244511) (lf 999920078253801626) (lf 135255098540210))) (node (node (node (lf 1679493) (lf 3178761) (lf 1679493) (lf 1679493)) (node (lf 7315234859) (lf 15704662122) (lf 7315234859) (lf 7315234859)) (lf 1026937276964839556) (lf 6913024035)) (node (node (lf 117110136316053) (lf 3359035) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661834789) (lf 125358553464916) (lf 33538661834789) (lf 33538661834789)) (lf 15906480325) (lf 15638257893)) (node (node (lf 1286173) (lf 3178861) (lf 1286173) (lf 1286173)) (lf 105015911276699) (lf 1761367) (lf 69826438291535)) (node (node (lf 11476983971) (lf 15301910628) (lf 11476983971) (lf 11476983971)) (lf 140200686117023) (lf 14832853149) (lf 136905708339384)))) (node (node (node (node (lf 1335429) (lf 139104127525053) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 12483354682) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557171361) (lf 69825364418639)) (node (node (lf 927837191354318982) (lf 3162391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 102266661453876) (lf 4228243499) (lf 4228243499)) (lf 57729259970569) (lf 13134568226422340206660)) (node (node (lf 711652314142883974) (lf 3195211) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228276263) (lf 128658162139236) (lf 4228276263) (lf 4228276263)) (lf 16040714439) (lf 109412288167125515646877738)) (node (node (lf 1302559) (lf 3506553) (lf 1302559) (lf 1302559)) (lf 68723839311917) (lf 14564384921) (lf 16040960233))) (node (node (node (lf 1351813) (lf 140203773386943) (lf 1351813) (lf 1351813)) (node (lf 828759099600830600) (lf 15704580202) (lf 828759099600830600) (lf 828759099600830600)) (lf 13356277955) (lf 140202699612367)) (node (node (lf 5570224147) (lf 3211553) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 1892455)) (node (node (lf 119307817394325) (lf 3359067) (lf 119307817394325) (lf 119307817394325)) (lf 35737953542169) (lf 6107586579) (lf 68726792478765)) (node (node (lf 14966841503) (lf 3178881) (lf 14966841503) (lf 14966841503)) (lf 139101174472877) (lf 104576584825608357357961290) (lf 1007699))) (node (node (node (lf 368657) (lf 3219847) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 1187912) (lf 129205167038635) (lf 129205167038635)) (lf 55530505183301) (lf 999920078052524192)) (node (node (lf 46732801155093) (lf 3375413) (lf 46732801155093) (lf 46732801155093)) (node (lf 417827) (lf 139650862661696) (lf 417827) (lf 417827)) (lf 6241787981) (lf 9076870068535266394278)) (node (node (lf 10404368998033204142098) (lf 3539301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576115755) (lf 12544200348022960848916) (lf 15906676909)) (node (node (lf 1335331) (lf 12483338298) (lf 1335331) (lf 1335331)) (lf 8523358271) (lf 51133398294605) (lf 17114783975))) (node (node (node (lf 918828892453732484) (lf 3178765) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315365933) (lf 16912621692) (lf 7315365933) (lf 7315365933)) (lf 47834058006599) (lf 15772459235)) (node (node (lf 7822230218758660702340) (lf 3522875) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11363446580124630417428) (lf 138552693194836) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465223) (lf 16712016101)) (node (node (lf 2214830101) (lf 3285391) (lf 2214830101) (lf 2214830101)) (lf 855787295844221082) (lf 1540282755446358038) (lf 17114718443)) (node (node (lf 1351717) (lf 15704563818) (lf 1351717) (lf 1351717)) (lf 1144019871287689390) (lf 139103053766861) (lf 8523849851)))) (node (node (node (node (lf 1597575) (lf 139104060407996) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 1105992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 869299194305118384) (lf 14967070935)) (node (node (lf 401425) (lf 3375385) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 117659824472116) (lf 7449600047) (lf 7449600047)) (lf 12101532526851584983048) (lf 13134568226422339960868)) (node (node (lf 1253401) (lf 3375445) (lf 1253401) (lf 1253401)) (node (lf 1396149973103820838) (lf 128658296356966) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 1513254010252525584) (lf 130307900137643)) (node (node (lf 6375596055) (lf 3375485) (lf 6375596055) (lf 6375596055)) (lf 106115557187765) (lf 136903762026649) (lf 16040927409))) (node (node (node (lf 188423) (lf 140203706269886) (lf 188423) (lf 188423)) (node (lf 1044936280432230536) (lf 16912539772) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 13624729795) (lf 9371950412022486253726)) (node (node (lf 10403094675) (lf 3227941) (lf 10403094675) (lf 10403094675)) (node (lf 1450159) (lf 136351925076026) (lf 1450159) (lf 1450159)) (lf 120410416439491) (lf 61029808136231)) (node (node (lf 7969714099905612644488) (lf 3195229) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953526453) (lf 14295916691) (lf 13429788191944845393964)) (node (node (lf 35736342732825) (lf 1105925) (lf 35736342732825) (lf 35736342732825)) (lf 7084401006900703232156) (lf 104576584825607806998102042) (lf 679987))) (node (node (node (lf 630789) (lf 3326211) (lf 630789) (lf 630789)) (node (lf 129205167022243) (lf 14362484822) (lf 129205167022243) (lf 129205167022243)) (lf 117111747289283) (lf 120960776274080)) (node (node (lf 86321931657363) (lf 3506485) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550840499) (lf 15301640264) (lf 12550840499) (lf 12550840499)) (lf 14027432139) (lf 9076870067985174806694)) (node (node (lf 120407060603027) (lf 3457383) (lf 120407060603027) (lf 120407060603027)) (lf 94905178115550791936065562) (lf 119311307415701) (lf 139104127590573)) (node (node (lf 6644080675) (lf 1089608) (lf 6644080675) (lf 6644080675)) (lf 69823216705583) (lf 68725718605853) (lf 2039929))) (node (node (node (lf 385055) (lf 3293453) (lf 385055) (lf 385055)) (node (lf 15906218155) (lf 102264782405656) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 15504007363)) (node (node (lf 1677910035) (lf 3440961) (lf 1677910035) (lf 1677910035)) (node (lf 103915996995733) (lf 126458199326806) (lf 103915996995733) (lf 103915996995733)) (lf 7449731147) (lf 1925227)) (node (node (lf 85837127663781805736280084) (lf 3359091) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548349) (lf 122610110881991) (lf 16040911055)) (node (node (lf 10773132750418740527108) (lf 16912523388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1581121) (lf 14832803997) (lf 8523833451)))) (node (node (node (node (lf 873787397950718084) (lf 8523735135) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338427555) (lf 14362402902) (lf 127005338427555) (lf 127005338427555)) (lf 869298094524989600) (lf 14967038159)) (node (node (lf 1450129) (lf 3522841) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 128654940913716) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 125909316706469)) (node (node (lf 10330428896601853558792) (lf 3490133) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1396149972701069334) (lf 136355146301546) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 5839167571) (lf 1071986469458493610)) (node (node (lf 10805829783) (lf 3473789) (lf 10805829783) (lf 10805829783)) (lf 103916399665325) (lf 52233044189259) (lf 15638077617))) (node (node (node (lf 1237127) (lf 8523849793) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 10201735192) (lf 58827831894059) (lf 58827831894059)) (lf 8338874188302428700867) (lf 14967054545)) (node (node (lf 12013756563) (lf 3211559) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 116561118134336) (lf 12953460909) (lf 12953460909)) (lf 981897982156300482) (lf 13208337187768711561254)) (node (node (lf 7969822190145161560200) (lf 3318163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622837) (lf 14698569923) (lf 15906726061)) (node (node (lf 106113677910169) (lf 1187845) (lf 106113677910169) (lf 106113677910169)) (lf 9298010295745849426076) (lf 122610245066955) (lf 2023603))) (node (node (node (lf 1417361) (lf 3482023) (lf 1417361) (lf 1417361)) (node (lf 1417261) (lf 15302008932) (lf 1417261) (lf 1417261)) (lf 954875284410613892) (lf 6778806339)) (node (node (lf 117108525670547) (lf 3424567) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 16912449608) (lf 12550824083) (lf 12550824083)) (lf 14027432133) (lf 66527500755017)) (node (node (lf 120409073901723) (lf 3391851) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559963) (lf 990910679573217428) (lf 61030076833871)) (node (node (lf 6644129827) (lf 14362386518) (lf 6644129827) (lf 6644129827)) (lf 106115691405487) (lf 12839492372788972978204) (lf 136905775456441))) (node (node (node (lf 1433745) (lf 3244303) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 117657945423896) (lf 12684992677) (lf 12684992677)) (lf 127008023044291) (lf 8634112179769926238370)) (node (node (lf 5838675991) (lf 3457347) (lf 5838675991) (lf 5838675991)) (node (lf 846777897163571364) (lf 139652339056726) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027448523) (lf 59930565173323)) (node (node (lf 14832345243) (lf 3506547) (lf 14832345243) (lf 14832345243)) (lf 68723839311931) (lf 9076798002144061571222) (lf 140203773485287)) (node (node (lf 15369281699) (lf 1187847) (lf 15369281699) (lf 15369281699)) (lf 4362575905) (lf 139103053717661) (lf 8255266875))))) (node (node (node (node (node (lf 548883) (lf 8389500989) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 12080021511) (lf 15369347237) (lf 15369347237)) (lf 106115691389105) (lf 52232909938719)) (node (node (lf 1433759) (lf 3178773) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 136349643374616) (lf 3288719399) (lf 3288719399)) (lf 1035945575865442438) (lf 59930430971941)) (node (node (lf 118207768879251) (lf 3457353) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825623063) (lf 138553095848026) (lf 3825623063) (lf 3825623063)) (lf 14966972619) (lf 58830516477995)) (node (node (lf 14832345237) (lf 3424633) (lf 14832345237) (lf 14832345237)) (lf 35738221977645) (lf 136903762043093) (lf 140203773452495))) (node (node (node (lf 565253) (lf 140204310388959) (lf 565253) (lf 565253)) (node (lf 12416589989) (lf 15435874311) (lf 12416589989) (lf 12416589989)) (lf 5570617411) (lf 122610245099727)) (node (node (lf 3422724115) (lf 3440925) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 12482838586) (lf 16040452263) (lf 16040452263)) (lf 12175328513094859710530) (lf 1044961022799544484)) (node (node (lf 119307817394327) (lf 3473751) (lf 119307817394327) (lf 119307817394327)) (node (lf 4362543129) (lf 139654889193596) (lf 4362543129) (lf 4362543129)) (lf 5839151171) (lf 59930565189709)) (node (node (lf 14966579355) (lf 3408255) (lf 14966579355) (lf 14966579355)) (lf 106115557138605) (lf 52232909905995) (lf 130857454665904))) (node (node (node (lf 9740205138888510980100) (lf 3162371) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 12885426193) (lf 129204361732267) (lf 129204361732267)) (lf 55530505150531) (lf 14832771233)) (node (node (lf 46732801122323) (lf 3244331) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187619) (lf 128655746220096) (lf 3557187619) (lf 3557187619)) (lf 6241755211) (lf 131407143526567)) (node (node (lf 50031738740763) (lf 3424613) (lf 50031738740763) (lf 50031738740763)) (lf 16711622809) (lf 1531274456545771588) (lf 139104127639725)) (node (node (lf 12953329821) (lf 12080021509) (lf 12953329821) (lf 12953329821)) (lf 69823350956091) (lf 990912328639266970) (lf 17114800375))) (node (node (node (lf 1417373) (lf 3211529) (lf 1417373) (lf 1417373)) (node (lf 3288703013) (lf 16643981329) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 7181459523)) (node (node (lf 117110136348821) (lf 3391803) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140480991253) (lf 126458065109076) (lf 29140480991253) (lf 29140480991253)) (lf 15906611405) (lf 16712016103)) (node (node (lf 2214830107) (lf 3244397) (lf 2214830107) (lf 2214830107)) (lf 105015911211163) (lf 52232641470487) (lf 69826438291503)) (node (node (lf 12013854883) (lf 15435874309) (lf 12013854883) (lf 12013854883)) (lf 140200551866543) (lf 121510733455565) (lf 136905708208312)))) (node (node (node (node (lf 1597573) (lf 16980476124) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 12885426183) (lf 1368103) (lf 1368103)) (lf 106115557105825) (lf 69825364418591)) (node (node (lf 1187857) (lf 3211543) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 105565196386356) (lf 7449468971) (lf 7449468971)) (lf 12101532530700077023300) (lf 13134568226422340206628)) (node (node (lf 963853893275631750) (lf 3244363) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228276247) (lf 136354743648356) (lf 4228276247) (lf 4228276247)) (lf 16040845519) (lf 109412288176132714901618730)) (node (node (lf 2080595991) (lf 3539321) (lf 2080595991) (lf 2080595991)) (lf 68723839311901) (lf 136903762043033) (lf 16040960209))) (node (node (node (lf 1613957) (lf 140204243271902) (lf 1613957) (lf 1613957)) (node (lf 1044936280432230564) (lf 16643981319) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 13624713411) (lf 140202699612319)) (node (node (lf 5570256915) (lf 3244321) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783085) (lf 125356808634426) (lf 106114751783085) (lf 106114751783085)) (lf 120410282221763) (lf 61029942616103)) (node (node (lf 119309428007061) (lf 3391835) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023605) (lf 14430150867) (lf 68726792429645)) (node (node (lf 8191210140627843104918) (lf 3211649) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472861) (lf 104576584825608357357961242) (lf 1007667))) (node (node (node (lf 630801) (lf 3227907) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 14227767313) (lf 102816082649251) (lf 102816082649251)) (lf 55531042054213) (lf 122060556402848)) (node (node (lf 46732801187861) (lf 3391797) (lf 46732801187861) (lf 46732801187861)) (node (lf 417811) (lf 14227767368) (lf 417811) (lf 417811)) (lf 6241755205) (lf 8781695141208057757862)) (node (node (lf 102815008792731) (lf 3359079) (lf 102815008792731) (lf 102815008792731)) (lf 67624193450011) (lf 1531274456545656852) (lf 16980484301)) (node (node (lf 2617548835) (lf 12885426181) (lf 2617548835) (lf 2617548835)) (lf 4228341807) (lf 68725718605909) (lf 17114783959))) (node (node (node (lf 253969) (lf 3195149) (lf 253969) (lf 253969)) (node (lf 11879686315) (lf 17046683665) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 15369789635)) (node (node (lf 7822230220957683957892) (lf 3350935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363464594523139899412) (lf 139652204838996) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6376005711) (lf 1908965)) (node (node (lf 4093878293) (lf 3309935) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 1540278906820018198) (lf 16040943823)) (node (node (lf 29140078338083) (lf 16643981317) (lf 29140078338083) (lf 29140078338083)) (lf 1144019871287689374) (lf 139103053766813) (lf 8389615723)))) (node (node (node (node (lf 1335443) (lf 139104060407996) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 14227767303) (lf 11745419427) (lf 11745419427)) (lf 869299194305118368) (lf 14967070927)) (node (node (lf 663569) (lf 3408153) (lf 663569) (lf 663569)) (node (lf 11879702699) (lf 119858847760436) (lf 11879702699) (lf 11879702699)) (lf 12101532530700077023240) (lf 130307766132963)) (node (node (lf 31338296188951) (lf 3391829) (lf 31338296188951) (lf 31338296188951)) (node (lf 1396149973103820822) (lf 136354877866086) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 1712335) (lf 131407411765419)) (node (node (lf 6375858207) (lf 3391869) (lf 6375858207) (lf 6375858207)) (lf 106115557187757) (lf 16711884953) (lf 16040730801))) (node (node (node (lf 319495) (lf 1148553160883421374) (lf 319495) (lf 319495)) (node (lf 1044936280432214152) (lf 17046683655) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 15235342531) (lf 14967087321)) (node (node (lf 14161191059) (lf 3260709) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 138550948364346) (lf 12953460911) (lf 12953460911)) (lf 129206509461699) (lf 13208364209916567371846)) (node (node (lf 7969822190145161576596) (lf 3277149) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703129) (lf 14698602707) (lf 15906726117)) (node (node (lf 10625473221738958618640) (lf 1089543) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9298023808194401697964) (lf 122610379350219) (lf 1666398938913718322))) (node (node (node (lf 630829) (lf 3350935) (lf 630829) (lf 630829)) (node (lf 837765199746654370) (lf 14630469649) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 1859683)) (node (node (lf 99516071190675) (lf 3522869) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170915) (lf 15435874376) (lf 12148170915) (lf 12148170915)) (lf 13758980293) (lf 1908841)) (node (node (lf 120409073885339) (lf 3506535) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124557991190806554) (lf 121510330671253) (lf 9298226494919463764140)) (node (node (lf 2886000675) (lf 14227767301) (lf 2886000675) (lf 2886000675)) (lf 69823216705567) (lf 68725718556749) (lf 8121032761))) (node (node (node (lf 647199) (lf 3326221) (lf 647199) (lf 647199)) (node (lf 11879686309) (lf 105563317338136) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 15504007331)) (node (node (lf 47830433718291) (lf 3522881) (lf 47830433718291) (lf 47830433718291)) (node (lf 99517816152213) (lf 128657222615126) (lf 99517816152213) (lf 99517816152213)) (lf 6375989319) (lf 61030211084387)) (node (node (lf 10805813403) (lf 3391859) (lf 10805813403) (lf 10805813403)) (lf 35738222026805) (lf 122609976533143) (lf 16040911023)) (node (node (lf 10773348923200854310916) (lf 17046683653) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 35738356260897) (lf 16980353229) (lf 8523833435)))) (node (node (node (node (lf 1089541) (lf 8523735103) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 14630469639) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1597507) (lf 17114587351)) (node (node (lf 1712273) (lf 3162395) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 136351522422836) (lf 11745452199) (lf 11745452199)) (lf 50033081278531) (lf 130307766132933)) (node (node (lf 10330428900450345598984) (lf 3539285) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515577) (lf 138554169589866) (lf 1515577) (lf 1515577)) (lf 6107603027) (lf 1062978719843958954)) (node (node (lf 12819112095) (lf 3506557) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 52233044189211) (lf 130857723298000))) (node (node (node (lf 1368199) (lf 8523817025) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 12080021521) (lf 58827831861283) (lf 58827831861283)) (lf 1613893) (lf 14967054497)) (node (node (lf 7748434236364146507923) (lf 3227943) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581233) (lf 117660629778496) (lf 1581233) (lf 1581233)) (lf 1053955576194228418) (lf 13208364209916567142438)) (node (node (lf 1269787) (lf 3342687) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 14698569875) (lf 139104127639781)) (node (node (lf 10805829785) (lf 1089553) (lf 10805829785) (lf 10805829785)) (lf 9298023808193998979228) (lf 122610245001371) (lf 1859795))) (node (node (node (lf 1679505) (lf 3514795) (lf 1679505) (lf 1679505)) (node (lf 3288703019) (lf 15435874321) (lf 3288703019) (lf 3288703019)) (lf 1026932878448541828) (lf 6778806307)) (node (node (lf 117110136283283) (lf 3473719) (lf 117110136283283) (lf 117110136283283)) (node (lf 837768498751226002) (lf 17046683720) (lf 837768498751226002) (lf 837768498751226002)) (lf 14832771277) (lf 66527500738633)) (node (node (lf 120409073868947) (lf 3441003) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648923) (lf 972894631594852500) (lf 61030076833839)) (node (node (lf 11208532131) (lf 14630469637) (lf 11208532131) (lf 11208532131)) (lf 106115691405471) (lf 14832853205) (lf 136905775325369))) (node (node (node (lf 1695889) (lf 3260687) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 119856968712216) (lf 15906218149) (lf 15906218149)) (lf 127008023109831) (lf 1876069)) (node (node (lf 2080563219) (lf 3490115) (lf 2080563219) (lf 2080563219)) (node (lf 846777897163571348) (lf 125358956118106) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027448519) (lf 59930565173291)) (node (node (lf 10805813397) (lf 3539315) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 9076770979996205891734) (lf 131407411994831)) (node (node (lf 99517413499043) (lf 1105937) (lf 99517413499043) (lf 99517413499043)) (lf 96716463925156082222497824) (lf 9298154428528259072156) (lf 8255135803))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8389369917) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15369412773) (lf 12080701492) (lf 15369412773) (lf 15369412773)) (lf 106115691389089) (lf 69825364451407)) (node (node (lf 1695903) (lf 3227925) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 138548666662936) (lf 4228259887) (lf 4228259887)) (lf 40136939708425) (lf 57731139018789)) (node (node (lf 118208171548823) (lf 3490121) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228325399) (lf 139652607492186) (lf 4228325399) (lf 4228325399)) (lf 16040714443) (lf 109412288176133265261609034)) (node (node (lf 14832607389) (lf 3449251) (lf 14832607389) (lf 14832607389)) (lf 35738221977629) (lf 119311441764505) (lf 140203773452463))) (node (node (node (lf 1122437) (lf 140204310388927) (lf 1122437) (lf 1122437)) (node (lf 15637815461) (lf 15436144742) (lf 15637815461) (lf 15637815461)) (lf 6644392003) (lf 140202699612375)) (node (node (lf 5570207763) (lf 3408159) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 116560715481146) (lf 16040583343) (lf 16040583343)) (lf 12175328519692063703115) (lf 1062975421309026468)) (node (node (lf 88520954912905) (lf 3490135) (lf 88520954912905) (lf 88520954912905)) (lf 8120705081) (lf 5839151123) (lf 59930565189677)) (node (node (lf 12819095703) (lf 3441023) (lf 12819095703) (lf 12819095703)) (lf 106115557138589) (lf 52232909905947) (lf 129757943038128))) (node (node (node (lf 684626317392527492) (lf 3187075) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102815948431523) (lf 12886089792) (lf 102815948431523) (lf 102815948431523)) (lf 55531042021443) (lf 14564335777)) (node (node (lf 29139004497941) (lf 3260715) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187603) (lf 136352327729216) (lf 3557187603) (lf 3557187603)) (lf 7315497035) (lf 131407143297191)) (node (node (lf 50031738707987) (lf 3457381) (lf 50031738707987) (lf 50031738707987)) (lf 1116998273120764056) (lf 1531274456545771540) (lf 16980484325)) (node (node (lf 12953329817) (lf 12080685108) (lf 12953329817) (lf 12953329817)) (lf 4362592303) (lf 999919527894007962) (lf 16712130791))) (node (node (node (lf 1679517) (lf 3227913) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 16644186232) (lf 4094009381) (lf 4094009381)) (lf 47833655337027) (lf 7181459491)) (node (node (lf 6641530511650192507012) (lf 3440955) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363464596172608782372) (lf 128657088397396) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8707854109071898132676) (lf 1908967)) (node (node (lf 1946378261) (lf 3309933) (lf 1946378261) (lf 1946378261)) (lf 102816351084699) (lf 52232641372183) (lf 13503584176538449985582)) (node (node (lf 15235113123) (lf 15436128358) (lf 15235113123) (lf 15235113123)) (lf 140200551866527) (lf 139103053766869) (lf 1121531562716496056)))) (node (node (node (node (lf 1204359) (lf 16980476092) (lf 1204359) (lf 1204359)) (node (lf 6912532515) (lf 12886007872) (lf 6912532515) (lf 6912532515)) (lf 106115288670369) (lf 12913148743045081579550)) (node (node (lf 139273) (lf 3227927) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 12080185396) (lf 4228243495) (lf 4228243495)) (lf 12101424440460528091144) (lf 13134550210374361710628)) (node (node (lf 963857191877664902) (lf 3342667) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3422871575) (lf 138553766936676) (lf 3422871575) (lf 3422871575)) (lf 8781650092566125297862) (lf 131407546245323)) (node (node (lf 6375596059) (lf 3187075) (lf 6375596059) (lf 6375596059)) (lf 68723570810925) (lf 16711885013) (lf 16040960177))) (node (node (node (lf 1105927) (lf 140204243271870) (lf 1105927) (lf 1105927)) (node (lf 1044931881714614408) (lf 16644104312) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14161584323) (lf 140202699579599)) (node (node (lf 82814444134824463330082835) (lf 3178789) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702701) (lf 126456320278586) (lf 11879702701) (lf 11879702701)) (lf 129206375243971) (lf 57731273252903)) (node (node (lf 119309428072601) (lf 3440987) (lf 119309428072601) (lf 119309428072601)) (lf 66524279119897) (lf 14698586323) (lf 68726792429613)) (node (node (lf 1318945) (lf 3244417) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 104576584825608357357895706) (lf 811091))) (node (node (node (lf 237573) (lf 3260675) (lf 237573) (lf 237573)) (node (lf 129204361715875) (lf 14228267092) (lf 129204361715875) (lf 129204361715875)) (lf 55531042086981) (lf 122060556337312)) (node (node (lf 83417800140907063963435012) (lf 3424565) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840803) (lf 14362001480) (lf 3959840803) (lf 3959840803)) (lf 7315497029) (lf 9076843046387410583718)) (node (node (lf 120407194837147) (lf 3408231) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124558541550665770) (lf 121510599237829) (lf 16980484269)) (node (node (lf 2885984291) (lf 12885991488) (lf 2885984291) (lf 2885984291)) (lf 4228341791) (lf 51133398294557) (lf 16577781975))) (node (node (node (lf 385041) (lf 3244301) (lf 385041) (lf 385041)) (node (lf 11611234469) (lf 17046839422) (lf 11611234469) (lf 11611234469)) (lf 56630687899719) (lf 15369789603)) (node (node (lf 7822230220957885309060) (lf 3375425) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11363464596172608667668) (lf 119861129461846) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449747535) (lf 16712016101)) (node (node (lf 6241361941) (lf 3342703) (lf 6241361941) (lf 6241361941)) (lf 846779546229620890) (lf 1540282755446259734) (lf 16040943791)) (node (node (lf 55528894275619) (lf 16644087928) (lf 55528894275619) (lf 55528894275619)) (lf 1144019871287591070) (lf 14832804045) (lf 8389615707)))) (node (node (node (node (lf 1597587) (lf 139104060407996) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 14228185172) (lf 15503515811) (lf 15503515811)) (lf 869299194305052832) (lf 17114587355)) (node (node (lf 1187977) (lf 3473689) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 125356405981236) (lf 11879702695) (lf 11879702695)) (lf 12101532530700077006856) (lf 128108474425541)) (node (node (lf 84626873552489231146975240) (lf 3424597) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1396146674166186006) (lf 138553901154406) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 1712333) (lf 1071986469458690250)) (node (node (lf 86441664369572614550798358) (lf 3416479) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557187741) (lf 1117012018962530456) (lf 15906709713))) (node (node (node (lf 581639) (lf 1148553160883421374) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 17046757502) (lf 1400875) (lf 1400875)) (lf 14161633475) (lf 14967087313)) (node (node (lf 10403111059) (lf 3309861) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 139650460008506) (lf 12953460909) (lf 12953460909)) (lf 129207314800843) (lf 13208364209916567371814)) (node (node (lf 7969822186296669536392) (lf 3342685) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184565) (lf 14430134467) (lf 16980484331)) (node (node (lf 10625612834976808796176) (lf 1106053) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 9298023808194401697948) (lf 122610379350171) (lf 2023651))) (node (node (node (lf 9887797121271134814212) (lf 3416479) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 14630920282) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377182403) (lf 6913040483)) (node (node (lf 117108257235091) (lf 3359031) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170899) (lf 15704342600) (lf 12148170899) (lf 12148170899)) (lf 14832738507) (lf 66527500755045)) (node (node (lf 102815008776339) (lf 3539303) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559987) (lf 990910679573217476) (lf 1957999)) (node (node (lf 3422871587) (lf 14228168788) (lf 3422871587) (lf 3422871587)) (lf 8523341871) (lf 68725718556701) (lf 206716307046456))) (node (node (node (lf 9961593105864873607174) (lf 3162383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 10201137176) (lf 12685025453) (lf 12685025453)) (lf 118211393151171) (lf 15772442819)) (node (node (lf 2080579607) (lf 3547567) (lf 2080579607) (lf 2080579607)) (node (lf 103916265447573) (lf 136353804124246) (lf 103916265447573) (lf 103916265447573)) (lf 7449731143) (lf 61030211084363)) (node (node (lf 10537361557) (lf 3424627) (lf 10537361557) (lf 10537361557)) (lf 35738222026797) (lf 9076798002144061571270) (lf 17114718415)) (node (node (lf 11611185315) (lf 17046741118) (lf 11611185315) (lf 11611185315)) (lf 4362592317) (lf 16980353181) (lf 8523833403)))) (node (node (node (node (lf 73733) (lf 8523604031) (lf 73733) (lf 73733)) (node (lf 12416508069) (lf 14630838362) (lf 12416508069) (lf 12416508069)) (lf 5033730115) (lf 14967038111)) (node (node (lf 1204243) (lf 3195163) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 138550545711156) (lf 12819226795) (lf 12819226795)) (lf 58829979639883) (lf 128108474179749)) (node (node (lf 10330428900450345582600) (lf 3359063) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362543157) (lf 139653681234026) (lf 4362543157) (lf 4362543157)) (lf 5704933443) (lf 1071985919098699946)) (node (node (lf 14966595743) (lf 3539325) (lf 14966595743) (lf 14966595743)) (lf 139100906021045) (lf 51133398278219) (lf 130857723297968))) (node (node (node (lf 1630343) (lf 8389599297) (lf 1630343) (lf 1630343)) (node (lf 10994520702001000833058) (lf 12080783412) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734143692867) (lf 14966988961)) (node (node (lf 1220629) (lf 3309863) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 119859653066816) (lf 1466419) (lf 1466419)) (lf 1053962173398212802) (lf 13208364209366475784230)) (node (node (lf 32437673631771) (lf 3514795) (lf 32437673631771) (lf 32437673631771)) (lf 12953526425) (lf 1744981) (lf 130307900350669)) (node (node (lf 12953329823) (lf 1187973) (lf 12953329823) (lf 12953329823)) (lf 1564735) (lf 999920078253867210) (lf 1859763))) (node (node (node (lf 1286277) (lf 3547567) (lf 1286277) (lf 1286277)) (node (lf 3020251173) (lf 15436226662) (lf 3020251173) (lf 3020251173)) (lf 1026937276495052932) (lf 7181492323)) (node (node (lf 99516339658901) (lf 3506487) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 117661971955796) (lf 1482805) (lf 1482805)) (lf 15906513101) (lf 15638257893)) (node (node (lf 837756402579759250) (lf 3457387) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399583387) (lf 990909030104334484) (lf 69826438324303)) (node (node (lf 11476967587) (lf 14630821978) (lf 11476967587) (lf 11476967587)) (lf 140200686117051) (lf 14832853197) (lf 136904835801273))) (node (node (node (lf 1302663) (lf 3293455) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 125354526933016) (lf 15906349229) (lf 15906349229)) (lf 963883583311200390) (lf 57731139264549)) (node (node (lf 5838659603) (lf 3342661) (lf 5838659603) (lf 5838659603)) (node (lf 828761849185206420) (lf 126458467762266) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966989007) (lf 59930564976683)) (node (node (lf 12684894365) (lf 3252619) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 9076798002144061472918) (lf 131407411994799)) (node (node (lf 125905692565667) (lf 1187975) (lf 125905692565667) (lf 125905692565667)) (lf 106115691421881) (lf 1826911) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaf420c4c4f932e2652626c82317df302c465483593b220d44f68003022a03c45f74c4b8b0a1f92622c7c90b121874328857b0afe14dc27e848097ab00940108bd497df31144e287c917de2794624c6e9188f0cec3f14c458046008416082eb0626310e5a088ca986b0d04603c6f1180d307e1ef8b3c97df1f242c48bef05822714602c6f118092fbe3e4802300420c4c46b886111960bac4e28c0517de1bbc4e889e10cae307a41ac9d9000604540c680f1106930a629685830c3a15ea41ac04f1372000441a87cf0f9a27944fa8c290592052444e8847115220f40db4c298626235c4308981187d20d60d78835057e1ec43d982c1059227144e48bff13ca30d44e68333072631025ffcc29139a0ccc1c98bff13c2081c17d4bff8dae2ffa614cb2f0fae1b5c41f89e113e2304e3a3839f101d2cbe01280211306215c48a854913aa14b42c18c12906b06bc18988d710c2232c4c08c29187e279461a89cd003a26cc10b8b2f0432008c01082eb138a0ccc41a89f5107227c41d48c41857a106a41ac9bb136620d43178631011520d64dd89b30b0211f4363808b07c620d2614c7d7187e279461a8c28987f309c3eb4c13907a304a001c0fb00052fc62978bf0982312e42e34bf18bba170246ac85f11a9000e00189d9022a0c3c6088bf0987b0d045fc4c3b86821f8a608cc1118731f3c61bcc2713c930d641e89f518671874618c771105930be3bc808a9823083461389e5182230a64e68c29185b1b5401280230042007c33486cf0d9611944e882bd0ee2303c4fa89c505d6233442b89031072123c4f8851118571d1c3d34c1193ca30443348c2993c21b744e84c1193ca1b541068c10984f1b6c4e84c25875601aa188c02300421f5c4c18997119a0baa001c9d9022a0634078830f0622000c4f68c238de21ea2610c85d1235307e0128023003e1a3c4a0894310c2215c4b989030f6a124c28c84650af930762a48c1b928e25c448c4c199236305e49f88d29813265c48a4c078f921f8a602c33b0fcd2ce65b888d08f531624275c7c90fc1000e4ec80250046008400187a90f561f5c5ff898313c2215c466891505d615244e289d50dda081c1fd87b70f9a1a8c4fa87eb0fe627c439e89e887f714b42c1857b0c3a184c4fa87f513b9000e4ec8113180e000c028c7cd182d000e4ec8113180e301410689b9136230244f2821113a21f5c4c4885b120a000c2758b388007007c01287d71312216c482849308ca260443089730422014402780030002227c461814902960fec120865f0f6a2ecc28c89d50b0615f21fdc7d71302218447183fb069d305e41e89f4982b1d1c4074c138af618744fa4c0998123046365883d0ee227d2602c6e713ca30346024c0793b208340118021139a301c3e789e5181a278415e86ed0fae260c42b88cd05d62714607c333040e08b2605c9a31341301e4e6820d137626cc0118021003a301c60589e50fae260c42b88cd05d627141998c0d13c2081c0238230981b195c5ff4c0b804a007c4e887d71312216c482849308ca1b3c604c6550cd22ffc4f04c07804a007c37389e50fae262442d890513a2124c3588bff180b1bb44f04c03857a08b2600cbbd13012ffe01280230d1e2ff65c287d697f7189c2c04bf9857a08ca5fbc46d0d692fd632b868e97e724144b88988972720441b7880f0bee13945c948bd92fe22f25f8c9ed17df1f2436a8bdc97db21844714beb804600841754be9866e2f9e17589c497cb1b843f0490790ba241a5f1c73d101d2f8623a856909f21ad25efc3370fc52f762c487e097b7197c3da4bd98a46180423a856897af13ac4e84bd58a3a15225e9c90510b62f464c487d6979f21845e6c9810fad2f2e3b887a497932e0c46644eb804a007c2754bc78752106a5e2c7cf0b122f0e37287e097830ea440744eb892613ac24b48c792d6231a5dfc2c307020b9a5dec9a312992eee226868e9773195c3464bb78f8a2ed62ca87e497671fe428e87b49723135c5c84bb18a5a16142bd4baf8d4a1a8c271874b00d52eb635286a309c6116a5cec50b17392eae129871e9753085c37486ce974f1dcc0454ba58ed21c7a5d1c7c70f852e8632c87230e0d2e7e4d18958973b0a9c0454b9b8f8a20b25ccc4b904a6006a5cbc6590e192e5626c8b9384e601aa5c8c4d910192e3e3e0835d0b812e36121836c97170f9c1f2808a97130e843a7880e970f1ddc4164b8592862e0e4cb89829703040407f8b7896ff0c4c35b8b7d91ba2dee4b8895296f3083c1088b3b9676001a5bbc0bf0a8d2dd61b581ab0b812dce0ae85c096e3216c4a34b6f81f60c525b6c56b0a8e2dae5b0891e96d3139438b4b678e22203a5b2c36b0f7620ba5b1c857119a0ba25b0c86112252d0e00381f116852d7e2f5806a96bb0e8c1d0806a96b71c6438f827f09b201aa5acc743101d2d5e15181e896ab1dac38c4b538f8a20c25a8c1eb03d12d3e3c1878101152d3643c886d80ae212c4364b4b908a001a5a4c67709721c725a3c0cd168b001c5a1c057108a263c4354b419346235a3a2c86108de253435a47438e8a1d0c0354b3f896e18ac2df4b3d85a60e4c1b54b3b80ee21244c888789673212c59bc87900ed2cd642c8998966725cc4d18980966310c42168716965f14dc29c801a965b085c3674b2b81c60bfa594c2070d492c9e19183271519) (q (ReplayFast.packedGroup 6 0x24cc4e88c7913a92746012801f0a5a160c2f8857d0ca632544e84b2f907a309c59789f497ff081c376866b0e6a1a8a597cc3313c926c628c8580800303c45d889ed138a2cbc4e6832913b226ec010801f003a00043dd87cd13ea326408f8333035e26c44f883a9101e204420d82fd09ca0adc0c2806a93632ec441c89ec800303c45d889ed138a03dc59789cd0652000465089f5136227c41d488110b922ffc4f289d9137626cc5b383e107c631946184bff875200940108c270fae30344c189e110ae317448a8c6e93632cbc4e6832913b2013c4dc8021003e30a408f81af036e1874454884710ee30c44f289b1077e2f5e1998c5093630ca45ff8c3f065226e44d889811312218442d88d7120a0c4c613821117ae01da614c0250042224c44a886110ae238c48a8b93077e0f7c61489c913aa0b241a888070a9932860788bb113da271459789cd06522764010801f1932047c0d7883913e2327e1d48c9d8666310264cc0250042225442b8915107227c41d48c9913aa153464dc5c9102132664dd801d0a5a160c2f8855b102e03946404c978e9a01aa597c9d900a2276441e89f50c3a20b43ab8b2f0ee22792597c329187e260459788610a321ebc4a6858108ca309c35a4c378fae30cc61b4c9588ca14442474c9385a60e4c17d4bff86520afc3d887b305922ffc4e44c8786660af42084c798a9a2f542ed4881927a215603b885511012ec607d8bb098ef0e041a84c6f8a9a2752622c7bf0e312ec607889d917621f242c48c4513ea1fd44ee8c078a6a31da5d8c9d917620c746034c6b8de21f8a5d8c9d90b1227645d88c6f13992ec6078800117622762622c7c9137626cc30e857f0fc220c44168b9d0d8206746224bb1976227543e487e10daa274463c80250042007c489891510c2215c49588951206047c2498497035e1194288857f0afa194c2ff86130a3217246434bb18f9214b45d8857d0a1230a44fa87e1136631aa648c42b090131e6012802118f1323e1cf8814991b05741b84c8b8e9201aa644c3a91021321e2d689dc990b30745dd400181f600025fac02500462fd2641c7490f4d32063a68c70966b2cd44674c7f966a245a63ec6570d6931d632b86ba967b18bc3c2c7851059227e151808a87f3181c3af882280032764000813d0042007c44f89cd07f20efc183830d023e225442b88cd167a2e4c4fa4b3d877e0f444e4802300420bac59e89c496cf26ec4d98b6697d30cdc3f24899932e23321fcc0010042007c1fc8309061e047c44a889910ae2174466898b17d227b461687cf18ea279263dc6db0fad31d6106802300421f5c17586d50dae271415e8c74985b08344e887d70db61b744f28c2d13c131e62a48bd50a32277463bc6130af52fa62c487c9004600845f487e498eb303c4f043f9800204f41fc831d0652301c4f64c73932e250a1fcc0250042007c08f8893112a218442b88d7122a0c4c3d982c1059215244e289c913aa0e4c63989ed07f2307c4fa43f9803e008408f889310c2235c18982c913920afc41c83f913e131ce2c28c6e98e31d3c0354c6f8f920d043f24c6d927e226244fc89f13b131ae41d89f10dca17c4240842b0aad319e3ac86be98c7235c4d188ee97cf21644c2489d931e22725ccc7c917171bc43f0489f864a00040788021003e047c449889510c2215c46b8915113e2e645f389f1107e27b463383bf06261f344dd89b3004a00843d982c917152f9e1df83f3027a00940108be713ea20f418989ed057e1ecc16082c90f9215244e289c913aa0e7c1b78bb1053e06ac1f74b8b8a9227244ea8b8b0c5e2ec25ccc0f1061e04f46318b9898d30dcc4084c63912a215c48a8be78f9a0094010861d185227545ea85490a9a277428c85c90b81227e449886111ae2f9c44f8c6298cf20ec4fa4c658c5e022a62ac7cd18a9227e09e8b9313ea0f2c18982bf05820b2444f89c497cf0c3c5f34c6393e220fc41d89ed13ea1f2462ac61d106130be169836a97cf2e4c5ccc9f5107a27b43e48589112a215c466802300421f9419d8be6972726ec4d987cd16cf20bc41886310c5e30ba000c0fb0001227e4e48879873e0daa314c025004204521fcc9bb003a2e4a1a6c777062314543d141158a361522001c7b51196268c4b94001835e063409e80f1137626cc02789b9003a00044d889d90622000c1df834d1392052444f884b10f204544e68b6713ea1fac3fa87f307ae27c44ee89e900ee0e6429a84e906d60db416d82511732022c31485c6822b0fe4001c311000604546314b4f937626cc3e683df07c20f8c4e4808b0ff618bc4f48b4f10592d9e3e68c5513ba1ff43f787f9139227c44f4839906da2d9c4174c638f5a1eac4ec813d01e200940108c6313ea1f3461489d50a92244c43088d70625318e3f587f513e2277429a85e10c261702630c4530aad31764dd801d1022203c2fc85fb18b31d4c03548358f9a30a2188c8350622316462e4c5f8dd230ea62ec3bf139a06bc1a08c5098b327640d780f113660f2c4fa8bc518890c4641a89d9062227941fc89ed139a0efc0d78c5913ea0f4441c89c913e20e6462dc2bd082d31663e78c538ee220ba188c11507f20c344f68c53138a309c1884c578bf22032629c9cd077e314a62ac9bb136614d431385c10b8e16040d688370866135c2818b4f0979314e19981af18a3) (ReplayFast.packedGroup 6 0x1b545e58d25907a29ba67cc1eb19f2026c04c80971a4a0c7419987d7147e1b5436b82c1045e297c1068bcb062629bc1df83d1082e0e645214d258136026404b82350daa1f5c20d83a9064628fa691c7590d6d33e60f58a630cb219f402e805b0eaa33e404e809b012e1f5c18e822b046a083437387a314be1d5c35b444b88961a2a690c5251695347e39188089a3b03ec68dc3c10629346633e809d0136026402e805b14d61d5441f8839148e29bc327841910561e8a68bc5c514ad3456390880c9a27292c6788a4e9a23147c2908b449a1f1964392844f0d15343637287e293f7235c4d18892937702fc17f408d93f626ec04680c301922d12685c58f149d32ce3728bca96571fec16487b483a307ac04d809703a2297c5958a670dd208bc11a820d063a0d0419d8a47147e0b046594d098b0a292c2268a4e996725d44ad8a630cb219f404e809b179632cc3d287a714de1d5c39087f307961c1c3da83130932146446d8859134e208c2ff85a514ae17842df4b2b83a2297c4a18a630cb22cac3738ce50d16341e36e8a4a99cb027404d8ce4890f15b4243811a9a0b06cc0638118909326444244b4d969a01da595c1eb03a2297c34386891655340e07d856c9657250c53186590136025c373822f046a2f2c106831d14de20f452587d7148e33c44c08333067e293c4308a3f1476160c46b82c114a6211e07d83168d730b0418a41d183d6298c32c809d0136025c35c81d10e421c8c39387250d121e8c3d38a6b0eae1bc4533880f101a211c115820d0d6e253443089810fae0c8c51f83a9064e291a423c37314ce292c48a86b912ea233432c831d0fae2604430894d0d6e1ad40e6846f08d2294c59585e70b0e295c51d87f9108e1ed41608a3f073e0b24521484793f626ec04687b30a56001c422884710d622bc02b81f319ff031c1744b2b8b92293c2a2851d0bc2295a35cc6d914950456065811483a31aac4a181eb14c6196404d80970d16292c2268a4f0d72299c0e8831d04560c7403d89ff043a0c8c19481e5147e2cac51d41d194c619640f58a4b089a293c35c8a670882026c04b87d71302218446b894d19fe08ac10686b70d761d5c3ac875d0eb611bc0e88a6e99ff298c32c81eb1496113452786b914ce1f5c4c08861129a247c46b84410cfa027404d805d00b634143ab87590eba1d6c3d18a6f0eaa33fc35d846f03a3294c2c387cd147620bc1df89fb13760234189831903a20b3407b8b3a99ff1d6c0f58cff077e341c199833f147e28ec1608d03062933fe359875914de1d6c3ab89fb1376023467f88330f9a17fc5298b810add341e03d8079077e0fa46838a3f073e0b4c40885510601341e4fd89bb011a0b7c1608347062a161c5c08a529a0b1ad4237858314a5340e4fd89bb011a03cc07b8b788d73027404d80970b0a164c3788a5314761e94117823508de1d5c106831d06761ae451f8953058203ec42d88dd062d340619682c306ea0b9a67fc757105d2f2e04e809b179533f63b887a299f721ac02b4cf9813a026c36a87a699ef17fc4114cf58a3633ce065854699e31b74677c44d0d1533b65258ceb8db62f2c52f4b4b908e2d2a674c46f0ad1339e19487d699bf337c4c54ce58e421e9a671c6d519c3026c6594cdf9842151a66ec09b013220fc523880910720dcc1c08a6f082e0f7c5214cdb81960ba266cc44d0d16306c2a24cd7847208f42d685ab0286051c250849b168924264c78908876f10b426a8460876b0edc03283b499ab14bc2e04c5799a630943a68c5699a7204440785fb1901334632b8659162a1da458d4c838a2e320a05cc0b9021530961d68c24999f137c26d86a0999b14d429685fc99971dd410d86ca998f331c664c5f50ea22032663cc59198533160e285f70c99330e406880f0bee309262ec47d18b93306272806b0bee1d5265fc4e108b532f62c48af0997716245674cb989c2118265bc7750f4932d604c809d14a616243284cb380b6017404e87550f4d32a665287510ea632a2658c74714b532be4f389e3195b19a43524cab994a1d3c3a68ca996be01ac653c3ad10213296406880f07562d7a651c19b034e105a5afc5ed16bd328628384fb0f492566404899310c225644b987070b4a1ed264cc33f038e04e264bc3a905f92e0e5c187d6992b186c3244ba78eea2e9a620c1c7188131c60c084e518e131e615e841298df0acc3d24c65856e08d2482c971120931763b986c8987f27a439189e0987330244c14c3790ba262a616c27b00d530a6604854c984f21844d08822981b21844a686ba97eb1dac5cd4923930e248a5d8cb6b0ad12e4e4d1891e96cf16343f24b4f977a2502597cb2f13c9000607d8000965f2fd44f049d18f6e272610386ed0d4524ce3a7884b875e203a1fdc3b1075e325a028c46f0d69013e33587c280032ec44f6832913b200040788bb113da013c4e683fb0f9a01444fa43fb93b2013c4e6805113ea2d3c5b340518fee1fac3fa87f3139227c44ee89e907321cdc2f08812809f0144027883d186e27d2027c7ab004a00844c18857122a15241fd89d4800327640008bb113da0cbc0118021003e0b0417588cb119a234c430885710ba235c44a89031306246c08f87d718722ec44f680f701e22cbc4e6804f13ea2e4c1df8c2d0625013e0d78053009e26e40128021107227c40db88ab1096))) (q (ReplayFast.packedGroup 6 0x4e402e80590c2617f26a4c7470d45350652d88f514bd34e6493893f11bd2db6490899712e90d7636a835c91eb146c237844d0ad22dac2a242f38daa1f8c672834506760bcc51d80cb147d04e65278a530a3617fc2e48099012e18d45b68d3911ea299c52381391a8226044c1886110ae247c48a8d09017e04cc6a3c5511475350641e883f14de350453541398132025c18e8331027228ea6a0c09d01361f5c69dc6d50f4a1e9c3b8874714be1b5c52d48f5949e294c69c8a6716da17fc2e4805d00b2350451d88f51a8e185c19485fd0fae34ec36a809d013602641d4841710561e926a3c07d00f229bc31985e11a8b20e453548f58a3623d44c04d418132025c19f81389a73293c04b8b6d0132350409c8a3b0fca294c28d85ff0b92026c04c807d00f601e43dd87c514de18cc2a885e1123e29ac43089131a12032c69c8a3f1076291c20c839307e135065298a4f0bfe17246a083451475350e5d88d089a830cec69dca3f0a3634960658d3a96db03c45278a530a3617fc2e4809d0136026404b8d43147e2db4533856b1a82247c05f80cb10c228ec4c0813b063a1f5c36a8a4b0db6297c19f87a5148e1dc46924b6d949e17242ff8d43147e03c4529851b1a8a28ec0658b6c9a8b026404b807913fe044405883450275350e6a18099012e01e44ff810f067204ea6a1c0f114a602fc6a0c51b16d934fe5c989809a7b218448f8d369a7734d46844d39817e032c17e8a3e9a6f146c2a84c37924e30dc3eb4d3591ea244a693c861123e15aa68acd1505d1342e1cf83e899cb027404d876b0e6e1e8a42dca630cb207441ae8ce50d1a2504430894d061a027404d8bcb0f4a297c3ab86b508de292a186c35d03a2298c32c8a6f0fe6163c5258a4f0a3611345dd8941128e218442d891f12e6268448c87b50a8a172404e809b01321e9432787570bfe0c3260ec37305cd0d760e88a630cb20d745378c1d14961a345a78d269213185c327435d83a2298c32c835d14962eec685435d928221843728a4b14be242428c851b0a46293c1ae8a569a5f146c2a24d178eae1ad268acb9311950bce0e88a6314960bcc685435d8f8a03bc33e807900ba016c02c89bf1a2a1d542f3855f102211742168431002e17143e1835d02bd345604e809b0de21e9a47ac86111e9307604e809b00fa01ec3908ce50dca1e243d1490988de1f145318659123e25342b486b50bfe1d5c416430d90460c342b548f5923e154607d856a85e7196447a40ef83a2298c32c80bf01de28ec1798a4f0aa216345298a4b11eb146c22685491232216c4a386911a2e2eea2a8ca6303a203bc51d82f3149e02fc32c8a670b16294c525851b0dba113464242f3817e0bcc53586590b26038c2a88a67147e292c36e88591306215c4a18d150d19216619187d685e7196439182f30b22293a179cc1d14ce162c5298a4b0a3623d2077c0bf03a2298c32c82f310b203bc4848c1d14cd342628d854699c7014452f490994d619f453186590136026441f8ce3148e1a3420d8943063a2e0a435c9830fad19ee02b84a3121221aa077c67d02260bcc6848d2f14ce298c32c807b00b601644df88110aa2293c07780e9002a005c05a82d70166095c1b78a430ff619ec3e187cd0f96294c52f82c90652146c36b8b338f6a2ccc3eb467b8f6e19ec3b88d338c6a20b2697c059137e1f14408855101de03a400a8017016a0b5c3e18cb30cf5349e36a86e51a66297a684ca6303a2216432c82f31a12295c68cc5e11021342604e809900fa01e42cc8d090aa2160c319864e9a1302fc60e8a67149e147447a8a4a983b16246938a52919b12f42e3485985e61c845318723101e29aa179c113017e298c32c809d013601644df82f314ce2164390872314d6233417c82f7075230745238d091302260c4308857129a245441e8a6f101a1e8c2e485510eae1dc452780e914be151c05a80b10d6a146c28e846514a6295c5fdc7cd17f5233642c82f314ce0dcc05f81d1147e0cbc17788cd10ae260c3eb8d178daa339242cc2f314ce0dcc05f81d114c6196442c8a3f065e0bbc468885b128e341e683868c90b30dcc531865905f20bdc60e868d1286251442b8859130626646848d1914d617243f688089a130ea452383310fad307604d80970daa08d247accf1089a3072179c113017e0744531865900fa017402c89bf11ea294c3e485851a12293c07780e905e6005400b80b5016612f46978691128e216c48c85490a9a14742e48d169a5f19f404e809b0e421e9c3728d3491eb044c33e809d013601644df8d2f11ea1c843d3880d0fb21b942a880ef01d20bcc00a8017016a34d633d87c291eb02fc0e88a630cb2349a42fc85f11e934ce2378d318eb21ad2697c0bf03a2298c32c8a6b0e46349e2c78a4b149e146c2268c1d0d2107460f58cf914ce07446934b6198fe20220e8ccf914ce298c0e8885711b234bc5238b61067628fa5b0c7dd0fbe0c740f586590136025c1a2822f147608341608317062603ec1df83cb14a629bc2c28d09149e20c4065862714ae14745d9854916c225ca697ccf914ce0d0467c8a6703d6349a696c0fb1a570b2418a4d278136025c378823499f3074442b88d9129e260c67c8a4703d6298c32c809b012e349c52f86d70fae0c741988a3b0456162c1068a53149634a623786ba9a4f349c19387d69a4f) (q (ReplayFast.packedGroup 6 0x1b221aeccb502720d7402c86e50ac601ec02d89ff00fa1da41b34ce398fe151248bc987122d0d9e33887c70d9211fc00c853b09721c7c2e3825506ce1f0a1aec6e506ba1f1c3f0435d996a0d746ba8ce2928b261c4a24ce38f8e1f8c5358cb500b2027404d85c90f4a1dc453785dd0b2a293c51d8ce7063a20ec40f8a47066e338c51f4ce78a36349451f883b066e291a1aec6e106ba296a65acce714ce04e465a4ce794a635d46738d4514dd35d62f0805891c323dc4704ce78f9a016429a8139013a026403c89ff00fa01743288c130b161d5c3b888e30ed6292c51d8a5f0db6339c4c4897112a61ad423285810216005c05b88cc817702ec0af4d738ee2353a6b8c46f1adf15a435a8d6d96f624926b4c2dd0f852f0e3e38bc29acf027404d87570f46355439b8a5f0eb2298a6a6c2170d952f3e04e809b179d351e3e685769a7712ec38e4cf98e8e027404d86eb0f4d016602c81391707027404c865085c314b42bb405994ae04e403d807900b201742e482e114a632d42c1858b14ce293c2fe8a4b147614741948b8314b633e43e68b9910621d1c4078cdf147e342e1d48d0a982f19a410386e30d49246e48d8c1705d133e628e8cf914dd34b621e854499f30ca404e809b0e8e1e9c40786d519be33ae51f83a9107a291a609c7cd10592e0e36e844d0a8a21765c1891485c3295c09c805900ba172429182e114ce163c2ca8a4f0bfa28ec525885d14b611342a289131346247c4a68c1314de180c2a84c138f8a20b43ab877114be11bc1798c7c978f03ec1928551079621e669c831490bb0b84533805d00b2163c2fe85951476293c52b852300f601e42e4885d14de1fd43018d25147e2f1c52383ef01f60c942a883cb1242249c4cb893f125a237c2d68315027a0afc164887890bb0b8453385951476017402c858f0bfa293c09c85c90f8a20c41df885d178e28fc1908ce2978f026c04c8337178d217602e805905c2299c2c785fd02721f1441883bf0b2a28ec52785c9148e2174521832519c6304c51f4ce381f6032c1608d09062a2d04489485d82721f14418807b00f20d241f442e194ae04e402c805d0b9221743018a6f19d60b842fe49478cb21a32170ca4f19c620b43e58a5f19ba0b824a1c31517020c4a170c09d013633943d18a630e421d1c32f8a5b19f21a344a08943128e268c4cb897112e6260c48c8bb30fae34241708d4c99c7293c2918099012e34b45258b991a8e0c743b88ce314be253c4a9846f132e25c448a89251a1234ec2b64d4794962e643eb898912e2254c671487b90f601da696c7d30ac6165a675ca5710ba180c5378139013a026c2c885f1149628ec5358d47107e291c69686d519d534b63eb8989130225c44d1895311ae34b44198ce38eae1dc44718ce29a5b0efc1ef8d2d1485350607d8ced88de15b242eca570a4633b45378d41107a20e45238a6b0be2293c3e985630b92292c2cb885d130626044cb89a3122a247c2a28569087a11342378a5b14be19a43a38d638dbe1a826a0cced14de027404d80990b920c746a285f1149e292c41e8a470836202c3d386ed0dce35026b0c3231a9b353451f4d3b817e03c40984ced813a026c6b08d3b0daa33b26b0c323147e35346a3c05900ba17f42c88329147534ee52b852300b201743eb89811346247c69d85fd0b22351a69dc5230fae26044d1891f0ad204e4525852308de34ec52f8d4f8f9620b269dc757013a026c3b888e314be11bc2b4892512e2254c35a86d50db2353a66ec09d013634ea5e7c7470f452f2e5e788d697331b5436d8bcb14bd218600b815d1199215e3e6857a8e0b148c2a841399ac229ac6b18b9914a604e42ff85c91ace299c41f8a470bba295c29187ef0e0a337443087ef0a46215c6b44cdd863a027404d898113260ccc51f8cdd0e421e9c6b5c6d50fad35a649589730b5a1ed409e82c1059228fc60f8a4290af0c7404e809b11c61e9442b86d5186d238e3b8876b14be197c5314857863a027404d87a50f461b5439087d70aa2260c51d8857066a265466e8a3e8e0b1fbc2ff809d0136026420c841b077e20ac1ef83730f46290c39082c91012264c43088e3125625cc1a785ab0f6a08dc38284990caa1c7c5314d679ac61f1409c8d658b1e2e2a6b1cb99027201f403c85dd0c652e6609c861d14de3584535883914ce163c5cc4c4b8f92312a6b0c5f10271357e32f86b49abb0b041734d5b827a16b26acc3bf105d345e2328d168cff02fc33f4d5781ba0c0233fc43d0ab904e609c861d0cfd355604e809b0dca1e926a9c7210d15354606582ea8cff04e431a867f1732299a6a5c86112e60b043da4c9f934e30ae4c388da9343269c4a8c98712a119fe53781390c26295c3fa8a4f0a3a352c2ff85c9013a026c64f8a3f107a291c160867f130221844958973134216ac3da84990caa354452f8d5314c6196452d86df1855354e6a587370ed21c5a6a8c6550cae197c52d8a630e7a203c38b83990eae290c1e888228cff17245278d4b14de04e43098a570a3a1fd464f8a3f107a291c19182c10cfe28ec42ec09d013602643eb86d50f4e202c19f841a8cff027404d80cb19be151c36a89131236218442e897311a61ed4175867f1a9f30ac52d4cdf8196337c3eb4c9f9a9629bc04c883d193e291a6a6c09b01320c741938bc7148d21e643c8a429a97) (ReplayFast.packedGroup 6 0x21bc02b485390e2015a003c853000d21464288006909f213c003484d909a001a5d5c679175525663f6895899af1fec66b4bb38cb22eca66cc6571a89332e36c8cd8970300cc5c04b79806a2de24a9c09912a532fe1978cde90c314f44304c338f9a30ca359c0230d650fee3a383fa99730cac6824c678cbe319a629c7cb18a530ee3778c3a992319d466541038066040a5d2c671174906de04881b6836b02440da40d1804203420f9c02303e507d601181f4842700d41094451804a11425d4c6751751010e00f80428a2702542894045803e0112067c021019d2e863f68ba098e309bc6e54bdb866636e25d3c03f19212e760168cbe972f00b465c40b9807602e223fc03f08fd120e01f8482890b00fc2424481807e120222fc02d08bd039e01480e681d700a407540e9805203a2076c02901d9072604c81c8808f00e402348db807e2e72085c03b0215043e01d810e821b00ec08641118076044222dc02d08b5087601e821c88c300b4230445d805a1172231c02d08c5082e015820a908b13546bb43b7805a0eda359c6570cc2198c00381f5108a263c45745a5949e275c35983db07be2bb42d288db15d60e64408880f0bee320246dc2bd142e293c4eb883915d20d043e386f111b61fa24c2c4b70b7d236e2ca8047046608d40ee821c8b4b1acc50b8a4f07b60f7404585a5057a2e9c37385150f49204e3278649038e165a2d2c6b307be2bb450b8a4f07b60f7404583bf15ca0af46fc831d06820cfc203833307fe2ba453c8a9110720b0457585150b4a261c46d8985062a03ec56f861b0c9e17dc6fd87d68b4b20e45758dfd149e275c4d385a519021cdc2fb8ae70c9e1fcc67b45a5934e257441c8aeb1bfa0b0418e8a17149e36ac3d387a310261b54376822918e21784571828115ce2b8411b87f30fae2e5c41189830b4a25d64cb897517b537f63ab87590f461cdc5734df9857a1acc1ef8aed149e275c6fb8df915d220e457583991902203a6fdca4f13ae1b5436b8def19162b8a6fcc397038a106a6fbc34118d537d639b880e9be7070420d4df18a1a13fc3d24def8f3e14043d3477d896e19c43be8716988b0c845b746b3857a293c4eb8def0d661f2c3e38aed188a2ba2359cdef0d661b5452789d718762ba46298c4515d937be5728acd0d661b5452789d70db61b645748ae3057a0d046da84130f6e0e5c1ca806b1916333c3d3495f92e2257a62ec7cf18b9317e3e38c5e919f261c4674ded8c062b824adc99712b5379e3e5882e9bbf1f144174dd3834a0daa359ca4f13ae377c5748dd30d6537262918ade9b5f145c3274c718ede1db40454953901e31c4408491f8e721cec035487790ee01da359cddf15d22b345768c5515be36bc18e833f066629e454880fb05821f5c3598989130225c44d18953123e379a6d7cddf15d22b345768c5515be285c52789d7057a104c20c83730726071c5488a79008e0b0419187d701f63724359898913021b9c4b889a315ca254c48f8dae9bd709cc12b4de79bd6148c570861710621f2c6f34deb9a06154423785ff15ca37a63e588309bcf2b946d7c46f1b5d357e2378d5e85270a4c14883129bcb031c1c882e89b7736ec354487380ae24ec4394de38f5e1a2a6f0c7c106d5377e50b8a4f13ae0d0461a8adf0de20af4209841906e60e4c54881c714f2011c07d83211b91377632387a69bb71e7c26f87a49bb31bc41a08dd78f8a1f8a6eac19f0831374e15e8c4590722bac1cc880f0732320446bc1c5082d212642480068d671d5c41788330f9a1f2c2ff8adf15ca03ec3eb89811346235c48f83170d6615ba143cc4506d10a161438285062537461b98dcf817e0ba26e6c399101d372e0ef820a9b930b0411a823303d608341738c43062d371e07d8a789b8b09bc1b44dc38d9e083418b4dc1841e198c35b4dbf980e15ec29c81609b7b094c1b445798f7215e26ddc1eb05cd36e61038c929b6f06fc0ad81ac9b5f36bc35a4db58dde1f8a6d9c4b5087536c62918ae09b5f1ebc2b64dad86e20da40bc8b5a99171d2c6454dab949e275c6d188129b530b241e883509b4f14bc2f3881119aa0fb62df827f02f22e4403543eb87da02141f54da58bf617e40354da38bea17dc0354da180ce01a41d94d9f85fe0bec0c180e8975b2eb46cec02d0d49336632b8cd89b370b241e083129b331bc46234d978ef2360a6cac9750f692dfe32f8b7e9b2707ec3514d918dd62f7244fc03d113d363e3bc83e5105d36363178b869b170acc3bc87a49b1300a4016855c9b0f1bac3544d858a6a17026c1c61d18252ece2268bb30d162dc44bc4d818c6220c26bfc1a70b0135f63e287cd15ed10de2e085c3086e12f26bdc6570cb22c4a5b6c1790b892cae5958b6d0aa12d465a88bb890ef263c43b4d7996720b9a6bbc42d0979351635a8b4f0d1534960148183190126563da8b6d0ad10fee4f183fb152d2536014802d0abd245616182e686bb151460d868e811b01642f080590bba02320ecc7c50fc102365358cb506ba04e404e80990b92293c32885951476292c52f851b08de253452d809d01361bac3d387a50e421cd43ab8a630cbe02344cb89211a0502363f68915132a256c4ba85450a8e202438487b5089210fc0ec82610119253604e809b0cae113436c85451226268c4a686b50eae1bc43d24ce79346247c2b643678ed2)))) (q (q (ReplayFast.packedGroup 6 0x17c476bc52d0ab53b4632c8882998b38345ac83ab1b45277e662800913be178429a8ed10b8206fc0af4ed58be22042769c037006615b2768c5e10c261932767c5b30b56051c0a185cb16893a16161837f1d093b365f183ad198d3b2e06585489d931ad43d785689d8f0b441a84ec5885a3b0e26a845c9d673acc2464ec18a3a151275fc66510993ad62338eb49d7b02840814ebb8a5e179c2ad4eb989aa171275bc45b0d4d3ad629285689d672e4c4804eb18a46249a757c51b0ad13ab67518cd49d57140c25e4ea59d4a16fa754c7350d41352636f86691a913a9e58d865916193a960d285c49d4705dc05980e69d431f3c2bd4e9f8e7a205267fc2c306fe33fa74ec04309293a6e11b87189d330f541e98b369c530b247144e978892125a74aca3f001e004c00889729d2714b42ae4e91831a02a40a54935919e239a2ecc5d910a624d2747c01112f93a3605085270ad53a2e3ac8b14803f008400f800102353a2622b85569d0f373c2ad4e85819a0bb2741c521018a151a740cb7b10fd39fe27b85689cfb1cb45a2444390ee110c59b4e7b8f8e1b4a73cc65915351d4e408880f0ea62d7a73bc44d0925110e67d8443109139d632e865b109139ce33586a29cbf078c12a4ca59cbe1d0c6524e718a362bea737c91b1a1139b65b8868c9cd7299c4f78caa8847108c49344438a3e110c2a24e0b862a0a4c70581029cd3151432a843d0d4d399e28c88829ccb196457a4e6381963986226854c9cbf17b46534b678f922d9a72ec51f0cca229272dc67904921c6272cc51b0ad5395e28d88a49cab0b0c1bf8e53819a0ba2728c19f082d393e009800f0079387e33487351c3d39363348e1f8dbe1a8a6d3c6590ec2387a1f6c811101a0fb42e04b6d8bce2044406827f0a5e25346d38b6d0e7a1d440358179030617142af8e4b8a0a21125b6c5e71022203413f852f129a369c5b6818300d62e442e280b317512db613f852f0bce25342af84e308ba01ac2168b6c9c9311345474e098b9638222a1c2eb0f5e150c3474897920a225a723cb3905d5391628f85211695390e295884c9c831ccc02b89689c7f16142754e3d94ba28945a6467f98e62264347867f05d538ee3328e398a52249a71bc5870aad38d62958529028a2cea719c8e7125e335c1a74e318a920bac21e81eb195938be335873d0d462034407827b1b4938b637586a29c570d0c3f44e2987a20c52713c50b08fd389633486e10f8e1b22711c0e10ac1388633486a09c3f1a3459b872510d938761ea83d316992226068884f1111386e0a38b449c331cdc4064e138b26384a661c4d119f517ee70685fb0bf21d0c6614e178582249a52bca570026003c00889309c2b0b0c4934e1386861f92708c84d1141383e3fb87fd160d38364068811075a1d0a705c88f10f5382622785449c0f1294426890c9c0b1fdc3fa8aaa9c070b241894e01848a1c6a6ffcd23086a15f26fec2531b5937ee07283a705f937e607d856e9b9706940b04db985420a940f4421b84361b4a6d5c253123e1c626cec91f0e2d365604485051aef1c7c4d982549a8b1fc43f68ab09a4700fc01d857c9a0b06a40874cf78fde1fb45804cdf8cbe348a51bca3718e32c7c3918b10975306940af4a37963e28bc58840ef81de296a519cd7b0e461a2a517c6590d1528ae0158d9c944f00ac01482fe944719e416a87c2943f1fc43f58ab6943714c433b87c2942f06a40884a138ce61b22507c00900160b72505c55d030a155a503c2d70a661f0a501c7ef0fe22aaa136c26d0e3127fe033815e93fb00ac014830293e700fc01e86d28b6b14bc25c84b10b6a11742ab49b7897210ea4d9c71704e61c7a179c7c505e5268e046880c8037276c00d498f93ae263a4c3c9cf130d25fe4f9897e92fb27bc4be497b93ee25ea4bcc9eb12f125de4e9897692e7271c4b94971938625c24b5c9e712d524fe4f1893e9277272c49d493193be24c24cbc7c71751022e4df808a925b26fc496492b937a24aa01cc027007100be4da802e91db00744764991805631c2023c027008d010e0478042808b023c02240438062010a022c0310089022e4db808a8027004c04540118022022a007c00f0115006e50d801a931f285c00d4987941e006a4bfca33003525f6517801a92f728dc00d49799456006a4bbca13003525ce503801a92e3280c00d496b944e006a49fca23003524ee505801a9263287c00d492d93fe006a495c9fd00350206040801a80ff01fc00d403f807e006a01ec03d003500e601c801a805f00bc00d48ed9366006a041c083003500ee01d801a80af23b402b400791da001a434c8ed10d101de49d807690a324ec428487192d621c2429c96b10a5213e4b5884e916b25ac45a484d92fe2132459c97f1165223e4bf888e910f25fc443486792fe219a485c9911215230e4c888c29163264445848c1931e230245cc98f1171222e4c7888a914b261c4524927932e365247ec997125923964cb88e49107268c4414875934621d247bc9a3125523ae47b88ea913723dc44d487d927e21f2057c93f015d23ee49f893091f324fc493442992e210a23dac97d0f69229e4bd87b4914b25dc3da488392e61ed243fc9790f6910a647d842890fb23f4214487591f210a20cbc8a7032d05ce4528172815f220c057407790fe01da438c87d00ed015e43a805690df) (q (ReplayFast.packedGroup 6 0x3adc2ff8f409d6f202c3ef86d50b92276c2f889d70012003400585e112623ca44f187bb1d6e3d0e5e189e69d6f146c226854512262ef432b846f11ea1ad43018757105a27da405c9db0be2275c28d8009001a002c2f089310b921eec15f87bf00c600ac3f187e50b2a18d44b889d31e86278c75b86e110161cf44b589fd13d625cc3fc865f1dd233d27a1c7bb0fc63d0430189f71e7e1b027a0c8f51e5d3cfe3dd883117360a9c1f38f3d8eee022a79dc3df10613cc66ac83149e5f1b944f34f298f7e00b401586eb0d493b5e60c85448773018402f82d3067a0ee44fe4ebb889e111c5a24ead96da2042743c5050b892db6005800907520e6416e46c1941e272c15f800d001600244fe83a9139e0f0419286c10bfe2204611801a910326fc006800b001203ec18a88df11f2154472c8523131e2db449846c1941e27f41d489cf13960f043dd87e3057e1f04006800b00122e6c41882a707d2021c0d3888100361604360848091032e6c3ab83250daa0034005800901f60c5446e8b7b1ae62fd44b5888113d538be0e4863d033a20c2707c5831dad1d060f889468e7f1d0439f806a99a7038c17e4cb980ce01943aa4c2d8ada21f66b686ba8fb711cc23a8b3a875f0ebc1d8806a818f031c1a28a888367203c40686a3030e30b2063c0c71e521f1c58c87c915f61f6c3ee87bb063a0d0456580fb087a0b040d9887d15da146c06581730a920fd6489891d1682226c18a83f5023121f6588865714de27dc43e8b070a4632e455b8cd3133b0e841d1899c99730f04707831516bb23843da499d9b4a01ac271880c90fb2db42f38811101a0e841d184e300d506ce07d843d058229bc4fb81b315da38bc22c8b1f15ba197c237887d0a462c1c5b68b5d0ea521f653789f70ada248444c89270ff22c1c3a98dd11d7506ce07d82c114de27dc28d80cb02e615241b983751226203c4088ab7168231640bd8315077e0daa063cf290f8e2c643e48afb0fb61f743dc87b7164a031c58881b30e421a8c1a28341151207ac21e82c1063a29bc4fb8acb071207ec102817305ce2bb4465845908ae2e4c56e806b12f611bc68180db0a46156c2f48b0683672c94794843d0f8e2c643e48afb0fba1ee418e8add06822b2c1a281b2894f14442ff864883670e2423782c105be2a2407d817315da06cc490856d1bf2148c2ff8b071dc2177475641b38712313c44c81b31d0d05ce28d80cb022f246c2a440c7964a3ca421e82c10f8e2c643e48afb0fba1ee418e865706820d145658a890712045c06382e911a22dc40b9868b0db22b720b9cb25063a1f1c3e48afb1e5210f41a08acb068a2a2407d82c107121ee43ee8b19022e031c17488cb11a631b45c981f103de29b451a89f515ba11bc6818cb90a4e05ca063c1f103de03ec1c48657058229b451a89f5017e032c06380c115da156c253899d11be25540d9828f062a1cb434283c910de21b44268b370a4a11cc35a84f309f210a44928570894f03ec32b8a6d146a27d40b981b313323b8458387ef0a4622920d9c5c910121fbc2ee8b0682e723e432b87230e5a015c4378cfb121e213429284730ae221f42788f21094e23643f78926822f2bec07d8b2515960e2458c8657087a0b0418e8a6d146a27d417388d11196234c4678b7116822e4c63686910d1e0c5c14783150e5e1cb436c86af041e0efc1e083c9156e05cc022811710da33ec59b81b301822d2c292842909e215c20d9c31d0235045e06381b3022d05ce1c482df10ca21b40b180c703663ccc09e880302e53ca679483451e613cb607d8a889e531f1c58c87c915f61f743dd87b9063a0d041a28acb05820b7c53789f7151203ec7948f3b156e3cf444a88d9062a0efc7968aed1e5e04641fa82e89e7b2a2479482df14de27dc604889905d20dcc40788110b923cf467a8aec9e7b15746d28ea304e60dba79dc2c107820dd479cc3151e6f2d8c46c4f318f721f745448f290f922bec07d82c105be1f1c58c831d164a3cc44658f2f16822bb418a855d14160efc75183411e663cd656583c1156d3cce3dd836b06e209c41de4f3185820c74174838906822b2a797c51b11962e4c2b6846f15b93cb62ae85571d463694795c36b04e20dc2794c0bf019615745764f278512075411f4f25985e0dbc14f8dea9e47081c3514f21862a0a3c1e488769e3f1a3478ec7b105cd3c6e2978ee10bba3a8c2e085b50b893c66226851d1dbb3b743454b4383de2d0a1b3c67106cd3c5e32e82c5124d3c561c085cd1e270ba460c85469e230cd46494f0f8342042a147c315051e0c5a786c52508ce15b2785c0c1058e0ba26bbc7bf1aed3c26008801300753c1e0e3813a9e0b1da43654f0383d62efa64ac51519293c0633587889dff11646b14bcf80fa01ec3c48bce9dfb145c3294efb8e8e203277cc51d0b593bde05880e69deb0aec3d14bc997920ba2779c1cf04be0902778c1d303e93bbe065811a9ddb226c4944eeb8a923ba661088a69dcf071c3264ee58656336a771c42b08b93b8629785dd0ab522066af89d28c1f22043074be58f8e2f9276fc4330a0611fa706c5f71021268e5c1873d1345331670685f719893b765b8887e996b026404e8cb50c9d31663a88c589d9b11242464b839d9a19ac39e802b005a1a9a09cc13917053b6e014802d13ae17c42b041398132027409c86529db3) (ReplayFast.packedGroup 6 0x14742a34dd58992132c6974dcd801a002c00486590cae25e43bd89e696db147465f4a0f84320ac415449fd8f760f7c1abc61710610bc60f8838505cd0b76128871880c7283c031831d001a002c00482dd12fa1eec3df8b6d13ee20b441781ab1b9a278c1788dd50daa1b5c4f38f590d96086404542f1930637344f18a0f0f762db44fb882d13fa273c006800b00120b744be82bf107e0bc44bf87370c3a185c4f589db126219641ab4dd5801a002c00482dd0fae25f26e6c9fd139e0034005800905ba25f43df802d00561a9c3a38d33907e25fa5b6c9fd1e9528ae1e58312941f27f44e7800d0016002416e897d1ebe018c18e8a0f05e10d5e3fc8eb085e327f44e78063001a002c00482dd12fa018402f883f12fe203c7aa82f106ae0eca507c76b13d60034004800b0ee225ac32f82dd12fa1d5c3df802700561e2c3c78a2b13c61b5c3eb898916f61adc106822e93fb018c4fe89f7141e1de43bb808b07c63d52507c7bb001a002c004882d105e17fc0d583bf141e0f8419a808b12e218bc7a489da93fb0034005800905ba25f47a68ead13fa0034005800905ba25f415f883912fe17c42f089d71262147469989eb16da1c843a389e30cb2220c4a08cf112ed34ce39b8b6c93fb003400580090fe61fac3fb897912fe24ec39b8dcc8d03302449386810a89018e006800b00120b744be806313ee3d34005800d001227f44c7802d00521f042f8855e80c7018c3dd8f551ea63d6c01680290f820024006800b13fa263c2af8d890f761ddc69949fd80c61eec4fe8f6313ee39f4507882f10621de43bb878f1baa022a507c3df141d39f64fe8b6d1eca1efc016802b0d4e278c4fe800b00120034031897305ba25f44bf83231eba0034005800905ba25f415f89bd136a009c00e802b0fae260c4c48c7311322dec17382e903de07c406280cd057a3d84373822b13a625ac106844d0cae1aec34584691cf93d967b189f713fa002c004800d00c625cc3dd8373101e25fc1c0893b07be363c4178831082a1ddc0cf808a9ec70034005800905ba25f441c897f13fa3d7403189730f7e0184013802b057a3d84373822b0dda274c4b5820d13c6113432b8f630fae260c4c48c7316f61a2c66f86b70e4225e43ab87191b9a0a7412a4f63801a002c00482dd064625f27b0c02700560ee27aec02700561b541dc49fd801a002c00482dd12fa018c4b989cf13fa0dcc1c4837512fe24ec7ae8f5f907a27da7a8c1ab1ea13d7640787370f7601840058d8f04ae3d6404583e710623d460d2836c93fb0034005800905ba25f40318973139e0cb43dd8f5113ee3d544fe89c31eae3d647adc08b1b1e283a7acc621170d3d5e0148027037a069c0984f558f7620bc41887790eee188c04549fd8016002400689730f760afc4fe882d170e1de40458f5387ce283a4fec5ff0c3a34544ed406380c627dc4fe8f4a9ea30034005800905ba3d3e41e897c93fb018c4fb800d0016002416e897d13fa0ea47a6c83912fd3d2e006800b00120b744be8b2b907a273a031c0630c3a018c00687bb0f8220c441687710ef21ddc04581a7142f12042c0406396560034005800905ba25f44fe837305a6272c3dd82bf0f8226f44da8029004e007403189db142e20c441687710ef21ddc3b5896b011627ac25e818b07c606740d381a30ff6171c4e7813112620c9c4b8852301f60c5446c88df11ca23e41a783510ada08f411d81470fb5285e4ed8b2b0052009c00485ff142e3d244e181370c7a04c279ec7791e793d26006800b00120b744be82bf0f8200b401480fb06520c5446f88f90aa239647a3c523131e24c47a2c5dd0abd2cae16989cb001a002c00487bb0052009c1df83d113ee20bc41887710ef21ddc3b585ff12d6022c4f586310c5a067c0d4865f13b624c40988523165625c27a0c58917d13cfe32d865d16950b763dd86f117ba0b72797cc29129d2db65b6880e9e53246c2a647e5868a1f9231ac65b0cba2d121dcc2bd04690b763dd82bf001a002c00489db05ba25fc31a8f2f13ae0ee44b98f3f12e23ca44f186f10fc6274c226817307120d044c34eed9dda046a79fc7bb0d8316545c543b985ba00a401386c1138616541dc833d1e0d3cbe3e0858f1b111b0619d80090016003416e897f05a6272c3f889db0f760afc3f187e50b1e275c4e986c10a363cbc32b846f176b229c405c8f91a0518d63dd86351b32271a31ac31d0f760c845da89c285bb276c3dd800d0016002431a880b0fca165416e89708d831bac4f142dd90220dcc15f87c1001a002c00480fb16da273c19282dd138e0b4c4e586c1078227dc44083150c061fdc2ff88d9126223942e0813d1b510b765b689cf064a0dcc3e0894d13ae0afc006800b00120b7c68a82dd0bfe2e3c79f89310c0627da405c63510220dcc3e0894d13ae276c15f800d0016002418e82f112e6202c2ff8d15068a270a68ac51b019634542a8480b8012002c31a881105e20b74006880b171e24c2405c63510220bc43e0894d13ae202c4ed4eb78b2a2f0a405c51b057e00340058009068a0d0416e8971139e3cfc4fb8603178d18d6006800b001225dc2f889d713b60024006800b0bc224c44058f2913c60c7428d85c90f760afc226854512262d045c98eb70fc2165431a89710aa2180c4fb8831077e2dba75bc9db0be2275c79489e30b92))) (q (q (ReplayFast.packedGroup 6 0x67c4e7831f05820fd44be887913ae20fc4bf82df00c2017c2f0883d13ee185c68c83730766246c00d853518aa0d6c2e04879801a002c004802d005221e4498852f1e8921e6006800b00120fd44be811305be067c4e78879079627dc4ed85ff1299276e0cf89cf10f20f2c4fb8009001a002c1e0893b077e0fd44be811305be25342cc800d00160024160806300be188430e86231b96022c4ed83710a460a8412885511bce27ac47c896b0ff2197c45348798582067c4e7831f13be3b6c4fb8e2f0c3a276c07d852310f13b6e006800b00120fd4595c97d033e2caa4efc00d001600242ff8e2f13ee180c00d858313bd38be006800b00120fd44be811305be067c4e7894d9a6614fc030805f0be23b6c4a688110f723dac1d98e2f1062193c1f283e71e9314040454ead9b96022c150837087eb0b040cf89cf063e003400580091846276c07d8f611ede0fd4243897687eb308c4ed8f611ede032c07d82c1033e273c18f8f4907ea3ab27b0cc2313b603ec160819f139e0c7c006800b001225fc1c48f610b1e275c4e984878196146c0b982e91196234c5c98c6d090d3d860cf89cf0012002c006897f0712308c4ed82c1063e00b40148f610b92246c4c7855d0f722e2a48dc0cb123633d27b0c19f139e0e2461189db01f60b0418f802d005215844eb80cb1a2a0ba42ff88d318da04640d7864c9ea71bbc3f04f49801a002c0048373071220444bf4d358a3a33d43018d349103046c4fd8316833f067c4f783410de23d820cfc88100c600a4015819f138e0e4c1804f438ebe21da768c3d901ee0c520cfcf75033d2f96016802b1b11067e1608881033e27dc006800b001225fc1cc8be512e23b5468c89d701960034005800912621fd47684687914e1ed44938c2111aa260c2a482eb0d0e1f5a768c9d70012003400589310a3a20444078ead0e6e1d1c48989eb1da2278a63cc52f0abd2f9619f88810732009c005802b057a3d8463c822b0dce0f6c10e4881833e272c7a4888117ca270c4fb800d001600244be897f1ea625cc1918f4311c226343eb86d5067e3d827a1c1c7001600240068f5312e60c8c1e882c90052009c7b183149e0f0024006800b131e164476d4be5801a002c004897d12fe27dc1e882c906522f944c78edb0be2160c4a689db0a3214bc07d8931062a330e30188df11f215425f2c9f70012002c006897f12fa0ca47a9897307a20b24016802b01962f941898cc313c61d1c6c4c6ed0d512f9646c8c0911322f92661c0270056083466182eb1132260c3eb86d51ecd330e10689bd136a009c006800b003a002401581cd03e20af411786d50dce1f5c4e9896b1306113432b8c73181222642a4854d0d1639547228cc291030024005800d1e9225fc0cf888113ed277e2968d889347195c4ca4881801600240068f5312e6272c3fb83d105923da47b789df134616242ca888113b625c449880fb0196346418a83731e6d268e0058009001a3d4c4b98f6f1ed23c1c4b880cb1346229c4418c2111962f9617483731d5a20424d1c00b001200345f289791346278c32b8f4297cb196432f89e317ca279a440c9cb07a20b24006800b001216242ca89db12e2180c4404f0786863c1a4efcf6f001a002c004851b0a3a006c49885890c26277a7b7c00d001600244c7858f1db53d264e5819f1ede271c7ba8f4913dd3dd60cf883913ed3dbe4fb800d001600247b78f73907225f27b7cf69070227dc1e882c9001a002c0048f6d0b12163c2ca89db13ae25c407d80cb1e713db61a086f10fd13c1e01480271e0d3da60148027063a0c8419189c313de1654783419f9ed23dbc0cf4f4d883e128a0cfc009001600340cf8f691bbe25f47a6882f0f961f347af896b13b61f5c4c08b930bfe003400580090c2e3db27b8c0fb10f321e42a84f6f87c20f8c310808a9edb24c42918ce912ed3da60cf8029004e0034005800900563da44b982c110660efc1f083e3173620b4609897d0f96276c0888f4d1ebe08743eb898116820c5407d89c3067e08ac20481309017202c46f4f4b8a3a3d2a7b5c7b910593da6031802900560bfc18083ff1065067e03180290056067c4e38d8186660bfa0cfc00d0016002479e83e3033e006c3e68d809ecf0af41174f5f801a002c00487b70f963d7c4b54f658c5a16fa7a3c6b50d7a19845c0419f9e7a3d1c006800b0012067c4be832307c61d5c31188310f6e1ee43e5896b1ebe1f5c4c08b931eca263c6c4859112e235044e94f6586461f5c4c48b7b1b8226045c98b41131606fc2b182c1031626f44da800d001600740048f6512e2043407d80cb035a0a3c2b6813d015e1f6a7b2c029004e274c237856d1ec703c419f81309ebf00b401586d50dae1a944f14f5d8c4620c20cfc3e3001a002c00487c5106217fc31881a9033e276c7ae89710aa224944948b7b11c203ec3e28757004e0034005800900563d244b982c106420c5c1068c5f18760d04118896b13c61b546e686b508de274a7aec029004e0d0c0984f4b81963c527a4c063005200ac7a54f479e7a3d1c7a48f5b87c620c27a3c519005a00a4006800b00121f344ed851b1e8d3d26006800b001218b43188f489eab220c4c04f5380c600a401583a906013d36031831d0646289c4e34f4b866e0bfa7a4c9310a46276a758c39306d13ab6006800b001217242f089311cfb) (ReplayFast.packedGroup 6 0x27404c807b00f201f43f5883914ce023409c864f0b1e16242ff8a4f14a6292c28d8f891d2a338452f846f05822652670c6710cd233827c4c7b71b3133863728ce09f0f14c47444f85887a1a82368c7b70da13e0e071855a9f030af43cf49bf8f9626fa761cb311d853dfe129871c9efb0b4c17d8f7b87360e740354f7985aa19bc7bbc2ff05f61a8c352818309c609fc0354b578cf21c3c13e8b571b5920de41b8f758f6e1c627b7c7bb06d60dc40c3827100d53b265de8b931d913da6272818700d5390e2948e429ecf3d842fb8da319023d8e1d0880e9ec3204440683a319013d7e28e8b3287631d0c1d888109eaf1b9c7a7c2190d95112e396844a9e931e1c1f0882e9e831f247a04f45857a1e9a4b0c8eb12c13cf62ee8e0e9e133c1c564883d16493c1e41c883f15953b6e16b86710f760b544f982d31aee10cc37386c89d5b270451c88729d2f289c165884c9d27015c4b487309d0f14bc7438cd492e328ec0088013001e25c24d1c2c11345399e160831f062502d617f80b51b3d267604d8097045e1f7c1154009801226721d7c009075d394e0048f0898b3002462c473f80121cfa5acc00916b117ee00485fa836700240d943ed80120fb23a9c0090ea532960048ca49c9f00247274dab801236aa6fec0091bf9020600480809b3b00246ce407f801201fa01dc0090075020e0048082807b002401e4d238012348a01fc009007d27ce00489f29bff00246ff49538012254a6d2c0091b49322e0048c8a9b4700246d14dad801236b248fc009123d367e0048d9e998300246604c818012320262bc00918ad32a60048ca8998f00246634c2580123092655c00919552d7e0048b5e972b00245ca4baf80122eba035c00900d52d6e0048b5a8e8700243a14909813a02644844e2f89c611726e6c45d0abd372e26a84ba9a6705e40af4cc58be22032657c26f04a9326e0be841697cb05ec0b04b438ce21f2c36949f786760bf24f5c51b178d279e0048cc493c7113c2238b4293af072432749d38ce21da436649cf8ada13d42b549cb83de0b14175411981f604624e3c7d7138730e42a449bf8ef620ba455c78d0c9d0fee07c86051cb1018e291806283af110432d868e833f178440640638c0615aa02fc5150f3900ae43180428053146c2b6401d8b7e143438b400d837e192a005c1d7039a0b9a004c063137e00a4006800b001200ac0cf89cf003a271c4f3897d00be278c1808be507f634ca02fc01d138e018c014802b05fe017c19c89c280bf00744e38009001600344f3897d033e273c41f897f13ae272c164883d13ee017c45589d30dba1f5c4c08b41062a03c407d801b0c3a1f346b98c131eb21dac6e6848113d616043fd8e6698d30c54595cd390ad9289e1668521124d27be21f8b4480bf0034005800900bd279e00e89c700c600a4015833b05fd277e310882c93b70efc62949d780c600a4015839f0601017e02f897d033e273c1e0893b003a271c031802900560c041cf8d32937b1fb44ba405f833e273c1e589f70f8a017a455c01d138e018c18e8a2690bf1f343e144678a3a17342a342858b0e3a4a09bc6e70d9501864378027916607d200ec19f139e009c4fb8009001a002c00e801b00c21f247a74061804e27dc03089c300120034005801d0036162c0cf89cf107a2e2c4f74133917a084a091c2a707dd009e03089c300120034005801d0036162c3e6861d105a20c41538137004e048c0838f490ca1009e2c589bf0052009c099857f037a236a09bc06113863d5c79e401d80c2270c2b1801d0b2a0d1409b405f833e273c031805f001a002c00483bf078220c4417893b0c42188c30b8eac827709441f2837081171724326402d907625fa00ec13b13ae0184160819f139e0c7c006800b001225f44e989df13ee00b43eb89831302263444c8b4110be24c44da801d078e0a14189821113ce1f2c04581b5115622b4433846681170034005800907fa0dd4045893a936b0b0418f83c902020c5200ec19f139e0c7c09d89d7001a002c004897d00c200b43eb89811726262448289d30a3626f44da801d10ca2cdc235856909da3a7200ec19f139e0c7c160813b13ae0034005800912fa018401687d71306226449889811726262448289d30a3626f44da801d08ce218c433887708d615a42b684ed01fe1234224843f10de21241c281ed05cd24c61c38e5288cf1f5c4c18c09137a0034005801d0012119c1b98389070a25fc4ed886c805b274c016802b0daa1b7436d8cae88cf1f5c4c189891132241417482e7018a26f44da801d08ce21240f680431261119e21f84670086124a4efc00d0016002459549db8892326c697494d8c1611ac2b4493190da375474b48798fae34fc67444a793022e4c4c4890508de33a4253848c827701844e1800d0016002429f85911e0e25fc03089c30ac604dc0cf89cf107e0d144f741378052009c00481370276066c08843f58dd21f9a030c009001a002c0cf89cf063e0fd44be88790b920b0416f89cf00c2017c0168029001a002c004883d107e27dc4bf8c6910220ecc04587b91ebe157c4eb80cb17921f5a045cf591b1e022c1f38f5c90f30034005800907ea25f416f819f02260d1c16089cf063e009c015887913ae032c4a689310a3a32fc2a386d5122624745a088d505d20fdc189820d04612536004800b001a)) (q (ReplayFast.packedGroup 6 0x34f62c18ed8818f1f1406346c5853a397a03ec50300f91a6634c86c4995f077c6574d2b816e3c3a693c0590022003c009896a9a270164008800f0026261a685c059001e004c00889f2913f016444f4d078022393a682c399102133f60f5843d0d5133e6164831699df0f447014ceb8712339618f8d5c996b0b643e14c45981234ba5fdc8450b7d039e00a80e697d31bac5ef4bcf81962e6619082e894df0c846a84a6b81c6299e19c82fe94c71f2c3e14a5f8796399a52dcc6d023d07960f2821c94a7094c38c4a4f8a6a2fea4a5cc0918e6252a525c01501d9291e1e08d2a947f31cc44c8f1e94771dac1ef882e9297378c2a2490985820c5a471c65d039a1a32382c5610ab614c422e42ef8582311209cce1317d2039a077c01701cd027644c82ee8133195c35b408d846a08cc0ee820a80fb10cc240407b9a7237e203cc38905820ba202dc5230c0633a202cc05900b6293c0778a6b013a026403d807900fa04e42c785910b06299c51d8a53149620e4537832917321f5c4c08b931212193c52b85ff0e09016602d8a4f0bba016202dc0ef14d6016c0468a6f107204e42ca8a6690b706442b543058baa11242a2409b864e0c6204bc8631d39023604680970dce297a04bc08d060a292c65a809701350c160778a6b013a02642e4885b0c9d026e04d809d0f461c8428d8ccb0dda296a04bc05b0272292c65a846f011a1b542ca8a670a36027404c80970eae238c6b786b50bfe253c4aa8b7b0c9e302447c89890b9215b43eb854701e20c7405f8130811b32d402d81390b2a299c525851b01de29ac04e809b0f4a1d5c3b8876b11c6297c531846f0db61ad44a7895516f626f447c89890ada0c143eb405b8a7e252c2b181390b2e04e44a5851b147603bc535809d0136026403d807d011a193c52585ff00b629bc41d8a470de21e9c3d28721147e297c3c48ce90e6a248452d8c730cae1b646774a3f813602743d287a70f8e1da461d8bce80b717fc28d885b0aa22484604854519ea10f42268a3f14b61bac02d8b2899c31b843f14cdd864a032c1c482c11e6e21e249ec855127a1842659c4f91cfd2dce29e8b729297294c659894b14cd31fe63f8466996703bc5358cb5107229ba658c0e90601251e0f58bb890f30f2c5b741d1897216fa077cd75013a026404b81390c9e17fc67087211966299c43c831d065228ec2c5859114a6292c527851b0e8e1cdc52d81d101de113436e81310d2603c4693894090f333946ba8879102232cc5338a6f19d632cc5338a5b1aea20441b98ce10e4204e452586dd0fae260c63988991e3e1cdc0e848799aea204465a807900f601f46ba890914ae148c04e80990c9e32cc5338ce10e4204e443c8ce51ac2296c66e85ff0fae260c4c08c7316822e4c2b484651962298c0e88946996326fc3bd8b43041a0efc03d807900fa342c18982c11d2921e66708cb11966299c52f8cdd196a01e403d807d1aea242452b8523013a026432785ff027233e42c88a3b14960ca443c4cf994be195c65a807900f601f46ba890914ae148c6598a6719c21c8404e80990c9e17fc5278a4b19d226746784cb38272163c527858914a6165451d8a4b19c2027404c8d750c9e17fc67c8737179f296c226872114c6074432c86911a7a250221ac4350901290e0ae836e925b1c8c346485b80f601e403e85cd0c2e295a186c51b1ae10bce218846080bb05742e2405b80ba29ac4968a67011a203439b805d14d624b4533808d101a1ef43db8cf900b629bc186878b0fc203bc1798a4f0d8a157a179cc2314a633e452d82f310b50c3602e8a6b125a299c02d8a6f1966297c67c8c2314a6296c046880d0e421ef43db8655013a026c41687a50bfe1b54525846f061a1b142ab8a4f0a3611342b4868b133b31cc49046c5886238ba186c92d14ce01745358c2314a6026c04e87a50daa33e442d8a5a80b70174535892d14ce33e43db830d0cea2f0c6aa86c500b63664105899c861b0174535892d14ce359c40c8cf914b6027404d807b00fa297c3c487a50daa292c4a58a5308de0174535892d14ce023440687210f7a0c3466c843d089a155c527494b8b1204e2496c05d14d624b44a586690cd62f3a4a5c92d14de20f4523813900ba29ac32a807b00f201f452d8d7510222034644837307321c8439b8e95148607443fb8d05129633f446a8a53122a162c1978a3a9a0b19546834cfd858625044a5888311aa146c48a8a4f065e164451d492d80ba29ac4968ce58e8e33866ba880c925b01745358d75101a1c846728a5b19ba1ef432a8d6117fa1a2c346843d03a2155c6894695970a33c202ec09d0136016c02e87ff19c229bc34a86710cd21d5467e469594be338453787b70caa24b4533883f148e04e465a8d05147616445278a4b0a361b6c2378695106220b41ef87570ed6290c35a8d4505923a0234accb508de146c32a809d013601ec03c807d0bfe185c6b78a570eae17343d287a311ea1a5452d4cb594a6187465a4d059a0a292a7c5c92711b22dba682c3290f6e195436d846f0fae26244c08b7b17261ad43ab882d0bfe37e2496ca5f19c229bc3df87bd013a026403d807900fa023409c89090c9e163c2c4859514ae17fc5278a5314961fbc2e6852319d223d44908a5b181223f4336866f1a123be449680bf027a341405e4f8992421542670c7ff0caa) (ReplayFast.packedGroup 6 0x41ae0aa818306dd41a65bc8312a0cf01ac2588d9c9f6b3dec7da506585460fba831cb170b9a2bfa830c46f0a36123448388a6a0bf019c03483ba83a314ec0e8505d879a0f3c59b505b840e0ccc1814e0d92b6253a663ce0d198d41661978c7aa0af1ef4334857d0af6142421a50558c3e186c818c0112061414e15e86e704652d1e2268c731812343c5dd8e830a9a2d1c2a250518a5e3a1c42285c4a09f1bb43ce4f079e0e2b1c41d8b22a09b34bc2a2851d15dd412e3768f76a0930b4444150478f860b5416b803ea08b1efc17f50438cd21b8c820c1fb17593f661018302850b038c1424fb98cd23ee270dc1431c3504860908fd8a07f1de4417503d808e08aa09bc771026d40ee0658aa31a2a2b2281cc47b007d384e21f8e12a06740bc81950379c9e1b3a81acc25102d40ce0d5850d054e40c6007801312f540be28681ab054e0042816c8b310dd40ae23d847d001e00fa814c013001e004400d5027907e2c5a812c8630089408e0c280e8a04301ac22c8556a03f19d4339803aa03b13f423f501b8b223f5c2ad41a18c3206827d8c1cd0512097c7d85019867e071c09a428d851a07543568212a02f1b5c42c4f438a3626520f3c71b0e2e079c12a4ecd8ec23d0a6eacdd51d9935c63738f448aff1d6432f8d708af315e42bf50158b9a16c2809c3a7074a01aa807d00f0b8140462978cd5201f16fc0aa84b100d53ec61098fb103e940364d986c4a01714ec29e896aa0130ca41938a749fe71fec3fc8aaa8bf33b547f9880f101a17e41d7500783f20bea802c811101a3fce3a683ae9c4f1b2c71386ce9b4b14b46d28ff315f5369629685330a62006c6d28fff8f723ffc3bc877700223d761f18f5c9b4b14b455e8da5200720fc57c5001849e00426d2cda51fe31cdc6624da58a5a14bc5778da515521ff428c8af518ae3b5455e85f1101a1d1c3a68af1075e196454982c3065a3fc45674fff8f723dac41781ab0c420f840084da58a5a3fcc57d85330a62006c3dc8fff1b4a2be27ffcd8f107e2af41ef882f10621ddc31180109ffb0e5c1ca806a9ff70b044de4ff987460e840354ff7902220341d18c589feb126c5a64da59ec23b541d08da49fe714b441c883d15f2315c55e4ff18dba2cca382c5f10e093da63b6876f001d016602c8f689edf01647b74f7d80b23df27b3c0591ecd3d8602c8f609ef301647bc49e780b2279a004c05900110ebe02c83ae98b3016462c473f80b21cfa5acc05916b117ee02c85fa970701645c141b380b206ca1f6c05907d91d4e02c87529b5701646d54dfd80b237f26cec0591b39004602c8010801f0164007401380b2004a6d2c0591b49322e02c8c8a9b4701646d14dad80b236b248fc059123d349602c8d24998301646604c8180b2320262bc05918ad32a602c8ca8998f01646634c2580b23092655c05919552d7e02c8b5e972b01645ca4baf80b22eba023c059008d236e02c88da80d701640354b5b80b22d6a5f2c36f06d2068c5f24fef8a3e14845bc4fed8dae07c45dc826b05cd3fae02c8d07001e004c008803f0d993fa632b86d70d153f9e02c85e90bca01aa09fc86f027e21ea496c65912593f9613d820a9fc70cac7854fe180b20ebc4078fdf84fa0c02747c05900263a3a7eec4e309ca157a7bbc059040e3dda7bdc0591ef51d0e02c87430e313f6e0bd80b69fb302c40854dd38356374a759ceb30ad93f5e02c85ef0be601aa71dc7ad1c753f562f285c49fa73f4c59287ef160d3f4e3f587f516093f4638e8717054209527e7c0590022003c009893a9f971c5c7e5871a9f9b0c9c4a14fcb8cf23f2614f8254876301641d8880c9f8f2b1441e8b1a9e133c245904fc5954620f45594fc380b220e44f38a9e994b016465243f58f8e0fd26b6cd6d0add3f06281843309753efe00c84b504ad068602c84b100d6178c0a785c0816f068405b4fbd8cae33c27ddc17d03913ee636f86ca9f6f1b74226848c9f6b05541b74fb38eb22a6a7d8c8b9115d3ebe10781f29f5b071c3284fab918233ea7d4c3e307c23a527d3c2bb08353e9602c879f0f3a0aec28b8da3184a205a084c10900fd3e8e39085110f393e861e882c906353e7e02c863f038a247c3d14f9d842e08c27cdc5890aed3dfe2268f7e9f330f447cbc927134a208a7cac46f0eb233625abc059097212c40aa815d00d62d5c0404f93889a146c32b8ce91f1e24827c8c44d0a36195c23786d91f1e24844a78ce910361ad27c7cc7318121a2c40185449f1b11342378f7f8db233627abc51b19953d2e1648a8a9e6f135c25e4d1b863e346a78fc1a707d13c562e385bf02f6057a05bc0b702bd397e02c88311cbe20b2729c059001e394a5a3c51f03de2d1a787c3e307ce2b241ba8ab49dff18bc76cc78110593b3e3c1882e9d2f3cdc5b74e7f80b20044009800f12fd397e0d388da9c9f0a94683c0591a0d38f6391876b15e9384e3fe8e3c9a2b14747094879864a21e2519c2c11a291d063798a328e4f1c9c3a04d678f6e359a368c05902ee01aa366c6d10d9938f628e8ece9c771ec474b49e38046278a3edc0370fb5384e1618f149ae31b6c6b84dff85863d2a68ac3211a29378e4f28e3c9b531d2477f4d958ff238ea6bac50d1b2934c632f8d309acf1ef46ff4b3d8f9a2cf26b0c7751ead086e33a821a9abb1fdc6d44d558cf23dfa5a1c77b1685))))) (q (q (q (ReplayFast.packedGroup 6 0x43c657c8a9f05de2a1a844c62721113ae61698eb8a1df069c72950eb83560fc2873c54f17390bce29d801709720bca6bad0e71aea43ac09c50ed8c2a18dc84a8012a1d706ac1f882a7053218dc3d150e98bc601aa873c6171ae94396575851b15f135d609c90c5002e14ec6ba50e395d22acc58d8af7162a2a7428d8d2f0cbe0b0c7744bc990722adc58c8a8915422b7457680cb065e2f2482c50e1830a061c18045bb810e16ea86dcaa901f629ca86bd01320b5431609c85dd173a04e285cc4070ca142d642e8d2ea06714340094fc987020dec5464363827217741b14e87a0260bf26bac42d05e527fe270845c85e70bcc2e3482b810e068c42285c68b7702241f8436382721384231435985923b72179c17b0346057a09cce8702720bcc6ba86970d3e42641ac85bb21460d8c86d901119aa092c1ad87190f260a021b1c52f06c620ac414871906c21f0a1b1c52f2022335412583630e32209c02743599d3e0e841d1835900d6135438e45bb93fe06ac09c8d750d2e42642dd8e8721b516ee6ba869705e604e44ff882b10523f2438c85bb06c2013a4ffc2f30272432c4ff4eb99ef60c026bac2f31aea14bc819881507420e8c1ad8eb900d540ce85c8d7505e642d487081391d0e1b5485190d70bfe14bc1df8ec51f9217143ab850d20660d940098e7f0fd61c744bb8f730caa1edc3388d271046269c4a88051218a40a285cc2f3216a04e441590b8a1c30bcc09c82a721733b147e450b5a17235d617981391d0e0edc849805d13fe35d47e4850d21693f2638b871b0f7a0d942e24d75854e2cc404049ff8b7e170c3de83650e390bce17989ff214604e434b909907e227fc851813905e61a5c7438617213233544c2815f00ca3f2438c876b07e127fe09c82f30d2e426474390e1035635d400989fea1c304e417986971d0e07444ff49858a7a26140074ec3834601fc29e85c093ff432c870845a85e7438c743813905e6428c1f88e8702720bcc85190e30a5e2cfc00990b910563b0c4ff845ca1c704e41538ec321bd2f261618bc888c30ca453f42f3876e424c86f8461215a16fc6ba850d05e627fe0348fca88c30edc4ff80130b8a11843de90e180d23f4286fc2a721bb38047e550db8dd63dca86ccb73217616fa86bc00f0a0a017629e805ca1ab20fc73f4d57a0260b5c6ab50d39072434c58e41398dda04e2869caeb15f22c5c56d90d18a3615fa7b9c6152062004c0078f731cfd432e26a842d08b542de8098300a13f3ba469749c195662a741618350803f007c4e04c27a10e2aa42a88a7297f70b0c1ba835082733a1c1df843d0daa427c29790a317f641440ae835b02aa205485d85bf0bfe432c1ed83df20ee42dc30a858f2062004c73f855b027225e449f87c70e82349c4a08759184d433e77a806aa16f185485b9030a197427c5fd8e8720a2057485d835b102a432c3788f08a19b1d6441150cb8a5e185c2df50c58b0a348a85dc845085a020a7d9cfb315312fee84f90a321760fc41538bfb053243127cacb0d16362c8456c8af7162a1c8c7ca4c9f963a2a7c57c8b17150e1d641778c9f104543261918aa099b32c445928afb15ba31c458c846f19b1431e32c8ab0a18b429482890751dc1430e83a905097f7427c297808917f54306215847ea0f720e483d50bf963a1d6458b50bb8c2e42ea85ec33905f942ee84f90b98a5e3b142df509fa13e0edc849845f0a76420400950b79cfe20e474750b58026117a859cb27063e2b1a858c327157542be31585bf215b14ec29e808293ff004c00789ff08c142ae161846f1e8542a66998814a14f429c3fb87f31561429e55b87fb163d41d6059907498ef31dc850c8eb0f6935166a28ab50ff62c7284fc299054e41f43d1508f946e2c9283ec4db08c53a1e743907d2146004484790a10cde1a7c84f50a19d0e41f4851801105320a9c00c87a309b61172847ce8720fa428c008829f054e14bc847866f0e32428442285bf00220a9c14c90a58c761e8a2b9c57308fd428e0d581a319a9428629780150ab641d4828508fa11e19e484c508f810a41f400c801520a2057c033845ca0fb3a1c00c908f20fa19bc34f909f0022056c0d585c3108a12c422d509f85b20a8c84ec24d03d1425e1f283e7002141de83b9096a11f3a1c847509b943e1fdc55a5099854e0a7c38c50979efa2c9284ac299054e1e8a847c01908be116c337869f00ce135484790938356068c2e1508f802a004444f815f053e17143e081e8a0eb05dc0af4e87810e3a1c044907507e134a657d8b191a522b7283ad0750a5e18ac2df84a9211d42461618c76a11f0064842c6ed08b941d600c90752109423632f86b6a1172b9c32f8ae4a11314d46a350859d0e0224043908507e1421e554851b154d4216743808700320054842815f00ce116a842c62b0b853a1e3768e86a10318542df507f96162bc45848ad308de34c2743c6151d0d3df63f587f316393a1e83f8e871efa055429785bf0952141c27d908100d53c267838f08a1072e1451b50818112021c77a83ee9d173a2c58d4f7d803241c4254845c83fb07f47be507f8dda41f600c845ea0e318ac838507b96361d0458650799af62c2c32f8b08a0ef1fac3f68b1ea0eb12a422d507385f60c0419c80e88f0b1f2c3c250718b7e41be297845ea0db136c22d457d8f9e15f2262c4c50bb1) (q (ReplayFast.packedGroup 6 0x5d42188f08908f2ba428d8af6906f211c53c44559aea2ab2218c615082e0ad4009422384460aa2114c80d04510ab67e3883d15722aec55e90d1158508a602e842d0862007429d85c502aa3a9400c81390c2e3c247b982b5045243b426d863f1ffa105a114c4550c2e184c00c8f731e120ad42ff843d0daa08a483e87a30eae33648698f948453006430b8f731e120ad409c845300d63ff415682290825115630b80190d3e115403582ad9e123dcc7fe82ac8e8b03ec48446979ef60da2156c243055916f61e58ac68aff34dc53a44ed8a3633a200ec53b1d4a0074887801280bb1bc402e43b78ed6377a1afc7c51b1d091e57a8a331505017612384ed0e8a04e42de805d0b82403c476835f072a15fc784405d82721d1427682470b7a36e434b83b700ba1714752808106be1c6c406876b1ee50ede26a83b700123ff430b8f088d2f04e43a284ed048e16f434b880d0c2e20dc78484d51ff916f64b988170b7a2dcc807897d12fe092c41c857f12f516f64b985bd00ba3a9404090b68b7b25cc2de836b06da0b6c128871500fe2d947b94db99aaa16f42aa497385b236f241bc5c506be1c722aac2d90aa915fe3b58836848f20343a284ed1b8a392c2e281551d4a17fc3738db912e60b640e586ed048e04e421e86d51e1218543098011049a0ad41b4839500d6136c3d1875719b23e5441c89f114622c5c57c8adb153e2c742bf8d5f08de149c292895516f62124483898910ca124c82c80429b8b1bb427690fe9b7325cc37684ed0e8a04e4890815b1d8a41c40088779049a085415982a892e713b43a290d91c96017475280810c2e20347b948ed89da1d1480783a110291b4e284850d0da513b6297845f0dd641bc36f852f219614d429e85190f7a091c21e86d5101a36e44be897312ee23b4495897f2016006c191846f0fae260c4c48981058224145bd8b93137a12346748ced12f213b438b87571e8d36e63a2869f0a5e41b48658535101a44143e087bd027242746dc88131e11129e25387d68aab094c1b842478e8a04e41698f11048e13842aa8fe71ef6371475c42478de2091a647cac10e462b12123c1391e2214bc3a282470aa63e0c1698ec500ba43fc7528c8f213a44c40fc8d811e113e0e34f82f788b23ae2123cf110e8a323c09c852f0ab6091c06e8f831d8a011c87f8ea5213a185417b913181023dca17bc2d303f20044126821505660da417b822a848f039429782d308b23dec0358369185e092c121824702b6436485bc6171ee53c465ce8f1108be1a7c3a28139216e017416991310fbe16546cf513182721d1485b805d08be116c033869f1962323c84e8f089b7318546dc509d8c2e20c43dc85be9e233c4422f4db9802242746dc82970f4544160ad91309e231bac788509da13a0042788c745027242dc647869f08b6019c788805d19623c22788c45b09b642ea658c2d307263c4465850678ed6419a85dc6170c9142de16984d5076e3dec34f8369185e3ae40ae86d10496091c85d4fd58a5e44142ad47458e8a44e42c78ee1216e3f542978ec5220944ee1e08ac2a273117c85bc6eb0e890d5e3e283569aaf355c85b82d512f9446e7e4911b151544de07d8e28a26b14d430985bea26716447c150c38b86430c0af430d95b22ba457b87590cbe0c32861c53d0b7d3cf68618f3c8e8b1bb43a251318c32170a738ce7115d944be31f8416a25b186466a90fd03321e44327512b8c32170c0cc864ea253038480d401d896e0072893c245055b0ab4140512595420cb4565512384ee0eea840c4b7210144862e085c50c56211288fcaf30aa22a02120c35306a20a2c120511d8e2a09242e1814f00d5441e3f89106a217003c0a9910b00d5446e1c48aa2a22b185c88a91198ed620ca5f5cbeb1389445e237865f0592265264dc183193544564228b970c5620ca889cc2b11cd27ce81681f28437342c10d89f2816302c401d511187822aea887c71705421c72886caf915d62a7c08a8a86a2171e0c1228718a213056403f4f6584060bea6f3c7871bcd2e5e28388448e8b1d147b28b971c3142161e58aa29ecb41bc7ea8f651d8a3a927b2cf650e8a421415e806709aa117c87f85c5220a2ea42ad8f692149441e1c08352a00319e48008718a1fb053c0ac90fd00d53d967b28f08a20b16fc81985c4a1fb396c03f4f4b85823d2a3a2d06f0e8940ce0d290748e8b43f47b290ff0c26185430c85ff214e10f436a845d09b61b9c83c90331e120af43d18757134220e483d8ad9162a2bdc3a2894093432b6c58b8af9220601444d08822a06733648188757206543b63ba90eca2070f4455a4b7d956a2b6c58b8b2115f22a1c16483d100a20ca45be8b6ea2032c8c8478a8917a32dc41948bd0a1ff3b1422e84e10b7d3d9609c8f650f720d5a87ec80d172f179c5cb50f58ef243b615a87a2a18b003c0af4fd58bba2e5a7b2cec508ba117c03384db09c23f548388f6502be003c3bc903385661e8a6bac3c1158120ae30a850e86c70a7c14c828082730d8c34f8d75218a14ec819882b085610b409c84e10bc601ac876853b0b8e0d941ad82810f3643d2819c431085a14ec38e909916620d942e381ab20653d8e7b18b5ea1f71f3c2bb50f986462a5a87bc24b0e3943d614090950f26143c009482b835620aa732ce6515e143ce6958578a113189c84488db1825) (ReplayFast.packedGroup 6 0x2c3c58b865715d629a451889f11e122d1c36a825b00d2056458e8adb089a0d8c8098a9f0586344454390d315f22d3e409851120c10d8e56d8b1d0576096c55a909b15d62c5c5348a3113e246bc0238a871a222a7c8d491b306c608343908cdf169e3ef2688c6570586032c82c832f0d0e260c63988991a1e39544e58d1086c701a48e5820306c60fc20acc069156a1bb45878b170cae2bac36a873b03a22b6c8da844d153e0b0c0ac8271224e06fc32787910e3243f43de85c0a24f2b6c0e8873b00ca2c5c8dd897f0a7a3da484085c10e323bd424080b70f6e14442c08985a0c22be20acc73b0576195c8d79147150e14f482c832f0b82260c0ac8543130a07ac893409d90722bac58b8f09168e2dcc15e8adb237a47748ef85171026193c29a9135037e452c26c84a912fe1e8c73f82d9049a0a9c727836921a60dcc1c9840b008e2a1c54f822b0196416419781eb013a260a8efc06b02aa361421b84fb0b8547765b9919903a2403c0358ffd12fe1f040aa825306dd46f6784883915b60af45a38b730dda2c3c58b86570daa0e548d7914720ee2c7485f91bd0e421e5c7de8813128244d45cf9178a37b2dcc15e8395228e2c74543806915d6113432b91bd153e41644c18c731812256c5dd910d03d644d46dc8499046e1c328a3c065123e09248a34b478bc22d1c2ff85c90dda20e458b8b0f15d6184c57c88f515b5380648f876f1c013cbe7fe83db082d2d1e2f086ed23ba172441c86d51e1227c45188a69162e2c3c56d8aeb2136177c87482bd0cae113412d91df163a3cbc8098b47153d478e4c190169e5f2b6c8d78047150e30a454f8333040646cc181820d017e3cbc66f51df95b60af487485e3156a2c5c2e4891f23be2a7c1618c29150e0cfc8d781c7083209c417991e115f2146c84f51e18a6a162c7d685bb0f22120438c87b70aed477e2f1891f057a43a42ef91cb202632741798249236225fa2a1cc731132150c49351dd907217848ee4b47a02e2d1c4c151dd8dda17247848b17161e2b6c57585e30bbe43a415e8ffd089a46bc0238a8718522a7c8e58333040646cc1ed8303043a476e00a80e8985341640658c29130546ce19982030455219643291b2a3b32aa41618a928e671a3c2678732a3af177489a8ec50bba14bc8c151d5812a023c528846f0929474e2378df8a3a30ce454244f789ee13bc7db42e585ca15228e7d199239547361df91cb857a0ccc8098412a333145c8cc51c98a9a15140668d10a33f1cec8cf512d8bba464c63c907501ca247c89651c78496290c124897ca38b0e6c10182d305f5470e26c85bea3832a6c1c08ab0a37f404c8d751bd96e60194169839b040641ca6c2d0e90c92193c0e181751b0a165a8ddc679227200443b79000a37319dc25c843b1a2e36728dbc52f00d217745f881d1225a41d46e6424983ee092414051b584060ae403280690666404c8d491af224e0c0c4c280e8a367010c24b51b1837e19147b487a2a35f0cfc8d6c1c7083546ae33b84b9136546a60df8c9c9f7b2c5c56d8fbd15d5469e0aa90e922b646960bf864ea34712c46aa51a18cee12e489c82dd20fd3ed61698fb500d5464e28b9192a33f0e6c15c824b04060a028a4c3af102137f633c82d91bf9404616d914888eb1d8c23a86b49fcf3f9c808519da1361fac5648e7f1ffa466e3b782b507b63e7c20b51998e7201748c949b78cee26da8cbc4d10d154656125806aa3271ce425885df09cd464601b80350d75354e36a843d1aa601728c7c44f0e5a1a2a8c6c5e12009462e0aa85c0a3130e6440b5187833246160ba81c8a307160c2ab5181955e1d64558517f81ba31e28bec2c917f6346c0c680a916f145ee0438619086d45e624c8706a2ef1d1c0cf51758d66249a8b9c0df060545c633086b4a2df05ec2e3516d86462a3a8b5c323152145a65e58e02a2cf14d441c90e90c2625fc0a985c08993215448884c8a2cb0e04161834e8993124c24a84c90a25458e3068822a2c314bc2ee9132a2bf1304035515d8d3a01728add00f0b861f04389836ea2b30e5413983688b7b16f459151319802357a857d131215d455e3158b86a2ab2b6c2378af8a2a71ddc3d1515196be2032521c2db1485453e7bd836a985f0b4c0ae8c2f16e5453629d914b8b8216fc0aa84ad00d545260ae8b731e5643a2747c00f1d1d451e0e8897ea28b146c67651438f820dc216ec76f05b943a62ef90e8a283162c7d6513f80fa160289ec0131ca6285a89cc4b70eda1c5a114c3db045135be3ac8d6ea26312cc04151218966004a617c5c709ae3dec617836f053e095a86ccd2b0b01434e2c58ee6a1a320ec58e50b784f60ef2854c839153d427658a8d31163541fe29d801302b6171a83ec779106541c65638389153941be138880ea0170f4479a4f838f923e6a7b9c645082d3d1e41d8ac49e23145441546979d720b4c13786969bbf195c0284b318ed62cc26e2c777106536f601f803b0af136e615d8ffd050135d6138871c9adb3ff41b64cd99abe11bc6b6405d80ba138466c86ed08c533662ee805c975341e44a289510d1641fa476c369052a104a218c24300d508a615a841680bb1bc402e41399f222ae202ec05d085a14ec2df805d085a14ec00b82290272171475290a8861b434c58d830d162904e6114805d085a14ec00b81390b8a3a945d48d330c2e))) (q (q (ReplayFast.packedGroup 6 0x404c54e85b5150a25f448f81790b8a1c4c03d8223083125f62ee852f00ba42942ab467b8586220a0acc24506e6027459087eb1e121bb45868b150cae29944f686d50b322b644be8b1b0e461d645b181bf02b22acc33d8ae90bba475c57b8f951abe10f44a78c7912b641d45a44159962a2c6c3ac8b0d0e462b643f58657072a3ff449a90e90a2e2ba4409844d226a41ec24c815896c7027458a897d16361d643768b0d16421c8c784824515b20dcc3f5865714ca27b436a859913422acc33d8ae90bba475c327864d15ee3e5428b85911abe10f4809894f18f2256c7518b498e0e12642e1467b8eb21c8c3f58657089a3dfc83d846d08d225045b88b9f13361c1c38488090472175c2ea867a93430e547fe90e91b5d25f678486ed013a2c3412282bd15b22c8458a919913422ba47c88af70a6a2d8c0e381c5037e247c03591bb04e22d244be91b11ed244d42e08b5b1a5601f43db858096c7027458a86ed161a3c241228ad9164226845748f9115ee14d48cc8ffd16c6193c89a85c10f2201f40bc80b700d616045ccc2710f6e2d6a5b1c09d162a1bb45868f09048a2b6459089a115d23e4457b91991ffa2acc8098a9d05860dcc2e485e321d2247c1388b47150a032c730891d11aa2e625a3cb49057a0cfc8f08418848b3c2404e8b150daa09142ff86130c2a186457b8e8f056a2b648d7846f008e2a145a38b1b0eb203ec66c4b478c32185474782b5235e2a143098af70bfe2d1c1568a9d082e01ee1df807b05dd0ab615a876f1f3d0916122809d16421fac78486ed161a2c5436a82ad16361c8c3ac893595b217742978b0d162a195c2df91d709322bdc3838e0d1abd0ab615e91af008e1774297908103a22d1c2e090ff0619091604e8b15048a2c6c3ac86ed161a2c845748f090daa2b6415e91af089a011c542907b1f2a25044a48bbd173e308466f8ba1041a126489a85c921d215348d980cb153909261218368848b02745748b210dda2c3458a86d5048a17fc3098af71f262b62122d199013a2ba459087eb1e121bb45868b150cae2b6423182bd235e11347c88047150a2bdc29a82ad1566092489a90810b8201f409e8b47153a032c49a81c5037e247c03580b7218a09142c0876f1ee924d616183810836105c18e83bf05d224d48484b47857a46648e78c9d2352227c0e291b300d5092615e82ad156646bc54286d50b92178c874891f0492261454e838101960b0c2a68913123a2ef446a91b905d225f418e91b10835261687482bd0bc6247c12491cf193a46cc17991b100790ab615681d1201e1cec8e342ad8bc643a448f91a1238d027604e82ad060f179c76a8e19101a3204692817920a231e2156c09d10721bb436a8f09162e2b6c1568b470bfe184c57c846f130a41dc58e90bf1abe33647648b7b130226a43eb83071045261630c86151cfe184c57c85ff15b60af436a91990ede3ff48098f9f153e26142da8a86930b11bc82c8985130210645a083bf05dd16d615e876f1f3e17742c8833f0ca616d420c879721b92d1e1568f09107202743768b0f15b6177458b86d513422c7485f8b4716c62a7c8eb8af91abe2dec4c49059150e2df62c88ee696c72b6c58b86570bba1b5480985170c9e19240df858315f2357c4a78c731aa645fc6998bf0968f2b6c2ee8b171ffa0e4c8eb8517153e2be43278d5f038e2dec543898920b126868cc8bf11ffa404c0bc83bb123e46da156cf0910721bb45878adb057a2c5c32b86d5235e2a1c15685ff0c26185430c8af91cfe11bc4c2841b08260f6c153909b13423e7c85f4985863a1f5c4c08b931bf10ab641c8f090dda027458782bd235e2a1c56d8b170cae177429786d5055a42fc4c28b47153e41644c1898918e62dec6a9805123062be25a3d0bf057a46bc58b86570daa46a45be85dd0a5e160c79e8556930b2c7483b82bd235e2a1c56d8b0f162e195c2ee852f0daa475c2df8af90932357c4a78b7b12b62624383870d0fae41643908237063a2a7c20991c516c63ed2156c839057a46bc2ee852f03a22fc487f82ad225a0c367518c78855b0af45b9914723b902761868cab013a184c18685ff168e3864156430d813a17fc36a8613061a3c2404e86151072186473f82b515d6184c57c851b0dda2c3c58b86570bfe20f48cc919d0ede3e7c7978ab515b611bc4ca82c31f860d8e8098c9c82b31c1c5cf8940813b02745a38159101a1e5c6c28c8082b31d3c406409d968e1bb441c8f09162e2c3c5758657013a426c55a815906c62c7456d89851a22417c28b88130c9e434c0df8047150e3ef426c91349f7b0ccc28b8adb057a1b5402e84e70f4612a4727822b03d62f445dd4d11889a195c5348a3113e21b540359013038a2a7c32782c31a2214448308a8721a62be24c2cadb057a2c7455a8aeb0dda2c3c58b8a69146227c436a91af150e26140e2806b0a2e204c7de8a9f1a23344482c8b850e4d3ef629a82bd0666104c8e18b638a2e017427387a3212a12a43c44985857a46bc5438ab514d228c44f8841b193a0c7454f87d71e963444065898306fa2d8a1b1c1591072027455a909b0dda2c3c58b865715d63c245a386d5233207440358adb038a3614226864d0a221e5c3c88363074e05e454f85c1058614d44c243639e120af40e291af082e165c7e5853522ce06848dd41599072027455a909b0dda) (ReplayFast.packedGroup 6 0x395c57b51bb84121a9a8dccabb151a354453a51b78a0e12f28dacaf516de2a0a6b4c0190cda35a21f6c5e107d946c61938ac492872b9450a8a4d12862b7a8d1c17900d546762f08f6b07d9465e32b8ac2a2ff11944db516f899a465a8b3ca970cae2a628b2c3c11a2533562ee8cd4a2c343a42e05151a1d206842df510ba002442c04049b3896e26ca8a5cfcf1a4e004c0089029001e1fc44c7893f0592146c32b8882a28f3d2c4de4e8786663a1a5b4c4b116d144fe1f083e31cfd3cb655a8aeb1e5a2be289ec089010e0fa289ccaeb15f233d454f51318ef20f84419512d87ce404403f50c58b82193c6c2c19902ea4312466c8cd102616fc28b85151b09233687485e30bbe1d2c15d834d1199449e254806aa203135c2e350dd9d2a0e047e750d38ed61cd484e509f8fe2459266accd518f2068c83a509d8cd6426438c8caf0d4d423e18486ba967f12dc847916f167d1d0e3b587370e8620b2847c91f2271420641981a31c1919ee3fd867aa0f70f8481f50738daa20c441683e31f7941be6998e0ca0d729748ea8a48a0930044009893e9f971aec18788829ed317847b44fc3955e2aa4552908719d13ef63ab87791a4e00440078013205225dc6ef893e9f6b2b9456f8ddf15993e5604380890eee0fa441948cda18a004c4664f699ed21ee41f64f69905a1e2c4064d85a24212f2313c5350c4e1f346c2915710621de4773cee722793cf65568ab1154a2a9c3918cf09dcf189c0d381a31dce171a796c51b0592220a773c7cd227d3b260e2864e9ca30cfc20c4e1587ca37f40404e0d8a5e170483a855e8e871d0c8a8401d8cee12e400e474380ca1dac3db906f0e8536e63dd82fc9b0b189c6094d3387c618b441949b78a7626da694c7b910520d942e04bd187ce425c009800f131d2f26082803a96c71e5c48f873b1b090d9687e836507d12d3e1b9839905d20b0c55b4b47818a278a47fc6571772278c345486990d223fa59ccea320a1078e14e81e3043926ee0ae8082926f1fdc70a45db80ae24dc2ed49a186461ae22acc5c921d2342410189ba848b41cc835830080f715646558559060e01ec56e8559048a2c6459186d515da17fc8c68613224a2bec3eb8d3f09d925ce692880c8ab301ec56e8b25048a17fc3768b1116462c6436a861315f63e4c57689a1143e2adc78485590fae43242ee852f226626a22acc5dd0a5e2b7458c861315f611bc2ff8983130222645c98ce90ade1ecc0788973154243241c0855905d22a2405f85912031268603d82450c2a186481882b31646184c2ff86ed16222c6432b86d51e120f6c4d087d7063a106420981c707262a241978aa093430f6c56e8b1915f611bc4fa8a6d131226045bd8b931d9234a475a856f0eae08341548251163e1d6c5c0497395f644cc796424592e632ac122430d902e106c0e08c80848b0c3403d8245156e2c9450f89730dda2c4459185dd15ba2684550855916fa2a222acc2c3070217742978b190cae28d44fa8a6d0daa0cbc3eb898318e622644938d5308963fb47858cff177e0ba467d81ef017e2d2c2ac85250b062bea4d0c5dd0a5e2ce480983a70a2e193c0df89a1002e43fc8bf4b39a2c22a2436a91a9193a07145e885dd16222c6432b8d5322fe26860af8bf0861b0c3403d8aed048a2adc5928a1f12e61bb45888b190cae2c8c36a8add089a268455082c31672434c5a78afa96732adc55083811791268603d8aed0dda2c444b9830d15ba11345918b190cae1b544d08b7113121f5c59c90132332145c32781c722012ce64b982bd00f62c8c8d789a986522a224d0caed16222b7422686d519e2423c3909199236a404c03581c519390c3603d8aed048a2adc5928a1f12e61bb45888b190cae2c8c2e4830d15420b0c56e844d18522a244d082bd16222c6436a90e9038e46bc138827f168e423c5c2901693432bb457d8e71213d2616722904916950c3603d8aed048a25cc3768b110daa177c8749013057646bc56e8047089a2614880424580f625cc3768b2316321b544d48245163e2ce42978cd50b7e2b748eb8ec5057a2bec5b18aa1061a3ff44d0851709b2071c3d18a890eae34468989058861b2d8c8d7830c96c7056c1c98333082631e48e283db0da212a48184b3980f62c943768973135209146388b111632195c59186d515da2ce456e8cf116e2262486487d6967301ec57686ed12e626a41228b110daa0e4c15e8b389693113461449a980f61bb44b985df21d226a42ee8aed05763ff458886d5167346bc56e844d220109165b9824503a23ff44bd8739234526a61ca873b049646845218db903ee25ea4b9cf0913523464784424596e607444bd825305b225cc1b781a302aa247c8dd409d85b20dba03dc09d162a01ec1228cab0bfe1b5456385e10c262bdc4648ab30fee0f1470c8fc70eb2208c4d389511abe2b62122c24500f626a62f0880d12fb1e5c8d28c80919317847b045b58d1e2ce467242459a3201ea111c1ab1ca1056614f836a80f71bb404e8b0d162a195c36a8f0916421fac12281590bfe184c30a861915ee3a3c1418ad91f2611bc574807b16363e5484e87230eb211044a78b7b18e6256c4d4892d0e12208c12f81cf04460f445594223945a27b41a48393047e2a7446488510a4e0b1c43f407b8bba14bc30c86151d1e0ad43098af70bfe46643b782ad1ffa)) (q (ReplayFast.packedGroup 6 0xc945384f8f9e963e3c5538ab7151633745394f8f9f923e3c28d91f7084a236444c89bd1dca2a6a8fbc83b151147d61ac8c078f8a0d5c5fa8b9b22ae1de41f481a3180e1ef429e853b208201fa8f3c7bd0a762eb27cdc66b0e6a1a8435190cb040a07ec7e84e2ba21e32bc38e4d698f8a3662603c5c10b8e135c25e91e71ad104e6603813915d62be455a83591c562c9484d8af9161e2c5c56d8e818592397e28d86571d0138ae09c8b17161e2bac55a83590f8a1f8c3f08595150e2fd46a291f69a3b14d43e485890af6397c7cd4cbb8b2a38aa275c2c907020c840b9442585920c9468e413982720d041ac87a9027213ac2128aad210e0d145548aaf14e62a94226846f1a06248419d8c09022a2a2a212c13909d60c742128b0915862bcc1e082c90a3632ec5b78345150132ee3f888d9124e35ec5fa880b90762c62212c13909d6109456083c105920d1418e8af10a36202a634c59510172b4c53f846f10162dba212c13909d632ec6348abd159e10948bec83b15f531a627583450cae1fc418e835903b231a45da83d123e938f63d387a50e761e2265dc6570fe204e427583590b2a47e455e8cbb084a20ec5da442585921b642268a5113b2195c3f88bf517362bd43ab8e3d0e823dfc76e8941067610942368bbd16822fb4549917d0d6d47e63f8859518d2195c18e91f7176a0f448f8833b1e9547de18e8357077e47d616491f18a36195c7c544eb86822a9c1ac91f509d62a9c1a291f0a3eb16242ca91f195ca47c4571413986b21fa42c48139155e2a9c55690870fd22a942c48aa90b2a29cc02386d908de195c8f6c0fb1a0630b4490820d18e647b4118413986b204e48f9c7e90b2a011c6eb4ddd857a08cc11a81dd1fca082c20d827d1bb9375e15e8233046a077410e82a505461e94323841898d30b247d1413986b204e4561883b1bae2c6209cc7e90b2a04e45718ac1197a29fc569851b01f60b2422a832508de31a209cc7f10fd216542c4865723e2375c5da883b02712ed67388add15f62a242378bb4a3e32aec53c9111159a2b7c41d832505921b645768b6f17ea2e6c46e8ae70eae2dec6af4fa38cae29dc53d851b1d033a047d151ef863e0c8453a51ed83d62eea850d0a11ab921e6164892711b221e27d1c51b0cae21fc5b8844d0db2377c830868b0eae3e8a074c0b302ee03a2731cab91cc629d28f5c657089a478226ec4e509ba1e9a8f4ca9915222a5c5498f57151d479e00b853d236e171a8f2c17902fe10dc2e184fb0c9d47867748544a3bf197c8eece8100a145f61e0917ca3af03ec24351cf854608728e3d139150d46fe5768afb12362a228ccc52f0bba163c2ab514b9cbe351a861c44d15b9423e13a8277060141ce03380690962177c8a890c2a093003c824506f90762b0a09cc13915793f6e41d8aba976b0b245da4fb591f2229a642c44d05fa0bec05f81eb19093ece5758abb1f1f20ec5764f3d834e042e00b810a9cb70f445534c078f92162429a8c070aee01f47ed4d2995f61d6457a4cd59f662a825b1cad70eb22b724dbcae70eb22bb21acc6f106b1156623787231efd0d6603d85590e860d6249ac27504f6105a313c7b710590d662ac807b0ed620cc1ac893522ba33521b2d0e921890d6603d86270daa1bb41b28ab3162a2c845748ad915ee2c343f8851b0cae11341ac82c91106200c4898d2e86cb01ec31385590ed63dac41687b7167e121437687bb10661b548cc8b6308c61c6484c89b7195e3cf41f48f1f06ca34a48a885c904e2396c03f80bd017e3e3c7da885d20032be47dbc83f1579217642e8d089f6b0c7417d8b269f1f2bac7b4c83f15753cf63b582bd1a661e8c89f90012296349c00790290a2224044bb893f131e11bc7db455980f63da42ac47518ea217ac40648cda2623dac69988cc8ab31564376807b126b14bc2ee85bf1d8a24d47ca89430ef21e44862494399aa20ca49ac5dd0a5e44c483787910eee43122acc9350dda41e403d86271a8a1b544a1855915522abc55a90871e7a2a94556894108de2ef45c9888318ea0c3c67649438dda41e431386d515ce2c4c58e8af515ae2c2c28d846f089a3e3c490894f130633b463a83090fad1566376907900f6189c6a286d50b3215645878af913e229a45758f2d15b6113428d82c91282244c34785450a923b74687826902de176a2acc6ed20f201ec3138d450daa15645848ae515e6250c56a4559926a20fc376907900f6189c6a286d50ab22b0455e8ab91576250e39183588ab324d437690791a8a01ec313916d057a1bb436a82c90ab22b3c56f8af10e4633c45b889890fae405c1948a93237e29ea2acc07b0c4e45b415e91310dda1b544a1851b0ab226f48ab894f20e5250e57189d5149a2b348478525238e1f5c4c4898116f63ed43ab8b4113aa20cc69983bf229613a44a151c7865245ac8df8a78a2db145c2ef8812a11f11bc39189bd1dba24844a7844119da2f845c08c748ab3146c4de88831242253c4c189130fae0ca42ac846f211e33b22acc31d0f760af48b68a770ab246bc40991c58a2e404a840d08f0fad24d66a28b1b00f6189c57b8b150cbe2c8455986d50dda2b64586872306b22ba429785dd17e224d42df87571d8a42021acc51b089a0d627edc5bf1fb6171a5a3c0cd168d3ce607f80c51e71470e4738350a37b0f841f18e8e9caf) (ReplayFast.packedGroup 6 0x1fc41c082c3246648e457d8a7b15e23e6c69483d1189a2f3a91cc51b114e265447c846f1cb248de07d8a76a467011c16f867d1bb940965758adf24662b8c3758f9b19764092919d233246b1bc465d52338cfa011c918c6f11bbb0d046ee8f6ca44f3ecc913922f95f648b655e922990762be2913c51b2452146c16187f1114e23e42769226a457031c3f45229964a24dc49084ed15b5489e56e883b157148965658ee51511488e81892219076344a90fcac11dca29fa871c2b321c5487641d8aeaa4372ab455892198dd63e6a90bcd3905dd091e58e8381048d32a66578718994b32a465290789d9f0f8476752159c2e2482906cb25241a2b6a909ccf51511483e0078013241d48460078013002225da907c011131d222618f8ce505d207bc444520d88de1fdc7a151e58cd61cd484c47518dd61d428b6c83b1579438e378879e9cd714942398994916b04e41ac8b15116a195c32f8b1b1f362c324d6c2bd119b011c11a48b5916a04e47358b0d198e04e459081391cd62c341ac8f9b116a04e45748ab305862bdc28d87f1124e2484452895d0f6a23ac44188cb122639ac5868b15145a29944f68b1b119a2c8c3ac89ad00c22a140e3864f15b245b428a846f09da25342b6881f0c1a424484f813d015208f411d85c310f612f420e884c80c30e043f882c3019633d417688030baa175c384825f047a01824d6c8b502722ba457b835905be17242f190e919ea322c15d8a851bde1e7c0e3878921c60a9c21e841704f61aa2466c8b502722ba455982c315ee146c3f8887f16f6220c4658913070239ac58683f3162a28b44f682df10322f3c54291e50b922b6487188cd08de10fc3ab88430d7e3a0c4d6820f109147960e3864f119a14043ca91bd1ca139ae45a813915660d6473591e4a417257c43f51e585862c5459087f115d2405457b48b5916a04e48f291771619479645a813915662bdc5748b1506b20b0c8f29014916b04e458a88b50caa195c32f8b0d16363c2484ec7350ed620cc38b90cb213922d609c8ab315ee0d6457482c316421fc428d87b511d6238444188cb158e0dd458a8599241642cc1e08ce51a36399c107909f2122097c0fa88b51caa228c748520b95d20b0c80ace5f15b13e4e1e18bfa9efb03342a34c9f9efa327a43cc7f710f13bfe36c8f929d2f0b0474b4ddf8db2377a73dc51d202933263e68efe926724cc6d19004998f331c6648c249a171dec3e2882d0c2e19c4310882f0356227c73d8d0b053e1c7c84c84d91f8141a618a810101fe41a26d3c75f1b4d38ce3fc8e32a34f01948d3497d80b225f2476c3db11d92d5e3898b569fc301a47f04f2585a63c9259fc62b167d1a5e03486969d8706ac76150438032410a80ac7ef2029346e1608d1a9c0301947004e158f0638528d9c2b7236548263a78ef4a20f0b0c88342f385e60742848c7f1212104de3e58136a0af1edc82b52078dae1f5a6d5c6791b55402e1a4900aa3f30fcc8fc4d1d8c2634728cec617233942ce16f90b28ae714242b950558c3a41527dfc0891f7d3d362618f4c9e931f2c7a44da98cd236a284dc8192135372e2168dca80b309fc02c51e58ff61fdc58d8743164542363ae82112119475e41f8aa2a37f0dd4672516195be2aec2128a789f932bec55b8a89159639c41648b5d08492d7e8df8aa0827304e45af85e11c312d7e09c8753995646342f08d19101a36848f28c808ea31d4c3a38751101a19b45af827b04ee361c83687a69b8f0ba433d88ca8ea31d443a381b2980f2b0c5608abd158a2ae43fd8e5e976b371c56f413986b21ea409c8359180e2ed419b8cbb17be1edc3dc87bb1f92404c2ef85bf2196437626c86a09f930bec17e820901d24582690c5271a413de61008f78976b301c09c83590b323d2c65d8bb5156a27c45348aeb15f22a7c543832101f63f2459291031c523a5c46c837d06fe302467a9087a21a13342ed5025a3ae2bb25dac35919763d2c86e8a1f1f362ed456f8aa915262bec53d83d10702032c19082e911962fb49034bb586b2437465d8f4b176a48245208aaf154e28248438a8b156229cc4de80cb064203ec44a88d91242046c768828f0ada273c43b846f204948261ac8cbb21ba2ed47a591d724122a64540838107a23a5a904c359197643745da91d70a36287c7a59209153629c44de80fb124215b42378a8ea4130e0428d835919760f4474b8a830cbe1ed44759207a12204f48fe8c3a9d2f032c1908e96a3af287c7a58ae513aa293450a8a911cb62b9c4db8a7907020bbc19088d91856226447289bd134e3c2c5df909f0a4a208c0e7823b0c16183459d4bb5943e2ed455b50dd99763d2c3e283571eb644c43f191570022003c86e8013063a3ea48148971131e475c4bb4fc98f8a2d4c8ab913e9f1f23641774c0782720d649028f8f153e2be45758b1702720d646038f9b164a426c5648ab506ea146c7e49201150d3e3e09c8f8f06b248168c280472407081c19d8f7923eb08d411882b304392ed658c8b1f0cbe2ed28c2c595067a1fa28bec1eb19c9434632791850b853e3e7c781389f930b0c77288cb1106197c8688b1e9f1f0d648fa8fc91f1e202c5614fc9a2fa2af27c7cf4b1f3648047c78aa3157629d455c8a8d1f9203ec1908486a40316548ffc3450fd147f63dc87b70b82171c87490cb23f71d2c35051f9a3de)))) (q (q (ReplayFast.packedGroup 6 0xdcc3f1831d21a107a621b83bf02b6021c378920101d63d9c0f487b90f7617048a882b9049638f41b785110c820dcc3f4845f1d67031c550445f8c963f6c8b6851b1d663a5c41d8a7483d33fe4378920101d63d9c3f087e3063a117c15c8225044243a48a88b73220a3b0c3de87c11dfe07a222fcff908be464c1df815b0f3e1e9c28886410b823b0c88e85190f820dbc1b990d1a1362bb457d925b1541426e3258fdb22da31a47d1c2c11d6729c45478a99152e03ec237844d0db23aca634c7eb20de31a48f88fa28c972be45758a9f1d2e2a1a21bc15b010e1bc49008f672022426c0868789035a06e479987e10c86191c895917b09b21e7216ec2990f4903ae21b86190c2a1bac7b39201008e48f48d082b31906497c2f1815505ba0dcc0ac87bb05b61f84075863d03110b767b384370bfe1bac9008047247a186430a91a105ba47dc32590d1058246028fbcaed15f62a845198a88a1a3192c7ed916d21a229d45198a8ca1a327ac8fb464b95920f2c64f42dd8e6a19ac16e44378c9610dc04483ef0a2a1bac9008de10bc643a464582b91bdd37863279187039217040bf8de0886f192c7b38436849b2dcc1268243229a02024ebcf7b073a145c4eb4437a1a21bac9008047247a46841598c8324be178c0aa8436a4bf0acc3758c8b00d6438c1028e4f045d46866898e7f2052483c818897119ba3a52868d2270e6a432c8d08b9d08b6145c324859521a1192e3758087010a056c8fe87e124be192c3c485e30c82322c3ce525fa44e3fe484d90cb173a424a5b1cb63151549763778cba8e7f19ac125873f0e39496e74b8a88a4b347ec35084d900d52f3e1608bcea4af43a480750dd96322bec56e8f8d1621134e0ad84d32209426e7fc815b2022155403f4ff9810a021c84d4f6384120c02325c15b220a17048bd90cb0f7a4372269c64b09a645ea68cc5e11a323d8c68283a31ff2137c5c8864f0c9244142ca81c8a4ab0a9438f525393d228a45308b4ca4a327845108a591699493e01f803b0b01493654f82c1153e29bc5435249962e2c3c32b9248996b19bc65a415982b20dba925c7231535492636c8bbaa48f0acc1194e639cc62b02922c20b23e9490e10681eb045d490664586a0a47f22bc0fa523d8dde480a91dcabb0d722a4279bc5c71e6e170235cc31f0d7148e610286a8a467032c44043bd84fe0ef2918c4e308c53ba63dc87e299e73ba46794c858db232126a1c51b1a852da65b4806aa45f01941048baea4571bbc19d8f7680bb1a9c02e86a2a2e31f141af91570c5a40a2434cf2b04ad11462399170808b01144348450a44f1bac754462d8c5a486e1f38830a4330b0445252058f8a0d7c8ab8bd1241e18b45a9499d933a2eea8f9c037006600d46164f639ec62032896c3e72259385670a82db02ba04ea896c15b0aaa0214316909b225946161f283e71a25426e25c907e9c2b1e0c1288e150cee12e438f4bd187ca2f425a3cb4705cd3bfe25c825300fd335619b86f123e52d8e09c861715421fdc5b1880b15222a4c54c81390bfe48d490c8f4b1536197c91c4b638272185c550880b0bfe459c3fb8a911526146c91a88b514e1202e4058a8b154604e430b918d16c62ada405ccd510161bac902480b99aa3bfc561880b231a2c5a405c1390c2e202a77fccd5231a04e430b922f0272185c7e48eff0cae426a7e4c7f10fee2c9277fd21b0272185c2ff8fc91dfe2b2416489eb230a2a1a77fc83b15823bfc55c4fc99f9246163789184a437463409c86171f65335609c861715422a4c66a9177151a20ec54f4cd58272185c5508a9115322a5c8c08a9f0bc220343908cd51f1a2a3a66ace1919a9460641d8a8c9d5319ac754509b961e426c588502594fe3d1e2a88d390849221644280ce916b0b247da855091131c843cf4751916a091c5748b151566186430a86171d1e01ec3a888890cae197c5868b1b194b0ad439a876f0f3d222657b8b150c2e2c8c2ff851b126e24842768ad88ea3091c45a861715662ba457b851b162a17fc3a88657161a45dc784475196462b1c1e287f7126e26944118f090eb2178470c8b1a848f22d44448247155e195c32f921a848f185c2ff8751194a091c58b838115e62b942ff9180848f329416f865f204a48d47a386eb1f36091a7a3c04705be48c23a8cf470bc21d4470c90789e8f185c7a38b19158647fe41d8b169e8f185c32b865f244e47fc3758f9b1e8d489e5889219163d3d1e7a38b1ca41b195c8ffcb0f213720ec5604889916a185c2ff888915ca2bcc5578b190a360b0c3fb88831196426c8ff8cab162d47fe5728af3155e0e048c0d23514662a0284dc2c315ca2b0c1ba8ee51a532a04626c5950de247fa444c8b50c2e17fc4448aa9156e31346558aa715520b7c84d8aa508de3d2c7a14c4d956e2ea42f0880d154a1c8455387510e6e2ab48c08f8c97532a8c5b1c83b1569222645a86170bfe31346558888936f48ac3f048898bc2204416f880d04fe0ecc0b183730e420b0c3a88737214e22244db8afb157a2b3c5788d29078a113436c88231752269a4dbc51b114e249c47c89a509da2ae456e8b63078a208a444c2c315762b7c4ea8a1515da2b8c4db83c51046269c4678c2b114a0c7c5b785250a4e2222626c2c3116a185c2ff82df244e4094626920d15f1313630b85ff05be489c81292350de2) (q (ReplayFast.packedGroup 6 0x4b465a4dd78cde07fc3514db78dae367e36d8ad29a3b038c1814d1997e6125a66aca9907022c5a65ac41522461062646c77b1a9d321630b8d728f0f1f2c3c3882c98d319a422b8cb50f860b6c01e4bd196362c343918b20976f08647dc4ba384321b321cdc2d31d720e6c137836e972b1f146864b8f8ee22e6a5c6c00f002600e2515d1651f9d1a6676286990e3d1f962c987e48c5718ac3c2429b8dca0a6a3bfc77f1e9d25ee19e843306ad091e1238aba85bb1dfc38f42af82721f1c016862d005a04e43e386e506be455c14dc7711fd5085616e8a9682470f946f3402d82720abc14d86730cea19c4016815b035628aa016c1390f8e37dc09c87c7055e1b942078615024600b40078215052a32da016c1390536232433a867312f600b44c34a2b810a01fc16d880a93af324400848698c7e3cba14dc2af02721f1c37288370536324430c801090c324842b4429d87962b2214dc139055e18643e386e5106e25ac14d803d001e0a7410a429b8f8e1b9441b80130eea0a6c20787a4906f142428686c8901721a41b8429b85360a5c365440f8c761f8214ec29d05421b2a157c1390f8e0abc6fb8d190ce219d433987bd081e2184040807f244625fa207c0870112020c1f79010855f04e43e382af0dca1dcc28a833d0f4a1e7413c90e90c9e19242e18595081e461a325caf105de29fa321cafb15420bbc54444d3906e2b7a1c3caed24262bea16ecae30906487a157c1390f8e1b945c682af002a0064648801102b63cdc29a82dc855f04e45c686e50f8e265c430803d10160aa42ef83871ffa0aec157801307ba328c6db438782721f1c3728b8d132e218401e82a910160abc83f8433070d0abe37287c7055e2e3c65b438782721f1c3728997171a2184405803d0552275c68c864b20ee166436483570d9e1dd40ad820d20fe21148fd87c3057e1f8c3f08c4d063a190c1c3810d035a0efc269922d10762aec5608ac50cb228aa5c7c6410fc12e3637287c70ed20d9c5b19257055214d423f4b6384961cec38c49d7a0723e0a1c3cb2515920f2c1c3486182ba2dcc8808860932f14ec29e803c92d70d5c44f88db0d9500f601e803f0d9d202e2df85c102b60d5c219803e8c970b4c5d1455980260044927448385822a5a10dd03704350d5e3678e4f0d910b7637487c708fe265c16e433d8a0e140c36442dd88fe00f4367413985ba185c09c8d190f8a20b43ab835707ce0f9468e833d240a455c5fa91712422425c0099049001e349c73f855912f10cf616e8617027234643e28f3b06ae347419e91570dd6120c2ca81d8867b0b7419e804724790cf619e8bb689070f9c1f283bf1d2a2f448c28e7f2052120c4b845b588de268a16ecc230035048e09182dd07dd15fe32f870889a72bb457d8acb15422a24241c3891d2d0e1e57c89f1164a29a45648a9f150e120c1778387070a23646049087238d120e56483cb0c95091e2bf8abc842b0b6c646401b8fa6006c123880b19aa2d8a00dc01b246a011c378821488bf145430a87a505761024874864e886f235c645440f857643a432785bf081e3ba2126c6f11bba480402342158682375c7b641e58f761edc1288dac81d737ac5ca80190022120c788401b9ece1bc490080470036185430c8215056603ac19d87e9046618ec15287a481d73d9c3789201003617fc30a8619042a0acc02380eb03ca0efc0919065053e438c3d28ddb045e144431d827d0fc201ac3dd815506de0dcc8fb89d70c9645b428d8fa30fd620ec5618ab91cbe2b020f2c2b30c3218543788f67049a1f8431d87a50f4e393c0f2822f05b20ef613e820a849b0acc37887bb03ca438c6ed84370f763ccc1b88251197108566898e7f107640c200dc6f12402011c00d80850566093419d8233046a419410a820320220204154d0e92299093600d82b3010a1bc4900804701d63d9c12683bf0246419487187a51bb608bc119851103d609f418e90e900d61d540aa900f22b614643dc83730fc2426c58c8aed15ba2b2c5888aa1089a1b6432b85b4849b006c159808501121bc4900804701d63d9c22f87e10fc60c742698155230e25ac48f83bd049a393c455822f04fa43a2126c7a50a221904126836905520afc1068fb320ee41e45c68b1915f62b74588844d0db241825c6d07720f248b4515c51b124e2364515831701f629d24b5c2b3010a02243789201008e438c3ab876f1c9e079483b822f057e07ac4b58aed164a31c486e496ba0f248b44b589d7a43a2aea4b5c51b1106232c92691b9079631a2269c4d312d643a402c8b8c92d709348a185c089a70acc37890e30f4e0a840f28641171e0db222fc2b30de21eec0f290e31bb607a421bc15500d60ef412441e98f723dbc2e041e5810a02241508e4f06e20da41178155216d006e378920101d607941698d9906761ee43f481e907de40446cf820303f243a48a6893f0036263c4bb896b13ae195c28d8c8483d3021c0ad85c121d2190415c8e3c83cb1bc490080471ece07a41f791a10a2a37842f190e9057237bc139827d077a08bc0f2836883d31bc4043815b086e06740f4878908be134c327879d0f4a09e487444d38a2e19048bd445f82b61bc47b384d30fc2178c87487bb05721e7c13983bd06dd07a621b819d077e056c378920101d63d9c0f4873b123e43a48a891a70c9a456c28c87b90a22) (ReplayFast.packedGroup 6 0x35456088dba012481a228c9cd141a04b455d84e91032166420e884d08a10aa63bb91570a2a185c154893916e62c9c874920704ea2b02100d1570cbe1ddc28a812d15761fb46398c09124e0b0454689390402236c5604939a2ae1ee40968abb0c2e0aa45b9815d185e17242ef8b7707350aa63bb91570a2a04b455d8617130e42bc15485c904ea2ae42a2844d158121666f0812f025a21044058c850fda185c3ff898313022e4c28a91570eee1ee441983df172e2aec55e865f0a36249c1608a8d10b224e45608275040230bc0414939825a2aec32f8c7311b71c8c6788ab884031ee430b820104ea442c874918b191521664e68a0d025a2aec27488190b32107471d8451957224e4228480b990a07a40968d272052483c00780111a26146c1ef89fd1016055442c8e9505820c8c4de898311931f5c36d921090b30e4c658826f06d1210641f812e90571ca4395886e8c23004c007801112f111ce37e834e88a313b48a281930c2104be6f08617025e14d43e68c55182612b4223c55911b6141c8448a4f0b8e0d6e2c58d2a825f378430b8c85025e0d641ad80870eee20cc22f83e886b721640978ab51a8a37840968c85163a2c5c32f8aeb15f2146c51889f114d2206473f818b1e5a0b244c0892711b224844a7835b1592210469989ab0eae4404228435b864e4412097c859163a37840968c85162e197c57c8a3113e229a4575861703d239fc274851522ae1ddc41983bf07be2b24193812f0b92177c8748275161e1b5c903835b10ba26042328473017e2d044158fcd0b720b041cd8a9e84eb1d2c88582750f450d6e28d86d7240e42d44c48981088e2dec5c986bb170215b2097d1570c2e1ddc41983df15920c9c3dc851509d207a451889f114d204b457585bf0b8242ec32784a902aa0d6c0e4812b00d604bc6dc825b15b62a7c36d846f05821f5c4c189891302302444c890516f62d044988dd5211a26d45a6462da1d216fc83e85c083d3185c1f3815b0c5a07a43dc85df0b8121666f08617233a17841f688311c7a236c42c8a4f226a141c72948599c7a0fb46f0812d190a23247ac9177231a349c90790491f463a5436b898110b138f630b83ed106217840d19093172245ea6f0c617025a1e1c88a8e3d15d22c6c57b8b150a36447459087ed0ef244c44168833158e1edc3dd83e506b21d445598a9d059226f456c88d91cbe37847bb8b0c9c7b185c3c39115025a38f489087ff107e448c8988ac515462aec55e865f0592146c4de8921129e260c55c86db08de42048a25123a2622e5a890c6170f0e38f488a812d22421de4898919d1a8a2c74564865f064e2b6c36d8f2d1799448658b911d8ef2467271ec6171c79445662a82a71825409e28d865f130626244c089bd16f62e4c1648aa50db611bc813914487db1ee430b83eca08f19a4823510b8f6e0172882c7d722031b6c56d50ff8376394287ec3df18a5438e4678ce49e2b10cc23f415f801e3cdc78a800f02be12f286ecabd158a2dbc32c8b5c96572b7c5538bb516564582868c8f90ad943164728bfaa16f19a436f86c89dd3085c09b4435886a2e9c35044ad8a6a069c0d184ad149d15660078558968f302444c8b470a8926ce25b87b70f7226cc38f8ee9002a0952859d13f223111461648dc108a234848328b4b04220f3407f831aa1370af41998c0f1ef2087284bc3231525421e4378cfb109a419407f828ea0ff2d2c4268cfb114208e41be814b06a541f60aa912684df09bc12b4e119c22052a014c037006600a450c506590ee2d2c07f89ce9f4740a4007801300223f3c8248e950a363e8c4bc4f8595b21134586496d8e6a19ac7c2476792da1d9a830c327158140e65d79037840a01aa813c30f0d750dde1bb886ca0231b843348356a01f19c4374877e9ff3104c20c8ffd202609fc0bf83ba9fd72a8c33d8a8c9fcf36dc56a8fdf8dba2c227edc8b515093e8e32c867a9f070dcc6724f6f85761e7a7a7c6d7045e08d4106831d0d6e300660092068253105c0948412895b12b42e341f783ee08bc11882b7068d3cce22a8a969e2301647ef4eff961e31f458b474595f22a1c54f832f0e893ba604384b71e293b0e8598b27153939ae191832914e13836102822c895b140c2198f3682bf019c256807f02bd09261f2824899ab1edc4184ca999aa2aba531cb1d0cb22c3a325c65514c641e222ac4550c952cfe1f087831065250e8968e8e825b185c0968c850a5e1dac419882d0f6e2cfc706835920e6250c17985dd17e243fc8518735221632a2706cb631fcd37ae0e885bf0b8212c40a7891f21f932a665486a29b0b19847354c79841a31d2096c617190a361429785dd0b7e2fc48988c7906b204b263cd1310bba2df429785bf17e20f7c4fe815b106644548908777236e004463c806904ae3ac47514d858a5e185c2ee85bf17e232146f58ec30a2e14541ac84bd108a00644a187790f2a3614890864d029e1644035804718f208747518203045d2e5e8138ac2825b3ba43bb8b971b0a431470685170f2a053c1f1806b082e0e940964ee98a5e17742df89431066117c4224ec397e2056c29785dd0b7e37ac28b8515097a448471ec3e520f937ae5f885dd2176193c2c891869bc310948e84ddd8572080c11a4cb5808e08ba4b7c96f0ecd04b6183852f0b8220cc3bb8d851c1a31e42ab814f1d46))) (q (q (ReplayFast.packedGroup 6 0x275c01d41a98f9e15d40d483569af703242a34d758f660cbc1744d45954620fc4998ab49a671eec8a74d0d8c9219440c081c8996336942ad4ca9893e1d6c383442d80b2061c33b86a709c210b46ba806a990b14c422b855f00b21a9a638ca5500c229b2002c7ef000a028c73d8ef909e21292622d15d233130be2c78ee0980f08ec1a7437786f20dda5fccc4512412e3e3de853b0a7a00f410b8e26971b20ec5434b819ce2018431549fd8a3621e2315c9fd0c562b7a5bbcf35201642125b9ce0321b60c625a8cc7116492c9e57e8b050e462c02527c4670a92290e56d844d161d27f63158db093771b943e38c4693672b242e68aba930f1f1c85b8773202125e630e864892ef1fcc3fa8b0092873d94035493988d211b459d484186460b0436e8f5e8743203c40683a11b451f5633389268f03390c43d475188b611fc2a98e0e897b10cc19e84bc8e871b1492a46afa36601aa03dc06100f518b61d488148c57147428d8aee8563086415882328c2f404c7ec806a8a030a946ed44d387c21062256c1a707e111460f58e2b0caa1a3a223c5010a1a19421fac51d160d0fb62bd81070ab10e6e06383f50271031e19d8aa1018e1f821acc7c71a190cae4f1854885e70cac1c485cd123509161df81c71ca107a611f870a82a72bb48618b10825b3e145744061825a018409c8617171d04be5608a7505924372030c61700c204bc096815315d2018430b8c8d162a091457b82f30f6e0fb459081e915660d643f882c9213a405458642f38c2e01843b5882c84f30c9454241e982a6018470a894282a7018430b8153025f02243c0812f136620b20a9c61700c2323409681e9048a054c59f90b30ed644644168d3307be1edc0098fcf001e00446939029241e0d6484e87f1059224fc72f897682a7018430b8c8d048a04b40f48b970ed620b47b588330f6e1eec13c835905e64274136915121d2419c2e08153073620fc55e8aa315762b0455c87f11d010e6e44f8ac9064e2c3c36b92071cfe260c14f909918e61c845a8897e84f31dac30b827884db1cec136879e84f32d8c92b427584f209fc20b42458c2e14d43e68c55222a3b9a0f4c6170e8504be25b87810c2e2eac85692570b8e46ac4dd40eb8dc63c8a030c617025e18ac3bb883300c20d6422f913c80c3018409791570eee14543dc839b04ea2c341f68bd100ca2c6c59087ed025a2ba46be851b0f9a1eec3158b150cbe021c6f082b90f4a1e8c36a80eb04fa09fc7c281e91dba0b0454e41e9825a290c122412f80c2378430b8e8f025e12b462a412f80c2378474781e9025a32143a88a9d025e2b1c8de81fd837e2f5a097c0611bc23a3c0f48ab3059238f46a2812d15d22bdc28d8b1b190a2c5432f88a511ce2c843a88a9d0c2e0d640c58a65145a27b41e0837b06a204f456c8e5f161a47f4103882d23ce1d5c223406183fa185c030862b06b204bc3bb845f10650d9607d83170d5e15b2097c1fd0c2e3e54030cde10c2e018429a87cd18aa12b42ac4061825e07f46f0806115ea184410083e3037e202c1008611037e0f8c55882c9025a2b9c15e8bd721fe470454d8a8301f6121c56b4201907e2b12030cde1108232140308af3157a40a40df83e3025a2b7c15e8bd721fe105c5498a7b06e62f3c44c898320b22b3a030c1fd0c2e32141ac8de1108204bc3ff8d45025a08043dc862d08a20f8c0df8d3309a61f541b290270fae481c36d865f0a3634cc3ab81bf07c60af487f841708320dcc1998f4b137a220c45288951226232c4ae801f119229dc5478a4900c123265398bcf15151f566f081fd025a185c0978841190a0d6410087b90c5a11440df83e3101637844208c8509a607f40968617025e0d6410087b90c5a1ffc22883e31a8a232483c8d7b0cca2abc16482bd0faa426c87f88d3153232a45408c6d019605cc48d80fb02361334243804491932abc164851b037e0f8c44188cb057a43fc20b841915020dcc1998bcf1531134e6f081fd025a185c0978841190a0d6410087b90c5a1ffc2288d330eae06fc1f18d45154e422c57288c91016134c3eb48c9825a216636d8acc89a70b2450a8a4d13aa062c4c189811132256c4de8b411726149429382bd21fe106453c8bb509a60ccc147820f16f22a443ed884d1bca37e441584f10e0d1146096861706b208043dd87b70ffe2e5c5518abb0a360b244de898308a20c745938f77180d0d9618e84190f2a0aec1b2480b863a31423eac2bd213643fc54c8ca9179e2a02316c617002600440af42018ffe351441682010eae146c3168f5d1f9e341c0088d2705922e344de898311920c745fc462d972e2a8c32f82c9124e253c4c184510faa357c55c445185521f5a223c2c90a3622944ae88e71106244c49389210c2e3cdc2e385c1083a12642e490e90e0e1c342a3825b100a1ca411d823d06a241940b38cfa85531b6c55c4201a41e3d7455d41fd9bc2185c0f481fd0a6a1f3462a8447182507f60f48de10c2e07f4308884104022b120fec12f1bc2185c420880b03fa08061ef8dc483fb21646f0812f025a21044058c850fda1ffc5cb8abb157a14548ab87770cbe146c3dc820112420aa41cd806904ea2b04903831d03fa2c9a1cdc6170c590aa68ab87b9025a2aec28d87770a2a185c154891311060b0416682cb151a11440418b7302ba30bc2ef839b04ea) (ReplayFast.packedGroup 6 0x17345814d3f8eea1dcc0074d398b2e1932693ce9922c62cda691c70907ae08fa51dc2930ebe21ea369c6710ee61f2c6468a3b0a0a1b4c8068ba49a2719c478244c78fee1ff457d806115dd109e3f788e7125e26641a8834f0b5620240ed8427098e098c70d4d078cb2195c5418d0b150131665578ac3084a2a020cdc2c9155104862c188350c3a19340cd812098a300bc4c14c238c3a20ca5f7c0fb16de34e40314be58a3a47825acc0f11069295e07185911cf528ae47c806293ef00cc01a890893a70cfc62849c3918621244cec1470481263e29191dc92ff1f144bacf5d1d9e003c3108ed887470e8462c85f7074620424b8c6031add1cf6335873d127f2034350893b89c206ca21cc71b16b61e8c21c8515097524ae5788ac1204a2ab23f2d13d105e143441845e789c6155a2acc44d14ed0e7e717856082bf155c2ad84e30da104c61cf88110262057c03085e7005904c61cf880f10221394169801502622d640358f2501663f820afc39f101e204427282d317ca09cc0358131830a27da01cc7350e3100be3fc8974802330247348926801f057c74780110026003c01c8d13005e263c0989049107e25fc2f88e7087871b8c33486ce82630f0c0988e7e87870044009800f005e263c2f880130022003c017898f0bf23a5401c8d1302be3a3c1968ed51ec23864406893b1b421844692865902be3a3c33e80131b9a1464908821b8cf61b745e6402f8072344c0af8e8f00260044007802f0b9239c449f81972062004c008800f00c2295c01785cd12fe17244068039032e40c40088013001e018452b802f0b9a25fc1e18e9502be3a3c39b86110ff238f2017c1972062018452b851d02be3a3c01c8d130022004c007892b005e0c9c10d893b07d21ff4164883f12fe315481489331d2a0dd47378559127e2d1c4c187d70dba48422acc83f12fe1d1c73886ed0bea3cdc32a81b28787344c0af8e8f00260044007883f126625fa10dc15f1d1e00e46898f6721a904c601c8d1302be20fc747403982be3a3c72980130022003c0989029242200e469386db032e40c482a80610f9a0f0c41a8f3b1b7a295c927898f1276162c28e8f6b059225c43b583290c221f5c32f8f54807f416406589c280730af409890290022004c007803f0072394c68386e720a61f3c6b3821b045e0ccc3de86690416156413e863b0f4d0f0e0308a570026004400787ef0ff225fc4f386108263065c818806114ae148c7298d0702be3a3c0098011001e00e415e83c30dce1bb49088d27127e11bc3f28e95066608ac09889710652340c69f920682630ccc0e391af05f204c23f2c3c30dce349c0098011001e1bb449f865702be3a3c908846f0daa0af40cb903100c2295c29182c106461f5c4c18981124e2e4c3fe87ef1a0624ec4bf8971073246ba1e1c2bd032e40c40308a570a46341c0af8e8f0022004c007803f007208cc199833f1d2a25c407d9211063e349c3b886cc863f33b469f905885371b9c4e9419782be385474740c18ffa05140d883c30c0a03e48628196815f0b0c291814701ea030478580af11a5057e908815f189a25c20afc0110026003c0af831f053640a218fc7c91a450a6e14d903102be3cb468980130022003c18f897f060e295c29186031e8e38ea18fc29b20623cb4910429b82be3cb468980130022003c03087c50536295c6918d272052148c237899d12fe17e474a831f058228ac49f86d917de1f944b84bef9a0603ec492892916f623847de8f30933b057c4ce904914571bac2c781d8933b018452b87ef0536349c00780110026057c3e28d23205211bc29186570fca35a44b88e95130f4854681415f8de20044009800f131e261c49f844d02be295c5158d27133a40c46b48e9505822fbc611902897df263c72f87fd0fde24ec7b3897e933b004c008800f130e24fc4c7844d02be295c5158d270cae1b6401c8bef1d2a366419d87c923ea40a40f5899d00b52fbe0af8a570fea004c008800f130e24fc4c7844d1456349c1608e5f1dad28ae28e80110026003c01f8d0705361f1c36790311b3219543fa8e950fc60b041a2888312e2244c765415f8022004c007898f1e5a344c01f8d0700c204e401690310f8e1b341b386cf127628ac8538d990eae1ef41648e950fc6057c1ba83450bfe25c44118bef1dc9261e0088013001e00fc01c89870dd639449018e949daf1ea48144e518022004c007803f130e04e452b898f1dae17242e68e509daf0044009800f131e00fc4c3813914ae147469386eb1e5a344c76b897f0e8e3cd479b87f9101a18445ce92269e6f0b043da91e111aa10f435481eb1f06203a79ac7470026195432f86a10c222e7470c4ed78022004c007898f007e261c09c8a570a3a349c3758f2d1a260e243f78f350caa197c5d6861103d6489c672843d1dad3cd67968d1307120b043da883b11aa40c477281d90b2a25c2796c0110026003c01c8d07187b1bc461e4ee78dd61ea2691c5850a5a348a740ced50be209fc4064e7b8be2156a6b3cd670f9e1b3a738c83f1ca33bec4bf4e158022004c007883912fe24cc41e8d131c2a32ac52b898f1d2a3d9c70289e70c22331c49f8e3d8cb221049084e3b9ece24ea70ac0130022003c41c8c5712fd37862928665124d36c6078857a9afb061c2fe44db89b6138432745758b223a2201dc107020a)) (q (ReplayFast.packedGroup 6 0xa47ee81eb039e097c45288e7069e0d443da88e111e61c847448315236a08340c680a91e6a0aac3cc83fd0c9e02442ff8ebb1f2e3b7451d88bd05193cce7a58b4111063e147994fe19cf2085432c8ac515063b945734fdd8d2224547244b9b998224fc640881102fe3f744558b9a9fbb389c2078d8a9f9b40fc7e0ce27106123264648aa6825f04bc5514cc1927e1d3c39b8225198139e673c8a969f7b20bc0d5882c9f4f0f8c20b4fa3956e0b0c5504f858cb246d27c1cff315621ff458043f587ea2bb26c3c7c705822a6269dc3d1219924fe40685f5127e1f1c3e28d87101a203c0c3806b04e209ec13b879f1bde178469d8f349e6f2bcc3018afe9e6b313465a4d3b852e08743c480191a7524fe406880f030e24fa6c3c80d101e061c3db893f8fc217d403582770c821e9a112c6eb0e8e3cd449f87b70fc62034407818704ee01ac27082251b0d24fe3a386eb127d24ee49d880c9e6b1d1c37587a71e6e3cd27b5caa114e22a3454a8a8b15263d963018f469e6f1d1c37587a70f6e1f84320880c9e6b333c0d94297854a0a5c3cf4f3190623cb61f1800e9e0b139413e891f19161d52269c2b509a53bb622b86a699a7139402c8cd29db7368c1d58fa68ab3156453c4ed98be2205a40ac6a30d5219b45ce88149daf0ce48b94ecf86aa1fac2d84ecb8b12076274ac47b208d3a3e3778c469ac719a46b142d785aa0b5c03f4e879b462032713c6211c4d39fe3db87bb245538b633587351c59389e311800e8fd723ec47442db85b601fa3c5d0d1114d1c4600c86751c4d1c3e3b6876f001d06860d08ea48b4f20ec55f44459092111443643eb8e6a1cdc390876f0e221db43b4878b0f1e1dac00781a3033a39fc2d3870f1d0e0fac04e821d077a1fac1164e87833a106c743834116413a1e1df8b0f162e2a7c18e833f05821b5c7438313041a2ff436b8bb903d632d2743cb17161e1b5c5e5470f8e1e32741f5470f85a60dba2d3c76b0e6e247c39d876f0eda003c73f819d0356068c3c6878f0f161c442d3870f1d0e0fac64e8ab707d60c74550833f15123b247eb90e915da37fc5834e878e6e1cd43b787110ed21e2c3c7876b0eda003c0d1819d1cfe1c3c1ee809d06de087416983bd0fd51c3e20d83eb06de1eec74745a78ed61da439b891f0e6a1c3c3b7876d001e39fc0d1878f0f161c4474385a707d602741b7821d0f760b4c1de87eb1d1f1f8c78447eb9e120d1465a45a78fd606740d581a30f1e1d5c1df83dd08363a3c7a58e951d9626644c98c0b17da208c41c8ecf0cae229428c85c706822a7458185a721213b3e1a08b0c9d971fac3c6872110720d0454e8381101217247644e9590720d045594e8f833a3272744c2c916ba380a743c19d0f1e41bc20d883906822c5273fc19d035639c602c88aa9cd30b241608ab5073a2a7a728c7190a0e1c7226cc7190e3e136425d45398a7214dc03f4e3d8356003a71ccea306d5385607081870ab536061f383e5001d35fe318800e9adf332c65e4cd386d645640bd806a81b7163c4cb855b1d12036c03f4a6f858229ba4f7ceed1cb1030e28e84670a8a0c1406480c313dd304629d8c10813b094c04e4c978cc238e2632c3e307c2003a601c7b91eb1003630f800c974b19cc23d8b61a1f6186c2be81a921f5265e7eb902093231a8c350820908b201aa4a1c0e50d8717cc2ad4357906e0d5a05ac7c1016914f623385cd16c111e63dd82fa861b0f74007408381060ea419982bd190232740c0830c81b301ac15b91ae81070ea4199808307520ccc06c8c8909ca185c0c08c9c81b300f48118c8881070b5c64b82fb01b209f4041806a856314f429d807e810306ac6bf403d807a1b1c27184e505620ccc040821703f20ee63738c0285630374299855e8103020401e833300fe14c45d280e305f2011c37383b8810300f436384e309b20ccc17e82fb01ba07e403f86730a6210ec15886c30f8501fe03f8080856300f429886c709c60ccc66984d90ce610ec02382b108f246a400748cd915206da363c3331bf6404c4a1403d86661efc3dd82d505ae1b9c01e86c718ae233422b84e31972185c07182f518c9233637387c106660af44c884e50abe038c17a88cc9323315c37386c7182e32e4199861700d6038c0238ddc8107139464440818106020400746c793220bd416a87bb01ca038c06e8671066600f463286c7132d3196271899780d6011c63246c78f7619c43bf87c109b23b6c21d86c7008e08c24c8c6710dce265c5d287bb0efe3f744c84ba586660bf4743805909c6157a4cbc7b90f8214cc2988d8103f200f24c8ce870ed23b6a362d113069d1a6639c85170f3909563388dbd1e121da437382bd1f02376c3d28735123e1cec28a81c50d320a6c36587cf08fe00642198ba504aa003c14f89d317ae011c4c8822e84ab021471d82548d3336f4784876915ba2c8c3738f810e6a2c4436e891f038a0af43d285150e76376c5928671041a08640078e3b156e1b1470a83a700b2060c86489970f721f3c34c871f15f6157c0d08aed02a635bc85a49978ed21b9c7c0891f042e1cec15e8ddb038a1e9428a8219001e38ec36286710d92265c5d24e15857a46a420b90c9077e45a24cbc6711f82265c70a4e3b9ffa0f7420b4e1583423f026dec6710ed21b9c1368da31c3135be6b3883915da17345834d6795d2) (ReplayFast.packedGroup 6 0xd5e16587d4820b1f3c23e857d0aee041c082835688fb1f3c3de8b2d0a7100ee23d847d0f9e00ea837caf50e462bc2833cae70e462b8a832cad70e462b4a831d24b152d4156541872314fd412615d806aa083389c4194fcf8c6e43042ab4fc38b0611f42bb4865837e3e9a265cfad21ea389a222c05509a2132c22288649f071d8c5fb4e058dce3e026ecc1c713a52ea6397886e83b32ea40ec86e5208135167eb856099e7071405b4ba998be07666798aa517522a9c09c8aab0a3a076455780a90dd62ad42e687a919762aa486d8a73008e11bc2b68921181233d491e8a8a97532ea41a08cf383b21bbc8204ba983b21bbc5b3c58f0fd10d0e336807e83b30d0c5b38aa30de207625b3cdd906870d0c55b80a9175218c62c78f6c86872abc09c8aab0c622adc702834314e62adc553902f15461474556865701522ad42e68b671e822aa46a28aa496cf2a2c7a58cf2868704e43188ab7154e2abc1a18fc48c632ab409c8aab154e02a455a85cd04ee2a9422687c50a3a2abc66585450e421c8c4898ab1172623dc5fa876b0bfe20bc2d58fc30932437c318434395562ab41a18ab7154a35145b38aa89a8b180c47a85cd01522ad202ece2b00b91ac63d886b1062d150e0f785431e2d309e61380a91a8a2aca613c0a915662a8c7c185f11daa3a0440689331b420ecc0c187470e0a16446134f8381522acc4998aa315160cb481d8aa7154a01845558ab1033e2abc32f86db05823d7a0cfc277033e1eae3d58f8284ef2ad450f80611405067e0cf8075156d067e39b819f1c0901d603087370ed638642fb8da30bea09dc6fa40058a3a1fbc2d685ab000a052403a84a48c6318bc3188fce9fe73fcc40a504799061d1c6128e4d1fe7205c1028da2970b2e145174d4592662a2c0308aab18ae331c5538aad208e3fcc6a2504793ce2ac26a2c65910822a92613c061155629cc1f98d451516309c5538ed51d020ecc0c18d3d1552436c2918aa5063e40ec5574c2787e635147a58a8b14e60cc40308aab0a3a309c3e587cd155e2aa486d831f1549309e53980cb0a7e3f341df90470bfe18745549217184d411e0308aab0a3a35cc4168aaf0ed63e0c558865f0d0e229c5568c210e8e151c2e4880c9297260c226894a8f57018485345438f561ebc3d98542a0832a8c8178ab703b33b2c55480a9156a018455581d90b1e16545538a731ad22a2c7a582f2a0771f2c6b986e70ee2314c3f28fbd0c3a389c7ee889f1b1619cc80e86cca05f0fcc7e2cba901523f1245fc8bf0425111673a868d0d1607bc2225029831e06544e05027828e301a808c1bf0c9d3c8e01e8f22980f0b24426884910f64174603500d8b22156c7c380d690fb195c43e4f4f8ff641fa79cc6571e9d34ee2b190109a1b1fcc69d40db81ba036a654c2c11e712fae06e900c974b00646864b8f80322faa29bc65f19510e6e030839a8a6714d45c740ed8a6e2e9200dc0610035037629880ec80ff037403f415182a201fa0abc15700fd034e069807e81af035c03f40d581aa01fa0aec15d00fd03b6299807e816702cc03f409f813e01fa00bc01701d9058600b8160821b005c0864015802a0582088c015022140964d98abe9cb318140808e58a0474934575417582fe05d404e4cc38c562c148788a8719862be2810c5cd1a690a7614e8b24a03f2afc80ac51d1575404688f856b19d248da806c5f301b5402e0bf817d0601281e5038a1b00fd3f268318ae4834343a40d04a1f9f92287c55a42db8aaa40bc5d542d985b20b6a041c3a90106203a7fac2c123d525c623785230cbe25c22dac5230b692d360a28b4c9fc30f7c20a4ce18f8e3382082c105203d3f760d5896a93fb1bc4016858f0fd200b41a2833b13f93ece0168f858b1e2f0a59ccd3f0d9927f661791990bba2ce2016cc4d02721f1c6fb8139178a3e14030802d01523ecc7ee8a8d15422a2c5388e7913fa2a4a7eecb771fba2adc5448b2502a613ac57d4fdd9fba2ea4916883b07022aec74b8a749fbb3f7454342218d9608843d24fdd94c62ad48728af910f22b227c2c9bb02713dae23d8a129e673ccc03080a920ed3cd656287f315953cce0548cc09dc72d4c3c2878707ce003a660ccf719822c7212bc36f02b2095a4bbc977163e1fe45834d0d8dde2faa27ec48109fa021c6864e5b8c5e1ddc6094cc18ff22c12637cabb14ea2a3481d8abe97d719bc8204b9ba3f247bc5464a3b834e15e24bdca71237e29ca4b9c49f1fe924fe16188a690fb11bc43e8ce8919317d461248bd87823a22054c6f101511f7657f851d15c91d4e57e851d15c51b06771850e8b27396c57644398e1e1e8a155d0791f06249a13bc27104ee10e2146ced50be225cc73d4225810e02143c442158ce625ea054d201127e1cdc6608f61042a1f1485390051e9608943a788111a4a0a343e390790f92006c31587b511c2235464083ad02fe0dcc0b188c922c218ac0548f6b23f22f3c53a428d8f8e1ee42ad855f0fba164c0238e2f0032491205ec0bd00fd085610a87e119823d8449f87370b12163c31587530c3204e430a840f1a7e31bc0074215927e32046608811075a3d845cd8b770e6e429c3f087e3063a1b04802817f06e6058c11285890b1e02a479988ca8153429c5bb812f1e961c845f5821511923f8445287b5114e21fc47388e111f22dc41a7864322c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87c8608cac87630d7c0ec85890b1e165403083b115de2b7c53d84c715260c846ff8d6e898f16241d8835f0b1e2b7c0308aef159e20645c087c51ade066c0ec84c715e617348f58e8f197911ce2638a1913b2294454991d901960dd477288cb11a62fb447b8c2117f60d3c2a385490b3a168c11c823d1c250ec61af81d905e60efc40c85890b1e2e042ca87c500c20ec4239889511b2248469d80a905923a3c61d8b9b21e231648b0897f003e280c3f68a3914fa18042e690690cc210fc8f0447387620d7c0ec82f3077e163c2ca87c508e62b945408e8f18762a645618b8786ea3a5a239c3b106be076417983bf103216242c78b810b2a1f145c382c91e66249c32f8473150624a44708c3b12fd2e1e1d882f30e6a19ac84c8e2717e925fe21282ef10cf3a3c54643b18b120d7c0ec88190b1e2e042ca806107622b4c5848a7f08de0b24681892112520aac470842512fe2b021d8c5890b1e16541af81d90762219c32b8819170201841648b8717be0aaa433c81917021f1446c89031242253c4338a77084a37dc55c48679da634ec32b846f0db215b42c2906b17c2064c43d84c910ce11bc6818042876302a40ec88191702018456a8aff15ca2a047e487fd089a0b248f083b120f224845efcbf50bfe34ea1d8cae518120aac82681150b923f241d88a98970f24a4470892106be076440c85890b1e2e042ca80610592249c15587fd12fe29f42128abe86bf0bcc1f383e5001e1f147138b8685e70d7c1794bd995322bfc5a9cae51bfe2a023f6cad1151e2b346ff8a7688fb0b245d9447395ae350454144438f6a1e2c47084651b850ede2268723209a306c51742f383b211f41db85950b1e1f1403080a918a60bcc58e8b1316022b5c5738a830b9a110c37587e3063a37fc6b48a9a88872c2c5ee8f5685e7076422182c918a61f142c4858f0b2a11f40ec806115fe0bcc54c80a91f922c5c1db8f3310322e043f68ac306f6316489d88d9189e2394493847310111fb62c78ae500c22bfc56a80a9162e3ccc3e28bdf17d21b5483c8b090fda3c62179c0a905be0b0c1798ac312f730ec12642f3962e2b941798a80888711f41db8f330b12163c2ca84428fbf29f40658ae08887197c355881917021f140308c6b1106229c3da8b531226232c44988f911c223ac18e87df1a76007c2ff88330ef21ddc007818b1da602a40ec8df7188e458463788bd078210945238211041e43c45388a3914fa25ec07f909f1caa17345ec825f088531ae16481d896a71f14635447d876e20642c4858f170216543e28061159e2bbc56f8a7b16a62bcc6bf85cd191e1bac3f1831d06be07646ff8e8f15250d7e1af847c9aff16246b7c0a915f12d4e6f3847d9c4e2d4a091c12303b216242c78adf00c22bbc5678f330b9a35fc23e8cbd089a413448b899910120e046b74d7f824607642ca858914f6163c56f806115de338418e8dff1adf26ec5494c8f88fa35ba091cee30246389a5eecbdd20c930fe291860501f215aa5eec7ff08fa2f44593c0c32135161635d82910d6911f63ff8bdd20de1f2461f8b27189a35fc23e851d0b0911f683180c3191e0e2482a87c91e6611f483c80030b0b419c2c28b8a9aff2f74837858917ba41bc3e48c0497bb1ffc5ee8b27187f030c64787ff00c220ec5a84bdd8a461ffc3f6846f1e6611f483c8c4d20aa340c4908bdd16a235a470b906297bb030c41d8c8e916b18bc6bf47ed88fa1fb2400cfd716f9030e3ff80c317a220e45a88061164e200423e90790e420af45ee83e121ea44c428b85ff0c3a18fc797906f13a6421429188b520a92f7639087ff01862f4441c8b51057a0d345ee906300c22c9c400847d20f2003c0df83e308320c7416090651e821f5c4c189270a4631548374bdd8ffe030c5e8883916a21c8415e8bdd07c20f8c1a6800e97bb0af45eb91cb037e145c87a9153001d1d4e2918b32818718c4626905520ce1ffc23e8139164e14744009079187e1d4c391872f145229845898bdd0186418a5eec47d20ce1ffc09c8b270a3a2014400907900070b040018bce88fb1ffc23e8bd10f8e1b94765877116a2200c402883b191e3e144dd8cbb20ce418c82a82c10642246c5ee4ecb8ffe11f45e890a703b23b2c5a88f331f0a26ec83382af20c62c9c160851d215a415419080cb08ce244c48e888311aa354441d86830ea6323a856c7ff08fa3adc5e850a78ffe11f45e88ecb16a20f448538eb720a9429e3ff847d17a226ec83183811f0a419c37287c71d2e2f765ee906e9d971ffc23e8bd10dca018459387c71f0a26ec765909d20ce418c7a5906f03b217341c08eb706b2415418e891aa13b363c713882c9f871f3c7e1447d88fa426e41f8c8ea11706fc3ca85171c7511f684587ff08fa424e311907ca1171c84373805ea11311ac0808c06a10b2ac43918aac8a07142428185bea0ff186c30f800e9fbf34fc44f86cc9e8336dc7ef47898f3e37bc3c447ed96121c8c5894753a0fe2c2c3f687ff20f2313482a863120ce04e459387531e82418c06584831106244c2334f418c6204e43a987ff164e419c6269055161241e4585872b0fda29644f08a2101873d04837906508de173407d8d030f1624841658c090185420615d8fd680bf34fc02f87d4a0ff26ec126507d87c637a2596c61b0c3e1f5669f800f056a1e7a23ec83916a1) (q (ReplayFast.packedGroup 6 0xfd42e681530a89140e37286c30f521f1c3748fb30da60e6c6898503042e0ac2281c0611f661f1c80786e916be1da41b3850320623a946f584b90ae51b4e36187a90dd21f1c5af889907020b0c297858f0da51ea637286c316be0d2409c852f0b1e155c7628fd48dcb1b0c3d480610dca22641c082c30b1e04e45768eb718be48923d4c6e50d86048c3d44837906e3f723f3cb81124d1ea66048b070b1e16242ca8aed0b9a0e1a391c655124d1b9664286c38dca163c41d889907020b0c39187a915821bac3f4831d177e0ba40f580bf0d851ea63728f8510761c8c56188990fe20e041618657124e163c16f86f1189a38fc5cd8abd05d2148c05f8ee1157d1c8e31886e48d87163c3758f530f6e1ee43618bae8dcb1c8c3728c5f02711c8e372883b157604e444c838105860d6475b831d19b629d2372c83b189e1fc41c087ff0dca1ea480f9025157e2aec40487230fce19a456047239076273450687228f530d041ac86e59076226437287a915c22bf455f925d172a29f23d4c6e510762264161896515762b8c57286eb19761ea453c862b064200bc5df8ae703d638b24b2c51d126e19543f3c3810a3a17343f38899179e313453f47e7989e0e043f888090e4230243758d2d0d411b9662787f107021ffc37289e515ca289457f8fc90fba2024391c7230e5a1cbc21188e511321fc41c082c3126e3c5c32d86831c3609047428faa8dcb20ec3f882c30cae249c3158c35203d1b4e3f3855b063a373a270c6711715108e2708a650d02108c41d8a448847108c52684e10c622992340c12314d9138644c83810586138405f8f0e89c30134024806f00e2012c036868124a2108c5268c4f0fe20e0416184e10e42202441c883f0b9229b46388a451c1e294429189270caa195c32c8a5d14c21b4c37387cb212625ac4df44e18702313c3728a55009a01240378071009601b43409251084629343f882c312ca249c28c852314a2160c707855d0b9213844048b27107229b4598845c92cb195c32c8a5d14c220e441f8a6d148a1dec70246e58b323b2a340cecb0d0220fc52246818d02148c5288423149a160c28c889907020b0c3728f0f017e383c2ae8fd7057620e453688350c3a1f341a6913105c2394c83e8ba68dcb160c3a58c8b1fae071441c864d0c3a29b2340c423149a01c4037806d009a01240258899189e1fc41c082c3124e19543408809107220fc2e48a6d148a0c8c5df82e903d602fc70786e50e6a322c92981c50cbe29743e586df0ee21b24656842b08fe407441b864e8dcb1a8c72686d50fae2fcc83546818e421fc416189270cfa27e4038806f00da01344dc80490096239444c838106462efc0f581d31c9a378c64b802f0e62258c460899d1695108e62787f107020b0c77188090dca299441c8c710a3a1a0452c842314b2147449389f900e201bc036804d137201240258c090dbe378c64b802f0cc63a0c398884d12c9259e017925288471b9453287f10586313c771883918e2147449386550702202439086a1087a108a372cf3314aa14746278ee307021fc4404807100de01b4026804900960b0c0918a6d107629143728de3005e249c32b8a590e621bac4b387a919763ab469a8a508dcb048c536883b148a22643728cbb172a28e2799c8991e653b8e44c85cd14aa3b8c5328f338a7e04e45ca8eb714713c3e19182e89de31a0c7784ee38b9a3b2e41c8c70884730242a288390a3a31c2210c4210845133e26784cd10113ace15a81c7235a106402c909496bf172437885dd027226ec1cd859500c22a840548b25055e2adc1c08fa30de20e6c54483210b122d7a757c33b1d65389650d807e887710ec05e4e21926a1aa270bcf2f001d284e2158a129c271b7c03d4ded8dce01ea6f3c2cf1105370e45b81f49aff035c2ae4d6f803219e46094bf984f6060c0354247957a2fe41234d699fa60abc50f4bb195f22a1c5d881149a172c042e68ae69a0f37b456f4cbd995e02246e54c6398c6366a647c2d90f8507fe0ff806a990b1bac4db4c6f837e38ea00ac1a3002931ae0548b2498271c6438e850709752fe63018abe81eb03e407a8b3a97eb2fe47574be980fe0bf25f0c13d01792f7e4898b9300c52e561c08bce8dc31b847104b8b8ed21c625bac7d30dae2cae12a8b1892ff25fc0ac85c10b8a1414007497f82b62dd247bc7cb1e923f023f6c2ff06061efc64282d6868719bc1a145a38cea1f0a2acc7cd182620bc1f288b4898f20fc54f44739c4e486c00744438ef2389a1d8c721101e0eac743435f854e43ba179c61d0ef21ddc3c8800f0ca2067462a421f8a463e2a097c1bf001d048e09187c51715048e1d889bb043e0d7c7a583b11a160bcc1df88190b12163c5c0859500c2048c32a84431e963ccc0ec8c5f173604bc7c58acf15de2b7c2398af488870ec46858f33103216242c78b810b2a018453e8a7914fe15648f085cd01522a1a091c21f0762342c799835f03b20bcc1df88190b12163c5c085950f8a1dc43728b950d960c74106812314fe341c744412385e61f141d886e50ee21b2c15186c908ca2e5418e80a9043e0d7c7a58d0b1e6607641df88190b12163c5c0859500c2317c6378b2b07d2110c26383751d2e048a263c3bf1e1e3a5c57c4443952639e407d8442843f0ec41af82f30b12338462f913d0cd21b843b881371c4a) (ReplayFast.packedGroup 6 0x2eec34886d51111267658686590cae2c6c58a829b0dce1f541dc803b04fe04441054979838e202c8d648f785be20e4864480b8a2a37bc3d28df11ce1181630e8b3f0f9a33247ae800e89c71f2c253cbb7208106e675f8926814f01843618c4f0fe20e040538721101217240dc84a709c626dc29187930c0a2cea3c9cd830b061e344bc469d933a28b2271c4a70372313c1c087f1014e1c8440485c900c21b0c3ff82c305be0d24271861d1c4e1de41f082b50f261e94405831d0d3a2c0c2918af69017104c82f8ff88d3b1b543d785190e42226463982e9017e157c21e869d0d162bc43a98afc89c7129c0dc8519189e0e043f880a70e4220242e480610d86239444c82c3069244c43608833077e0f8c84885a109c62c0a360d1310d81129e0dc8c4f07021fc405387211012172403088190d861ffc5c08d670c3a20fc8129131094e1b063bb812f1155129e40c81b91b062e020dccc4f07021fc4053872110120b0c1a481b91b061fc416180a7094e249c41f8349189e0e043908809037201843ff86c1204a202c7e487cb0c21202e32f86571a161cd457185cd15f91b063f882c3014e129c493883f06921b0c62783810e4220240dc85c911321b04405872311ee44c441983e309c523de39187ff05be17fc71383e10f260ad43d286d511ee194c20b827509a6164482f806b063a326c3eb89811726157c34e89e99a76447c4dcc65715e123de15681c5191641e23c9ce2707c2137c3cc863b0c7e1e4a405cac30cbe195c100873515811e4e13a806b1936156c391cfff01b91b063f882c3124e19543608e270f963582360c3490586029c62783810fe21c8440481b91a9d138e007851507d20c8c76482e9191602fc2af8ec509c61b02253c34905861b0c62783810fe21c8440481b900c2360c39187930f963ef42534793962a26e458d89270e6a195c58644a7894e18843c244a78f960aae6b0800e852b18ec7e741b98b9201843b587710eee1de43c68e27001e193c0dc8c8b0555029e03086c305860a542538771014e2c544dc89bd00c22c0c3bb851d15d220d41af8c54814f129c3bb8779001e1dc414a80610d860b0c41f80a706be0f8c56189e9137a20d459d40a78f2631540534793894e1ddc3bc800f0ee20a54379806111320e043ff82c3069226f41558b97037e1a9c0f5880b12291a9e3bc8e2719aa1ddc00786a30f261a9a053c83f094e1dc414a80610d862cec47b87770ef2003c0df8e2719aa062c03088190846226462787f107020b0c1918f03170214643ab86f306460ba405f80a7169a16445aa852315a229f436d8d1096ab28644ec8b810f5e164453d8acf0db641644c48b7b0d6a37048468938969b19442ad87910b921a8c5ee8808967726dc2918abc937326e458149e99586407c4de49e5945a27b459d49b7960620fc55f499d907e28324b2c95b11ca1fc451689ed16062c546ca8145028e386c60387290a6d23de579852315fd181641f8af6894f0a5440c86c311321fc41c082c305be0d246c184a70c221ee43e5860515ee2bcc84b89bd05d223dc5c046058c221f2c36180610586181458a89651605181630887cb0f761ee46c1881911320e04161860517020c8c17488f7817e20bc71390f50c6e18ec2ad482f906631941a6851505761024325cfd70c9d18163f882c31bc21bcc030842311ca22641c089bd124e1954333864b13ca28941918bbf05d207ac35186d515aa1f5c4c08b93105e17fc41983bf21222bfc3028601204d20be2b48e8d211215aa308c82f105a0f8471344a780c2184441f8abf157a148c4de8927158619643e58c53094e2b02308c06116062bdc29189bd124e2c5432c87cb18a62c34253c82d0fca06ac44f8fb8852b018436183810586129c100876b1b060a545818af7158e148c47287f10586249c1e086551d36427a14ac76b1b061fc4472899d0932018447e87ff107e2afc55e8523124e195438c8237069e0efc417883320821ee42ff8621052a16ac6e590a50b92155c812420184022c6a253c0610d86108c4728899189e1fc41c082c30692129c47b8bdd160228a44f48b0b0c2220245df85d10ba607c443789b705562cc63738b27a126017a47bc061103223f447288990fe20e0416182df0ed6267424c8b3111ee20bc62a911920822c9c3dc85ff0c4243d418e8dcb0c6e18ec1748557067e2e043ef8bd9124e16ac32b85cd15c52cc61df83e1213e389c11b8f7510592c9e3b5911920820ab426944a78d8622641c084a703d6245459386108fcf19ac5aa461186462c6a253c4a707c60f840078e27069a14543bb82bb0812193c3288fd70c22189c3534611a1ce432c287c42b0a1d129e3ff84a72262446441987770c221f9c3c98cd50d451e4e0df84db00c21e4c3c888650c9e19442a78d7c8fcf335435344a79c9a206444c87f107020b0c30e86211c4e1de487a82b50c6e18ec31f84190f3e0c7436a82e9017e129c35385610caa1f9a253c0610d8623943f88381058610f46e5899d16362c0457a8b1315ae148c2534b278ed629863768f8093f31b0c4f68a2d0846239484f90910476050c5a649b995ee259458a49b78b42390c0e79106933b1c6c38b82370f6e35641a749658a4626f23d4c269205a3bc2361c5030d86163c37889b68da71bc42b9c0c70fd1140e28186e50d8630240918b0715da))) (q (q (ReplayFast.packedGroup 6 0x7bc44c838105d205a405181f10342313c0f58b2315ba1b7415e8a350046044c065804715da1f5c1178981041a2d044848313028203dc1e68afb1b4a09042c181b9101206fc30f808a82d322641c082c305d202b405380390d862c8c068842311ca1fc41a89107077e08dc0e7828b04be37645448f0b01962bb40b481a1038a06fc1df8dd9057a008c0f58add008e08d4117840b079e050457d8da50b0606e4588899719160a020dcc20d146a1b743eb898913022dec5a0890901e206e458c8217043240ac2be41b9927231d20d0ca35004631cc36a8ded0dda1b9c5838b1103422b720b4c89905d2376454480cb15da3c2c05f82bd146a008c6278c73082e05a45838add032e1b5437686e71622068658c86b3192e112c5a24197857a2c8c0f5819702822bea0cbc2bd1016011c1178e0f0b9217cc02c88091f021d5c727819716222ebc726866b0449065e591867d1e722cac5ee4169857a2c8c6f685dd02822bec30985830c99050654480fb146a008c0f58add008e08bc106890911be238447c898d1e1a1f5c5a586dd247d02b605380390d86239444c87f107020b0c78382bd015a0ba467f8167151209141a840ad814e00e43618b2305be432201cc6c3014e3c1c068802303d61b0c21188e5189e30243f883810ffe0b0c16f8349032e20e40e382bd067e274c8d683bf20be427c84881cf04be00e40b48b0d03ea1bb445788b712f208b444f81ab028221cc26781a1015a051c58181b915d217542a541b98bba2df20d0c1c713a60af419f86ed045a25e444f818b113a28b45a581b90295050651681630282050c6458b4b16061aa420e845b0bba428a0b4c8e50d86071c4e983bf212204f419f82bd235a03440f58c4f0fe20e043ff82c305be0d2433e81a103b6058c0b4814307762024581827f17a21a0c6f6892712f208b43cf839f113e0d7c3b490190356473c5f88a4a834323941df909f046e424436180d103d60af43f882c3015a051c4938b030caa196466886571bda2c6c22f8719162a08b444f827f042e0ac40d041db8072034447286c3038e274c1df909f04be073c84880a7145a108c6278c090fe20e04161834903b60bb40c581ab048220242e4864d16fa0e7c1958ae884831cb4120439f8b22162c42342ed838e274c15183f08073034447286c3038e274c1df909f04be073c84880a703d6008c21187f107020b0c1a480bf02ce028c01c8b0d03b60a8c2568b0d145a302480c85910b162ba40968af71a5e146c2ea8635124d076e361833f01a207ac15e8a2d0846313c63987f107020b0c11683b915b21b546f68b1516061acc0a282ed0896090440440398146059c05f81c713a60cfc15e86ed007225e444f822c8373325c6ca8b151c3e2c6a0cbc6c310722a1419088390d862a1444c838105860ba40658f0b1bca28b40ed81b901a2008c21188e5189e1fc46ae83d1213e073c12f839f1012065c43785d9116621342d081f50cb6249a0cbcc4f07021fc416184230d8603440dc81db107222645428de51e160ba40658ae911ca35741e8909f039e097c1cf88090b9202fc15e81eb05be0d2426085d116060f4c45088c50296062c03990291da2065c7798c2b134e343458a821919690f4e2978a2d004622cc42681f5083a19f46e6439f857a28b40f587211f02011c1178e4f031609043968729161a39cc58d42418046214c43787a91146213449385290295076e41c86d501a2008c361842311ca313c63987f107020b0c5168ded16061bb43738b0d15b22c540f881ef192e195c493844b1c86386c462886f0482174c68f41b98d86313c3f8838109d206e441c81db10120e7c6f68b02873f1b0c51680d10046108c47287f107020b0c2e985d105da0d44883825f1c390bb63618a2d01a21fc416185a1028e1bb43738b0d162a07c48ba41db8a2a06e441c86c3145a13a4043880303b62c0c1cf814305da1cb43768b0c873f0344011842311fa23943f8838105860d44883881f07aa0f4c0e787810b590bb606882690e421b0c5168023084638744fc8b1b0e1e098e15e87a283b71c84709807b0efa2f720dcc8390d86145404380d10846239462787f107020b0c6ae83d1027a427c0e7825f03720af465087a70f4a1c843b68d3f10122c6c2e485c312c906e615e8df081a3029c36188990702245447b80d106422a12068c0a70d863c1c0e380d105861fc41c08899122a0bb405f88f7164628b4010831d0846239462782bd0dda274c4bc83bf213e42440b380a30072065c44f82a7194a3834116879f163607ec3908239047a20240dc8ae901ba406a0dcc0210baa15040dc886e807308dc0e389d3145a313c604818b034e406456c85910b162ba457b851b124e0c1432a81db04c621343308de1162a2c6c3b4803884c72284437814b04c6173440440d1814e1b0c16187f10702226448a82ed017e23dc5918a2d1e0e008418e842311ca302463982df06922c346ae832102ce028c54282bd038e10642dd80d10316069c80c85910b162ba40968af70a3634bc4938f170b9a196c70840d1950a071c15e8419235a2c3405f8197113e0a9c06886590cae267458d8b1520320a6c37387d50772162c23f8019077903465428ad9161a02fc01088890a7e16440688887073e1b54346844b17510e7e116879f077a016400c839e91132b645868ae9025a) (ReplayFast.packedGroup 6 0x12c36d87d713062624604890508ce475405f87cd0c0a435c239914724a50256376808f148a20f441f8a6d14d21d1c7b382971d0e40ec6eb821c811f023c526809518e214745368a4908a2296417981ed03b601c4037806d009a0124025847314820b240cb8a45044a20fc51e8a6906ea40ec04980751bc6259c4784197857a331c6078a69147a37fc51c8121838e0cfc6ec91af09a6202c79640959492023c526845114b220f441c8a45198e29a2047c2f3060e023c536883d0656291415e8c82811f0c1c52481ed011e1b6c52e87711f71023e1838a4903da076c047809502420f0c0cb412194a236942c181a1024217c453443079492012c026806d00de01c402492510dba07b40ed830714d220e45368c7108e61fbc52082c9095a1d4c5288583034112b632a8657026e29720d0c1ed107229b441f8a450e4629240ed861d0aee11940d041218242156a183ca4900960134036806f00e2012492886dd03b60c1c2f88f6714aa3fc452092530f560b2432c875314a234f409084ac8847145c6b842f39492012c026806d00de01c402486ed24a2114452686e71bc6195c3e9807b14aa1b540f681db084629a441f88390fde291453682bd08e62904164875314a21874302858305e620bc6118cb90f261e5c78290b91f5a40f2211ca4900960134036806f00e20124376925108a2293421184ad94da20f462b8a44884701b4037804b00e2012402686e71bc61bb492886570fa601ec52a86d5149207b40ed8fcd12663d642398c65147a29047a58a45095a1ff41ba8f5f14a2024c5268da50b06108a340ce0d100118d628a800e89c317bc77e43c388ca11bc1e18a5c88e742746c7877708e507b60f684e10b5b01b4037804b00e201240268de3148229242d68a450c6a29443e68a6d0fee20e453489e7198e32ac62b893324a241e452a8a4d108228f231ac06d00de012c0388049009a12b46f145ad907a29b43e684ad14a115ce3a68c2489c301c4037806d009a012402587cb14da20f441c8a4514d2331c62b9251149a114452441ed8ae607b452283df09c115f64128cd30d8113862708a6c8ae707b452284c5898a29a4524807100de01b40268049009620e45368c531bb21f346f18a3914a21b6c048889720d507b641f81ec89c320e40f6cf6714d105460a8806a8123076c047809103d9133e3dc8591203603844cb44c58f760e641d08cd31021108e16188f311e2233c21182e914d202fc73d44ad83b61b6c23781a088bf260c903445183b6023c04a844d0dba34643eb44398dba1f5a1c4c39b07110ea61d489531939076e18e832306520c9c51e8a39148a071c15e8dd9018e404c1d48a6903b60fd628b84d307c6389c007864f09ca454a1e9c6ed19050e6e53581f901b90e260718a6b0406406a1aeca5123aa11bc6068900868b1dc4308432b907a20e45228a6905db17c43a39034848b02a4534424190761a02118c0a914c9089641f893314d107b607d811c83b720e453641d38e6a13820dcc2711b45024e049809107820ff20d0c08f012a065e5e9849482e72c9485f8efe82d3157c21e845082830b5c36340db837e191421c40c7866a46b2056c3331925022e04580a9164a02b4377814115da2b742b992010b122a2457d80c71b6a338473f8b1902722a842378b070196340c5b58466818f022c3779201151202b42b9858915f603ec0548b2515da2b7418e833b06822a8456582c10712121a045c0ad15da054c04586e901b60c7419d8345018e0d045508a890b122b2c1608afb02e60e2463540db81161ba406d87e282830fd45c085890735022e0458afb0b121b4a045c0ad02720fd45838b111632195c56e86d901b6054c576846f015231343788d99164a35a4544804715421734045811506ba244c0f58bbd18f208c206dc6f116221f1c58c80ad0f922e0457d8eaf15da313432b8add0db211bc544804723d9034635086a308b207ec1028beb00d502b62c786d281170d144c38a8880ab07ec10280da8073322c3a591288047029c3618f07014e00e43618b2305be43240538039057a1b0c59180d103d622641c082c305d202fc56e808b16221bb40a08a89008e032c1178aed00463b8458380551962156c07d852301ba0c7c10b8b1880ab1bb415e8fd70be61d2c5d78f81052e37bc7268f008047029c01c808b162222641c082c305d2050454480cb15da03440f587f1189e1b0c59180470dda0af4117820d15ba05a405680230846256c2c18afb01f62424470898d20b22c6412a8e4d163e1c84404805503da074c0e789270e161684262405581a207ac053803901162c4437682bd07021fc462786c31646226416182e90282011c1178a8915ba08340658aed0b062bec07d890911c2263482c8b19043219a45d781c502d204f4656854f017e0624405800f03163934390880904aa2c7c46f88f91e1a028c0568a350046108c4728197180e01544e785a11e9d0506053803901162c44376838101a207ac44c82c305d22b7405f82bd015a008c21188e51812071c19f8dd912f208b41df889f213e069c0e7825f026a07d42c8858b116e2bb45c0830510e5022e053803907021fc406881eb0d862c8c44c82c305d22b740b480a3057a02b421181f103de1b740d0808b15120cfc6ec822d077e08345e5831281170b0c3f884230d86029c0688039015a)) (q (ReplayFast.packedGroup 6 0x28543e48035006200cc3f187e1063a16345008e8f140a0b0491941e780f2286404d87c903ce195c6c88a2083cf09048c881e71442255c4708955120e026c03c8a19006200dc119831d13ed09068c881e71442255448380791432026c0188037140a0cec119ca11189639dc50a41e780f2286404d87c903ce3a3c50241e792ae238403c8a1901361f244fb831d1b69026e5168079143200d401b81e7146a0914500809b0c0a28a432f832b067e08cc46e8b7b04821aea119c079143200d401989f7062e2814164823314110cae18e807914321814514865f00c228743fc86ab0646281411983a9024e28245088a3114422f746db82c91e32464450a894f050a31cc21e87408137283451680791432079c51a87cd006a00cc01b861d08e628241e0809b0d3a23745188b7b0655091603c8a19145a079c51a8c55077e00cc51681e7146a0ca401a831911ba2dec122807914321f3401b861d0d3a28c4195c82d00ea1d5c514865f0d7d091603c8a1903ce28d43e6824506560d7683d88b4865701e450c81e7146a1f3441842f38c5e3712122c0791432079c51a87cd1b1a3192119c7cd07260b4c79d88ed1169079e1198a0106520bcc51086ed05e6288401a8037048a079a179c035006e1b5c63a824592ae238417942338466090412241e798ce28a439e81e6848b00d4019824511ba3e8450482f3063a0c8c1938a05141a0c1e1c98c4085e700cc01a8839121228c44998a04848b00d401b8b7b18ce31d435e8a2914421d5c39a904e846714445088233006a00cc46e8fa1141220e47b38a3084671b6c0188037120a1252093c20706660af43768f79046a08b4112905b239e011c0938c86844b0ccc3768207057a08d47bc83a7175e19b482280d5008d07b64c08b4113ed01ee0f58cea80f301e450e8523006600dc0f682250ae224a44708233146a1f1403d87e3063a311c4fb8a0483db28b412081ec846707b41198a2d04831b6c5084233806e00d403c8a1d0a4600cc3018571124a2dec6338a2900f6091435f8657048208cc5104245806e00d403c8a1d0a4600cc3018571124a2dec6338a2903da01ec3ab8245052f288436c8a10848b19ac39a92270f3a14546e58716848300dc01a8079143a148c01986030ae224945bd8c67145224a4470807b0f62195c51087351076283465d8a01062e0c7419087e313a22812119c73d146108c63a3874d1a4a1c120f6ca1100f22874291807b006200cc01b8ced23e6249432f8657120a28a4510896d0925079e41c8a3080f301e45168061146a079c518883d195628320f3c079145a01840edc839146901e603d86ab027230bc05f85dd0a5e02a45b38a31063a076c8998cbb140a28344fb8c4300f1076e09c8b67063a30bc05f8035006200cc01b8a011102046c3d98ce7112501ee01a80370daa01ec51681ed1442195c63a894f12aa31cc47c81e7142a076c50e8d53233108963018123011507b603d86eb1459079e2b1802880f71aac3e9807b143a076e29186d5006a00cc01b8c2d0cae1bb451041cd8cde19b46bf41a187c21ee481f419794061ff4582414d84a6092c0ab814d095e01aa048c19701221cdc40787690e6e19c438b8b911849065e0548b0d0dda1cf2048c0a90e6e2b644078095057a024204ac5171849024602480a907322acc6128cab011e1ff42fd8ae90a3a1cdc5e08a9d058613041b98b150db2113432b86f313da28b404887a316461d5c49b88830f6a253c4a088eb1f061ad435b868f08d207340f88e1b13863a641a84091875630941cc87370ed643d45c881e680e33a0c07f8bde80df20f428d853f01f60c9469b89eb1e8e248449489230f5a0b0416582cd205e302447e88e1134e15143148319104600d40378071011e0abc4998a9c811f02a45814071852200d42d584f30986107c4268849121a22ec2528759042501be41e8b2122720abc4dd8b05162e16ac3b187590986107c703406d846608d410b8fe4809b20ec53a8abd15762afc8128d3480971a942158bac8093023c5328245011e29941208a451eda0af4378834100da01bc0258071009201340488de3024648045b3858914da28e45248047149a04e4528823514aa3e4423785cd0c0629646a18207019628f2048c08f14ca1f1c3748c47012229a4120897b14890246118808f80e201bc036804d0092012c0489251011e1b7452440938f9611ca047c04b009a01b4037807100920244928808f041a076c04a8a45107e29a45248451149a3b547b383731482318c0494095832e29b404a808f03420a8c1f18e27001e35cc3bb85ad105906860cb8a6d1492012c026806d00de01c4024809124a2023c1068c5318aa378c32b835c832f0254520808f041a076c5e58cee812b012c026806d00de01c4024809124a20254536883914d2292462b8451149902561ef84c508e5024604a8197149a1bb404782bd19060bb40d08a6d01220d347c082971c9e1dc41f1821d03ba1a9a048c1a114da065c52687230dda0af4641808f041a076c3a580391fae28e43c98a51012203ec4498b4112120c648e68a3c8343065c52686ed057a320c19541978dda14fc04a82bd1906065c41c8a690e8e30947f94197812a0af4376808f14da065c52e82190ee2424c31a87a4832f02545368a49198e29a4638851d0dda0af464181db00e201bc036804d0092) (ReplayFast.packedGroup 6 0x18ac3e2808b10f60cec1e183cb14f2341c5e38f4710760b040ec8aeb02622a421e5c7c501161f2400d80550c560f2c53e8a7f14ee1fd4301846f11ea268c41d85c914e2401454343cb8f8a022c1e587c90036015422882df19ba02a466144518f92006c31587c5011601bc57e8a950cae21e40ec8131063320ec582406f864a03ec1e587f50c06018c4f589211252248c41d87b1059631cc60488e1134e01bc31483191046172c2e786ad08a20ea40548ada88a302a458743a9889a2eec1d4868a878718ac12389cd157e2ae455d8ac1124224943fa860308de113432b86d910fa31cc604890511ea268c345868f041e37542e783a984d2214a19dc87b189a1f2400d80550c561f1404587bb0f6e48ac19d8247157e29d455d8a8d1242180c69a82c1005e28cc2e49025158a0dcc74f433b8f6e1eec9158c4d00aa006c3e2808b0f920f2c054883b19850346261849280ab313431883c307520cec3758b67063a02a42c7801b0f8a022c3e487c70f761ee43db804701a21cd464585f30ab601540c1817d0ca6193428a87990bfe18cc1178dd3041a07645bb8b73193e236446f86e511f22a4c54a805b151d0f0e3e280a90b1e022c3e3845087530cec2c787b90f6e250c1e1433b87521bc419d8b6690f702a43e2808b0f9248b21d4cc4d01521f142c7808b0f8e0ea4228cb1710763db456143a98b1e3db42c7888101521f14045920d17360ea47eb85c901521f1400d8fd301161f1c3dd845110f62a3453a86030a460b047c588a5077e2ddc4978d5b1e551146054845101f62e32228c3cb08a1220605487c501161f247b6922c875302a43e2801b1fa6163c04587c90f8e0ea44408f6d1579220662687c70f921f14045801b01523f4c2c787b90ab602fc1d4887b0a463a8c3188ac3151a2b045cd8a750582195c07d87b505821f1404587bb11aa238417483151c520dcc1df836b03b121ee2c7801b1eda2afa1d4c0a924520f2c05483a908a320ec58b8b0f160a2a7c32b852305822d7435c43a9815203ec41d8c4d150d006e22887c90f8e0ea400d89fc809301244f2444580923a4a014c0290092111207ac029009203d243bc0290092301a439c049005225ca1bbc04906ed21c602480291a4d21be01480491271109e0148049084d21b601480491d75215602480291e9d214e02489f290a300a40249086909f00a4024893c909b01240148b46905701244154849809241a2423c0291a4120960248e40901700a44c245db8092176a3f8c049005223fa307c0490052183a264c049005213223edc049005247223eac049005241723d4c0290092386a3c3c0291e7d1e0601480491d9904fe0248029027d1df60248fee8ec700a47214705805201244f146d3809200a479046c380921f6a35ec0291c891ace02480291b4d1a960148e748d3b00a40248e988bb301242ec468380520124705463580522142003c029000d18be014884e8c0b00a442445fb809200a471945ad8052012471a458d80522132279c0291695137e0148049166d1316014804910f5130e024802910ed1306014804910a912be014804910e101de014804900ed12b6024887280af012402b44a5809221ba24ac04910d9124e0248cfa82ef00a40248cd6816701245bc401b8f921f1c00d8c2f2332163c6229051016605dc64540b382ee1ee47c389971bae02ca228c7c90f8e006c3db84510e6a311406844518f921f1c00d858f189a1bc45b3833b1e35107e4a8892323a6377c53f43c38dd6322c4c843b388de350a1d4c5dd00350cae4968b0f15d6298c521868e852f355426b8d6e84ef148c7b242459fae383a120c2c9156508ce38f850509b1065e0cb8276837706ec083813483db396c0f641e7979204d20edc3931fc1026e57c885d15d501e600c8fd0806b2bac41c8aec80671c8424c871a805300cc506802900f228940f38035007a281201ac079144a026c51682330066283401a8a3113ee23640118a0921fa076a119c09b064628b20f3c079144a1b9c0f341eda262003a0f3c035146200cc506809b145a01e4512805f2126076a01ac033141a315c0144033813628b41f98079144a20f451a8031812640ea004c5911d0217c476a8a570aae385400483b28053026c5168029146a00cc50a809b145a00d45008029146a01e4512883914622844194803714421b745e98030806f0af43739046806b00a451a809b145a01e45128839107a28c450682bd235e30943a684228063026c5168031006e079a019c83d141900a650880330052286403c8a250f96026c51687710dba28845db88b5105900ce04d8a2d0066281419181ed0fad00ce50a8029143200cc0308a1d0a3a01e451287cb013628b40188037142200d42a28919120a124c36a86dd144219a41038771009642da019c061143a01e451285c90b9a28c430e8c55101a1e1c59e9149001e137c0ce864e8053018450e8a15013628b42b18029124230240198327064628345028a11006a34bc2e485cd191228c201ac079144a10f42268c17144100ce2b180291252238403c8a25006a00cc4ed831883cf1b7473b409b813601e47c28a248137026c6268a008137026c18e807906b2289204dc1e71432285403c8a250136146c01880330196046c4498b931da5079e03c8bc51449026e4dd8a0480f3079c14b80791432026c0f386d51c7e)))) (q (q (ReplayFast.packedGroup 6 0x9ec54c86a70586030c83c895886830f7c8208777001e06fc845864f1fae17bc19ec2bb1c750bbe0308aff0a46048c58a832f067a2c5c011889511b224844c18ad5065e1f5c17780fb1a060f3408ec48902390cf60918b1500c22bfc7f885f11ece331456a8efb0f560b043c98f4120f20abe3a98af2849b0b0414740df81be03545d742478936172c2d54221867e37ca09cd2091b4502a615e91ae809b1bb415e84371f0100164498004805b14ac0594005800a2aec09183c2800b048c045883b01522ae40028ac1089a0134562865917ba1ffc29f8d69005a2224626901f204a2a347318919122e2dc44cc869110120b8c8f040a9800a22241264005800a3644091808b107622040028f530b2a29d43ff8ab9245a04e44dd8a8d01961bac3f1831d0a3614fc16080fb0152121c5c9911b055e088209cc53f000a04e4561808f204a11bc3018d430196219a02eca9b01962a0a026c04d0dd6013439a853f00ba023c2e6866b0246022c41d80050fc21a842ca8589087a41344898b930443048c04580051876091a0e8c33d1e290136091808b10761ffc29f800511120d0433886e924020d6462f87e1151a16243b483670442103c320901d03a201321a0c8890246022c41d87ff0a7e35a409c808f0a3a173434e8341151a2ae45608ff515851a764448123011620ec3ff824d0de22ae45608ac30fd23e442c4922c8143028418a4533924e248469d44639e9222d21a5ca8f019629da02ec1390cd20abc39a805d21961b8208dc31513f6046a168c7f70e0e1c2424f84a1093608ec11e823905a2220c489834b092a173c6bd434b8fee1a7426f86091f2d0b463fb82d106961814411860909bd113e250849b04720cea054c913119638c2037c0a900dd0c962c688c482af055c1b5429d889e172c697406f80de1ba4491890f053a224c5758a4302462c940028589124a2c1401682af0a6619c40ec87c3064a317c564432585922a1c57c80fb21ca2bac5218325148e27ac46c88df0bfe302447c9073221a340c231917f05ad24965438af901f6224c0918b25000a018c4908c0918924432037c923121e224c0028b170272162457c8df700dd248e2ca890f989a0a744498aeb14862a1c5e1890f153e0014602490f91262bac06582c1121d01be4498aeb0246023c28e8ac915b62a1c592829d1486158c2378603176201ba487c123112635a4575829d161e2c5c09c8657011e1474775458f8f02124a14ec58f120e048c14e890f1d6e2a1c4dd8a9f15d6241c5648ee715f2248c1578b8703b1248e4878eb713763b9c0918cc31649243e4838123164a3b9c002829d1ea6163c2ca8139008e48f46614907800a37da47fcb7b08ca31f2461c8c309bd23de06280cd067522fe31a88be91eb1e2c4a7830918e923ce84686c2919b0f8c87f48bb9306260464b8b41109121f619a8d1c88ef11dc6d9476f957220f456e41cd8f7a073210ec0dd0ab5078e10e81e30ede1c623e9cfd31982427443e85a783ca410218cc7a30a2a145c637800e811f1f4c04788bb15fe224c091808b160a2b8418c89bb189a2a5453e85a70b122bbc1268cdd157d169e091808b0b4e2c1245dc12301162c1445d8aef0b12169e7b685a691772b444498ae10246022c58283191f222bf2449c0051ac922260028d988633222455f81230116224c18c489789e61142449c7d3011d22263e98b031103001461d487d8ffe3f4c50187ef07be00144db487b898225ba0b5c2d31d6104c63d987ad177a2e4c098411d82360474261816b119921e63a6881690e708ec11c88728b47021c04284810032087202ec73500b90b5616a85a290c30ce47ec485380fe156a3ecc23d0f510e6e3e0839a8f93038c19c82070fd91c463dc871101b91ab622c86ac8b1f00142c78f528e23085c38847c781ca0d0c8dd806a8f8b03c471446ef8cf21c72372c58315f10356336866f01a91ab63a486a88c6307e4056462f9ef60562314cb1b06462a6a281c2b102ba1712280c24111051146395872909250f2e5e4857a866f26045c9898916f604c67e5856c80e31eec4e8820719164384805864e80ab2bfc6748ad080373164579400793722bca002c0a907960cdc09887c90036015431587c50116001456f8d0715d62a442d28acd03b211bc2818860800b0f2c19b81310f92006c02a862b0f8e00145778a9506822b44237824d174a1bbc65d804714fa47d468181eb12422264537400587960cdc3e281310f92022c3db800515262a7c54786030b9a11bc7b684ed11ea2fd43ec8595124a2a5c21e804716f61a8439a8a9b187a08346334005866e04c402a87c90f8e001457c8341049a2e943778cbb008e29ec8fa80cb03d6119c60c8a6e800b1f14045800515b6173469a8c4d14ed00163e2808b0c060b041e5833700363f4c09887c900aa18ac3db846f09da268c7a18d851242197c3318899000a2c3c58e87350dde1a8c65d81eb20450016604862911fa180c2e6802308ce0c1403880cd000e18bc48788a300090f2e19b87c50036015404587c90f8e2bcc57f8ae51f922a6469a8d28866f04c47b681310f8e1f642ca8047066e0af461e823503ba473c10e850123950f0e41d808a867713cc24941318f92006c02a862b0f8a022c3e38c4d06762bcc79b8ae515862a044f58f471b0e076409891fe867731343e4801b00aa) (q (ReplayFast.packedGroup 6 0x4102131c08f16061b74568414d82722c140638a95011e2c0c0a6851715a23ff45558023130609d436e826315f909d63ee808f0fae2c0a131c139160a2b4404a808f16061b6c57f883909c62c1a0a6c37302722c143ee8095011e2c0c0638a95029a1c841318afd19160e5c5558023130620e43eb8b070daa0edc3d2426382722c141a087dd012a023c58180c7152a27746ec82bd14fa1e9456886d50dce1f5c57f89830cae31cc6278899147e112c678880903e217640a8c2c11bc9053609c8b05012a023c58187a3056a41040fe4139812a0534131813902a218fc3cc84168273098c04a8139102e32040e28c5a84c7309428b874d04c505360a68c250bea145c3a6864f081a1e8a0a6c14d02a232043cc88d682a3145c7d290350f363dca0a6c139102e3b2464040d984a2092c0a6800f09563efc0a84095811e2c0c0638a9506460252053c5f71b4617d41d580d8812b023c58180a7160e1df40538b07057a0efc0478b03012a1e8c3d281390e6e320436a8b0112ee3b242ff87d713021b9c60590cd15fd025604a8c57018e2a540478b03015209d2186c3db0619029e15e83df07c60f847138aab001e029c28a834d0f4a04e44be8810814f023c58180c7152a2c1405389830a2a35ac3d247e19c4e06ac83f8633160e023c58185bb1ece1df641c8b0483fb20e458340c7811e2c0c3f08839160e1fa40478b030fc220e458380c70ef21ddc63281fd001d031e0478b030fc220e458387dd106e1df440a88e1131a0af40478b030fc21f7406387d68efb023c58187e110722c1c41b83e3100e1f7415e80c70f461c845e586ab011e2c0c3f08839160e049c57e865715a20f7c55582c918ca13a41f08e2707c6201c1df83410fba277418a80f110a62bbc8a0883514fa2b8407b844d0efa3b72429c84908de149419bc3370fad20de0478b030fc220e458387dd1066410461185ff056a2bbc063883714fa1f5c4c08b9323a62b4241bc335038e134a40ac3bf07be380c55548078a2a145c007901322620f8415a912e8fd30d1457f4413857a0ccc20947e38e5a1252063c6d50f4a376c80980c7008e0bea1a2c7cb06891f864998b0485f303746308694843b07e417c821c86c7071c2c884e106c51f763ca831d011e2c0c41c89b7160e0ca453e81c71bb20af464e87d387ea404a3caca95011e0c8c581479388122c1a3c1c08f160620fc7b38b0487930f2426f46f191c60b2c18946eb8b0618748a5883486830d0450146e995fa018458846e19242302444c8cf50d3b201c5e74405842e07ec34e8405045d1abe41b882c8d4b34fc7dc41a18666068234ec1fb0dc63e7234ac0dd10a5192e3348f230f9240220cec2bd082632747c0819d1a7d17ee36d8d5e8b2b195c3a945898f963ee22b9c6050d4a14fe220868a881f1fe420744378ffa27b454e8381101226644c988a517da14a42958351213e051411e887680671ff43da88a7114a23ac47d8999069e16ac40482370065106636f8836881f22942fd44098f9a396c6c7800f116a486a203cae90a3a00ba200c8091e0e01846b343c384220f1c18943418ffe3f4c67b876b0fa5009e01384a485f7145428b91cb202632740ce81c5113e1aba13aca7d065e1f7c5708ad10a2e309413a90350b920d0416082fb13050d0619787d720b21b7457f803715f90bee5688ae1181222647308d5115fa07ac376881484eb1c8439b874716022bf436e86590d2a1f5a0f2ca8515662ba45818a9d064237fa0d0c2071359035606a904482471e0c45a40c3855e0edc20b857300c22bfc15783b7082e01641e1877918462bcc29191310bfe068420c831d04ea1c840918b15162e100417d80c312ea247c0f28c9b074e0d045578a992036008c490911e88032c5c20c831d082e01646458c9b072e0e9c5578a990046260c3eb86d50f4a18ec2ad8dd917b10f0e71388ab20810ede15a878f20810d0643588fd189e2bfc58b87ef15ca3f2442e8ef9101202fc09e83730311030e5898b17055e01845848cb905f6030c54081c704ea01ac77e85910b162b545728fc9076d030e0918b15055e030c0308aff18aa2bcc2918c370aa10bee5848123162a1b7456a42af82462c540308aff07be0f841f18341155e003c0e381c508121ff43bb851505922a048a987a50652322c48f86d520f20bec15787dd16650abe0918b1500c22bfc3c982ae85f70d040e283e107c6003c28a840922a6320458b81230eee1e9436a8b15038e2a0419482ef080e100c1ef8aaf1e0a0bec54c83a5804621aa1a0c3df155e0b241f083e3001e14543bb806115fe1ff471383bf02462c54327865106b20d047eb85f30b22160c77a8c8b123e2a0457990790652087a1acc3e107c6003c200805922a50d061f083e3001e1ddc28a8e270c9e04e458b83df155e048c58a8061193a0af48d78a9906462f62177c7bb0c21030e2ff9131024641043bb800f037e030c1a0908b18aa19446ec8596818717fc89890410eee003c0df83f3162e018455780c3057a3e9c20c831d05de145c80988cd17b10bbe030913120821ddc00781bf0c9e35f4199905e818741043bb800f037e17fc061841705761e5432540c3a0821ddc00781bf0316018457f85ff01862df4326864f1502160c28b8af3202618041778a9881870dcc2ff911916261d5c58b806115fe17247eb8059074a) (ReplayFast.packedGroup 6 0x1f9a00ac2c705ed004e0098cc100c241da009c0131fa61dac00a401d85b2055a00ac0131fa6065c04a801d002a19dc063401580263f4c0cb8095002a0b6409d8e26802b004c0cb8015003a034c3db909d1fa5034e38c80d90e2d02560098fd30c4e004c7e98833000a007438c8013032e005438b80d904a201443f78fd302ea2c3c59083bf07ce0f7c1b0800f159212d42558327012a08cc3dc87cd0f962be458b86d717961eb418a8b6f01e2034c5434233802620b47e94175802600743358717032e1c641288fd302ea0f9c00784fb209d034e06980bc82eb004c7e9883300263f4c0cb801d0cd6031e38c82511c4d007639a8005002601443f78b0f0e422c844f881971fa6102457c909d0f962c5c00e8ac9064e02941df83e507ce003c2748adb0dae1eb43eb8983130231cc5a08fe90882212200ec01d123d02962d38472803b0f7c1cb8340802b004c0cb801904a619e45d5823309b213ec00a809d052e46945ad40158026065c6fe8bab0032094c33c84d9046613ec0098197002a05ec0ba864e8027018450f801302b6007416c815d04a619e4063871f1b5a02945ab84b7061a0fba063c061143e004c0ad870e803b018450f801302b6055425c853b003a16fc387867723562da200ec061143e004c0aa85b7123e0072009c061143e031c16d8c110972004a16dc0c70a7612e487485c4818f018450f82d9018e0dbc04e824b056243a44bf40c7800a018450f80c71e123ff42588bab0bbe140a063c00500c2287c16c80c7096e1c541b8830d1e11031e0308a1f018e171c2e182b104a61bbc02c809c818f018450f82d9018e0b6c8748502818f092c795836f054e09fc38e87bd018e171a009d1ab0a1a19dc12590f704fe0db47a882a70025100e3fa85b287ff1de400743e3800a27b45598b1b028e050c17b43b785922d74523414b88c6052a1d5c3cf01650016483800486bb018402842f585ea3892137c70910e61c1a11fc02311b1077e0ef826e80df230c11f4005800a01ba1a3c4e50bcd0cee2918fb50ad50a5e1298059052d0cb61618145114a470a0ecc1d91565022e0458b2285ef128424d833a85e30cb4178428185720a02052c67914a5028605280a08533146442f862a85070d0c34d82f684eb19d477442318f9635cc20c8c5283fb19b477641ed8d6215b20bfc2c70b1901ee03d86a2829b26045a089830582268449380f11361052e7a487cb0f0a3cc2053c39305a60ccc17e408f8f9a0d743e68f5b03d901566578e4c80a301441418a9480a3023c5818051157e0c9c053805513ba20fc41e8b05160e35cc57f8f67155601d458087ab0cbe052c02a8d7315fe023c5818051157e0c9c3eb86db15a1052e1e083750582260c4c0889911ca2d044988d1b1b360ba40058351018a06340a589271142147c2c640a780a2023c13a8ae11daa3a0466285f1011e029c02a80511df632044be823102fe16443278047068e1e6404640a795c2014455f808f160620fc2fc8b048057130c01584c8812f22c40fa405583fa014455f808f16060c9c56880550fae1b6c57f878320750156047805113022e4c13a814d15de2b4404b85ff00a2314c57f805523a6029c53e4283811e01441f1414d80a22afc0478b030c3a0532053c519001218aa04bcad1011e2c0c05387e103fa187457783ab15fa0f9455582c900a22afc193829905060efc2ff89dd0dba1f5c4c18989130231cc4828b7b16822e4c6cd8425148e3ad408080ff076e1b9c57f80551bbe11bc424820f108e13bc04b43e3926609d21dbceb50f3e1e9439085110de213cc2c68863098a11ac74e43ab811e014414c86ed0f3e1d1c13ac9b7160907f60478b0300a22afc0a6c83d160d029e0538443160d029e0288abf011e20f45814095a32a304a028c09500a204e40538b0482731e343c7874d190230942fb81c5082e193c15380c78356143400740a7812a01443c7808f160620e458387790eee389c00786c100b22192028cad10272053458283ab15fa09d457f8657011e2c0c36e80950eae031c54a80a7102e0dcc1cc8aab03fa0b0c6ec8a7d20b2260c4c4889916f60ba402880bf0fbe34f457741fd827205345828afd04ea2bfc0538817073240d415e8095054e07f40af83ff07ea43aa053c0c7152a023c58185c90be2029c5708b4914f907f604a82a70272053458283ab15fa031c54a81bf08061c3c007881716021ddc4bb81fc8757031c3ca4275818e2a540478b03064602543b48b010ee225dc09c814d160a2bf40638a9503fa108c81a41fd811e2c0c36e89dd0b9217c46d18ae104b611343eb898318e630242a18d0f0fb5057e6d79034829b023c5818afd0dba07f404a87710ed62bfc0af8b00827302540478b03029a1b6c57f8771006e04e20a6c14d198e2c12131c2bd07a509267148ed101e602ca0a6c14d160202540478b0302be2bfc3b881fc82bf1f740478b030fae02543ab808f1606031c54a89831312008c5bd8aab1abe2bbc41c8792829b02540478b0317061dac09cc1fd1609025604a814d009a053409c8b05012a031c54a808f16062bf41318ad104ea260c639802315560eac5808bdd0cb233c441c8ae1057a2c1c391841705de20cc8208b65049218fc31e863902be43d21d5cafd018e2a5404a8139160a098c13a8983011e2c0c0a68023155607f41a0c8332336))) (q (q (ReplayFast.packedGroup 6 0x1b9c0ce41318f6204c22f0c51d149d177e371864a81eb1fe407a45038c36140a2eec0650e7d16662cc86328b8b16642fe41618b32058225dc599097512fe2cc84be80a3171402845c18b8201422ecd10900a105760ae8050896712cc02845c78bca01422e1c5e900a116fe2f680508b7316e4028414f829e01420aac15500a1056e0ad80508b7b17ac02845b78c3201422dac61500a1169e30980508b2f178c02845958bc201422c4c5df00a115d62ee8050896f12dc02845358c4a0142254c4a900a112e625c8050896312c402842b185620142297c53500a11336297805082af1ec40ab4029899a00a22b5c2c310a9049636c81248a771fec43b426f8ff209ba195c67d065514de4268f12833b0ccc0ce44ff998e1a9a04dc09b044d0a5627f82948a631fdc438442b88561d42287c745044d0a663e78e94848f1bb481c406180c20a6207ac51d048d008601088f68003000407a4025804a21b223bc67708ed143629687108a0714b47e145018ff214da27dc3330c2d13be298857489cb19c43bf44e38ee2162226cc76f0415135e5ba808a89a71f3c7b544c999023c1212ac00704a903ae33480ea896b46c411944afa1f20612255d16b03a11216864808a88d744940454463885641b2221c5bf00a110ee2e180508803171c0284005800a100221bc0051d15108e0028436880f00142034419800a18a2206c0051d850fbe0028500848300141204049800a01221cfc005073d0806002820087cf001475343e5800a40a21b8c0051a710956002825483ef00140fb412d800a04b21b7c00517a10d860028e56868300148de4337800a16f2187c00520e10bbe002881285bb00146ab42db800a2702156c0051e110a5e0028fc684f30014668425d800a27b2127c005158d08ce0028b1a844f0014590420b800a2b620f2c00515ed075e002859683a3001457441c9800a2a720e1c005150906d600287d0832f001458a4185800a2c3206cc22f067e011a052c0dd00fe1a544ff855c812b0744364407585823d52003c005012a1dac03080511b06030c03a8013000e0294629818101b22b1c5518ac1157a0b2436b8125157103663b58095018601d400380a518a606040c280d91569061641f80050ed602540618075000e02946298181156603661e080d8830300140c04007800a001c0618185012606020c2c005000e1dac061913d029206065cb8b1482af196c32e8850829301843388c8d0356389c44f829f16860b7421984d8800f0efc061876b012a001c6c0807501b104ae41f8ac081b3360c37980d8824b195c291875308de049206cc00500c2014406c8113002604ac0a489ed04822bdc56c8ac715662c8458685230db20dec32b8e89076e249c44188a50422083c08080ff11e22504473844b069e0d440a181571152124c0da825d07f9055e46084f31de6075a0a4c0131b6e05245518ac1157a0b242ca41499b6e055c0a485232005055e32b883f161d05260099003027620fc56d413b88de0cda095c01300c201440958db7064e2a8c5608ab9157a0b2432b846f0a460492095c00500c20144009824115ee2b64586852308de1b6432b8125924e23d206cc0d9021f00148048279158d03660878013000a034c06c8d9f1619043e002852320022bda06cc00501a62c344f0892b155a2bc43eb8601059222ea069c0050cae034c4c088db04822bdc7c58a8481a72d045c9888316e6066c164830f19da2a92067c00515ee3f6c5594007800a030c3b58d83012a021c3108c030a2a001c324864f019e07242cb8fbb00ce157c6e68ec50a1d033e3b58621105a1eec3db80c31f2a300c0e18125025636ac48f8d9d01a612d405e40078ed6030c3108f95105a1edc5b187bb1ece14542748d83012a018402888191fae2e0406c81810ca2033c38b8721000a061c0c285c90b2e42f400280c71b6e004c3558ec323d21f5c4c18c73165e260c35582c11176001c49340cf800a145431080c31f2a3d9c3b5882d0f6e2d8c7eb80d902f61eec0c3836f013a06140b188191b062e042e480130692300c2748087012a01840288499096a1c4c04f80bd0f461e74078810f0daa089c5338113019e2b645748b0d1fea2a72067c0051d86004c3eb89831302302447e8b410b5616c491d818f0292293c45088a3110e12bc12680ce81b31dac03085fd09ae3672063c00515ee2b6409d8ae8818700140618c650a2a1dac30888291b060af41a6891f0e760714764865106b23f5c0548596818702544f380130ed618443dc87b705de0d146c1806100a2446405290410bfe0ab43108623056a134c20b831d018e380438f87171b3a1d0c127872101860e9c64d81790416036421e8157008e08bc36a81750fae260c6398fe9161e2ab40118a9682eb001457b8ad9153a16d45864157a03648c209dcf571619036619f810f090a10ea063c76b2082446415684d3063a0ad420b86210bfe029404a89e7002618443dc83451b06018440c8dcb0276247c02c80c3074e326c7a5855f17020cfc0638db701b104ee18e82b50c4617fc0098061103243d43cf90a5100e18dc36a8f4b0aae0cfc5c080c701b31f5c4c18981124e2e4c4f440c7800a079459040958cd61dac39a871700c2413c28a8dcb012a479400783e721a502563b58735012a19ac38b8061014a1bb439a866b0d4632f475440958e6a) (ReplayFast.packedGroup 6 0x88e1a8834f028a050c37c823b0926208c30384c283eb076412783c104821eac09f81d10466097439082071c9a065c32f86ed139224cc4e8828b0d521ef43df866d044e10f41bd82ad06ba1f942e6851d081e0fbc45285ff1226239c66a882d0a960d441af85ea827f1c8430881f501d607d43088721027e0a0c120413f8466065c32f81f50e4218441118cc5044e1ca43958013049e082c12e828303b20dec1e086ed13921f2410385ed0d5a0a2c1a181c3008e043c12c809f027e083411782b900d609140b181e508a2211c7c5413f8782197c6cd88d911ba23945bd8351069e1be411d86bf08da11a409f42598782072c107823d00fe0d3c3f688e7063a30ac6cd41f584661c843088223198a089c394872b0026093c33e825d03920c3c20682c11076022c1ae807b03b20ed41e0802311b20fa467581eb1c9a065c6cd820f0dda09640fa86ad00d622dc0b184ac87d3076412e88cb17da0d441a781430dfa08f4415876307dd0bb621e8d6280f70d741608409012611cc0f281970f6e148c32f888311961bb403d42dd83ea22cc41542238c221c8411182dd05da019c03485170bde265c32484e71f0e133428284be85db0b74390861104460bb46c4827b17f23512176c2ed0152070a176c11305da0794296855d14161f1c77b9057048d0bb61768d63041608cc1f484c685bb1c8430882231ac6082c11985830b2207940e182dd1db2131c13183e8898f065c23782271a0624840938ffb0391115e32f846f0f150fa628c87b30a460d742ba855f017e0fa43e381c887d30c841f488cb11a62d046368b6f02320efc0d78c5a87d30bac0f58e4d09950b762c881c30b06079416e852306ba1544045822704c63ff480981d903920f440118f8e85bb098c2c881c30b0607941768ffd2026089c0ec81c900460c8446c8921226e340c045846f0a16065a111c61104160974390845905da089c11185830b2207940e180fb05ba0dcc7fe901303b209040e4802306422364490913716de33e4786808b079e0d742858523015e065c4e780b285bb16440e1858303ca03ec2a9845905da004c22b820b04660fa472682dd032e072432f846f05821e2c291835d09950fa62c881c30b0607942a7869f057a03ec6f7879f0f4e211431d8647082e106c1a0830d054e0c7404581d9001e44dc0d188df145610ea111c61108b21c841f48223011613fc1a68865098e003c34f87790f3d13fe15d82b51fae01ac71381c50c99131e1a688650682003c27f8417106618fc87a42238446206426384cb81521bb415e8a61008e1e24152822e898f206422c869f0d360af453082470f120a9c46b422388b219a436f82230be6091a111c05f037e193415e822287d308cc308845905da089c394872b0026097439083731ffa076412084c707d21ebc33286670dfa1bec3d4835311d223ec40185b0898f11641768227202607247fe81d900462694119835d099a15d4045855b17f239340cb8d0d0bfe19245be85151d46211421d43e98e420fa404584c71c4e1de453044c788b20bb4113850b032e1c8c80981c91ffa076401189210416131c0e184cb1a8e07942918d408a171b7c59344cb974e1ddc41744c78996200428a827b068213fc41943e988b20bb4113901303923ff40ec802311b209041b9825d0e420fa42ff860303ca14b426380f10af615e43e78ba70a162982263c1c91f4238a4106831d06421bb415e868103850fa61e887290e56131c40183e88c231c84662836e8603081c18040d9857a03641dc44638f9e19a437186cf08f600ec084804703f608ba159c6e30cd21dd410c82b30d9a1e8423186a08bfb1bb414545f78dda1e9c3c4879f054e0a841b6836902aa1efc6678246851719bc6c9406f851601ba2f6c66d08ae1a822dfc52d1c6d0a0e376820713920a0c35445bd8b7e16f403545eb817e2f822a8c80f101a16f4612413f8b1a04fa1f4c7f30df20fa43f583d1069d131e3f988231f2e269429488e506a21f641a744a784823e6222dc443206601421bbc76309490d661a7835506ee0d621f4c7f30ebe1d8437b85af028a050c0684359828a137a167c7f911fa0b3c25085aa859f23f44938ef9059e1ea2016c02d0f960d64239903a82931dec3e589df029226fa016c007151e0d640168b7b131210340e48a9908b6481c54b402d86b2103422d8a97094e0fa40e48a9915361b5c140920715160d743fc8a9906b22a344e2898313022d047a58d9b005e325c01643e986b210341ac845b152e062c1ae8a9b0ff2072454c86d722ce3d2c3a98a9318aa365c1f4445b86b22a340e484a708b6131a140c65f0eb62fda12cc6ed0572375c3cf8259040a0a0212cc2a104b1116e1ac8747182a3bec7438cc51b4217dc13d86ed048e1aa4336845a894f3d9c1ac8a8d098e07221acc1c906b20f842a88a8f0dba1b6c54b8a990f961dc425343e19bb239aa1acc1c906b239ac2a886d51f521ddc28a82bd0f490d661f08e271f52071c28a864f06b202a22a8c551011e2a4a2a8ca8f03920d7429187d713022e4c2f58dd914e2154407d85ff19da37a454c45eb86ba001c54d87f9057a07241ef8fa91e961ddc28a87530f4a1bb473c45e983ca07641f385231d11179619f841b030604d22f1c89f0d49055e1618dc680a71ebc0ab402980a600a2213c7b1084d0cae379832a833b)) (q (ReplayFast.packedGroup 6 0x2e9c0fe855d041203ba0eac5890b2e01aa0c4c5150a0e3b24867413f856a0a943d1407b856a0a843d1406780ce06240fa8bdb00f5028e2c48597209204fa03dc18900ce01ec0fa8721014616242cb8ffd00d60aec376813f9bde1e9c1868f7281470724160807b06ba022c0c4806703ea331c11380a304661cac3f98349027e074412e872104460efc16e82b303862f3c4688b7b12be0c9414c81c50dda017c0cb865f0006146428d81e50b4e170422181d51a56319c23285810f6e432c92c4299864a0bb414c800f1ffa0ad41e9432582b616dc0df85c10a5e0dc2159c35d01161fcc0e382ed064a003c2db82b30c9e145c7fe43258416071c15a8f2f0a2e3bf464190ed073e162c36a819723be0792176c5150b6a193a16ec07b06ba022c11183d907ae07240c4806703ea331c113813f0466097439083730722114426184e905310ace0ad85b706d61f042e042998532042c007429986ba0ad415985f684471c84033818903ea01ec663822704b207241ae808b014608cc09f81d1100a088a12cc1c906421bb415e81c31bde0c346ec42238582331c11387290e560d7404587f304ba1c841118bcf05d2070c06681c708a2082c445822904b2146c1cf81e50b4e193212cc2c105d22f3c44187b51f2e244c4708313062a002c0c9880300423af421f8d2e8453199412c422386ba022c3f9834904ba2344465895f18162d044118313062a17fc07881d51106197c0cb86df00be056c0df83dd0359075628c87af0a42147c22184990e1a3c9c0ea832483eb062403d80670e420dbc2ca9188831301ec1ae808b00ce06240c7c83b049d01ee033807b03133d9c11341678452003a05bc3d70985028e5ee823304ba1c843ab84370dbe017c3cf879d03160aec28b878100d6058c228407b814607945ee86ed00f604fc3ff80670e4202dc33482b318ba003c156810b8dda0af40df8c831c7502de5ee86ed00f6019c39080b7057a320c3c48ffd0452132c0e29036816f1ffc15640a397ba01ec045813f03a208cc3ff87f900ce180c05180b7032e197c08581c917b60ab2085c6030b9a1474160883b1a6a3e5c12781c3017b0efc6ec40b78116180c0e885cd0a3a1fe439080eb03920b0469a81c3016e16ac37d8f97077e376419b40b783a21734394872b0a3a1fe4390892f122e397445286670042059a051c07b011604fc0e885cd17ba147411987f90e4210dc37a86f701d616ac0e49219125d01ee0338473027e2f74119872100f60b0405b407b8126065c32f847303a2173428e87f91106244c051824f00f602de4e881c88147024c20481e503a20f7c6ec8127038633d40e44067827e074411987210f56076412080bd05ba0dbc113806706ba142c28e81970cbe220c46582bd024e0d340e48341172a37640e1406784660b7411387290e5609040ec87ab027e074412e808b07a2019c2e68223100a07d2033c08b05ba089c1b780bd048207643d5813f0466019c05b80a30cca199c37e86690e421b7c02f85b7037e1ca439581d10216239c401891702ce02fc01081c9245e1a8426d901300d6165c0a7818882cf0744176854a81471ed447580a302170f44402834e81471ed447588831226074412e823d100a200c6ae820b23c2151c21f81670146225a05bc06703b2022c1e8823305ba089c394872b06de02f412087ab027e07440cb84370cbe26f47cb888310fe1ed44028803134a244c4758d5d069e063c37f823d047602dc2b1860f09ea049c10581c9021610fc01085468217152c2148020816f074412e81e50c1614c424a81670a8d01c680985172281019e09f81d10a3607942d387af0a32076404583d105ba089c1b780bd04821eac119825d0e4201c403387b70f9e10dc05b84430b82126409e810b048e058c22886bd047a0d544b0870c8217135437686a0816f16242cb824680cf146c0f285a70a32019c20085c10b12165c03583b5057616042bb8ca30b16190408591b71de9019e28d81e50b4e146405b8067038a165c32684430b160ed486c40b783b20f441d880b70392160414c812680e3074428d81e50b4e14640ec83d1044e10cc0bc8071076208940e4407183a2146c0f285a70f6e091c28b807120bd10ce2d381d907a2089c20085c10b12061c80983b50392008c46c83e90f6e091a1f4c5810aee162c07881c306420c521dac4331d550ec60ec813d016e42442bd88e70b16233c5ca81c285bb0ec405e42598cce0082111c51d1cba229433386fd0df61ea476741f591ce269c11140bd83ea10340e481d9049e04fc0e88233017a0dbc11382ad06ba147401188d90e5619f41ba83c104ba399c10684e3032e197c107867b02ae232c06682dd19d502f639080bd0b2a203205ec1d9049e07d40e48375081a0f0412087ab027e0744119825d0e42147412c81970cbe101c1f7832d02ae22941db8e89129e232c05f80cd11ce03c4108820f19ca0b6c1a781eb04d204f437c80bd0e4a1a1401084930d6a11c426140bd830a1bb414586a30f7a1efc33680bc868709a468682230c0e1c94261923e84b304fc0e8851d03b2093c0fa81c906ea10341e082410f5608cc12e86ab2076022c12c89370cf6229474489a51196239c672834f04d23ec4392822284b3076412781f503920dd41e082410f5608cc1f386fd1a920d3c0f590e311cd07d60fa893306dd) (ReplayFast.packedGroup 6 0xe6411381c904423ff40ec8023129e004c105801703ca0b04452895d045a065c3b4841900ce1c1a116c46f0f160c2435f42218b12417c176830c8287103415e811106920c740a18227038e31046ec8c2507ea0e620a1c111044207642068349057a0c740a181970dce37644bc830c8287044411081d9081a00cc12c8111002e1fbc20683490066050c24281e50c0605d2110c111002e07942068349006607243f78143090a180c29180231242253c4d283d110461d5c7028f8114c2082c0cb86d5095e11bc32b86bb061215c20a1c2bd069a0d046ec4017881a023c20682bd02220724160803306920c7424282210122004c113836f032e071c6208dd90b160dcc1df8017095e035c3d185170a2a3ff40ec802311b201cc22385a70a5e120432683e903aa165c5cc407384161b6432b81c903b2008c4a78f8311b20efc2b182c104ba044c0dd822d11ce23a44758945114a23ec4cf844b0a3a07440a180730eca0c8a0a1c5290ac6044c0a1835f03161824007829f0e36126476285af0b9216fa1afc0b3098a3e844478102828705140a185a109be20243978494845b07240ec8023129e3e0c46c825d05b6427c0a2823706461c6c3b284bb098a107444780b302063e820ddc52b028e31da06bc58b1bb2310415e870f0eda0d7c30f83dd037615e48a0905f17f2168c3c8822c802f162c6ec81c706de0af43768a6101ae32944bc870f06be41fc0dd85790bca005c2404447897219dc38b44278e5e07c434640d78dda035a110c0330692103418e836f04410f8633a8d4c86df1b9c15e81c7188237647c089791a7e0d7c30f836e8443121420c87f302221034033856303920b041a48197086e197c1f081d90442008c1c089a5038e162c68685ff0c9a172440489591336264c4af8bed0e0e1c241f283ed89e208ec3074221822200cc1a4840d044e071c11083eb873237621f0c40d057a00cc1a481c71bb2162c18683db088e0c621e5c24b21ee0c342dc8d6c876312dc18643af9b820c8c330858c8647370435b86b5042221ba0d4c58b03510c860fd821704590ade2c5907f056d0c6e2ff860303ca162c15bc53907621f3c1e541e7896e17746aa847081af17b414580d703cd09162ff8442844346bc40b82b71b45078638b8b63096201aa0d4d07f07d904461a4840d063a0af48d68323005a2a841a4840d07c2071c1cc90a880670d24206821300660c8c016808da1522a82019c221081a0d24109822703920b04009831d03520af425781c71bb246b41228059026a12ac088839f0066247c1dd83e7061a47842e682ec80670d2418e840d035212bc0e482c104420af41098dd9235a091409a84ab0222162c0f2839f00b20dcc1df81c7044e082c12e801319720e5c0bc80c307d60764242802311b2240c49081e10c9e14443cb808d1cbe01040cb848f0ce2119436686c9041a1ee47d085c10ace17340198545122e109a0f0c5ff0c7613b43d286e7032d044615e91ad00b209146ec81c70416084c00987211dfa1934329806b0eaa3ff40d585150f2e179406183f1113e08b47f281e1003204441d785a7032e147432b86d91db904d60e3859109c2200403581ab0269088618e83490352103415e843d025a071c8d68591048a138402c8e2300d5084e15e82208383040407f8048835306a4191802d15421d1c85441a98e4210340e4832103861bb43a3874b1916004c11380a906e601640bc84e7101206a42ff88010956173426a85c083531c843a3822709b6121418e840d097e0724160832119161d2439a8013057a070c0e08411083202a41b984e71012274c18681d90046269446c805902f2058c376825d104634343ab84370ebe1d8433481a909d212ac2e684d50426427c47388a51cba199c18d86cb0d9a1f3c76f8050863702a44e9820d113e0c6c0c581a7035601241b780ff03c9084e3b08239047a1c0410990a089d31bb42868038842717342ea8493113a22e47488213063506a6334840d097e07241908c8b057a070c0e080a900b21bb428c839f007219342f284ab035213a2273c747044e072425f840d0642070c64581c1063a0b0426d84850e921cd400982bd082210644e9830d03b2008c4d280a900b20dcc0b1874b04ba26644c9891717da0b6c84f8239047a08ec27388230ebe1c0445285190b5a0e7c01c864d0956169c274c51b03c9139e0e48023134a24842068321038602a402c820b04ba17fc40d88010c9a12ac2c5839f060a07944a684950a61138e0a785c089b71d1c20684bf06820c7415e87491ff1091615b827f235d04d62c8806501c2091480d81350222037226acb8f056112fe206831d057a1bb425f81c9064225e40e144bf881a0af418e89791cd510461df83d108223ff40ec43ff857a3e046f783fe895b19a462e447183aa0ac4219c4b707af16d422143d3872a0e5c4cb43b18b1603b21d6c4b108850e6661283ad0732320446485170b76425471e815e875f021404482a712d61b343e7847e86df0af48a087cf0b16145c2bd864d0bca309466642218e9a32046128220869339ac0e4832103850b7628c851d08850b3e2e48e7d0b290ace02d81e4854b203415642a18a3a1fcc1e28823134a23f407a82ce8533180c27642239bce202a104c06900ca17120fec1d1134e269448b88a5126e151c15f81c9017e0ebc7b140ef8902))))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc7a5805313ea2b2c5768b1117022bec55b8aa106ea135c65487d7130631cc44c853712620bc412a8b190cae1fc48b7882480a70a944998f671e962ddc00b8009107a3f140cf89cd15762b0455e8a8d00a6465c25540538e6e1da43388719046e106c02987d70dba1362029c51b13062604604889911ca249c5a08b93053a39541a78e5906fa014a20dc5951c310a960048f670f5612cc25f82a517022c7c55b8b190cbe0b2449389830fae1b6c26c42a58966106c7b387ab16ee1d1c004883d052e3f1455d8abd1586197c164851b054a1d647cb86030b2912fe49980168967106c257c7470dbe19a449d8d62822f2a841ba8d01022e232c4698bed110630841a786670cca151411c85cb004112ae004883d1f8a2aec5608abd15860b2428d89330dae249c00b886a88d72b9c32c8ae288ab056c2db85c0883700243ff8933002e136422a89f515962bb4588815317022bec58f8aa10dba196485a82c10fae260c6398899124e1c9c68789310835115600b883d052e2aec79a8ac1157a2a3428d86dd0cb20b04599441b8ff2176a1e4c52f0b4e15da172cc731812249c1728bba875f00842ed8e6e869b147401f428d8b6e003a0cfc7f7033d09de28e8e088307169c2ca80d38a5e110a060d1db01d23c92004cff1001217c477d4009830617e4069824f0be23b541a883730792005c00480c081a717e40c1802d081a0d741a8827720f23d9c1e48f4b0f56002414689270a32148c0698abc851b23644c18455240e006a069c18306a20f240048f670f56309c2fc8f4b04ee17c44068721081a0d742af843d07820a345698ad5159e148c069428da0f23d043a987d715e22e1457a42778062060e2f88efb1ece1eac26c827720f20d34119808b032e10dc66285f10bf207247b381d9058609fc28c81850db232040c1898f085e079213bc34d049e3314373850d1ece32040c1828d0b22160c13b434d998a17e426c8c81069a10345608ac50dba19642fc8a8d1ece2a8c16187ab0be23b541e483f51a7a1d4c55e434d990217e47b387ab09b220f42358b11163e1b7432c834d030610bc20d41838be2060c76a4077898a01dc3b383ae82ff0b140bf44a78ffa05147c944859e8214fa238c4b100a200ae015815b0e1d0f262f888111a4a33120c1c18302f2157c7628050801317c44068591079200221a8c52d0f9a1baa060c35d04661fe40f28523005a0b04105825d038603ec2388ff7184e10941e08f470182236446f860111ca23e41a8834f1e1a051c11e853a88e303ec1ae82330ff2148c01682c107ce115c7c589db032d113e3fe819e885f14b42c1828c883b0b043a943f5899a060c0bc83f50abd09de04581c303b209dc0f2441b907a2c4455b8b1f15f61b7432c82c90ea5106656e86dd16210fd60288e4b0b810f8e36e8adc87af12cc1eb43c9879215821eac2f900d50f262178e2e878f452c42b43c5886e377c0cb43a190721f5c54f832f150d0e660458a8915ba2c445508b1f16a21b741978bfd145d0de60e3859109c10d7e5e6808a869b022c6d284cd055a3d9c7d187528693065442d4341878e0f22184ca8300ba0cbc4e342d18ff21bcc033825d0e0e113c38442b983a214743fc86f300ce097443f88a51f2e257c49783d50e1209bc2e781768543129c0ec4279836609fa116c1d11996082a0d9c22d032e368c3a785f504f219a436f81b284f30a8411681970b2a17c46d1874f0fe609e40e8851d04821bcc1f38883119622944ae81d900ce097416f86e7002e395415c87571a7e062c13742b98e9e0ae43cf42a19712368a116c6ab03fa093c3ac865f0b2a17c40e8851d1b46096c2e487f30de6019c12e82d1114a239c4ae87070afe12847b381d9078a0a8411e860904590b7636c8bb285a3368c3a783a11b4607641618279909607220fec7f3032e1d6437980670cbe097413c81c304160b742e485950be217d46d181d10a3a332c0c28f6703b207f4168895d0482229216ec2dd1a0a090216eccc70416061436c87f30eb21bcc033865f04fe315c0e8812d1e323e3451781e51282169c5cf917905b909fe10581850db21fcc3ac86f300ce197c8ee8edd03ca10f4096852d230509e632f87f304f23094054427998ae07440e3874d0bea3bf40af862d2312162c2ff81c90416076485581e484b32034408827f088617045c891a2845b076411980670e1208ec383825d04de127c1f183791d8e01220d2c58903aa404c15d873b01b6106a03fc2d7200e01fa0a1c7bf0cf219dc5f441119c56116c18140bb89621c72019c0510886069405d402b82aa111c6d5815c802f050c1ae8017022207940e482c100660d24206831d038e31046ec83730732004c113802b0b9207542cb857504f609c4255851b045a34bc8f089170caa266440480670e3a2d6c86582791b120612116c43d1b1204b2015c111081a0c741a48c41038e050c1ae8dd90732089c0e482211ffa0764011894f1242240c019820b090a005c0f28113045a38147c08a61032e1b54257846f18ea195c2c283091f0600ac306856e845b0444206831d069231040e3814306ba37641cc8227039208847fe81d9004626942dd8013077e00cc2428757054e208c00785ff034619345be864f08760e7c3c88499219608b432a82790d420612116c7570222103418e83491882071c0a1835d1bb2) (q (ReplayFast.packedGroup 6 0xc37383d10612152404b82cf0892122c0af811b027203cc36584f3041a124c677837d04721b12184c6e7122624745a088d519de0a76537820d0539099e28e87d7197e260c2e785cb113229bc5e7802784ce009a12cc0170fea147412c8309063e2a3c1a582c10d0d0c7e28e80170dba10e4226898318e630241ab8d0f17aa151442085cf07510c2654d884115ad096673c865915ae1b742268308836736f40c281d1025a0f9c001814b011636f411987f30366019c0e4801705823d840ec83d105a2146428e825885a31b9c43f8e8905432dc41068691053b07ac06c40838106000a14cc00303920d740a58cc703260d440cb818500ce08cc0e882c105ba082a149c6670ad509fe1978eee84f719ac1e584b70bb909e653c832f152109de0f7867e84e317242e0426f8a5e110c2e0807d21e505c60b885da849b2e4c72c41b985ca260a0c9c9e70005061e3908689183a205a0c1c51d1b9103f63d882c10d16392454840119dbe110a004c52301f60c7a001c003126600b400882c106ba001c11980fd1df6172460a83730e8e00240e8824f1b4609ec6a481970dda06e2018d20b0e11004607e8003126600b41ae8009081a00c40038c151df61d1c1b985c900222aec5618ac5058214743fc865f23c21ed421e88d50dda36ea008c1930306061c07e80031df6172460a83730e8e001c499802d081a0d7400889830fae1b5436d8ad7037314743fc865f23c21ed421e88d522fa1aa2008c1930306000c1ae851d01fa3bec2e48c1506e61d1c499802d113233940f583a3089e00420c9c00312660b04016418780060d7428e80fd182a3bec0c385c90e8e001c0188933005a10340048b130ff20b046d1827b0022260c3eb86d5175e1aa43368b9c830703f40018c151df60dcc0038031126600b4206867d00122b9457383a31b46309c12d91110306260c42c87d683070b041ae87f913aa22644728c97005e33941a7852b047a13cc91f414d8c0a05320bbc6690461053644684df0206093207ec003000e000c1ae814d04661fe41f38067126600b416080170012074428e8185049e09740bb8197080e220c453887f11b2244c46588fb12be0f0c04b82770a02060c24984950da6130c1a0818d01fa064c18985b3041e0bda0c1c1f1070a33920bbc14d1266005c001835d00120744127802d18a6024c1df81d906ea30cc0ec82330ff20f9c160851d030a09740f285e91952249c441887f065a055c46c89211226232c4af80cd04ee245400582d103e20a4c65980d0829b000c00380311266000c016840d06ba002483c81770f9a187462a8d83077e1d5c0c18f4b0f56053428e8146829b41e45718ae50dae405c4c488ff0299060e001840902ed053657387f9029905de01890791266000c206881900122e047b38f4b0f56051e49389831fce1f5a018c0310005045e32f8116828b13e443d4133841a1f3c7dc41179306249c4c48b7b130204c4513835711e503d6224843f0446124a04bc51d0b9e3df2029c72119021a3434581630e09000e029808b066e025c39b8003101a045c2ca40039266072416080170de600240e8824f030a36f40cb86571ece07640cf83750836147449f88a50f6a22f41db8003065a23e447388d504220b6c1a780f5122a051c0818ef3118e224207ac2990415025e029808b046606cc77d8053046600240e8808b012e065c7b3824101ea07941ad851d04f103d612081b30a3609fa04bc05307ce022c11987f300ce0cdc00481d1049e09743558f6703b2090404b81e50306147449388830f6a229446c88cb11d6257449981c9002e0dd472a8bfb094e2f3c13781470ebe1a0a04bc24103b21fcc28d892711061ed445388d9119623ac47d80971266072400b83750d72297c72a8bfb069e002c748823b0266228204bc51b048207643f9825d0c060a8407a875f0ec20d6411c870302ee100c2e781450b1d014e0048053012e24cc00b81b906b6045c1388aed16322a84588851d0582195c7b38ab70ffa249c4c1842c822f24cc39b8f670cd62f8c40681171b420a746d1427180a606e41ad87f51266002441e8abb15822b0c546865704e106e66de8096822f38640dc8df4812f014c2b180091ece2ddc3d5811706b60d0c5658aed163e2adc58c83270a3a0b2432f802f11061ed474483b71306232c475820f085a19f44998aa106ea34042538ee502ae0d3c75e8239012e2232216d20716210d0e21684bf00a6045c1ad8f670f562ddc004883d139a2aec5628aa3158614744998c1505921d6432f802f1fd62a341b987b5114a3a244d288cb1caa0cb4173800b11d62574108834304dd10b608b907900a60d6c7b387ab16ee002449980171e9620f44e68abb158a2b045518a8d1586147433d87590dae3a244a088cb1f2e1c9c68782111caa181c30480d086b7165414bc52f04b3169c12c41179ece1eac5bb80530012060c14b8acb15da2c7c55b851d064e0b241ad8b110e8e35246b1893303d610f408b435b85920c9c178c659124e260c152c43915b90a5e2578183001224cc3d58297107a2aec5608a8d0cb209c64208ab883071f3c49985950a5e169c0c185c1054a0ed413890fa854b368443c427186b61602029c2a50e6e24cc0298f670cd62f8c4068da11b461654138829d84f6394438e842d0975014e1528933002e1bcc00487ff1ece) (ReplayFast.packedGroup 6 0x3340628029004207c478e826b0d25052e04680170122052c0c381930026024404680170296061c2c587cf0dce041401d815f10722c7c56e8659063d061e00180130b161f3c5878a630dce041456d803b1082057e2d3852f0af5052e0a581930006004c0a58bdd011a024437382ad10720af419f8dd9163e2e040a98979077e0c3432c82c105a22ada0a5c003011a298c87280170006004c5878a4315b61b740dc8438822b000c85440918006004c08a835d005a001c0498091044e07440e1806703b21734065838118fe2022048c003022a024c016809115c62bac13c8aa70046260c3eb86dd15990246009835d0a3a024c003802d0296005c7a5809114fe2a0c32c81868123004c28e8dff155a2ac432c80908297000c0098b0f14c62a1c55a832f01960b0c34341158006052c3e7815f044e06140e481d10386022c10a86710ed2082c00b86e707c2344c2698539041a323c0ec826102290856001801302be022c12e81d10392070c065822700ce20ec12782c1002e0f9c119818502961f3c105812d0dce0964290851f0a3214742d3826111b20a5c0ec82150b920754730825b072a244c48e80a3173e235413e89cb01b2163410688c50626207469142978dce2e5467782a111a109860658c0911321a747304215857a1b9c22185c1064a328410a89d702b909660098eea82bf000c0af803483fb2a9c2d28aba82bf000c0cf814b02be023400b81fd042720e412a41fd80061da43e78a8714862b6c065843913061b9c27283e118120d9c269907f0a7217842a6902b0bb209c20afc003033e0234001815f02a60e620afc0171072004c00189f1163a298c54382c10196024428e8adb0dba10e44c18c731812226468787271cc205c45e7414b8006005c0af8227039207440e1808b03ca3374127814b0ed20af43738e050f4a247c0968515038a06cc27581d883670e5c19b414b80260b040e881e50a36070c0c2806704660f9c0a589271f1620847c4415f800600d4001815f033f2c3c0c9c8391621057e0af82551072005c0018a4315b6443461c843882bf000c04680350026005c0c9883916222c7c5c08a890cb2057a0c9c00300262c3c5318a8721ca057e1608090811b000c046413980060ab206dc15b064a3cac0ea40138006004a031c0fb00c5030e06d84168123032c3434083861a003c0df8414806f08cc0cb84370cbe0ae2001c003198e00dc00180831266005c04881e515f62a4c7b380c318ae0d1416087ab1702051a048c0030106005c09c85230122057c7b38c57068a1eac7a58147030a019c119820b03a20b740cb415f802e057c04540918006024462b80c304aa06cc0cf4139802e000c041803706ba1ba40c98f671542315c5c08138828f41e40a3415f8a462c4458f8aa105821fe41784139963e19640458ab70cf6260415240839ece000c40c81b31266005c01b819301061eac7a5813913b22bc457a8aa91cca2a4c5678a7b0dba1f5c4c189811132249c5a08cff1c523b440af8c570305057e05588e518e6000c62b8bb51a1e150c28f856a8273057c301852303261eac0018037103206cc15e8f4b04261b9c0fe899504b2119410686cd16721d5c09c81bf1f2e35c41df8517184a105a0fecf4b002e07f48638aac83fb098432c81fd14fd09860fe8a8284b33d2c00b852300a6249c08a90da842741e429941b384b2000a08ac8d919dd020e40c8003006e0794048823307ce1fcc10981d10a3606cc0cb8083025a072416088a7184204540e18259838e0fac05441b38006024435581b28427315c00141fd87a23dc2029c7f500a5052e3f981e5038603ec16081d10196146c49387b51f1600c449088d506920f444e789cb05d2098403740538c060cea01bc2971266014c00186ed0e7a1d1c530803703f903f600b87d680a7000c07e8c5700a503f600181c704260cfc2c58edb1dfa40d2029c00302960a5c0c980fd20f209645508b1115ba2bb40a98a8916323f9c0cf803f065e032c90385950a42260c639889900a62d3c40b4297811e000a12cc299011503f60a58003032606cc7f3907906b6005c3fa87d7130626046398c0b16822cbc14b851d04b2249c39080fd09050a5e3fa801710321694573859315ca29e45538f4b1b2a0c4c1fc824884b33024001851d124e120c7a591890b920b3c2a2844d069507f600182bd02721e247a282a70a2e30947b990348367000c0fe8232833f2a8456e8aed02a62a241a68b1882bf057c00141878a3a0b04420834b0d0d057e2a8874f190216f4653414b885e0d0400186e7002e36f43e7814b0366057c57689d5152216945718ae714f2164c56682c1033e2a9c32c86dd0fae260c4c08c731132249c6058b410e4e33fc28c8ed11c5233bc078820d01b207ac34786b30d1a208c39081870bfe35c4320857a82bf000c1a081b3002e36f40a5825913c22c445858a7f09062a5c56980cb1ece2ab418482cf052e0f443f980030f9e147414e865502be358483f429d8dce1ed474488d50539057e0018309019614742a4843f0dce1f3c32a86671ac23174133800f037e057a12cc003068206cc00b8dbd02961ffc12c89f515422b740a98b1f15121b7421c80cb130631cc60488991a1e1c9c2a48e61179e14740b8425983660d046de825906b50d060018213067e0dba19bc30d082d057e065851d0fea))) (q (q (ReplayFast.packedGroup 6 0x1d9410880988297000c012814915b600d458b86d70cae3e0c3798a9f02e623940b689a718562f9c82c8a87029602a41bc8dd906e63ff41df89a1156a06346ae41738006004c2c1865713e223644c19059150e02a41bc8dd906e63ff41df82c113422ad418980f1041e406405f82e911962fb40dc888282db000c009802515b600d458b86d70cae3e0c3798a9f13e22264472816d02e623844c69059150e02a41bc83731ffa0b041738ab5124e07bc0dcc5ad1ab905b60b6814a82e7000c44c802502922b6c01a8b170dae195c7c185830de62a7c40e814b05823b444d08a8701e202a46e890188297004c0a582c1192d052e0018013113231cc32b86d713e21304262896902fe249c7f6876303de1ccc5dc4149800600d458b86570dae27c457c8149240e26244c08b7b16822e4c77f8475103620742b487b30a4a2122050c003006a2c5c6008003163a00d459290bf055a2c5c36b8a9f004a05cc0a481e9211a02844d38be7240d028636b816d0372052c46c8983014106e600186d70371028600186d70132195c4f884c515b641642348a8701520de46ec83731ffa0efc6e080b3156a1d8c050815683d3160c2ba85a716fa09ba0a5c003013205b40a581b985022b6a0b6c0130c120f64411414b8006004c63987271132195c4f884c509be2b6c234817f124e1d8c4e588e300161c940b684948293000c01a9155162d040e387879d0f3e145408141098026124c17b88c103d100d60018035161e20e441f814b162100d60018035004a052415687690dce0af470282550a1a1e9448f873b1072042428a81c503662b6c88186dd0fae26045a090f1026b0cfc09a8dd8806b00d401280ab8f961dc404982750dce03741a28c53105a1f946c18e270c46362c14a8fde806b000c15681b910722a841f187d700262b7416086e7163e19644fa8983130231cc44c892716821c9c51b892d089610840f581ef01b208341898909077e02ac6ec858d006a2a220dcc00314c606e436e8ada80a703ec02941b980060ab45928a9f004a06e439087d70006004c54f82c10dce260c4c08c73124e2d04346851903d603641068219017a24243e7858320fe36c20dcc00305820af43738f810f4e1d5c69f850d21162ad488187d70026000c4c18981124e302c5a088231c5217fc078856515f21b947504075802601d2084c5830211064e25c871e817b000c28780bd062506463248b7d0c9a11ec28b81c508ba3bdc2b041098dce03b43e7876906ce13941f0902b20fe04242bd41878dce1c845ee87691f01007600e800e82e3466c83f41558b6e138a0a3c515022707140d94103856a003a05cc01307ce352a048c8cd07fd010e1b48d6d0f7602e46df402980260ba459a8808804b010c0c28029032e07440e4820b025a0b04048801700490246001822706ba001c28e85cd00ce332a012c003032e1b6432b822704ba022c04885210a3e040c08981ef0b1a051c0f880250baa12920a3c3910bae3ca2089ce471775040e001801304ba089c04580910a3a146c0f285a70a3e148436c8657019615040e1839f02061a2c1568b712282071c4cd85150c9a20240ea837307020aec19b81d88207004c06580cd0e5e1cb424a8021111a150c10788d912120c4c0c881028123004c36c8657012247ac07e88831dba0964481894f0baa250439780c51f062eec0f78056820b004c29e40258a421af401284930a9a306c8c740fd8722175c0668f12808700a40218a9115c62b9436b801700062bac3eb8983107e008c0fe405780ae124c48884f30a261104234848c808700a4021801700260d74003802d0a3a0b040a340438006010c0cf402b82aa247c0154043811a00a47f38105008601b432b883915ba054c07e8983002e481a07ecc73181202448c78cf11776147c397880303de00842a6404380063f9c56d8a43055a03f40018b170cae27c44c1898918e622640488905249233c428e85210a3e07bc0f885a709e6218c0898a870086450428884968227000c28e89f1019630a46ba84d102e104167f3810500da195c41c8b8115ba054c04891e2820b000c59290e515b6290c58b8af90cae0244490894f19d2206c6ef409180260b92036c839163100d66f284a48053000c0098029044e07240e8803506ba001c04985cd0a3a019c0ec812d0702338c4044035805207440e48091006a04b416080030026162c3e782270dce0414089803b07ce057c2e68be4806b000c014808b044e024401a820b025a005c0c780030dce07241608769044e071c15e833f1bb202a434c897908221e94186806d0a220764020802311b2240c189848f041a119414d4035802e000c009802907ce019c0e881e50a36022c0e48185044e024409682c11076478412785cd038e0af419f8dd9015208842088ffd05a20762014c01300520d74016800701261dc400b8035159a2b8c2358aa70dba0b0c3a98d8315bd00d6014802d002e024c003835d0a3a00d40018b1d161e298c55a821b15b500d641f803502970d145604035805a0d7441f851d002e024c0038f4b006a260c21c8345157100d60098023218e249a014c003006a052c048802902271f3c3b486e709ca0f8415b40298052084c0a540298006004c04680170122044c57c8b0f21ca0b0456d8a430dba10e485a8983131231cc60488991e2e249c48285490cb6) (ReplayFast.packedGroup 6 0xc340ca870f2116030c006407381121db418c40598002009410582bd032e022c02081c9030a089c12e81d9070200d40e18379067e46bc6ec819101ae16ec02c8072806b008c46c8cef0422195c4a78f8305863b4412484df0a52110415082d11196379401a41918002076411381c90046236471480f1070200942c182bd032e06140e38379067e2df46ec85e501ae186c48f8072808301040c8806d800201b40f280250aea13340e482bd0dce09b40ec84551a7e017c6ed87a5033e1454139830d141e003a136c2c10dce0af4113802307a22364189831516de083407881c301b216441bc91af17f240620c8c041000210dc0cb806d03ca08cc01281c9030a097409a81d902da070c16080fb0322149410583c519b2255c40f860b11c221220c8c001032e07941f38325041504d600081e5039206141138023129e0f14105406d804a06440f44041804a0004036829d03ca076402081970ed219c400082270392008c46c80250dce09b489b81348083000411381c903b2008c4a7892103ca0614012804104161cec6ef881b23a604d609a81c2808300040c28657044e0724011894f03ca11d4490890311b20b0c12e8025057a082c2378ddf0eae207440d87a30a2238a48e9884901e2070c22085911932010424843959cda0ae20a3c769057a1b9c70287a5028e247a14ec5750291030e7eb82bb072a030a0bac00102e906463e780250b0615d42d383c90322057a036c5830a5a15d40f485a700da19343e785c119e615ea091c7cd199215646c08123106105fe4a2844b0d1a1a2c25281ef08821d8c0bf82ac8027004c14e4031802600c208bc013022d03d600980f48447004c11143ab8026115a001c003098d06ee00981ba8413000c1044073802601ca1d0c0030741035e00180d68753000c2e243a38026445a092c013024904ee009813a819f004c0674175802605d21cfc013076d0cb6009832c800b004c002421f8026087a1abc01306ad0e6600983ee870b000c3724377802610821bac00322a9026e001809a8657000c195436b80261d4a1b4c01307c90d9e001902286c3004c64b435f80263e5a1adc0130f150d660018e6886ab000c4d94353802647aa1a7c00314850d3600190e48697004c6f0434980063fe21a1c00314c5060600181808683004c2bf433b8006492219bc01323c10cbe00191c6864b004c8ee431f8026202a18bc01306c10bde00190be85b7004c16d42f18006440a172c00322190b8e0098f5e85bb004c51342d180263b72167c00319710b1e0098e5c8573004c43f42ad80262292152c0130f690a8600988828537004c49342998026265214bc00313e10a56009870a850f000c58e427d8026208a113c003044d09e60018ac884ef000c54f426f80062a1a135c00315d509860018b1684b3000c592424b80062b6a110c00315f1086e00183ba842b004c1aa41fd80260d4a0dcc013069d067e0018754831b000c587417380261c220a8c0130e0d052e00988088143000c55a406d8a5a0284015830d0a6a01b201ac72f0fc500060018001161e04ac000814b000e00d483c8483161205446db801306ba1d4c5784151811e052e0018001033d0526266802b01420ec402840a1814200ac7fe8d6d06d6092c16c806b0972170c02840298aae15742e480bf005102862e3873908e101b625b84008003009401a8001005a01b40a480a106a200b41ae845f0026195c16089270a463eda0a4c001004a00d401680a1011e01b422f8013000e2f7403686570dae0d746398023165e0b04493852315ea2b3c554814b02da29ea050c001004a00d4016806d0cae1b5c903800315b6001c58e89f106ba26244c0807516f62d043d985230a5614a41408af9106a10240788ab513420eac18b406d80060604009800720f20d740478af31fce1072000c003055a028401a8025057a000403681b915420524266857515ba07a457d9207130626240118b7b156e377c22a802b0eae06320a4c1b9154201b4050802508be27d432b86d718e622640118ab702da2a240a48afb1b4a160c56e9059089626244c0890502a2109c0b9415182a22a220b9c0130cae12940b98f17124e0b1c0bf8057088211a424e88748293052490341738f6605ca0a4c0131302195c0a441b9907202820cac7a30632145c1288ffd050d01b6050803500d906362e080511f3e16d42588e1682e3160c48f85f3038a0e5c0b8864c82e709dc3b14001806a009400081e9004a00042c18035014220e458c8b1f154227d45ee9079057a05cc46c898315ba416454480a9038e0de46ec816d06e60efc55b8fa313420c4c078820f2032179405f806b02ae00a412d87630ba2174c252417393ea008c55b816d15122b740a5c0130dae31cc5dc81ef12b614043938c4f089641640a58989058e0b8c48280570ba620220a5c899137a37941bb4001806a028441c8b190dae2a8483c8afb06be2ef45a08b930296117c0128afb16321b5c58f8aa117ba41e4639802317722adc0f78add0bf611bc24282810eba00040b6c0a906f23ff2000cafb151200042b78643032a213a0a5c0130dae0d7c0a4c5231a9502860018035004a2a7c58b8b25055a02840a4858315b6052c4a7895716f62264470898920b22a1c0548dd906e60efc16089a105d203c405f90188297000c0128035029207a458b86d70296)) (q (ReplayFast.packedGroup 6 0x11945d140818aea36a43348247038a0bb415e84cd0dbe0fd42e08443082e053c1da8fde80f715d426686df038e2df401c84ef201a0bb42db8e4d08fe077459c40558aea133436f8b7d007216dc02f40418002008436f86690f9e169c2978839014201044658b411c5233bc078820d0b023ee413180d908f612f469f820503f617640ea843a8083000436f803504d619a462e852f0f9e0af46b0800f035206fc1378367179e07ac1b984170096020201dcb610076057a01ac5a70f9e15d45be85831c1e03b40af864d0162071407340218dbe074c39a8ca500a900760108001027200d433587350056079c186801d0aaa1c3c15884550b1209ec0ea403584c61bb40208ffd0b2e322c051402180422c645508ab701160964011898318f62b72010c0350042089c12e81c9032e07440ec82c3004624844a789a50272082c03d81e50a3611bc4a680fd013608cc03384370cbe319c01882a1051208e44898531060a125204dc1d103ca146c11381c900462484000820b032e13b42ff894d11b20e04161881f0136070c0eb891b0b9219340df80b78dda00a204dc1d10416146c12e88490cc210fc3768dd909aa0cdc01481a304e101ee11381c903b2008c4d288d907020b0c0e881970002158c03d823300ce10dc32f83d104fa026c0e180cb05d22344465895f17da05cc0a8836907d9026e2d381c70b1619340ea8cef0dda0aec106833f1c1901ee0e8852f0b4e00040e481d90416089c011894f112a0e04161819704ba19f4379866b0e6a0f4403d81c301960ba446588d3119e2fb4610899905b6427c09e82370b821c642e481d50eae3c4c2a6814b04b61ebc28f8449088a1cc40b28963023e0c7c2458dc080f7000439a86ed1f020cfc06b4021806a01ec41c829704ee0984135824b04420d3405083750db61f5c4c189891302302444c88e5126e24145c98dd51caa198433184ed103e02dc1be85db0042026a05bce5505860a5c48a83af04be06e203dc139022a000403d803510720984135824b01420bdc143865f0db60b0c3eb8983131222645bd86b7041a169c37682bd0112071c2c5833f0c9a38340ea4089808e09bc11781eb1aa101ee00080350dda3e6a01ac0350271013e01c85fd201900d600081e9009e01ec0ec82270392022c0cb81e5004623644d28575006a08cc68691370bfe2df40e1407b800207a403d825904c2092c1ba86db0fae26245bd8d31006a0a1a03dc001009e01be41c8b1900db2a84029cadd156e1b6c1d2404f8aea052402040438aea133428a85b51d92110c64584a90311010615e82631ffa17dc64581c505da06ca01ac6ed04c615d4266866b0052055412340298e6a040a00ec02b0aaa1c6438b81e1088e094425b8397003900960da86ed0e6a00942f682d8804b1bb439a804f05160372006c52d0b0e07345059240800300040e48227004a003402180290126076401188d9012607643e58771049e1b9c6cd8a47041a03c409b86cd106a19cc3f2847e805300040c28197008200040cb822700860c3c127800d000e07d41f3823303920b041ae8185004a014c0ec840908e607943dc852301720b444de82ad072a2504465843d11b225740f78029078626d4280803509bd014e000822700860c3c127800d000e07d41f3823303920b041ae8185004a008c46c8d1b078203c441a81e5043e148c0e180b905a2055c2c88993087a02fc2b085c90295010e000800d00860d140cb404387e60004006800707ce08cc0e482c106ba20640c2825d044e009410588430db226ac4d7804303b205b420481c303ca03ec291846f06b5010e1c0802311b2253c140908d09860f3c1968313041e1d8a006c00101160724012800d02720b0403d81d9028e05b402183e700da070c02981e4801b00340008185032e010636c820a806b09742c881c304163f8c2b9400d8272000404581c9004a0104006803503ca01ec16081d90a4606141138187028e05b411983e70386087c1ca82b9103a0f640f881ef12be05cc037849f174101ee000803503ca00040e4826d004900d6000803503b2010e0128503061a1f3c2c1852d0dce05b4076807b008615ec2f785f308ba3bdc2ae407b8dce0af483f813f196d00d600082270392008c46c87cf004a160c29686e71c5233bc078820d0af6036483f8b2d19220ef2006c0010116003421b823300ce06140cb8041039200d40f286030a4604d404440358002022c00684370466019c0c281970cae01040e4822704ba009401a81d902da070c160807b0b923f5c12d820b029a25744cc8501068205440a5849b0722124c4608f2716fe0f6405b414d919e37940bf407b804a160c64a830d004a160c0b6800103920b0429682bd04660614113804320fe187c09f865300f607140a681710bce067a0b8c27322b205d41b6414d829a009209fc51710d101ee2c1816d008641fc329807b027e05c4061417582c20b620b8c2bd06e6102c81e81eb1af224b2021cc950c9a19240e281bf0a2e003c7fe806b0486010a0a6c3471ff9030e1b68ea31c1d02261608657072a0d7c01882b903e207bc1ec806f12be140201ac001044e0724011894f1a62269446c82c30ac6061432b825d04160a0423483d1006a370468681bb0c12053202cc8d50549003600081970116010400681e50c0605d2006c2bd004a160c02c817100e6) (ReplayFast.packedGroup 6 0x260c604802515da173402a8386801b00a45508259163200740088add0db600341ee8037007e2bb454485cd16d900360148b190002004400e8add0db62a8412c800d15da173428e8cbf00aa2a22014c115002200a402f402584c6009415e8ffd008217cc0e28f2f007501061318c8b00d60814265403b857a1bb4131800f007614546f88ec880530074000810b005100fe30f81bf0b16041c8a0864d035a145c0bd83a8806f187c0df858309c219348408e3a80530074008800110720984125800d04d6147463d89830dda00a41438027858200ba006c5631b4a160c1e986ed02da003464a8f8719620c3416c8e38803b04e400e81d9044e07240118921032e022c01b80110002082c15981bf0c3e009c027858b2282041c3268517057a17941d440278c3e06fc04285830081007609c801d163201b412c401d822a00dc0df80870022000433e801d058601bc41c829704c209ac28e824b0db6016c63d82e30442260c32a86630cbe187c6048287012e1cd4013826f0b16041c3268579041201f403c8480804f31ec4c18899019600fc6a882e90892009a037c1bf010a20e4130824b00b608841c2861f0083138432685f31fae0aec01dcc8b0dda091c3358788806f01040ec8139000200440e4822707020b0c0cb808b007607442e686ed006d013e0e882271bfe070a01dc0110392082c11380231242065c04582b3000200440e4808b0102160c296822707020b0c0cb8e0f0aae3e1c64a80bf08b212ec174803b11a2232c467823300ce10dc4af89990cbe19ec0a8859f029500de014823300ce10dc01b865f12b10106008800100de096413b82610142092c16186db0272016c110804f0002010409c80818dda00362c18fd7057617cc64580290f4e1e7c6f78789001a191472782a7008e24d4117400d9fae00346eb85ed0f4e37bc5e48637174e15e203dc5f3175d014e55786db154901060088041011a014c02fc83904c20884125805b8db630dc02d40418272023402080539632014c12c40418022000441c82610142092c16186db0082013e13582e30cbe02dc143404184c2092c36d82c30a5a160c70785571f0e325405f84590976003c01d82b5050e0104023826f20b2260c4c4889916f60bac66f86ed24850106296804e8077003c3358735221d00d655b8a891bfe2bb200ec83901410046000801d006a089c04580110082063a008c035011607241138001003a1b7c0ec82c30702017c0c5820b002217242ba859703a2322c01d81e51cde146c06280cd0272089c0ec83810586097401080670466052c4cc8993122e0b1c1568bed060a0a4a01dc1d5044e008c46c87cf0076190441d87a70576093a008c01d006a089c0e481d90046236404580110386017c03d913703c901ee2db82270392076401188d907020b0c00086df0cd21f3c297803b0b060744065883b05d2093c4658021037e2fb43278d5d0a2e0f4409e83e9097a10ea01dc7c502bd004601a801d00be022c09c80010cd21b7c01d8081037a01ec2db82270392076401188d905de145c677820d00221e342e08443029e068c8658e2100d5004636f80110d99017e01a81d90002007436f80950b2e322c02f8138812b007469f8035044e072401188d90116000404a81c3226e33bc09981e4812b00d400e82270392008c49088d90116000436f8669007601ec0f2808103a2146c677820d1672119476f82450ad100d6000801d006a010409c40818dbe133426a40438432491a020c0410086025404081bf0b6e0f740ad80db035a043416c40818dbe34fc04081c5013d025602086df0cd2071c04080950b120cf40ea409582b616dc22a82ef08761ee4845809481031b7c69f8081013f322c3ce879f0a2e4122040c597072e0bb40b3405584c63ff405440439b5213342ba80431ffa11541868d3f0099010636f80410cd2317429785a70f9e3584007815b08aa10042cb81d52196322c91c40418a5e1f3c2ba858318d2155a01ac139008200d457d825915422adc011892111b20e047d18001003a1b7c010805515122b7407d848719f22bb410680810bfe16dc6fc8465167101560208001003a008458f803515f609645508ab7004623641c08fa313ea1b7c355805515da2e046ec83bf1c0632a410680d903d62efc4658bed0cf606e43328667047622fa01ac04104b22a8455b802311b20e047d189f50002007436f86690d561f3c2d3852f18ba00ec0238a890272098c15e82551ac200d458f800f15da06fc0658bcf11962fb4058858108f612f405c83bf080a068c0dc8e03013e10ec11d823d117e172428f8f128173105c0d681790bb2086c10b81f681631b7c3348c5d0f9e358400780f108c6083467c4041822a0074020813880f736a426685750b2200e42ad8e4d201a03840ff403b8a5e1f3c2c5803a80830004010804110720a5c11080a100f609ac12580b104de0bc41848e97065e0b941bf837d0892176a058c8390002010401080a100f609ac1a6809a8147342469784490451026e12580a105860004010828704420a5c36f867d01520bc41b98ca90136236449080bd1c522534106810101b207ac48a88cb17da19ec33286670a75026e161889911ca0d2c1ab8915037218d412f8dc280f7088400086df0cd236a42ba807b04de091c0e2913705da237c47c80810bfe16dc6fc8d3f001e)))) (q (q (ReplayFast.packedGroup 6 0x1eec23c86c7096238aa00bc0010666050c15e87c314460b5c0f184b91c5621f481e400f85be0002005c2a11325002622a8433001d000e29783ac8003005c005800102ee00241138003061e093c005800700ce08cc01682c104ba0d740cb865f003a0794291802f05420ab415c88d91326232c4ae800502960b9c17485010b9217442e980bf041611bc011859107560a640e180f90b36054414a875d04be0342011c35d0a46001c119865f0ab615843dc80dd087a11cc0e581d90786291c0e084a10851007600587cd0012089c001830f049e001c0338233005a0b041ae847303b2007401183c10b9a236435c8b5903a10026004800b0ee20004008c6690dbe0042009c77100231f2c3578c5280130044005802d000e0d740048221050e0b0401282608013002c1ae80110012060c0018007107e06041008abd1572197c006c6db027500260088003001600b4003835d0026002441f818114ea2ae40068ac3004e2af2009c0010016004c23987b7099e01a40328246802700440058003000e0d747a5883f0302080455e8ab90cbe0082008c00b0f9a1874618800b005a004c003828706ba098432f801104d6147403a8c7b0495004e005861d0f9a30c40058409000600b41ae8013002220fc55d8aa31bfe29d2009c00b0812000c30e87cd0b163e5462a8d97078e3c7c29c857900321202008c3510015000e0058001002600440f2834506ba148c00382330052070c001820a80531bb401b40118026002c0168011044200a41a2826080530d741608007050e009632f824b00431b6c1b5401180160d140148013001600b4003835d00021bb401a8f4b006e00840088b53004900de15e8120804f148c01340298002004c1f9800b005a001c1ae8029001200d47a58011155e2bcc56a8a810046148c07d889511b224844c1856d051e273c61f811d0fad00d613186ed07be11cc0858ffd0f760ffc2be804c80233d2c01a8523159e2aa40088a7a806b00bc46c892113061f5c36d8acf06ca29da004cb1315ea2b5c0048a8280530af4376872300720242012caaf0cbe2a9c02982e280432ac4573805d1a290076113814b13262fb44cd895f03b209740cb865f0a020e64211852b0a521f54302823d03fa16a414a401585e620cc007875703160c8a009c08f00150046011800d93064162005c1390022004c0058183002a09640458aa115f62bb42e6800d15120e1c56e80fb0dc232fc48e856d1136122413f40158016004c00880010cfa003400a82270392070c0e8902103c900560128839103e09dc110826b04de0b0407d80cb1a6a34dc4f785cb124223e4604898b05ca0e841bb848b008900360068055000100360058013002200540068138802b007400a8f4b107200ea006c001001a00847a580110026002c0c186df015237641b983bf005209645508afb15da2adc58f8add0b9a008c46c8e03041a03640f582e71196234c5f6867b1842427c11c80a28053000415e86df067e0c846ec83bf01520dcc0108f4b03061aac014822704ba072410581d903a2079418d82330046173465488d9124226942078cef1d6a09f43338291117d00a641c826b013609da00ac259006a2a82005c139000200540858001001a004c01f800b039200dc045400b9e960004006802100261aac008803b107227d45508afb15ba2c7c5448ab70052148c07d83cd00460e0446c8921015e33e478688bf0cce0164005403f9b521b7c33485910a1a02a470a8246804b009441c82c104ed00ee12c82f100490056000800d0026004400a8d3f1b521b7c334850d057a091c3d285f3038a14540078599022608643268f4b167210ac2af8c9b077e00a401281c9006f076413681e4805309645508643047e2ada012c83904422fbc13740159a7e1b7c00a87b9099e00e47b740159a7e1b7c33486c9002a14242cc40158b22071c7d68801002a14542f189348027004c09c401d8392013c0ec40158dbe19a403d864c802700040068011002a0074012801303a2070c11381c91bfe042c0ec4013800200440068015003a0094009825915422bb45448dff02162ada009c115000200740858001003a187c0df818b002a1f3c36f86690cfa008441c82970142092c13582870052322c0b1803704de0bc4065851d05860fcc00983090cca199c2a3854904ce172424588ab02361b2c079820d0b1a33bc45688df036e296a01bc61f010a1b7c3e7858b1f5a0adc3c683e08053000400e86df002a20e4135851d01420b0c0108287052e1aac012826f019600a446c89a51c0a0af4178875713420c4c009830904fa03cc10686650cce151c2ce8089117e232c11d8bed042900a60658c091132152467e8d50804b021436f9043056d007636f84ad0f9e19a415540158dbe12b43e786690556160c29687cf0dbe19a40df861f0c9a15ec7eb807b034e24d2006c139001a065c04581c9044e00740088001002a0794301802503a2173410583b3019601540e14025802a0074000810b00490056006808b0392007400880010052074402a81c30196005408580b6802b089c2338913173e14740cb825d0466019c21b865f020a0a840a8838f07220b1400a40298002007401b80810b0614b41e980371c1e32542ab800f061a116415a8129022610c4061400d82720074008800100522a84006810b04b22c6456e86db0fae) (q (ReplayFast.packedGroup 6 0x2b745c083a3163d013e006831d006e012a00ec32914f100660008037057a14b42c189430046007481e85bb239e227c00c81bf09c2050201bc0010b16071c6ec8c41006e06ac1f890130a2e3acc77e404b907226a201bc00100e23102019c001034a10ca014c32914e5004600082d709721efc15e8d7703261c5c14f8739069100360198029006e088400680a10ee2092c008800706ba06341a186dd05920daa020c0010dc6068201bc03318660032019c0290142003409c8259006600bc000800f0442092c14b818d0dba1f5c4c1898118122d0416480371c5209bc07f836304d60d341a7829b1a5e15243c3816f110900ce014813901420034017824b04b2063436e87d7130626046398b4119de0834000824b031a1b743e786e706660ee4689905303d60a1c0238033065500a600680290cd201041188138808300a4006802f80021b7c07581a1040e089476b8c8a80530104029804f008200bc1ae802917ba012c1008055907e2ae4560847d1575014e41f8038809f0034055802e809700bc1ae802917ba2a945538aad0fae17344a54041805e0d14006403b800200f4598402f805e04e201ccab90dba2b02017c029005e20e45888add02a61b748418438806b054c51b4033800200f4199836e805f000400686e7057a00f43d391c5033900b600082d7097200d41d380328053084c006402580020ccc01285c1088603a40a784b109f5009600082b103f202d2010c0010cd248ba00fc1bf0b6e0dc200ac7d71306260414d8b41172607b2006c00d002a09840128007050e197c050835d0052007c37682c904961b6c010802d06d60882016c7cd0c3a3e54027402184d600843eb401f84de09e40038287052e0d740c686d704960b241e087d7130626244c0802f1b2a2dec5a0852b0502007a014c001001a09840128007050e197c1ae8339005a081c37687c90496035406f8303175e09ac1ac8028805b00540068261004a001c143865f01420d740c682c904960494110804104d600a628e8c7b05422602010c51d18a1005600680250142000413082c9007e09bc00382870cbe0a5c1ae81271b6e092c01082210fae18744c18989130244c40178d9516f62d042958281002a007e1648e03062a03dc059400d801a00ec00dc181107e0aa2006c03b004a001c1ae8819009600a43eb898113162d04636801f0036003401c865f005900e65628af5084a2a0a006cab10cbe0032014c001009600ec01c80250f9a1874014852d0b060b844a18f95191603bc4cb4029804a00ec025800706ba475c0c087d7131631b400f8983189e30244c08201107e197c55d8355157229d428e854700521512027c0010a5a160c1708943191610d2025c03b00720094003835d0096000410386ed0f920ce406a8f7703060afc3eb89830536060432f8200809700ec01c80250c3a162c0208001040e1bb419c8b8f01aa012c29c8d46809b412c000403b8002049c01c4015877e0052014c43f0192088c07a8451005100e601c803b02561b5c0c0403b80720604435803b004a001c01c907906ba475c164883f202a0a6a020c0010b221f3430e828505c23e545d3403b8fae00940039079007201041ae8819130626246398b7b165e00ec006802d907e00b2006caa9154a148c006403b8f9a14b430e8583106a0b8401d8f3d09f900b655e802d14e90106000835d07120afc1a8883f1572008455e40399fce00e4012800720f20d740208aaf15ca1474164829b10d501063eb8025000e00e483c80411301011672c8116808300941ae808f03060a840cd82c9001a2a9201fc001057a0ccc0e38dd90fa6310201ccfe7004a001c01c9079004a2abc1ae87d70592260c14d852315e60abc00e403b8c3a160c6118d171a8d00e67f387d70002009415e8333000e41e45ee835d130626046398b41007200ec1b182c91c060c5414d820d01e2148c81e8835128e2bc201dc001004a001c5ee90790072260c6398b2f12b62394627835d10320efc209837302960d8c00e803b05920f3c14d8361004214ac2cf8af115ea0a545dc8501039e14ea01dcacf005a29da01cc00113122dec4c18c73057a0ccc556872306c62ee40238aa503d608ac10686bb08ca11bc554861d0b06351a012c1390002049c0124035800212e4088402582720004012803504c2028412c818d0442195c36b803704de0d8c1a6800d049500de5e59136806b00040128839163227d457d8ab71622195c36b802d15120d8c5c0800d15b900b616480fb0fae260c4c4898105362dec5a08b930a4e14945b78cf9051e0f3c10780b30d861ad46fc875b028900a61c1814a804f000426685c70962116c0b482fe804b0094013826101420634903800f05920634130865704d6096414b8983130231cc14d8b4119de083c35e88af04960cec67882691f5d009e41c8b191622481c0078839156e0b245888b190dae195c4fa802515da260c4c08c7305362d040138e03041e1af44578add19e22eec3978fae804f26245bd890516222c6432b8aed13060b7463986d713ea0f3c1e68add02a60c8c3a084f700ed009600085830a5a250c011813906660d8c15e801d0b7640f4151889f20fe168c51d40238002080c0fc8fd707a9007600082bd06c60ccc2c1852d2396104c5eb85170bde0d1c10e81bf192a1e8c727903c802f00041998143002e) (ReplayFast.packedGroup 6 0x34003803f003a000403d826b00c6017c3eb898117260a1c1ae851d04c20a5c022400180e600740068063021e01ec1ae800100ba1f5c4c18c0900fa035405f84671ed101f6031800d000201f43a4807508e501ee0068015000101ce000806f80ee0032031c001001a00d603b8138802b013437680d90d5a322c03780868003000401a800d007e007401a826f002a09ac0068001000e017c3eb898117260a1c1ae851d052e0fec08b809304c1000609c80a700c600540004063806a0984053828704b20bdc00a818d003a017c9038983131231cc5bd8099041a010c15e903d03d60caa030c08500a6010c039402380ba02ec05085ef019500560068015012604e403f8015806a0184143801d04de00341308063004609e4198807b002a00fe2048220802b00d40c6801d04de0a5c29180fb240e00544c48981059604c41668b7b172630fc01f407b806a09e441e825880470034029802300b70f7c064402380c600d41308259001a007402e8043015a01ec011824b00be016c1c2406386ba04e4006804f80a613342ba804f017603240ae83d70619018600e803504de003402e800704b20304041806100be088461b80628107001c05a8138806b020c01a80930019020e0558139006a02dc000c00d00a6007402e86e70186010c15e82cf000223b4041809d0ee6376a05bc13900fe00d2055c83904aa00d2027c05d02b2013c2e0407f801a014c034c03d0185018633887cf0a5a02e4069403580fe00d4034801d001a02ac087835d00ba11cc3db87cd0fae01844c1898118e62e4c597883f0302080455d8045157902ae003803480d3003400e805d00a6010c05580e900d100d609c807f003a029c41c89a90fae260c6398034814f010c0068053010a01ce03882bd0106071448f8072810b0f6c12880b680ff007406d807f010a0d7441f8181157a273453a80070a460ca410087d701f6260c4c48981002a0d5c5bd8b93059a04c48468c3f0d85021609c807f801a01740298043015a01ec053807f016a03441ae80ab07be058405b808503bd034605a9079001a029c05f80ad03d6014c06d80d1003a20e40388b1115122bec0d7868d135225246368118816b003402e80530086029c03f807b01b6286c0da835d015605840cc80b481b70034204800d00ba04e402180ad00f60372068cbdd000e036c068813881b72f7406f80db0271037e091800c81bb160c01140d197ba003405d80ad014e06d406840db8a5a003402e805300860284053807f08a611dc18680c881830024006401d801a017401c801c8003030400040d98506000206bc1a5000101fe03f800081ab0c0400040a5814a0002069ca070001034617a8000819b2ffc00040cb85f20002064c4130001031617d8000814f029c00040c3833a000205ec0df000102ee318800081730b5400040b782d6000205ac1db000102c60938000815b02b400040af87360002055cc1f000100f601e8000814703ac00040a18d8e000204fcd330001027627d8000813737740004097a45e000204acdb9000102468d98000811b43840004089a2660002043ceb900010206809800080fb3dec000407b9bf6000203cca23000101de5ed800080eb27440004071993a0002037c0e5000101b60718000801f003c0f9406b86060002034c2fd00010176169800080ab0e74000405387260002026c2070001010e199800080570ce40004029866a000200ec00d0056001c1ae8819003a024c2048041170200a41358297031a0a1c029826104421b5c9038117049a2602014c02b000e2f7400680410812024c1ae801d0051010600084730f720b4c071913320363c4434b908f1b02209c188403f8dae23ca01cc0010672081c06a804c8057007409c400980020b4c8cf802b007207541588051001212c4317403b8b4e034a01cc0010056094c04e86791ef61ce405d401d8002003419a8306801b003400e810f000200e43e4800d063a081c06a801d00860d7437689c900a62ebc59487211dae10f41b9803b0b9a052c4cc89171d8100ee00e90b1001900e6006801d0072014c021835d000e12d45ee803b00aa475a01dc001001a00740298bdd096a00e4071839b0b22406c2ad855d10c2172421e8373029626644a28a2f20c100a60c0883f15822af455d83551eae2ae200ec001007600740208126803b010c006803b08c20d7402f8029003a173428e8007068a2f7402e8ccb065229da01dc03f008500a6000800d0052177c0934029808600ec006804b00ba00a4230806900860d740068329059229dc0928a7a80d3023c021402980520032025c363000100e61938038808704e4021804b001a0c7403289a91072017a032c001057a1b9c1b18dd91882404c28b8ddb09ba34fc0d582ee80870004025800d063a1b9c01782bd00ca011c17d8043046a1e943d3907f0ed234fc16784c920210196006831d006d012e025813880a70c9c13c404b801a012c029805f865209ba029c001009609640508261001a0c7412586db0592049c0c6865706c600dc110834d06ea0a6440d8324809f16d4146404b8002012c093804f10722c6455b8afb16222b74164812480970034029804a80bb0ca454040598002404c8e58c9d0b760a9c09740538002013c006831d06c6376462083a72026162428b82ef0bfe16dc1f89095123e20e458c8ab715f6))) (q (q (ReplayFast.packedGroup 5 0x8cc32f8067002e070c07d801904161b6423783ab1a060b3409882cb124225044c9890112b6112c0a5850107160e3402b4019803600340008003032e001c119865f06ba003c0f285230012093c00b810f038603ec1cf818500ce174c2e8820b0db211bc1d58d03185a0b3409882cb12420c2c108894111de256c084892d145e14041c5826508820ff40d88048802f0004006800306ba003c0f285230012093c0cb80070466197c0338041073207644c980af06f6052c2e48088801f000400680030012093c0cb80070466197c033835d081207641bd800f03a2001428e83991325003e1a88002801302c40068001032e000c003806706ba0024007801183a21734063400f8096000400481e50006070c07d835d0a46001c119819704160eac120805300b500260478003827202c409c8001030a000c004800d0002022c0cb80610466019c00781d10b9a1474000822c801f000401185830416079436c8970801300040018009032e003400081d10a3a17340c28241000207441a9820a80130004001808b0012079430185230096065c0c28657019d0026021801880070004045801100060004004843700ce08cc02981d1030a065c054800f03ca3e34105400f800200340cb81850cae082c09680470db21d044a08bbd173e337c0a8820d093202440ea803a8007000404581d907a2090400881d1032e061432b80030466019c21b801703ca0c5c28d895d134e0e64018835f02a2250411c823d0476182c29888b11216003c7a68690802f0004006801b0116000c21b80670466010c120801103a2065c0c28657006e169c105812d008e1b647bf80c505a21d0423684690a4225045de8b9f19be37040a8820d0b1a024448681d509463b248af4003800200440e88197030a022c00181e5000200347c8820a8007010c06b80370a5e169c01d80330b82000c01284b91a5641d40408095142d0046027800103d20794025808b032e07641208011046610dc00b8d0d134e107c10540178002006c11981c303ca03ec0c2808b032e182c306820b078a0eac4ab85250a4e23840598fa0802300040f4808b036a15d42668197030a01e410586d90086005c3df8011005a1ce402c40178002010c26681d9030a02842e384b10e72014400b8027027a0dcc4a08bed1ab9006e000825c801b089c000c01b001a024c09c806f003a00040c686dd0495007600d80010daa0074006805d007e19a4010804d014600540668baf0e92015404380e9006a09d412b4035801a00d401fc01b001a024c00088390831006e000801b04c21b6c125401b807e003403b801b000100fe7f38001801a018c049800100c6) (ReplayFast.packedGroup 4 0x4448b899902960dcc00186e700860af46208071008e06fc0628d3f0f49004600681870005003e1ae8139001e0044023800900061b9c02182bd018a026c3d281d5003e34fa008c00f000600a4032400f8006003c02385a70dce010c15e80c501361e9c3d281d51a7e06fc455400f8b4e00a40e3858b2282193428b81d501020aec8d640098006002433486df0026003a004c003001e09d4000800f000e0f9c001877106ba00240e18011049e043c04981d904820f0410f81e50b0620d46118f3d0149004600783450005003e09c800f00a601a4001400f8272000c37382bd007a3e043d3851700b100262c8800300121dc43e5806d0dce09d405780a514261572004c04b0271000e000801703860054008800f000600240cb80070466197c033835d0dda0134087801b057e090423987b700ea025c5d78749011a021c368817d013e20a41b840178002003400a81d10022003c00481970006001c119865f00ce00e4376804d00560afc05e806b062e0dcc4cc8004802b0004008800306ba003c0f285230012093c0cb80070466197c00b81c3021e03ec1cf801503b10046006800100060d740078197000e019c00c80108037000400681d103ca093c18b821f13320fdc00240198002003400d818500060d7400781e50a4600241278197000e)) (q (ReplayFast.packedGroup 1 0xbc000c00d000200240e88003001e1474008824f002a001c049806707ce0764120837b0016001200ac13900230034000800903a2003c2e6812d1d82) (ReplayFast.packedGroup 0 0x180010cd21b7c00981390006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h64 h84 h91 h100 h112 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3160 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z880,Z3943,Z880,Z880⟩,Z1615,Z2393⟩,⟨⟨(R u71 Z309 71),Z3390,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,Z4026,Z1105,Z1105⟩,(R Z1795 u100 100),Z2547⟩,⟨⟨(R u27 Z493 27),Z3652,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R Z1320 u122 122),Z4135,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1994 71),Z2713⟩,⟨⟨(R u70 Z674 70),Z3858,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,Z2222,Z2846⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3231,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z982 84),Z3965,(R u84 Z982 84),(R u84 Z982 84)⟩,(R u1 Z1649 1),(R u112 Z2416 112)⟩,⟨⟨(R u1 Z370 1),Z3445,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),Z4062,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1869,(R Z2588 u122 122)⟩,⟨⟨Z554,Z3718,Z554,Z554⟩,⟨(R u27 Z1378 27),Z4165,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u57 Z2074 57),Z2753⟩,⟨⟨(R u71 Z723 71),Z3880,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1516,Z2283,(R u120 Z2908 120)⟩⟩,⟨⟨⟨Z141,(R u64 (R (R Z3288 u48 48) u56 56) 64),Z141,Z141⟩,⟨(R Z1027 u5 5),Z3987,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1696,(R u112 Z2472 112)⟩,⟨⟨Z424,Z3517,Z424,Z424⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4095,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1905,Z2626⟩,⟨⟨Z586,Z3775,Z586,Z586⟩,(R u84 Z1419 84),Z2124,Z2786⟩,⟨⟨Z777,Z3903,Z777,Z777⟩,(R u27 Z1535 27),(R Z2325 u125 125),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3341,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1065 6),Z4005,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1744,(R u57 Z2502 57)⟩,⟨⟨Z460,Z3579,Z460,Z460⟩,⟨Z1272,Z4114,Z1272,Z1272⟩,(R u70 Z1949 70),Z2675⟩,⟨⟨(R Z628 u69 69),Z3809,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1465,(R Z2169 u122 122),Z2821⟩,⟨⟨(R u65 Z828 65),Z3925,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1569,(R u112 Z2358 112),(R (R Z3099 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3183 u58 58),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z3951,Z889,Z889⟩,Z1621,Z2398⟩,⟨⟨(R u71 Z313 71),Z3417,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z4031,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1809,Z2560⟩,⟨⟨Z513,Z3661,Z513,Z513⟩,⟨(R u27 Z1330 27),Z4147,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u71 Z2002 71),Z2722⟩,⟨⟨Z682,Z3862,Z682,Z682⟩,Z1494,(R u112 Z2255 112),Z2858⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3256,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z992 84),Z3969,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1661,Z2421⟩,⟨⟨(R u1 Z379 1),Z3469,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1158,Z4080,Z1158,Z1158⟩,Z1880,(R Z2593 u122 122)⟩,⟨⟨Z565,Z3724,Z565,Z565⟩,(R u27 Z1385 27),(R u57 Z2081 57),Z2761⟩,⟨⟨(R u71 Z730 71),Z3884,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1520,Z2294,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3319,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,(R Z3991 u100 100),Z1037,Z1037⟩,Z1704,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z434,Z3524,Z434,Z434⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4100,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1918 6),Z2641⟩,⟨⟨(R Z601 u5 5),Z3782,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1428,(R (R Z2141 u44 44) u58 58),(R u120 Z2791 120)⟩,⟨⟨Z786,Z3911,Z786,Z786⟩,(R u27 Z1540 27),Z2329,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3359,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1076 6),Z4011,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1749,(R u121 Z2516 121)⟩,⟨⟨Z469,Z3595,Z469,Z469⟩,⟨(R Z1292 u58 58),Z4120,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1958,(R u84 Z2682 84)⟩,⟨⟨(R u6 Z642 6),Z3817,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1476 u125 125),(R (R Z2191 u44 44) u59 59),(R u120 Z2833 120)⟩,⟨⟨Z840,Z3929,Z840,Z840⟩,(R Z1581 u91 91),Z2362,(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z916 27),(R Z3955 u100 100),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1634,(R Z2406 u48 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3427,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1129 7),Z4052,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1822,(R Z2566 u58 58)⟩,⟨⟨(R Z526 u91 91),Z3696,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u27 Z1339 27),Z4152,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2011,Z2730⟩,⟨⟨(R u7 Z703 7),Z3868,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1500,(R u112 Z2262 112),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3260 u125 125) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1001 84),Z3975,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u65 Z1676 65),Z2427⟩,⟨⟨(R u65 Z396 65),Z3489,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u84 Z1194 84),Z4085,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1886,Z2610⟩,⟨⟨Z574,Z3739,Z574,Z574⟩,Z1394,(R u121 Z2098 121),(R Z2776 u56 56)⟩,⟨⟨Z745,Z3895,Z745,Z745⟩,Z1526,Z2301,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3325,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1045,Z3995,Z1045,Z1045⟩,Z1716,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z443,Z3568,Z443,Z443⟩,⟨(R u57 Z1235 57),(R Z4104 u100 100),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1925 6),Z2645⟩,⟨⟨Z612,Z3787,Z612,Z612⟩,Z1451,Z2156,Z2796⟩,⟨⟨(R u1 Z800 1),(R Z3915 u100 100),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1547 27),Z2337,(R Z3050 u91 91)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3376,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1091 70),Z4016,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1758,(R u121 Z2525 121)⟩,⟨⟨Z474,Z3615,Z474,Z474⟩,⟨Z1296,Z4125,Z1296,Z1296⟩,(R u7 Z1973 7),(R u120 (R u84 Z2691 84) 120)⟩,⟨⟨(R u6 Z653 6),Z3830,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1480 u125 125),(R Z2196 u59 59),(R u120 Z2837 120)⟩,⟨⟨Z863,Z3935,Z863,Z863⟩,(R Z1586 u91 91),(R u112 Z2367 112),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3211,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z931 84),Z3959,(R u84 Z931 84),(R u84 Z931 84)⟩,(R Z1638 u128 128),(R u112 Z2412 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3437,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1144 71),Z4057,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2573⟩,⟨⟨(R Z550 u44 44),Z3712,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4157,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2064,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3876,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1511,Z2276,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z3265 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1013,Z3979,Z1013,Z1013⟩,(R u65 Z1685 65),(R u112 Z2465 112)⟩,⟨⟨(R u65 Z408 65),Z3498,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u120 (R u84 Z1202 84) 120),(R Z4090 u100 100),(R u120 (R u84 Z1202 84) 120),(R u120 (R u84 Z1202 84) 120)⟩,Z1895,Z2617⟩,⟨⟨Z578,Z3753,Z578,Z578⟩,(R u84 Z1415 84),(R u121 Z2106 121),(R u120 Z2782 120)⟩,⟨⟨(R u112 Z769 112),Z3899,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1531,Z2311,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3333,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1056 u69 69),Z4001,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1736,(R u57 Z2493 57)⟩,⟨⟨Z453,Z3574,Z453,Z453⟩,⟨(R u121 Z1260 121),(R Z4110 u100 100),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1941 70),Z2650⟩,⟨⟨Z619,Z3801,Z619,Z619⟩,Z1456,Z2165,Z2817⟩,⟨⟨(R u1 Z809 1),Z3919,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u27 Z1553 27),(R Z2351 u48 48),Z3086⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3384,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),Z4021,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1784,(R u121 Z2532 121)⟩,⟨⟨Z481,Z3621,Z481,Z481⟩,⟨Z1312,Z4130,Z1312,Z1312⟩,(R u7 Z1978 7),Z2704⟩,⟨⟨(R u70 Z667 70),Z3839,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1484,Z2218,(R u120 Z2841 120)⟩,⟨⟨(R u84 Z873 84),Z3939,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u64 Z1597 64),Z2372,(R u57 Z3122 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3172 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z882 84),Z3944,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1616,Z2394⟩,⟨⟨(R u71 Z310 71),Z3408,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4027,Z1110,Z1110⟩,(R Z1796 u100 100),Z2548⟩,⟨⟨Z496,Z3653,Z496,Z496⟩,⟨(R Z1321 u122 122),Z4137,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1997 71),Z2716⟩,⟨⟨(R u70 Z676 70),Z3859,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1490,(R u112 Z2250 112),Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3237 u59 59),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z986 84),Z3966,(R u84 Z986 84),(R u84 Z986 84)⟩,(R u1 Z1650 1),(R u112 Z2418 112)⟩,⟨⟨(R u1 Z373 1),Z3446,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1153 71),Z4077,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1874 u5 5),(R Z2589 u122 122)⟩,⟨⟨Z559,Z3719,Z559,Z559⟩,⟨(R u27 Z1379 27),Z4166,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u57 Z2076 57),Z2758⟩,⟨⟨(R u71 Z726 71),Z3881,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1517,Z2285,(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u64 (R (R Z3289 u48 48) u56 56) 64),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1032,Z3988,Z1032,Z1032⟩,Z1698,(R u112 Z2474 112)⟩,⟨⟨Z425,Z3519,Z425,Z425⟩,⟨(R u57 Z1223 57),Z4096,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1912 6),Z2628⟩,⟨⟨Z590,Z3776,Z590,Z590⟩,Z1420,Z2126,Z2787⟩,⟨⟨(R u112 Z778 112),Z3904,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1537,(R Z2326 u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3351,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1067 6),Z4006,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1745 u100 100),(R u57 Z2503 57)⟩,⟨⟨Z463,Z3589,Z463,Z463⟩,⟨Z1274,Z4116,Z1274,Z1274⟩,(R u70 Z1950 70),(R u84 Z2677 84)⟩,⟨⟨Z633,Z3810,Z633,Z633⟩,Z1466,Z2170,Z2823⟩,⟨⟨(R u65 Z830 65),Z3926,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1570,(R u112 Z2359 112),(R (R Z3100 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3204,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z3952,Z896,Z896⟩,Z1625,Z2399⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3422,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1124 7),Z4049,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1815,(R Z2562 u58 58)⟩,⟨⟨(R Z521 u91 91),Z3663,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u27 Z1333 27),Z4148,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u71 Z2003 71),Z2725⟩,⟨⟨Z686,Z3863,Z686,Z686⟩,Z1496,(R u112 Z2256 112),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3257,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z998 84),Z3970,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u65 Z1670 65),Z2422⟩,⟨⟨(R u1 Z383 1),Z3470,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1163,Z4081,Z1163,Z1163⟩,Z1881,Z2594⟩,⟨⟨Z566,Z3733,Z566,Z566⟩,Z1387,(R u57 Z2083 57),Z2762⟩,⟨⟨(R u71 Z732 71),Z3887,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1522,Z2297,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3320,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,(R Z3992 u100 100),Z1039,Z1039⟩,Z1705,(R u112 Z2483 112)⟩,⟨⟨Z437,Z3563,Z437,Z437⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4101,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u6 Z1920 6),Z2642⟩,⟨⟨(R Z602 u5 5),Z3783,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1439,(R Z2142 u58 58),(R u120 Z2792 120)⟩,⟨⟨Z792,Z3912,Z792,Z792⟩,(R u27 Z1541 27),Z2334,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3372,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1077 6),Z4012,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1751,(R u121 Z2519 121)⟩,⟨⟨Z471,Z3596,Z471,Z471⟩,⟨(R Z1293 u58 58),Z4121,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1965 7),(R u120 Z2684 120)⟩,⟨⟨(R u6 Z644 6),Z3823,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1477 u125 125),(R (R Z2193 u44 44) u59 59),(R u120 Z2834 120)⟩,⟨⟨Z845,Z3930,Z845,Z845⟩,(R Z1582 u91 91),Z2363,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3208 u125 125) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z921 u20 20),(R Z3956 u100 100),(R Z921 u20 20),(R Z921 u20 20)⟩,(R Z1635 u128 128),(R u112 Z2409 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3432,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1130 7),Z4053,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1823 u44 44),(R Z2567 u58 58)⟩,⟨⟨Z527,Z3707,Z527,Z527⟩,⟨(R (R u27 Z1344 27) u59 59),Z4153,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R (R Z2035 u48 48) u56 56),Z2736⟩,⟨⟨(R u7 Z704 7),Z3873,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1508,Z2265,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3261 u125 125) u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),Z3976,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u65 Z1679 65),Z2434⟩,⟨⟨(R u65 Z399 65),Z3491,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u120 (R u84 Z1196 84) 120),Z4087,(R u120 (R u84 Z1196 84) 120),(R u120 (R u84 Z1196 84) 120)⟩,Z1889,Z2613⟩,⟨⟨Z575,Z3743,Z575,Z575⟩,(R u84 Z1412 84),(R u121 Z2100 121),(R Z2777 u56 56)⟩,⟨⟨Z751,Z3896,Z751,Z751⟩,Z1528,Z2302,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3327,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1048,Z3996,Z1048,Z1048⟩,Z1724,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z448,Z3569,Z448,Z448⟩,⟨(R u121 Z1249 121),(R Z4106 u100 100),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1935 70),Z2646⟩,⟨⟨Z613,Z3789,Z613,Z613⟩,Z1453,Z2158,Z2797⟩,⟨⟨(R u1 Z802 1),(R Z3916 u100 100),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1549,Z2339,Z3052⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3378,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1093 70),Z4018,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,(R u121 Z2528 121)⟩,⟨⟨(R u27 Z477 27),Z3616,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1301,Z4126,Z1301,Z1301⟩,(R u7 Z1974 7),Z2700⟩,⟨⟨Z656,Z3833,Z656,Z656⟩,Z1481,Z2201,(R u120 Z2838 120)⟩,⟨⟨(R Z866 u20 20),Z3936,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1587,(R u112 Z2368 112),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z3219 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z937,Z3960,Z937,Z937⟩,(R Z1639 u128 128),(R u112 Z2413 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3439,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1146 71),Z4058,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,Z2577⟩,⟨⟨(R Z551 u44 44),Z3713,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4159,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u57 Z2067 57),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3877,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1512,Z2278,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u64 Z3268 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1019,Z3980,Z1019,Z1019⟩,Z1687,(R u112 Z2466 112)⟩,⟨⟨(R u65 Z411 65),Z3500,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u120 Z1204 120),Z4091,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R Z1900 u69 69),(R Z2618 u59 59)⟩,⟨⟨Z579,Z3756,Z579,Z579⟩,(R u84 Z1416 84),(R u121 Z2107 121),(R u120 Z2783 120)⟩,⟨⟨Z771,Z3900,Z771,Z771⟩,Z1532,Z2313,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3335,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1057,Z4002,Z1057,Z1057⟩,(R Z1741 u100 100),(R u57 Z2496 57)⟩,⟨⟨Z454,Z3575,Z454,Z454⟩,⟨(R u121 Z1261 121),(R Z4111 u100 100),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1944 70),Z2655⟩,⟨⟨Z622,Z3803,Z622,Z622⟩,Z1457,(R Z2166 u122 122),Z2818⟩,⟨⟨(R u1 Z811 1),Z3920,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1562,(R Z2353 u48 48),Z3087⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3385,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z4022,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1786,Z2537⟩,⟨⟨(R u27 Z484 27),Z3627,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R Z1317 u122 122),Z4131,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1988 71),Z2706⟩,⟨⟨(R u70 Z668 70),Z3840,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1485,Z2219,Z2843⟩,⟨⟨(R u84 Z875 84),Z3940,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u64 Z1603 64),Z2374,(R u57 Z3123 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3173 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z884 84),Z3947,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1618,Z2395⟩,⟨⟨(R u71 Z311 71),Z3412,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1116 7),Z4029,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1797 u100 100),Z2554⟩,⟨⟨Z504,Z3656,Z504,Z504⟩,⟨(R u27 Z1325 27),Z4138,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u71 Z1999 71),Z2719⟩,⟨⟨(R u70 Z677 70),Z3860,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1492,Z2252,Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3254,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z988 84),Z3967,(R u84 Z988 84),(R u84 Z988 84)⟩,(R u1 Z1655 1),Z2419⟩,⟨⟨(R u1 Z376 1),Z3454,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1155 71),(R Z4078 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1875 u5 5),(R Z2591 u122 122)⟩,⟨⟨Z560,Z3721,Z560,Z560⟩,⟨(R u27 Z1381 27),Z4167,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u57 Z2078 57),Z2759⟩,⟨⟨(R u71 Z727 71),Z3882,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1518,Z2287,(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3317,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1034,Z3989,Z1034,Z1034⟩,Z1699,(R u112 Z2476 112)⟩,⟨⟨Z431,Z3521,Z431,Z431⟩,⟨(R u57 Z1225 57),Z4097,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1914 6),Z2633⟩,⟨⟨Z596,Z3778,Z596,Z596⟩,(R u84 Z1421 84),(R (R Z2138 u44 44) u58 58),Z2788⟩,⟨⟨(R u112 Z781 112),Z3907,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1538,(R Z2327 u125 125),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3352,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1069 6),Z4009,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,(R u57 Z2505 57)⟩,⟨⟨Z466,Z3591,Z466,Z466⟩,⟨Z1277,Z4117,Z1277,Z1277⟩,(R u70 Z1951 70),(R u120 Z2678 120)⟩,⟨⟨(R u6 Z635 6),Z3813,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1468,Z2183,Z2824⟩,⟨⟨(R u65 Z832 65),Z3927,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1575,Z2360,(R (R Z3101 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3953,Z898,Z898⟩,Z1627,Z2401⟩,⟨⟨Z315,Z3424,Z315,Z315⟩,⟨(R u7 Z1126 7),Z4050,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1820 u44 44),(R Z2563 u58 58)⟩,⟨⟨(R Z524 u91 91),Z3665,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u27 Z1334 27),Z4150,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u71 Z2004 71),Z2726⟩,⟨⟨(R u7 Z697 7),Z3864,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1497,Z2259,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3258 u125 125) u128 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z999 84),Z3973,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u65 Z1673 65),Z2424⟩,⟨⟨(R u1 Z386 1),Z3471,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1191,Z4083,Z1191,Z1191⟩,Z1883,Z2601⟩,⟨⟨Z569,Z3735,Z569,Z569⟩,Z1388,(R u121 Z2093 121),Z2770⟩,⟨⟨Z735,Z3888,Z735,Z735⟩,Z1523,Z2299,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3321,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z3993,Z1041,Z1041⟩,Z1707,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z440,Z3564,Z440,Z440⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4102 u100 100),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u6 Z1923 6),Z2643⟩,⟨⟨Z609,Z3784,Z609,Z609⟩,Z1444,(R (R Z2143 u44 44) u58 58),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z795 1),Z3913,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1545 27),Z2335,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3373,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1086 70),Z4013,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,(R u121 Z2522 121)⟩,⟨⟨Z472,Z3613,Z472,Z472⟩,⟨(R Z1294 u58 58),Z4122,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1967 7),(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u6 Z650 6),Z3824,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),(R (R Z2194 u44 44) u59 59),(R u120 Z2835 120)⟩,⟨⟨Z850,Z3933,Z850,Z850⟩,(R Z1583 u91 91),Z2365,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3209 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z925 84),Z3957,(R u84 Z925 84),(R u84 Z925 84)⟩,(R Z1636 u128 128),(R u112 Z2410 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3433,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1139 71),Z4054,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1824 u44 44),Z2568⟩,⟨⟨Z533,Z3708,Z533,Z533⟩,⟨(R (R u27 Z1345 27) u59 59),Z4155,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u120 (R u112 Z2045 112) 120),Z2742⟩,⟨⟨(R u7 Z706 7),Z3874,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1509,(R u112 Z2268 112),(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3262 u128 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1003 84),Z3977,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u65 Z1682 65),(R u112 Z2462 112)⟩,⟨⟨(R u65 Z403 65),Z3493,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u120 Z1198 120),Z4088,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1890,(R Z2615 u59 59)⟩,⟨⟨Z576,Z3746,Z576,Z576⟩,Z1413,(R u121 Z2102 121),(R u120 Z2780 120)⟩,⟨⟨(R Z761 u48 48),Z3897,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1529,Z2304,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3328,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1051 u69 69),Z3997,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,Z2488⟩,⟨⟨Z450,Z3570,Z450,Z450⟩,⟨(R u121 Z1251 121),(R Z4107 u100 100),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1938 70),Z2647⟩,⟨⟨Z616,Z3791,Z616,Z616⟩,Z1454,Z2161,Z2804⟩,⟨⟨(R u1 Z804 1),Z3917,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1550,Z2346,(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3380,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1095 70),Z4019,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,(R u121 Z2529 121)⟩,⟨⟨Z478,Z3619,Z478,Z478⟩,⟨Z1303,Z4127,Z1303,Z1303⟩,(R u7 Z1976 7),Z2701⟩,⟨⟨(R u70 Z661 70),Z3835,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1482,Z2214,(R u120 Z2839 120)⟩,⟨⟨(R Z868 u20 20),Z3937,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1590,(R u112 Z2369 112),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u64 Z3220 64),Z35,Z35⟩,⟨(R Z950 u91 91),Z3961,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1640,(R u112 Z2414 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3441,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),Z4060,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1863,Z2579⟩,⟨⟨(R Z552 u44 44),Z3715,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1375,Z4160,Z1375,Z1375⟩,(R u57 Z2070 57),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3878,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,Z2280,(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u64 Z3271 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1022,Z3983,Z1022,Z1022⟩,Z1693,(R u112 Z2468 112)⟩,⟨⟨Z417,Z3501,Z417,Z417⟩,⟨(R u120 (R u84 Z1207 84) 120),Z4092,(R u120 (R u84 Z1207 84) 120),(R u120 (R u84 Z1207 84) 120)⟩,(R Z1901 u69 69),(R Z2619 u59 59)⟩,⟨⟨Z580,Z3757,Z580,Z580⟩,Z1417,(R u121 Z2109 121),Z2784⟩,⟨⟨(R u112 Z772 112),Z3901,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1533,Z2317,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3337,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1060 6),Z4003,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1742 u100 100),(R u57 Z2497 57)⟩,⟨⟨Z457,Z3577,Z457,Z457⟩,⟨(R Z1263 u91 91),(R Z4112 u100 100),(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u70 Z1946 70),Z2661⟩,⟨⟨Z625,Z3805,Z625,Z625⟩,Z1460,(R Z2167 u122 122),Z2819⟩,⟨⟨(R u65 Z821 65),Z3921,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1563,(R u112 Z2356 112),Z3088⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3386,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4023,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1789,Z2541⟩,⟨⟨(R u27 Z486 27),Z3629,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R Z1318 u122 122),Z4133,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1991 71),Z2707⟩,⟨⟨(R u70 Z670 70),Z3841,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,Z2220,Z2844⟩,⟨⟨Z876,Z3941,Z876,Z876⟩,Z1608,Z2380,(R u57 Z3124 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u64 Z3174 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z886 84),Z3948,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1619,Z2396⟩,⟨⟨(R u71 Z312 71),Z3415,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1118 7),Z4030,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1803,Z2557⟩,⟨⟨Z507,Z3658,Z507,Z507⟩,⟨(R u27 Z1328 27),Z4139,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u71 Z2000 71),Z2721⟩,⟨⟨(R u70 Z679 70),Z3861,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1493,Z2253,Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3255,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z990 84),Z3968,(R u84 Z990 84),(R u84 Z990 84)⟩,(R u1 Z1659 1),Z2420⟩,⟨⟨(R u1 Z377 1),Z3462,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1156 71),Z4079,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1876 u5 5),(R Z2592 u122 122)⟩,⟨⟨Z564,Z3722,Z564,Z564⟩,(R u27 Z1382 27),(R u57 Z2080 57),Z2760⟩,⟨⟨(R u71 Z729 71),Z3883,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1519,Z2289,(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3318,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1035,Z3990,Z1035,Z1035⟩,Z1701,(R u112 Z2479 112)⟩,⟨⟨Z433,Z3522,Z433,Z433⟩,⟨(R u57 Z1226 57),Z4099,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1915 6),Z2639⟩,⟨⟨Z599,Z3780,Z599,Z599⟩,(R Z1424 u91 91),(R (R Z2140 u44 44) u58 58),(R u120 Z2790 120)⟩,⟨⟨(R u112 Z784 112),Z3908,(R u112 Z784 112),(R u112 Z784 112)⟩,(R u27 Z1539 27),(R Z2328 u125 125),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3353,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),Z4010,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1748,(R u57 Z2506 57)⟩,⟨⟨Z468,Z3593,Z468,Z468⟩,⟨(R Z1291 u58 58),Z4118,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1952,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u6 Z638 6),Z3816,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1471,Z2188,(R Z2830 u56 56)⟩,⟨⟨(R u65 Z837 65),Z3928,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1576,Z2361,(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z913 27),Z3954,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1630,(R Z2404 u48 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3425,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1127 7),(R Z4051 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1821 u44 44),(R Z2565 u58 58)⟩,⟨⟨(R Z525 u91 91),Z3670,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u27 Z1336 27),Z4151,(R u27 Z1336 27),(R u27 Z1336 27)⟩,Z2005,Z2729⟩,⟨⟨(R u7 Z701 7),Z3866,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1499,(R u112 Z2261 112),(R u120 Z2889 120)⟩⟩,⟨⟨⟨Z88,(R (R Z3259 u125 125) u128 128),Z88,Z88⟩,⟨(R u84 Z1000 84),Z3974,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u65 Z1675 65),Z2425⟩,⟨⟨Z391,Z3488,Z391,Z391⟩,⟨(R u120 Z1193 120),Z4084,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1884,Z2604⟩,⟨⟨Z572,Z3737,Z572,Z572⟩,Z1391,(R u121 Z2096 121),Z2771⟩,⟨⟨Z739,Z3889,Z739,Z739⟩,Z1525,Z2300,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3323,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1043,Z3994,Z1043,Z1043⟩,Z1710,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z442,Z3566,Z442,Z442⟩,⟨(R u57 Z1234 57),(R Z4103 u100 100),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1924 6),Z2644⟩,⟨⟨Z610,Z3786,Z610,Z610⟩,Z1450,Z2154,(R u120 Z2794 120)⟩,⟨⟨(R u1 Z798 1),Z3914,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1546 27),Z2336,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3375,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1089 70),Z4014,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1754,(R u121 Z2523 121)⟩,⟨⟨Z473,Z3614,Z473,Z473⟩,⟨(R Z1295 u58 58),Z4123,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1968 7),(R u84 Z2688 84)⟩,⟨⟨(R u6 Z651 6),Z3825,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1479 u125 125),(R (R Z2195 u44 44) u59 59),(R u120 Z2836 120)⟩,⟨⟨Z854,Z3934,Z854,Z854⟩,(R Z1585 u91 91),(R u112 Z2366 112),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3210 u122 122) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z928 84),Z3958,(R u84 Z928 84),(R u84 Z928 84)⟩,(R Z1637 u128 128),(R u112 Z2411 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3436,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1142 71),Z4056,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1825 u44 44),Z2570⟩,⟨⟨Z548,Z3710,Z548,Z548⟩,⟨(R (R u27 Z1346 27) u59 59),Z4156,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u120 (R u112 Z2051 112) 120),(R Z2747 u125 125)⟩,⟨⟨Z709,Z3875,Z709,Z709⟩,Z1510,(R Z2273 u100 100),(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3263 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1004,Z3978,Z1004,Z1004⟩,(R u65 Z1684 65),(R u112 Z2463 112)⟩,⟨⟨(R u65 Z405 65),Z3495,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u84 Z1200 84),Z4089,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1892,(R Z2616 u59 59)⟩,⟨⟨Z577,Z3749,Z577,Z577⟩,Z1414,(R u121 Z2104 121),(R u120 Z2781 120)⟩,⟨⟨(R Z763 u48 48),Z3898,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1530,Z2306,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3331,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),Z3998,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1727,(R u57 Z2490 57)⟩,⟨⟨Z451,Z3572,Z451,Z451⟩,⟨(R u121 Z1252 121),(R Z4108 u100 100),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1940 70),Z2649⟩,⟨⟨Z618,Z3792,Z618,Z618⟩,Z1455,(R Z2164 u122 122),Z2806⟩,⟨⟨(R u1 Z806 1),Z3918,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u27 Z1552 27),Z2348,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3382,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),(R Z4020 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1783,(R u121 Z2531 121)⟩,⟨⟨(R u27 Z480 27),Z3620,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1307,Z4129,Z1307,Z1307⟩,(R u7 Z1977 7),Z2703⟩,⟨⟨(R u70 Z664 70),Z3837,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1483,Z2217,(R u120 Z2840 120)⟩,⟨⟨(R u84 Z872 84),Z3938,(R u84 Z872 84),(R u84 Z872 84)⟩,(R u64 Z1591 64),(R u112 Z2371 112),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u64 Z3221 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z979 84),Z3962,(R u84 Z979 84),(R u84 Z979 84)⟩,(R u1 Z1647 1),(R u112 Z2415 112)⟩,⟨⟨Z368,Z3443,Z368,Z368⟩,⟨(R u71 Z1150 71),Z4061,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1866,Z2583⟩,⟨⟨(R Z553 u44 44),Z3716,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u27 Z1376 27),Z4161,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u57 Z2072 57),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3879,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1514,Z2281,(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u64 Z3277 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1025 u5 5),Z3984,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1695,(R u112 Z2470 112)⟩,⟨⟨Z421,Z3505,Z421,Z421⟩,⟨Z1216,Z4093,Z1216,Z1216⟩,(R Z1904 u69 69),(R Z2620 u59 59)⟩,⟨⟨Z583,Z3763,Z583,Z583⟩,(R u84 Z1418 84),Z2117,Z2785⟩,⟨⟨(R u112 Z775 112),Z3902,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1534,(R Z2323 u125 125),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3339,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1063 6),Z4004,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1743 u100 100),(R u57 Z2499 57)⟩,⟨⟨Z459,Z3578,Z459,Z459⟩,⟨Z1269,Z4113,Z1269,Z1269⟩,(R u70 Z1947 70),(R u120 Z2674 120)⟩,⟨⟨(R Z627 u69 69),Z3806,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1462,(R Z2168 u122 122),Z2820⟩,⟨⟨(R u65 Z824 65),Z3922,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1564,(R u112 Z2357 112),Z3098⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3388,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4025,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1794 u100 100),Z2545⟩,⟨⟨(R u27 Z490 27),Z3641,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R Z1319 u122 122),Z4134,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1993 71),Z2710⟩,⟨⟨(R u70 Z673 70),Z3854,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,Z2221,Z2845⟩,⟨⟨Z878,Z3942,Z878,Z878⟩,Z1614,Z2382,Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
