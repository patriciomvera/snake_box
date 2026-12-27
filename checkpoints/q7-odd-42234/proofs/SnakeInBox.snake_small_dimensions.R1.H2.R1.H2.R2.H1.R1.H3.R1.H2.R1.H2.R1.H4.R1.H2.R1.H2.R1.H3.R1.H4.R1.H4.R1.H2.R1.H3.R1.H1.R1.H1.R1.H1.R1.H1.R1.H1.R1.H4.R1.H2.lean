import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303419347153) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 3219847) (lf 99517413499043) (lf 99517413499043)) (lf 4228341807) (lf 136903762026697)) (node (node (lf 1695919) (lf 141304358904001) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 1785991) (lf 1400875) (lf 1400875)) (lf 55531042086981) (lf 140202699612375)) (node (node (lf 18143619768329) (lf 3359011) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446953) (lf 102265856147496) (lf 62126769446953) (lf 62126769446953)) (lf 128106595131529) (lf 131407277777063)) (node (node (lf 6375612447) (lf 3342667) (lf 6375612447) (lf 6375612447)) (node (lf 101716973658265) (lf 126458065109076) (lf 101716973658265) (lf 101716973658265)) (lf 8781650092566125297862) (lf 130307900350669))) (node (node (node (lf 172037) (lf 2089191) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 1089553) (lf 56628003282983) (lf 56628003282983)) (lf 1144019871287591070) (lf 122060556427466)) (node (node (lf 10403094675) (lf 3260675) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 10200743953) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8412670170696942895236) (lf 12986944728738600452128)) (node (node (lf 101715094446217) (lf 3309867) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827497287824) (lf 117659824472116) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 120410282221763) (lf 128108608430249)) (node (node (lf 1318945) (lf 3195229) (lf 1318945) (lf 1318945)) (node (lf 105016045559979) (lf 15302606948) (lf 105016045559979) (lf 105016045559979)) (lf 132506252353743) (lf 69826572574767))) (node (node (node (lf 1122313) (lf 136904835801273) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 1785861) (lf 22542605918217) (lf 22542605918217)) (lf 141300197744825) (lf 123709890977997)) (node (node (lf 99516071190675) (lf 3195149) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685025453) (lf 1785873) (lf 12685025453) (lf 12685025453)) (lf 127007083520195) (lf 123709622460577)) (node (node (lf 120407194837147) (lf 3506487) (lf 120407194837147) (lf 120407194837147)) (node (lf 101167217803412) (lf 125356808634426) (lf 101167217803412) (lf 101167217803412)) (lf 7315628109) (lf 1925227)) (node (node (lf 106113677893785) (lf 3506533) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860085) (lf 131956697071716) (lf 68723570860085) (lf 68723570860085)) (lf 121510599237829) (lf 140203773485287))) (node (node (node (lf 1286277) (lf 8523604031) (lf 1286277) (lf 1286277)) (node (lf 128104447402121) (lf 17046741118) (lf 128104447402121) (lf 128104447402121)) (lf 4765294659) (lf 69825498701903)) (node (node (lf 47830433718291) (lf 3178773) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 17046683665) (lf 12819243183) (lf 12819243183)) (lf 1477224663142154248) (lf 130307766132933)) (node (node (lf 6241361941) (lf 3490115) (lf 6241361941) (lf 6241361941)) (node (lf 3825541145) (lf 136352327729216) (lf 3825541145) (lf 3825541145)) (lf 5302214727) (lf 62129722712109)) (node (node (lf 1351717) (lf 3342703) (lf 1351717) (lf 1351717)) (node (lf 106115557138605) (lf 16644014200) (lf 106115557138605) (lf 106115557138605)) (lf 1540282755446259734) (lf 1657386792662171728)))) (node (node (node (node (lf 1204357) (lf 141303419314353) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 3473789) (lf 125905692598437) (lf 125905692598437)) (lf 8523341855) (lf 123709622395033)) (node (node (lf 270353) (lf 141303956119745) (lf 270353) (lf 270353)) (node (lf 96218878664867) (lf 15435874311) (lf 96218878664867) (lf 96218878664867)) (lf 112713432342723) (lf 140202699579551)) (node (node (lf 10330428900450345598984) (lf 3178789) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751783085) (lf 14631108648) (lf 106114751783085) (lf 106114751783085)) (lf 8560262142083443769540) (lf 16040911015)) (node (node (lf 6375858207) (lf 3375445) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184553) (lf 14228095060) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192783) (lf 1080994218402152652))) (node (node (node (lf 1220741) (lf 2039929) (lf 1220741) (lf 1220741)) (node (lf 6912598055) (lf 11275378728) (lf 6912598055) (lf 6912598055)) (lf 35738356260897) (lf 122060489179290)) (node (node (lf 29138736029715) (lf 3416479) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009387) (lf 12080021521) (lf 4094009387) (lf 4094009387)) (lf 47833655337027) (lf 123710025212113)) (node (node (lf 119309428072601) (lf 3309873) (lf 119309428072601) (lf 119309428072601)) (node (lf 31339638464533) (lf 126455917625396) (lf 31339638464533) (lf 31339638464533)) (lf 129206509461699) (lf 136904835899593)) (node (node (lf 35736342732825) (lf 3277151) (lf 35736342732825) (lf 35736342732825)) (node (lf 855787295844155546) (lf 16644784248) (lf 855787295844155546) (lf 855787295844155546)) (lf 132506252353737) (lf 69826438291535))) (node (node (node (lf 79791760605864921497911300) (lf 1024059) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724719606218145828) (lf 15301910628) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197728441) (lf 123709890928845)) (node (node (lf 117110136283283) (lf 3326221) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906349229) (lf 15301640209) (lf 15906349229) (lf 15906349229)) (lf 127008023044291) (lf 8302034753247350751392)) (node (node (lf 102815008776339) (lf 3277117) (lf 102815008776339) (lf 102815008776339)) (node (lf 170428463513638) (lf 136351925076026) (lf 170428463513638) (lf 170428463513638)) (lf 15906480331) (lf 131407546245323)) (node (node (lf 7084274890716363292816) (lf 3424615) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723839311917) (lf 128658296356966) (lf 68723839311917) (lf 68723839311917)) (lf 120960776315076) (lf 140203773485231))) (node (node (node (lf 1679517) (lf 17249067231) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 10201653272) (lf 128105521160357) (lf 128105521160357)) (lf 13624713411) (lf 12913153249393488019486)) (node (node (lf 5838659603) (lf 3375385) (lf 5838659603) (lf 5838659603)) (node (lf 16040452267) (lf 102264782405656) (lf 16040452267) (lf 16040452267)) (lf 128106595147973) (lf 129757943210180)) (node (node (lf 12684861595) (lf 3342661) (lf 12684861595) (lf 12684861595)) (node (lf 35737953542169) (lf 14631370824) (lf 35737953542169) (lf 35737953542169)) (lf 7449731143) (lf 68727060930661)) (node (node (lf 29140078338083) (lf 3457393) (lf 29140078338083) (lf 29140078338083)) (lf 864795044787617948) (lf 999917878962077846) (lf 132507192107241)))) (node (node (node (node (lf 1335431) (lf 9445818464107210014896) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 3383707) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117051) (lf 8265118743802991411352)) (node (node (lf 1319057) (lf 1157564758855778496) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 16107044871) (lf 129204227498147) (lf 129204227498147)) (lf 125907840311491) (lf 9371950412022486253726)) (node (node (lf 119307280507029) (lf 3326245) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607919) (lf 131952670539816) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443769480) (lf 132506789404901)) (node (node (lf 14966595743) (lf 3490133) (lf 14966595743) (lf 14966595743)) (node (lf 1116998273120764072) (lf 125358687682646) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 62128917192777) (lf 1080994217999302828))) (node (node (node (lf 73735) (lf 25233924152) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 12483338298) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238511067168) (lf 53332555767837)) (node (node (lf 46732801122323) (lf 3547567) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 12885426193) (lf 4094009381) (lf 4094009381)) (lf 56630687899719) (lf 123710025179297)) (node (node (lf 7969822186296669536392) (lf 3424565) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387139475112755220) (lf 12080611380) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1053955576194228418) (lf 136905372803241)) (node (node (lf 87045020344130017658339344) (lf 3408225) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 103366643761306) (lf 126458870415456) (lf 103366643761306) (lf 103366643761306)) (lf 8855446076609906933904) (lf 132507192090855))) (node (node (node (lf 7379454313395251101828) (lf 8389501021) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 15704563818) (lf 97318121824421) (lf 97318121824421)) (lf 141300197630113) (lf 1008927827197329564)) (node (node (lf 117110136348821) (lf 3260687) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 15704342545) (lf 3288719399) (lf 3288719399)) (lf 8486466157489772093574) (lf 9445746396616225063072)) (node (node (lf 837756402579759250) (lf 3375425) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 116561118134336) (lf 1515577) (lf 1515577)) (lf 14832738501) (lf 130857723322570)) (node (node (lf 8265006124671490523280) (lf 3391851) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 95507501207548606221221916) (lf 139653412798566) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 120960574849172) (lf 8855513644349823500462))) (node (node (node (lf 1302673) (lf 17114718399) (lf 1302673) (lf 1302673)) (node (lf 128104984289417) (lf 12483354682) (lf 128104984289417) (lf 128104984289417)) (lf 46734143692867) (lf 123710025195727)) (node (node (lf 118208171548823) (lf 3522841) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 125354526933016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 114912455614601) (lf 1062977070777794724)) (node (node (lf 14832378013) (lf 3342663) (lf 14832378013) (lf 14832378013)) (node (lf 66524279119897) (lf 128656283091016) (lf 66524279119897) (lf 66524279119897)) (lf 14966989007) (lf 68727060930605)) (node (node (lf 55528357437477) (lf 3375481) (lf 55528357437477) (lf 55528357437477)) (lf 4362592315) (lf 119311441764505) (lf 141303419363561)))) (node (node (node (node (lf 1597603) (lf 9445818463007429755056) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1105925) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 122610379350219)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 1015815) (lf 129205167055019) (lf 129205167055019)) (lf 125908377215173) (lf 53332689952801)) (node (node (lf 119309428007063) (lf 3424553) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607913) (lf 102266661453876) (lf 132504104607913) (lf 132504104607913)) (lf 1486246156383649867) (lf 136905372803303)) (node (node (lf 12819095703) (lf 3424599) (lf 12819095703) (lf 12819095703)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (lf 114912858317001) (lf 69826572574823))) (node (node (node (lf 1122439) (lf 16712016089) (lf 1122439) (lf 1122439)) (node (lf 1035923583082487942) (lf 14227767301) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115691421857) (lf 68725718556701)) (node (node (lf 46732801187861) (lf 3227913) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 14227767313) (lf 11611234469) (lf 11611234469)) (lf 98530627489893313900199942) (lf 123709890961617)) (node (node (lf 32437539397651) (lf 3359031) (lf 32437539397651) (lf 32437539397651)) (node (lf 101716973625493) (lf 116560715481146) (lf 101716973625493) (lf 101716973625493)) (lf 6241787981) (lf 9150666052579048063144)) (node (node (lf 123705863954589) (lf 3375461) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738222026797) (lf 15033401440) (lf 35738222026797) (lf 35738222026797)) (lf 186923151433796) (lf 140203907735783))) (node (node (node (lf 9887797121271134814212) (lf 1711436585126035516) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824393) (lf 16644087928) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933595480224) (lf 1826911)) (node (node (lf 7822230220957683957892) (lf 3391763) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 16643981329) (lf 7449468967) (lf 7449468967)) (lf 40136939708425) (lf 195720318328868)) (node (node (lf 2214830101) (lf 3547567) (lf 2214830101) (lf 2214830101)) (node (lf 8120639541) (lf 125357211287616) (lf 8120639541) (lf 8120639541)) (lf 1695823) (lf 130857655943338)) (node (node (lf 11208532131) (lf 3162479) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187757) (lf 139653681234026) (lf 106115557187757) (lf 106115557187757)) (lf 188022797295686) (lf 62129856946257))) (node (node (node (lf 1433735) (lf 141304358969585) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 14228185172) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042021443) (lf 123710025162911)) (node (node (lf 963857191877664902) (lf 3178785) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 62126769446959) (lf 136349643374616) (lf 62126769446959) (lf 62126769446959)) (lf 128107132035269) (lf 196819964190758)) (node (node (lf 8117414157133615939732) (lf 3457353) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279021593) (lf 117661971955796) (lf 66524279021593) (lf 66524279021593)) (lf 16040714443) (lf 110016824881924623630434348)) (node (node (lf 88255274378863047984037892) (lf 3473785) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4362592287) (lf 136903762043033) (lf 132507191877809))))) (node (node (node (node (node (lf 548883) (lf 141303419347121) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 3391869) (lf 125905692565667) (lf 125905692565667)) (lf 4228341791) (lf 119311307448473)) (node (node (lf 927837191354318982) (lf 141304358772929) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58826892337187) (lf 15033491552) (lf 58826892337187) (lf 58826892337187)) (lf 97926090784102505085681668) (lf 122610245099679)) (node (node (lf 18143619751945) (lf 3391779) (lf 18143619751945) (lf 18143619751945)) (node (lf 91880723694654925561987088) (lf 105564391079976) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107668971721) (lf 15638257863)) (node (node (lf 2080595991) (lf 3178833) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280873) (lf 128657088397396) (lf 136901614280873) (lf 136901614280873)) (lf 1712209) (lf 130307900350637))) (node (node (node (lf 303109) (lf 2089175) (lf 303109) (lf 303109)) (node (lf 6912548903) (lf 1187973) (lf 6912548903) (lf 6912548903)) (lf 1144019321196232862) (lf 122060556427418)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 10201735192) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670172895966150788) (lf 1585320401457250336)) (node (node (lf 119307280490633) (lf 3178801) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855301943827363070096) (lf 14631206964) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129206375243971) (lf 136905372803301)) (node (node (lf 35736342749209) (lf 3277149) (lf 35736342749209) (lf 35736342749209)) (node (lf 105016045559963) (lf 15436824678) (lf 105016045559963) (lf 105016045559963)) (lf 123709085556937) (lf 69826438324327))) (node (node (node (lf 40134926082057) (lf 1153058409375531192) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 1785989) (lf 26940786663433) (lf 26940786663433)) (lf 106115691323553) (lf 123709890977949)) (node (node (lf 117108257235091) (lf 3244301) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906250925) (lf 1786001) (lf 15906250925) (lf 15906250925)) (lf 118211393167559) (lf 141302345441441)) (node (node (lf 102814874558611) (lf 3522871) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366241058964) (lf 126456320278586) (lf 103366241058964) (lf 103366241058964)) (lf 14027432139) (lf 7449976939)) (node (node (lf 123705863938201) (lf 3539301) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738221977645) (lf 136354743648356) (lf 35738221977645) (lf 35738221977645)) (lf 121510599237781) (lf 131407411994831))) (node (node (node (lf 1417349) (lf 69826438225983) (lf 1417349) (lf 1417349)) (node (lf 101716705222821) (lf 1187847) (lf 101716705222821) (lf 101716705222821)) (lf 5033730115) (lf 69825498701855)) (node (node (lf 2080579607) (lf 3195157) (lf 2080579607) (lf 2080579607)) (node (lf 16040468655) (lf 17046839422) (lf 16040468655) (lf 16040468655)) (lf 1477224663142137864) (lf 130307766132901)) (node (node (lf 6241624093) (lf 3178821) (lf 6241624093) (lf 6241624093)) (node (lf 8120639529) (lf 12885917760) (lf 8120639529) (lf 8120639529)) (lf 6375989323) (lf 68726792478821)) (node (node (lf 24741763391523) (lf 3375473) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557138589) (lf 139654620758136) (lf 106115557138589) (lf 106115557138589)) (lf 14967054551) (lf 1657386792662171696)))) (node (node (node (node (lf 1335429) (lf 132506789224625) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 3506557) (lf 125906229469349) (lf 125906229469349)) (lf 96114251527134608856825886) (lf 136904298930329)) (node (node (lf 401425) (lf 141303419248833) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 15436144742) (lf 102816082665643) (lf 102816082665643)) (lf 117111478853827) (lf 8265145767599913156766)) (node (node (lf 10330428900450345582600) (lf 3195173) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030849709) (lf 125355600674856) (lf 132503030849709) (lf 132503030849709)) (lf 7969930299079227113608) (lf 131407143297191)) (node (node (lf 10805829787) (lf 3391829) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184537) (lf 139652204838996) (lf 136902151184537) (lf 136902151184537)) (lf 53331750395977) (lf 1080994218402152620))) (node (node (node (lf 1351813) (lf 3080313) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 12080021509) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356162593) (lf 1810525)) (node (node (lf 46730922074131) (lf 3449251) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 12080783412) (lf 3288703013) (lf 3288703013)) (lf 56629748359235) (lf 123710025212065)) (node (node (lf 6789122479188201341064) (lf 3326257) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661720085) (lf 128654940913716) (lf 33538661720085) (lf 33538661720085)) (lf 129207314800843) (lf 136904835899561)) (node (node (lf 53328528777241) (lf 3318163) (lf 53328528777241) (lf 53328528777241)) (node (lf 104466222637226) (lf 1785980) (lf 104466222637226) (lf 104466222637226)) (lf 8265082710607389065360) (lf 69826438291503))) (node (node (node (lf 110512261243017) (lf 1040491) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724715757726105608) (lf 15435874309) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115557105825) (lf 123709890928797)) (node (node (lf 99516339658901) (lf 3162383) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 15302008932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7896134315035445444742) (lf 9445746397716005191840)) (node (node (lf 120407194820755) (lf 3277119) (lf 120407194820755) (lf 120407194820755)) (node (lf 170428463513622) (lf 12483264570) (lf 170428463513622) (lf 170428463513622)) (lf 14027432133) (lf 131407546245291)) (node (node (lf 8264866511433774596240) (lf 3457383) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723839311901) (lf 131956831289446) (lf 68723839311901) (lf 68723839311901)) (lf 990910679573102740) (lf 140203773452495))) (node (node (node (lf 1679533) (lf 17249067199) (lf 1679533) (lf 1679533)) (node (lf 128104447385737) (lf 11275395112) (lf 128104447385737) (lf 128104447385737)) (lf 13624729795) (lf 12913288357932668928030)) (node (node (lf 5838725143) (lf 3408153) (lf 5838725143) (lf 5838725143)) (node (lf 12819226791) (lf 105563317338136) (lf 12819226791) (lf 12819226791)) (lf 110514274869385) (lf 129757943210148)) (node (node (lf 14832345243) (lf 3162439) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023605) (lf 123158724870216) (lf 66524816023605) (lf 66524816023605)) (lf 7449862223) (lf 62129722662989)) (node (node (lf 55528357404707) (lf 3482023) (lf 55528357404707) (lf 55528357404707)) (lf 851282596235411612) (lf 123709622509781) (lf 141303419363565)))) (node (node (node (node (lf 1597575) (lf 8892402629997261095088) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 3441023) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117039) (lf 9150593986187843240088)) (node (node (lf 1450129) (lf 1157564758318907584) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 16107233392) (lf 129205167038635) (lf 129205167038635)) (lf 125908377182403) (lf 1843297)) (node (node (lf 88520954929289) (lf 3211559) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751766697) (lf 136350717116456) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443753096) (lf 136904835916005)) (node (node (lf 10671579287) (lf 3539285) (lf 10671579287) (lf 10671579287)) (node (lf 1116998273120764056) (lf 126458199326806) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 101553310987325458780586000) (lf 1957999))) (node (node (node (lf 188423) (lf 25233924152) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 12885426181) (lf 127005338427555) (lf 127005338427555)) (lf 11806208974138999439392) (lf 68725987057741)) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 12886089792) (lf 7315234853) (lf 7315234853)) (lf 47834057990211) (lf 141302345490641)) (node (node (lf 7969822190145161576584) (lf 3473717) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387141674136010772) (lf 139650057355316) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1679437) (lf 132506789159081)) (node (node (lf 87046200935750735069642768) (lf 3440993) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 104466155389082) (lf 128657893703776) (lf 104466155389082) (lf 104466155389082)) (lf 8855446076609772716176) (lf 140203907735787))) (node (node (node (lf 630801) (lf 8389500989) (lf 630801) (lf 630801)) (node (lf 101716168335525) (lf 16107044869) (lf 101716168335525) (lf 101716168335525)) (lf 7121298999747529801888) (lf 1008927827197264028)) (node (node (lf 6641530511650192507012) (lf 3293455) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259887) (lf 15704662122) (lf 4228259887) (lf 4228259887)) (lf 8486466157489704943750) (lf 1876069)) (node (node (lf 981871590655615122) (lf 3408193) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543157) (lf 117660629778496) (lf 4362543157) (lf 4362543157)) (lf 15906480325) (lf 130857723322538)) (node (node (lf 1335331) (lf 3178861) (lf 1335331) (lf 1335331)) (node (lf 95509714830349899919622172) (lf 131957099724906) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 990910679573102740) (lf 9372026984762097385646))) (node (node (node (lf 1433745) (lf 17114587327) (lf 1433745) (lf 1433745)) (node (lf 128105521160329) (lf 12886007872) (lf 128105521160329) (lf 128105521160329)) (lf 55530236715075) (lf 140202833862875)) (node (node (lf 118208171532435) (lf 3162395) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450033) (lf 126454038577176) (lf 1450033) (lf 1450033)) (lf 128107668906183) (lf 1892455)) (node (node (lf 12684861589) (lf 3375433) (lf 12684861589) (lf 12684861589)) (node (lf 35737953443865) (lf 136352864600136) (lf 35737953443865) (lf 35737953443865)) (lf 16040730831) (lf 68726792429645)) (node (node (lf 55528894308389) (lf 3408249) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244511) (lf 123709622509769) (lf 132507192074449)))) (node (node (node (node (lf 873787397950718084) (lf 2089209) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782947) (lf 1089543) (lf 2751782947) (lf 2751782947)) (lf 864796144299262110) (lf 122610379350171)) (node (node (lf 1812127763) (lf 3195139) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 1106044) (lf 129205167022243) (lf 129205167022243)) (lf 125908377247941) (lf 53332555735073)) (node (node (lf 88520954912905) (lf 3457321) (lf 88520954912905) (lf 88520954912905)) (node (lf 7084346957107568115856) (lf 105565196386356) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 113813212455107) (lf 132506789404873)) (node (node (lf 14966579351) (lf 3473751) (lf 14966579351) (lf 14966579351)) (node (lf 4228358203) (lf 14362312790) (lf 4228358203) (lf 4228358203)) (lf 132505178595533) (lf 62129856897103))) (node (node (node (lf 1237127) (lf 16712016057) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 14228168788) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197744829) (lf 12839366271999003951132)) (node (node (lf 83417800140907063963435012) (lf 3260681) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992683) (lf 14228267092) (lf 12684992683) (lf 12684992683)) (lf 98531217785703672605851654) (lf 141302345474265)) (node (node (lf 1270031589472165906) (lf 3408183) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 103915996881045) (lf 117660227125306) (lf 103915996881045) (lf 103915996881045)) (lf 7315529805) (lf 9150634525732254580904)) (node (node (lf 106113677910169) (lf 3391845) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311931) (lf 139653010145376) (lf 68723839311931) (lf 68723839311931)) (lf 186923151433748) (lf 132507192058063))) (node (node (node (lf 1286289) (lf 2089087) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 1015813) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933327044768) (lf 53332690001999)) (node (node (lf 7822230220957885309060) (lf 3424531) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449600047) (lf 16644186232) (lf 7449600047) (lf 7449600047)) (lf 44535120437257) (lf 195719848296484)) (node (node (lf 4093911069) (lf 3359043) (lf 4093911069) (lf 4093911069)) (node (lf 4362543145) (lf 126456722931776) (lf 4362543145) (lf 4362543145)) (lf 5436465223) (lf 1941613)) (node (node (lf 11476967587) (lf 3211631) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187741) (lf 136355548954736) (lf 106115557187741) (lf 106115557187741)) (lf 188022797295638) (lf 62129856946225))) (node (node (node (lf 1695879) (lf 141304358969569) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 14362001415) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412161093) (lf 140202833862863)) (node (node (lf 963857191810515078) (lf 3211553) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737416605737) (lf 10201563160) (lf 35737416605737) (lf 35737416605737)) (lf 114912455598217) (lf 196819494158374)) (node (node (lf 1302559) (lf 3490121) (lf 1302559) (lf 1302559)) (node (lf 106115288703145) (lf 14631469140) (lf 106115288703145) (lf 106115288703145)) (lf 14966972615) (lf 132507057873125)) (node (node (lf 95119098552483) (lf 3506553) (lf 95119098552483) (lf 95119098552483)) (lf 8523358271) (lf 123709622493385) (lf 141303419347177))))) (node (node (node (node (node (lf 548899) (lf 132507057660081) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 3416479) (lf 125906229436579) (lf 125906229436579)) (lf 8523341883) (lf 136903762026649)) (node (node (lf 1187857) (lf 141303956250849) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 15301640199) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681079912863791333380) (lf 140202699612367)) (node (node (lf 10330428900450345598996) (lf 3457315) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 91882494582086001678942224) (lf 116559507521576) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119311039013001) (lf 15638257831)) (node (node (lf 4228112407) (lf 3211601) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280857) (lf 131955623329876) (lf 136901614280857) (lf 136901614280857)) (lf 53331750412361) (lf 132507057823949))) (node (node (node (lf 565253) (lf 1892567) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 10200743941) (lf 56628003266595) (lf 56628003266595)) (lf 1581121) (lf 999920078253801626)) (node (node (lf 84672462880915) (lf 3326211) (lf 84672462880915) (lf 84672462880915)) (node (lf 1417261) (lf 11274616849) (lf 1417261) (lf 1417261)) (lf 8412670172896167501956) (lf 1585320401323032608)) (node (node (lf 119309428007061) (lf 3211569) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 132506789388489)) (node (node (lf 53328528793625) (lf 3162463) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399583387) (lf 15705260138) (lf 103916399583387) (lf 103916399583387)) (lf 132505178579145) (lf 61030076833871))) (node (node (node (lf 79790579942186610048679940) (lf 1040509) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 15033475168) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744817) (lf 121510733455565)) (node (node (lf 99516339626131) (lf 3260685) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 15033171985) (lf 12684992677) (lf 12684992677)) (lf 127007486189767) (lf 141302345375905)) (node (node (lf 120407060603027) (lf 3391803) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 128655343566906) (lf 846777897163456660) (lf 846777897163456660)) (lf 13758980293) (lf 7449960491)) (node (node (lf 123708011454621) (lf 3359079) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738221977629) (lf 15301836900) (lf 35738221977629) (lf 35738221977629)) (lf 119311307415701) (lf 131407411994799))) (node (node (node (lf 1679493) (lf 1720444884026638398) (lf 1679493) (lf 1679493)) (node (lf 97318121808009) (lf 1105937) (lf 97318121808009) (lf 97318121808009)) (lf 1450199766641705027) (lf 69825364418639)) (node (node (lf 47830836387863) (lf 3227925) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 92369177608216) (lf 11745452199) (lf 11745452199)) (lf 114912455614661) (lf 128108474179749)) (node (node (lf 10805813403) (lf 3195205) (lf 10805813403) (lf 10805813403)) (node (lf 8120639513) (lf 139650862661696) (lf 8120639513) (lf 8120639513)) (lf 7449731147) (lf 59930565189709)) (node (node (lf 29139809902627) (lf 3408241) (lf 29139809902627) (lf 29139809902627)) (node (lf 864795044787683500) (lf 17046683772) (lf 864795044787683500) (lf 864795044787683500)) (lf 14564384919) (lf 1657386792661942320)))) (node (node (node (node (lf 1597573) (lf 141303419117745) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 3539325) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 136903761928345)) (node (node (lf 663569) (lf 1157564758855909600) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 15704342535) (lf 129204361732267) (lf 129204361732267)) (lf 125907571876035) (lf 9371954918371161129118)) (node (node (lf 88520954929301) (lf 3227941) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 126455112319016) (lf 106114751783081) (lf 106114751783081)) (lf 8560226109437932765320) (lf 15503777959)) (node (node (lf 10805829783) (lf 3424597) (lf 10805829783) (lf 10805829783)) (node (lf 136901614182553) (lf 14631485526) (lf 136901614182553) (lf 136901614182553)) (lf 62127843418185) (lf 1080994218401956012))) (node (node (node (lf 1613957) (lf 25233924152) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 12080685108) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779568176) (lf 53332555767885)) (node (node (lf 29139004465171) (lf 3482023) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094042157) (lf 12482723857) (lf 4094042157) (lf 4094042157)) (lf 47834058006599) (lf 123710025179345)) (node (node (lf 7969714099905612644488) (lf 3375413) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1387141674337476644) (lf 131953475846196) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 129207314768067) (lf 128108474212521)) (node (node (lf 53330676293661) (lf 3342687) (lf 53330676293661) (lf 53330676293661)) (node (lf 104466222637210) (lf 17047437438) (lf 104466222637210) (lf 104466222637210)) (lf 8855378520966094717072) (lf 110621361578709332567638062))) (node (node (node (lf 6198790635083801870468) (lf 1040443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724719606218145800) (lf 15436128358) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197728433) (lf 1008927827197329612)) (node (node (lf 117108525703317) (lf 3211535) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 15435874321) (lf 1433647) (lf 1433647)) (lf 8486430125394151096454) (lf 9445746397716005126304)) (node (node (lf 120409073901723) (lf 3309887) (lf 120409073901723) (lf 120409073901723)) (node (lf 170428060712982) (lf 139650460008506) (lf 170428060712982) (lf 170428060712982)) (lf 14832771277) (lf 130307900137643)) (node (node (lf 8265006124671624773776) (lf 3506535) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570810925) (lf 136354877866086) (lf 68723570810925) (lf 68723570810925)) (lf 120960776315028) (lf 9372026984762366017742))) (node (node (node (lf 918828892453732484) (lf 141304358756543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222793) (lf 12080701492) (lf 101716705222793) (lf 101716705222793)) (lf 111063963566275) (lf 12913288357382309134366)) (node (node (lf 87421443301523) (lf 3424537) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 116558433779736) (lf 16040452263) (lf 16040452263)) (lf 119311039013063) (lf 127558718357668)) (node (node (lf 10805813397) (lf 3211591) (lf 10805813397) (lf 10805813397)) (node (lf 31339638497305) (lf 125357748158536) (lf 31339638497305) (lf 31339638497305)) (lf 14027448523) (lf 62129722662957)) (node (node (lf 55528894275619) (lf 3506545) (lf 55528894275619) (lf 55528894275619)) (lf 864795044384964764) (lf 119311441764553) (lf 132507192107217)))) (node (node (node (node (lf 1335443) (lf 9445818464107209818288) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 3473791) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117023) (lf 9150562459341049888920)) (node (node (lf 1712273) (lf 1157561459784024256) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 16643981319) (lf 102816082649251) (lf 102816082649251)) (lf 117111747322053) (lf 53332690051153)) (node (node (lf 119307817394327) (lf 3227943) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030833321) (lf 11275305000) (lf 132503030833321) (lf 132503030833321)) (lf 1663051) (lf 128108608659657)) (node (node (lf 12819095707) (lf 3359063) (lf 12819095707) (lf 12819095707)) (node (lf 1116994424494424216) (lf 128657222615126) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 101553901283135817486237712) (lf 62129856929895))) (node (node (node (lf 319495) (lf 17249018089) (lf 319495) (lf 319495)) (node (lf 783718705347707014) (lf 12885991488) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691421881) (lf 68725987057693)) (node (node (lf 46731190542357) (lf 3178761) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 13422362641) (lf 7315365933) (lf 7315365933)) (lf 56630687883331) (lf 123710025113761)) (node (node (lf 7969822190145161560200) (lf 3506485) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916265447589) (lf 105565599039546) (lf 103916265447589) (lf 103916265447589)) (lf 5167996997) (lf 136904835670185)) (node (node (lf 87046201075363972919820304) (lf 3490145) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (lf 1744981) (lf 132507192090831))) (node (node (node (lf 368669) (lf 8389369917) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 16107217008) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545776) (lf 995415378645057692)) (node (node (lf 7822122132367603810436) (lf 3326223) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449485359) (lf 16107044881) (lf 7449485359) (lf 7449485359)) (lf 1646665) (lf 59930162274341)) (node (node (lf 981886983952629915) (lf 3440961) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639465) (lf 14631305280) (lf 3825639465) (lf 3825639465)) (lf 15906611405) (lf 1071986469458493610)) (node (node (lf 2617548835) (lf 3309933) (lf 2617548835) (lf 2617548835)) (node (lf 95509714816837451367415836) (lf 136355146301546) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1761367) (lf 9372022478413690945710))) (node (node (node (lf 1695889) (lf 140203773386943) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 13422878792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412128323) (lf 123710025195679)) (node (node (lf 711652314142883974) (lf 3195163) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737416622121) (lf 128653061865496) (lf 35737416622121) (lf 35737416622121)) (lf 119310502125705) (lf 61029808136231)) (node (node (lf 14832345237) (lf 3408201) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023593) (lf 13422788680) (lf 66524816023593) (lf 66524816023593)) (lf 13893198023) (lf 68726792429613)) (node (node (lf 55528894341157) (lf 3424633) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956091) (lf 123709622509721) (lf 132507192074417)))) (node (node (node (node (lf 1089541) (lf 2040039) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 1106053) (lf 56627600613411) (lf 56627600613411)) (lf 1144019871287689390) (lf 121510733373595)) (node (node (lf 1234000593027235859) (lf 3219847) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 837765199746654370) (lf 17046683655) (lf 837765199746654370) (lf 837765199746654370)) (lf 7822338331541218279556) (lf 1585320401457348688)) (node (node (lf 101715631349909) (lf 3522857) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855234388183685070992) (lf 109963242962996) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416455883) (lf 132506789404841)) (node (node (lf 14966841503) (lf 3490135) (lf 14966841503) (lf 14966841503)) (node (lf 4228341803) (lf 139652339056726) (lf 4228341803) (lf 4228341803)) (lf 123709085573321) (lf 62129856897071))) (node (node (node (lf 1368199) (lf 16711884985) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 14362001413) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 12839492374438441746460)) (node (node (lf 83418980732527781374738436) (lf 3326217) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218155) (lf 14362001425) (lf 15906218155) (lf 15906218155)) (lf 113812943986883) (lf 141302345474257)) (node (node (lf 1270046982769180699) (lf 3424567) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 103366442524836) (lf 14631256122) (lf 103366442524836) (lf 103366442524836)) (lf 6241755205) (lf 9150666052579047833768)) (node (node (lf 123705863954585) (lf 3424613) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064504365) (lf 126459138850916) (lf 33539064504365) (lf 33539064504365)) (lf 186922681532436) (lf 140203907735759))) (node (node (node (lf 1417361) (lf 8523735135) (lf 1417361) (lf 1417361)) (node (lf 101716168335497) (lf 1089660) (lf 101716168335497) (lf 101716168335497)) (lf 9445602263833815416992) (lf 69825498701911)) (node (node (lf 1237015) (lf 3490067) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 1015825) (lf 11879702699) (lf 11879702699)) (lf 1477224663142154308) (lf 1603340847750348836)) (node (node (lf 6241394717) (lf 3391811) (lf 6241394717) (lf 6241394717)) (node (lf 4362543129) (lf 128655746220096) (lf 4362543129) (lf 4362543129)) (lf 6376005711) (lf 62129722712165)) (node (node (lf 11476983971) (lf 3285391) (lf 11476983971) (lf 11476983971)) (node (lf 103916399665325) (lf 16107143280) (lf 103916399665325) (lf 103916399665325)) (lf 188022327394326) (lf 62129856716849))) (node (node (node (lf 1433759) (lf 141304358969537) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 14362402902) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530505183301) (lf 140202833862815)) (node (node (lf 1253401) (lf 3244321) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 139648178307096) (lf 62125695672361) (lf 62125695672361)) (lf 128107668906181) (lf 1612349146650951718)) (node (node (lf 2214846487) (lf 3162443) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703129) (lf 123159530176596) (lf 106115288703129) (lf 106115288703129)) (lf 16040714439) (lf 132507057873101)) (node (node (lf 99517145063587) (lf 3539321) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956079) (lf 136904298930389) (lf 132507057856721))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141303419314385) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 3441021) (lf 99517413531813) (lf 99517413531813)) (lf 8523341871) (lf 136904298930377)) (node (node (lf 139273) (lf 141303956250817) (lf 139273) (lf 139273)) (node (lf 10994736881380318609451) (lf 15301927012) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 97926681115943859833552900) (lf 140202699612319)) (node (node (lf 10330428896601853558792) (lf 3522851) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97318524526761) (lf 117659019165736) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906121) (lf 128108608413863)) (node (node (lf 6375596055) (lf 3342673) (lf 6375596055) (lf 6375596055)) (node (lf 106115288604825) (lf 136353669906516) (lf 106115288604825) (lf 106115288604825)) (lf 62127843434569) (lf 132507057823917))) (node (node (node (lf 1122437) (lf 139654621610198) (lf 1122437) (lf 1122437)) (node (lf 6912532515) (lf 10201636888) (lf 6912532515) (lf 6912532515)) (lf 35738356260913) (lf 120960977551514)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 11275477032) (lf 3288703019) (lf 3288703019)) (lf 1630279) (lf 123710025212121)) (node (node (lf 101715631349897) (lf 3244337) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538930286629) (lf 125356405981236) (lf 33538930286629) (lf 33538930286629)) (lf 120410416439491) (lf 132506789388457)) (node (node (lf 53330676293663) (lf 3211615) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015911211163) (lf 16107913328) (lf 105015911211163) (lf 105015911211163)) (lf 132506252353741) (lf 61030076833839))) (node (node (node (lf 79791760533807327459983364) (lf 1024107) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89462576903014139050622984) (lf 15301640197) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744801) (lf 121510733455517)) (node (node (lf 117108525670547) (lf 3293453) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218149) (lf 15033573472) (lf 15906218149) (lf 15906218149)) (lf 127007486173379) (lf 9445746397716005191888)) (node (node (lf 120409073885339) (lf 3178813) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228177943) (lf 131953878499386) (lf 4228177943) (lf 4228177943)) (lf 14832738507) (lf 13355938164705535279146)) (node (node (lf 123708011454617) (lf 3408231) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311925) (lf 139653278580836) (lf 68723839311925) (lf 68723839311925)) (lf 121510330671253) (lf 140203773485263))) (node (node (node (lf 1417373) (lf 17249067247) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 1187975) (lf 128104984289445) (lf 128104984289445)) (lf 13356277955) (lf 69825364418591)) (node (node (lf 5838675991) (lf 3277077) (lf 5838675991) (lf 5838675991)) (node (lf 12819226795) (lf 98966247473176) (lf 12819226795) (lf 12819226795)) (lf 119310502125765) (lf 130307497435301)) (node (node (lf 10537361557) (lf 3227973) (lf 10537361557) (lf 10537361557)) (node (lf 35737953542185) (lf 116561655005256) (lf 35737953542185) (lf 35737953542185)) (lf 6375989319) (lf 59930565189677)) (node (node (lf 55528088969251) (lf 3441009) (lf 55528088969251) (lf 55528088969251)) (lf 864795044787683484) (lf 14430036119) (lf 1657386792527724592)))) (node (node (node (node (lf 1204359) (lf 9445818464107210014928) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 3359103) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405471) (lf 9150593986187843240136)) (node (node (lf 1187977) (lf 1157564758855909568) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 15704580202) (lf 102815948431523) (lf 102815948431523)) (lf 117111747289283) (lf 9371954918370892693662)) (node (node (lf 84122774184073) (lf 3309861) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849705) (lf 128654135607336) (lf 132503030849705) (lf 132503030849705)) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 12819112095) (lf 3473749) (lf 12819112095) (lf 12819112095)) (node (lf 864792845361676440) (lf 123159664394326) (lf 864792845361676440) (lf 864792845361676440)) (lf 62128917192781) (lf 1067481769849749676))) (node (node (node (lf 1105927) (lf 25233924152) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 12482723845) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779568160) (lf 68725987057749)) (node (node (lf 46731190509587) (lf 3514795) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315267629) (lf 12483436602) (lf 7315267629) (lf 7315267629)) (lf 56630151028807) (lf 141302345490649)) (node (node (lf 7969822190145161576596) (lf 3391797) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1387141674337476628) (lf 136351522422836) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 981897982156300482) (lf 136905372803273)) (node (node (lf 53330676293657) (lf 3375457) (lf 53330676293657) (lf 53330676293657)) (node (lf 855787295844155546) (lf 125359358771296) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855446076609906966672) (lf 110621361574202983892762670))) (node (node (node (lf 7379382255801213173892) (lf 876603) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724719606218129416) (lf 15704342533) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 141300197728417) (lf 8265136760400524181660)) (node (node (lf 117110136316053) (lf 3244303) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 15436226662) (lf 3288719403) (lf 3288719403)) (lf 8486466154191170060422) (lf 9445746397715736690848)) (node (node (lf 120409073868947) (lf 3350935) (lf 120409073868947) (lf 120409073868947)) (node (lf 1396149973103722518) (lf 109964048269376) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 15906513101) (lf 131407411765419)) (node (node (lf 8265006124671624741008) (lf 3539303) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723570810909) (lf 15436054630) (lf 68723570810909) (lf 68723570810909)) (lf 118761551593620) (lf 9372026984762366017710))) (node (node (node (lf 9961593105864873607174) (lf 17114718431) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 12482723847) (lf 128105521225897) (lf 128105521225897)) (lf 1613893) (lf 123710025195735)) (node (node (lf 118207768879251) (lf 3490073) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 14630977560) (lf 16040583343) (lf 16040583343)) (lf 128107132035271) (lf 129757741613220)) (node (node (lf 12684894365) (lf 3227975) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119913) (lf 126457259802696) (lf 66524279119913) (lf 66524279119913)) (lf 14027448519) (lf 68727060930637)) (node (node (lf 29140078370853) (lf 3252619) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 136903762043093) (lf 132507192107185)))) (node (node (node (node (lf 1597587) (lf 9445818464106941382832) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 3506559) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866543) (lf 9150593986187843141784)) (node (node (lf 1204243) (lf 3162371) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 16644104312) (lf 129204361715875) (lf 129204361715875)) (lf 125907840344261) (lf 53332690051105)) (node (node (lf 119307280507017) (lf 3408169) (lf 119307280507017) (lf 119307280507017)) (node (lf 132504104607917) (lf 139649252048936) (lf 132504104607917) (lf 132504104607917)) (lf 1486230763086635074) (lf 128108608659625)) (node (node (lf 14966579355) (lf 3408215) (lf 14966579355) (lf 14966579355)) (node (lf 1116998273120665752) (lf 131955757547606) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 101553901350691461298487312) (lf 62129856929871))) (node (node (node (lf 581639) (lf 17249018041) (lf 581639) (lf 581639)) (node (lf 1035920284480454790) (lf 13422862408) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691421873) (lf 68725718556749)) (node (node (lf 46732801155093) (lf 3211529) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 13422960712) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 141302345490593)) (node (node (lf 1269787) (lf 3522869) (lf 1269787) (lf 1269787)) (node (lf 103916265447573) (lf 109963645616186) (lf 103916265447573) (lf 103916265447573)) (lf 5436448837) (lf 9150666052579048063176)) (node (node (lf 106113677910173) (lf 3514795) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222026805) (lf 136354475212896) (lf 35738222026805) (lf 35738222026805)) (lf 51132995510293) (lf 132507192090799))) (node (node (node (lf 630829) (lf 68726792364093) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 16643981317) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545760) (lf 1008927826794610844)) (node (node (lf 7822230218758660702340) (lf 3358995) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243495) (lf 16107315312) (lf 4228243495) (lf 4228243495)) (lf 44535120453701) (lf 195720318328900)) (node (node (lf 1286173) (lf 3522881) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 123158187999296) (lf 3825639449) (lf 3825639449)) (lf 8707854109071898132676) (lf 129758144315562)) (node (node (lf 1306066984232058915) (lf 3342701) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 106115557187765) (lf 15704490090) (lf 106115557187765) (lf 106115557187765)) (lf 52232641372183) (lf 1974385))) (node (node (node (lf 1302663) (lf 1153061708313116862) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 14227767303) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505150531) (lf 123710025162959)) (node (node (lf 963853893275631750) (lf 3277083) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 62125695688745) (lf 131951596797976) (lf 62125695688745) (lf 62125695688745)) (lf 119311039013061) (lf 196819964190790)) (node (node (lf 14832607389) (lf 3424585) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023577) (lf 139651399532616) (lf 66524816023577) (lf 66524816023577)) (lf 14966972619) (lf 110016382146554406048989228)) (node (node (lf 88253503491431971867082756) (lf 3449251) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4362592303) (lf 119311441666201) (lf 141303419363537)))) (node (node (node (node (lf 73733) (lf 2040023) (lf 73733) (lf 73733)) (node (lf 3154452519) (lf 1187845) (lf 3154452519) (lf 3154452519)) (lf 1144019871287689374) (lf 122610245001371)) (node (node (lf 10134659219) (lf 3227907) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 17046757502) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412634141899923931268) (lf 1585320401457348640)) (node (node (lf 119307817394325) (lf 3195179) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497320592) (lf 116560312827956) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206509478091) (lf 136904835915977)) (node (node (lf 8191210140627843104918) (lf 3539287) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584834534455803985946) (lf 15034171488) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132505178595529) (lf 69826572574799))) (node (node (node (lf 1630343) (lf 141303956185305) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 14362386518) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389089) (lf 123709890978005)) (node (node (lf 86321931657363) (lf 3178765) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686309) (lf 14362484822) (lf 11879686309) (lf 11879686309)) (lf 118210990497987) (lf 123709890896033)) (node (node (lf 102815008792731) (lf 3473719) (lf 102815008792731) (lf 102815008792731)) (node (lf 103366442524820) (lf 123157785346106) (lf 103366442524820) (lf 103366442524820)) (lf 7315497029) (lf 9150666052578913616040)) (node (node (lf 123708011454623) (lf 3457381) (lf 123708011454623) (lf 123708011454623)) (node (lf 33539064504349) (lf 128658162139236) (lf 33539064504349) (lf 33539064504349)) (lf 1531274456545656852) (lf 140203907735727))) (node (node (node (lf 1679505) (lf 8523735103) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 17046683653) (lf 128105521160359) (lf 128105521160359)) (lf 1597507) (lf 53332690001951)) (node (node (lf 1677910035) (lf 3522835) (lf 1677910035) (lf 1677910035)) (node (lf 11879702695) (lf 1187964) (lf 11879702695) (lf 11879702695)) (lf 1477220814650114056) (lf 1603340847750348836)) (node (node (lf 4093878293) (lf 3457347) (lf 4093878293) (lf 4093878293)) (node (lf 8120705081) (lf 131954281152576) (lf 8120705081) (lf 8120705081)) (lf 7449747535) (lf 68727060930667)) (node (node (lf 93469629776035) (lf 3309935) (lf 93469629776035) (lf 93469629776035)) (node (lf 103916399665309) (lf 139654083887216) (lf 103916399665309) (lf 103916399665309)) (lf 1540282755446259734) (lf 62129722499121))) (node (node (node (lf 1695903) (lf 141304358904033) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 1785863) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042054213) (lf 122610245099727)) (node (node (lf 18143619768341) (lf 3277089) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446957) (lf 98967321215016) (lf 62126769446957) (lf 62126769446957)) (lf 119310502109321) (lf 16040927463)) (node (node (lf 4228128799) (lf 3195211) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184565) (lf 125358553464916) (lf 136902151184565) (lf 136902151184565)) (lf 16040845519) (lf 132507057873069)) (node (node (lf 125905424130211) (lf 3187075) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956063) (lf 123709622493337) (lf 132507057856689))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x244e00389131137280444d4daf835a2336466806e9b5b0d941a64dab85561f9a6d4c0e70bb9369e15882ab08653696073834c9b47344426e4da1896216443f089e3180328446004d9f87f203ac1a54d9b9b362b4a6cec1a707f210c26cdc84715bd36661c1827e9b2708646c94d9781660cba6cac0b70b79364e37c8c07980e27126c8c1af0d45363e1db842e9b1b170c1a14d8b8f26086437c4d8986d6361e1db832c9b0b1d746b94d838d022b0a45fc8bf00b136061a888309aff19643664d7d83e631a26bdc359105d35e66b98ab69aef104422c4d75816e16ea6b9c47f0dad35c66a586d69adf0dc44174d6d99421b5a44cc6731585225e44c88969ad712c42ec4d69905602dc6b3c9fb194616ea669ccd3140d359605b832e9a7f34fc5014d6388fe1b5c4df85b89ac3324c36c497d93fe25f21f3c4690a8a128a1f2c3e700ce0f9267ec5a719f9357e2a7854b0dd135762a8849c9ab715442514d5980ba017c04a878f1031355e5ce85ef171535562bc856d102d354e3de859f102d35461c381c70265353e30486ce9a9b0dac4174d4b98ae20aa6a4c8191a8f0b8c4074d45845a09ea6a1c5bd1a83262c69fc8a91a7b27cc4154d3b942634e666c882a9a6f27ac4bc4d3593f220aa699c82f199634c664b89f29a5f22cc4ca85d89a5b0b9411d4d2b915224bc6374d29942226e24ccc9f71331349e61885d89a4b28444ca4d23858a0d02690c301049d347e63589b8990b039c6424d1d91a227744a54d1b84161c9c3754d1989621bda642ca3d10463212666c37b199932ce1bd8cb2934b27fc4d24cbd804a008465e4d1787ae0cf246ac37b0632114a453c9ad114701bc45388d48cd3234445189a90cd134563ee86a29a2716443514d11938a28444b94d0f829e18a2686c98b140a26c2685c6590d4534260a783b29a0f1e14036491d9162247248cc9f7123134166508c689a0719844324d01804a008c36d4cff89321ba267ec78510312fc65f8893099f71e6437b4cf989621bea67bc7990df133d6671891699e70bac0414cf1915626ca677c4a70ded33b6673895299d723bc4578ce993f620ba4a3c94707a5339e502892e99cb25d4671ca05137533864fd8cdf936e23ba66ec4950b91336e49c8a1112a1336645589f491e727fc4794cd793ea27dc4aa4cd592aa334e45589f5105933460ce842091eb280447a4ccf8ed21b62666c31908b5332e01280210b7933263de85a11029331e4fc8cc598a21be2661c49b00d9246e456891a998319fc65fc52b0c5132f631785be997727cc65cca05140532de606892c996b10445fd4c7b98f6092a641cc83127132ce18c845c996331c41964caf8a5a18a2656c63f0c4524de458893699570e2418c827c9953262c4548ca793e620ba652c83113e628144978330994722bc4c84ca18b7a26fe4df89eb131d327e1988c9d9322326e4db8934993325d464bca051315325636d8c93988624ca507ca11141d32464198c8f8dee323663589f09917315c4184c8993ea27dc4f34c8792f227ac4fc4c8594be211452d491593de245263dcc7b1235320e45989f1106132060118021066131fe24c851298fb22bc4bd4c7b915a31e64fc883298ef12dc2ec856b0ded31d64cc89f7142531ce467896f93de25ba638c83118ab31544974c6f87820cb2636c35504460cc437d892d18d728444e24c6988fe1b6a167c2cf0509319e37686eb0aa61e1c0364c618afa3182632c29b0eb1318e3d8875898c30bbc0414c5f8a5a0a6c00d4c5d8a920af40364c219842316e5d98847177131662a4862698af26ec62aca0513e5314e07580e9189d31464f589ca989f089c1148bf597ea001a624c0a70b7530866108bb8986f07843774c21986e308414c829b05262b1c5418a45108a2eec5cf852d0a56149400d808300da31240a78419189b05dc1d64c4b875a06743114c49986e308414c829b158e2a0c522884517762e7c2968c350036311e0a78622988b103c1d64c43915a26fa620c0e7069530fe23f85b8987b088c1a44c3b8bb616ec618cc31132930de6148c3718420a641498ac7150629145cf814d028e30d460f806d0c4230e62aa8750986f30dc3148b9e986f308414c8b9f158e2a0c6148c358d0e1a140414c33915224bc1974c3191662622611c6ef0dd21cac1074c13800e07d46094c2195062b1c6128bbb1846307c3ac8c21173e14ac0418c2d882e0eca611cc251776308420c83b298432b1c5418a45184605a45cf814d184230ae3a98759059215240364c23984630aa610cbb9108a3082615ca4515062b1c1d5819518561d4c3ac8549185a006c5cf81470a5601b404182c7185f0bac0ef4c2d8a5a2e7a615c195158e2a0c17780830f8e30a66128bba984f08640f081de984b21145dc4c23829e2e7a610cbbb183f1f243e38082919b233460ec059113b22744604c1b8f2a1be260cc8990162225e44b8006982f14b43ab4c15800e304e02c889713fe22fa608c8310692303e4f88c0d942224e2602cc051195302e2ec8c09932a301e45989f1105530164ff8982980722cc2588c01938a1bda5ffc52b17fb1a143104bfb87ae0eb25fcc4bd17ef149c2364bf580de226c50088cc97e723340374bf19156281a5f7c4690ea12fb606785ce97d70d7c4174be997ce2fa41b1835f04162c0a5f4c351067a2f9e1ac835f1635) (ReplayFast.packedGroup 6 0x23c25384b1115d3a2e4228e8990362b8a6fec77b1c7531fe3008c7e931b27dc4c649bd93ee26f2476c9f711d925ee6fe897a92ef27dc4bb4e87957e3a164118df29d070fbc6774e818f46372a607c359181d250e4ac894299230d7c6484e7f86be0d2a73ec20b04e9321e64384dc9cf71da46b94e79870e114a73bc8231c6139d605183ac9ce716440d786a49ce307cc1984e6f8bb21bdc628899a9cdb02540478a6700ea1444289848b09a539ae1fd834a98ff1ca463f4e699bce20ca733c20b155531fe04a808f18fd39964f589e89cc712c4730c59109b9397e4158d319a6216e272ec7231031326e10587170dd926464c88c9b065d396e073835d1bb20fec6ff834a9cb330344c44e578696314c1a448cf919e01ba72ac7930f723752729c0e71ca312c42ee4e25991e20aa678ccf11065366e35289b5936e26d24c5c86b0ca522ce00b814f1b9d22be2858ab68ca7206c32948a988de1b5a329c8af0126023c0398a6700be016c5118adb1316220443f8adf1566194c71d87b310420eac1d68acf053618740a7835f003608ec3a8882f0eb61fec3bd89f113e62b2c45988a9138a26ec36c86d703c211bc13c846d154e129c6dd498b9b36208c5338071115e0eb456d886710422b3c561814f01f6187455f80930122017c02e8a2318ca1d4400d8791131620b41a8845317d1262e02e805f0f22117c5318a1f010a016c4f889f3116622a44ca89c51316220c32b849318ee11b425386fb18a617724c5cadf0eb618ac50188591316017402f87910122023c5598895078e1aec31f8aab157616ec053812d067e0d0c1058396997732ec42c4cef81ba0d2a62fccef08d922be02f805d00b622bc55583ed110221f4441844915ae2b6c32b865315be0ed43158091011e01c45338a2310ce208c1ac882d13e622a44978a03065e0cb442c80a703c2211c3ad876915a62b2c3a987510dde0e9462f85c1014a04d407c48af95be0ed43158095011e01d453383d7156622bc35d887b10fe2b6c56b8867104620841af882d13e622a44c58a0310b2211c3ad876915a62b0c56587510c7e14b455d84d30b7211bc37786e90a16389271fc7690dad22be40d805b00be195c3298ac707ae2acc56f83b515b622541af8e3f014e033c55181af105e27ec45788ef020a039c727c823157d38fe1af862b14c6287c0428a67144638f44118821157e2b3c41789f113e622cc4548939132a27145018859108e1d6c56987510ea6187462f8c77012e029406e834b0bba176c1a68189096a313a71cc1e10db138b61a385da915b266c45689cb0df519566f986551c8d360e3ad86ea8cab38e4315882b13e222cc4ca8e3f15ae19645638e17156e360c55f86550cb20254048808f0bb617646ec80dd094e2a8c3018e2d025939361ac8aaa9c9721bc3a84e3f9be621a471f4e4381ba029271fc62b1be638fc5598adf10362b6c41589f31152280c72183b507762abc561861b10e60eb271fcadf1c7e1044724c849155d38fe56f80930122116c22c83b51c8638fc723c81b15b53916111834c9c8702540498859108e1d6c720cad30f66205271fc35119a538f63d98e3b908e2b4a71cc6551c6f18fc5614e359422278a719c7d30ea1360e6c18df29c6321145714e2f819e04d24d8ccb9136138b62e3850a9c571e5437b4ddf894e377a710c0a71c4138a606483429c4f0e5c1a04e2584161cf2711c391019e0e5a710c46f0b9d387e0f986d89a5334a449c4e1d9a76386e1fd88649c331d6c36b4c7398e601ba70bce0f1c2b33c44154e13905a2b6a708c0b70661383e2c8869c927b27dc49e4e0d9426382e4fb89c89c1307cc1968c9318d11a9e05b8d668cab1a9c02f805b0cae19bc32a46a780ea01c470486a70d1d382602f805b0cae19cc32a4e0782b21a7a702c2270df1380e2588e018b2217644ca88b3135e1a726ffc99d1bfb26dc4a04119824a04640524c3b896211fc2ec8c310b711a9e3538c3a9bf737645514c3b95762afc6fa8adb187619643158dfb1546376e1b2882f1bb627c26fdc091011e04cc0968df986a2029c6b3cd67105d37de1bb81af105e1a7c678ccf113e937d640d8df395c637c64228ade9a4f349c2dd4def860209326f5c4a70a1537a607381af0bb6265445989af0d3d379605b8de50b7530ee06e8abb157e19643158091011e37a45558def15b6176c61d8995014e02dc4598aa313e237aa6f7cabb0c5619646f48aab01ba2afc6f78aa3016e30ea6f7c0dd157e0244047807114ce03ec04f813506a20e345538def128222bc4ce85da9bdf0d341118ded903a2b3a6f4c091011e01c45338de91bda2b6c07c8385026937b606e8abf0122023c0388a670bb6265445989f101f237ae6c081349bd3037455f80a71875379e69289f09bcb376c4c44de3916626542ed4ddd9bba0cba6f0c3010fc5377e3c986f69bbb34944964ddb916626546ecc0e70bb5375e6a58c689bab34645674dd39a961b626e8c83318ae1b626e7c5310c51255e1bb8830916322c44ab4dcd8f26372e11186f89b9316443f04dc78b221f9a6e2c47d0dad370e12081069b83039c6dfc3f1069536f623785d09b77088c37d4db99062303e607834a915706bc41989f511560fc44aa842e8ecb1d9424086d69b6f04246dac939142223a26d9c75d0dad13662ee84d9020d36c60d480b30209)) (q (ReplayFast.packedGroup 6 0x24e41a68219061a2aec51d8457075a0eac0d0816513fe01b413d849703fe1ba43c0829e996f09947788b1f10c62bb41ab8ee901ce1cb40da8abb1476115422d83b507b60f640d0806d092e32dc4ff8b871086181c37486ed1dba072c3c081ff076601f414f49ff90623384787486384ca3bc458f872d036a2aec51d804b1a5a2e1c1ac883113e628144978863061a0c4c4ff806d092e1ba4376878103c207fc14f832d1b5b0ed41d549ff87b6070422b49bb814e0cba431c4551dea09fa132c1b516fe3ba41328aed01ce3c745c38365106227cc502892f13e2284449c89fb136e23bc4dd8319170a3bf418682f3132a27e44f589e90fc630d45c585db10c60d2a4b2ca0112c926ee22a845b076a0f5c0d089ff163d09965bf81b5009634b45c3826505e60c641868b851dfa36b44158edf13e627e450289eb137627a43f385830db2078413d870d1152143276fcb8114f22aec51d882b1dc227cc3c98795140a2e0c4dd8ecf0db20a6c0f0823b04f536b677485d5036a34b45bf826506322e1477e830d05e62e1c3908267104e345c58f8359106227e44f589e90fc630d653c8abb0f2630d443b4265836a34b45c3804b1dd210941cc8ab914ee11541da83d704ca2c7a696c7351407183442149ff865a0d3478781e11dbd09961ac882b13e627e44f88a0513d6284449789cb12720cb40f0827f04ea1c84399821917022e141a68cf7069203ac78241b59dd20e6451d8dad1e3a2e1c41589f913e227ac50889e9139624e44ca8a0308a211341d681b51de22c7c1ac84091dde2bb4073834b069a099477348cb8f26218c79142658e5a0c645c282f30baa109455c8a7710b6220c410861317023c6c78c82651b061f8a204c0a102ce03620daca03089a0eac18c8b8508a20c4c1798ee91e3a2e1c2ea8dad105627ec4db88ef13e228444ca893913f227ac4f4842507322ae453b8a3b16fe34b419f8b1f06b23bbc57680e706960d3416b82191dfe2e2c41384090e423c8413d80411e1e041c0598f0d0d2606d45c488f90ed227fc3f188cb0f3e01ba791c5df094e1c3a790c1db04293bfe2128ab914ee216c4108b8917021da478c87e29ddf012c0954d2d940611341d68319170a3c745c3882b13e628144dd8a3b0142059c06c8eff1a2d280e7748f1d170e36b441589fb136e23bc4f88a11127227cc502892f157628ec5018b7f0e5a3bc458f83591a5a2bb4073834d043209f47778f0f1e3f06842294d2d8e5a012c13f827d03c207fc1048331065a029c1da812b07560704172829f00da1e047684a039dce3ba478f8aed01ce3c745c3882b13f626dc47789f1142226544f98a0514062aec44088831a5a2e145c48b7d1df23c3c3b483b510b21a5c2ed4f1f9e3a2e1c415804b1dce34b64f98a05137629e455d8a3b110220844338b8517122e043b486d91dc207843ca827517063b3c14d8d2c9e3b206c7734f1b9e321f9437b8583094e144278ccf030dea06242ef4f1783ba0eaa78ac04b0c1a04ca789c34710c930d661a8b7a996f09fc13e81e104320cb465b834c9e230d340f0821904ed31d663a8dd89e1f01040258aed01ce0d940844dad9dd2175453c8dad1e1e1cb453c8abb14762e2473a83db07b201b424b86e90f02211c5c14dad9dd2175453c8f0f1b5a3b9a73ac4531cea063407d4ecd85720eaa6d6cb7f1d9a037443e8881170e2e145c48769105627cc4f88a05142226ec49c86d903c209dc13f8219009636b45764ecd9dd2175453c8ecd1e1f113473a80fb03260eb2766c735170e1c845c08733170a037477485d5084a0e6411e8a79157229dc7758b8b11062e245be8769105627cc4fc89f1140a27ac50889bb13d224e436c81e11a2e2c7c1ac834d069608641148275009603e40bd8f031d993c365c38b7d0cba3c2e6f1882a9e1308641a64f0790962e0a782c6f91e071e6c3ce8d1d80de34742054f018b2a3016602806e9dff078436c8efd8ed22e2277dc29b07553be61d68edd08a53bde18c8b849deb0ed4779c1e106593bbe1da844d1ddd3bc61058d169ddf0cb4776c1e104ed3bae4228b889dd33b8c773cb891dcb21145c54ee390462de2770c9f313f228144f589bb13d2272c36c87e30df207841798edf843209d276bc4a71dad3b760c5816503953b6e0df814d033d3b662378ed78b06142a71ac7e1138b38d44e24ed593d61e4c4e586fc9da719742ed4de39bc627c2768c4970dd13b3e1d983ab02d230aa683c3d708a51e2e3c38d068f131e24035878a9d9b1da43f087e30db216241558ecb86063b260378ea1124525ae4ff896a883f08fc36c441d883e01f420e4ec7896220ac6f385de9d8b0ba414f4ec38cb61a8c760c55b0bb13afe2c887950ebe1f8275ec82d1d77323437d4eb986820cf40b980d49d6f153c2d54eb587e20d22758ceb10dad3ace0ff86ea99cb339426f4cf3807a33ca758c47f16d13abe18787bf102d3ab6014802d0b9d3aae54080829d530d5474f4ea786a63a7e0f98e9f1c3d3a9654b80829d47206c4118b989d4327fc4654e9f99260cb268fc4b11a3d3a7623485309a3f1bdc68f86d69d3700a401685d09d3337c474bc82115c527664ff89d89d2b07bc1e1832c9d073a0c09549bf8b7226fc36d4c9988fe137464c85b89bf718346fd4e938eda1b62748c65d1c353a3e3cc8e1a9d1b0c043f348af812a) (ReplayFast.packedGroup 6 0x22c18241b1811206c20d9c089036502f601080bc8607022c18141f7804607da0fcc02303f108ae01a822a897300dc25c44bb806e12ea242c0250909120e01284828b2702342c94047803e011a022c01f0089165e04685968b2b02342ca4049803e012205dc02101753c8615c8f209e630dfc68b4f2d81263cb2778c37b1de13ade04a8eb69abb00b46ae4d5b805a356a2d8c0950b61134e01f84d2899700fc26544cf807e133a268c03f09a1133601f84cc894300b42504051807201422d9c0950b6516ae04a85aa8b5f02542d745ad812a16b2069c02901a5035e01480d681ab00a406a40d98052036218ec09306390c6e049831a8643024c190432381260c8a0e4c0910391073e04881ce809b00e402641d181220742027c039009d0b3e15382ce839702440e54c61807e318207ac03b01e903e601d80f881ef00ec07b4239807a08e211ac03d046903ee01d80fa893b00b424e40db8052036a18fc093063d085e0158216839b02440e64237807a08da11dc03d0475128e01684a2893f00b424f44a5805a129210ac02b042908460158210842700ac109420f8056083a76ec0911db9102601484089d3b151474e43e7805a0f9a797c1fd040e0a7a796c2b7063d3cae3c086ea9e5306bc1b4842e9e4f05dc32b8f2580d60fb2791c04b02653c6e29586209e3314ac3ab4f0d8d9a1b1c0e386149e1314ac3a84f058afe15c440b4ef7902215cc40c4edf84323042750c52b0f861d4273ac04b0a21342e2958580836b06d42088ee6986b0d5c6204c1f809604d24fac74d0c4d24c64fb893093a328144e849e982ca115a4e5c7810ea215143744979832e0eb249cc77d0efe01b2497c2ab06592366750806e836b3bac5c589791e3a2e1c0da8b67125e0d441c3837b15da2c7c6b789f911b227ac4e5882316f22084782492f92f23c745c381b51dbe2c7c1ac882d13e627e44f88a0513d6284449789e9127227d45be882316f2342c179830d06263bdc61a87e50fc6160c5c4875b14f22aec51d87690ebe2dfc5c18e75037e020c60f867b10ed39d622b83b507b60cb403681e11e32307c33e86cd0aa21bba685ca79157628ec22a845b076a071c1968aed009e07840738f0904e927d678e8b871dbe2c7c1ac882d13ea27dc4d989f913d6272c4bc81b516ce2e24685875b1cea2e1418c845b0342208c5bc8f0d0f261ee47824f0d90ee205432c85830d4539d60da8b671e3a2e1c4bc8e751712342c3ad8edf163e0d6441689f3140a24bc1da832d03c20f6455d8a3b07b601b44fc89eb139627a441187690ebe2de45bf8b831e1a3c663a885450ddd39d622a845705e60c640d08e751709342e0da8b671e3a2e1c76f8b1f06b220b44fa89f7136627e44f589e912f22aec51d8d0b170a0c6422a83db07b201b44238b8316f63c3e3d9877d1dfb14943a84d0b8b22371c3f082f30f26116c43b81a11a153b7e78e8b8712f206d45b38a79157628ec1eb8ef108aa115c5bf82f306320c340d08b851cea2df40e3804f10423bf439b8ede9ceb164441589f913ea27ac4fb89e913661f9435189ff8f26196443b497992f227fa243c4e109c611842434d1d85b60b641a449799dd625e24cac0b3079e0cba4bccf1d170e06d45b38979070e2bb41bd8b1f1ade27c45088995127227d44fb89b306a210941cc8ab914ee2e2c4418b7d0b22208c5bc80e706960d3416b8e750cbe196c68e4e758d46177c0d284ad1a3925e65c489791dc919a6334806e92f339d478e8b87036a2d9c53c8abb1476220c5c48b7d104616445bc882b13f227ac4f4897913963c344108b8109623afc27084dd170601042378ecf05320a6c11d827d05e6371c3ad87690dd22dfa73acb891cea3b92463c0591356231a77ccd3913cd39d678e8b870fae06d45b38a79157628ec4418b8916fa164441589f313f228144f5892f13d225e44e5882316f2183c786882117021cdc2588ebf1de213742708b83163e11bc0208ecf06b20a6414d823b1cea0bcc1338dc70eb61bba73ac27503c20cb419883b5014e39d40988ef89e1b16443c987e10ebe2e0c3e08f059a322e0277fc1590d49272650984b113ee2722774c6c110313b8e408854f102d27264e486f69dc3064422d48ef81ba0d32465c1c508b106d611e842509aa06d41a88389170e0e1c576837b163e232c7738399157228e453b885b11b23b8c073883113f227c44fd89eb142226dc4e5893911de0d341a582d710422e0470286f7096e12d4770817f1a393b860848105009202a445b889b9136001a46cc79310ee208c410865916f22e04073883113e2284449c8995069a1bd42ef48cb9dce06d41a88389170e0dec58f882d13e2284449c838715da3ba4073834b069a26544fc89eb139627cc50288d908920e6455c8a3914ee220c5be88cb10420eb45c081370dee12d425b80e70bb6197c62780a90139331e663882c919708642ea8ee11716209c39088ca9dc3109455c8a7710b622044108b851e322e0265bc303113b016444e892493ff2e144408ee692cf016424188c3118327bc4b3486380b2230450089250606099616982d1069106d655d8a3b04ca1cb47788b1f10c62bb41ab8cb706263c745c3883113e6281449781b5076a0f6c196806d03c2125c37641b59dd2218c57680e704ca3bc458f8357036a1cb465b83131e3a2e1c41889f11422))) (q (q (ReplayFast.packedGroup 6 0x40f61dd81af085d40ee23d84e2a0732aac0078013002226da0c1c62f16f5026e0c1809b027540de2c284ad09c140d60c2817f021140ce0c4865b17e540c631d88a5134531c6638832ea05f00444bf502d802227da815c0990bb540a647d8bf30362409e2c286a2990b008400f8c85020d409629285aaa0471264378502189c62ad280fc4990b9140760f28c14a037124c2e449bb9376173280cc17f0d3d405e0d88ec2a00b40141cc8f3ea02b02c42dd50138ad21762804c8d920122fca808c8d917e63f246b385b9090211e445f80af1135403e23f8e5ea01b02641a5500b91b22fcc7e48d67016a02ac804c8bf08ea226a803c94517e540164268be4a00723645f988cf113e22fc7e4847483bb077414e5001922e09227ffc04704953ff62378e5e9ff70edc7f44ff9932216ea120c2410df53fde043808b049d3fd616a82d904913fce41789f3192e23644678bf3117e3f2423a889f1fe302c46b3447588ea16e27f7c46f0ddd3fb605885bc9fd711fc36f4fe9816e3ca47f3cced065d3f9614887529fc70edc7f0c1a7085d3f7e1df8fdd81720cba7edc013001e00f27ecc7830ddd3f5e02184e29fab1c443754fd38ed6163c3f04fd183e632c27e7c1f30dbd3f3605e88e5119d3f2e2bb8e9c9f9318c43168c1c9f8f32742df4fc586da327e05b8c9f1ae93ede3168fb69f871de402c89d695132b3454488cc9f8307cc710cce319ce1b6c71083309f7f088410e8bf49f7b160c34e4fbb91b2258a7dcc82b17513ede2c5869c9f6b1bb437482c7041d3ece6af85aa9f630c042164faf86021f927d6cbd30b222dc2697cd2f13e13eae2c288cc9f5312c47374fa78e461baa7d2c30106ce10b27d1c38b10853e8647080bc9f3f2ddc1808dc69f3b124c2364f9b86de20b27ccc541117d3e5e04680890d453aae5618eaa9f2b0c045324007890a001c4b44f938362229447f4f918c5a3e3e24085b89f1b27e4662c22319893e2e7c5837506d62bfa7c5cb0306de2c6a7c4c82d1f0f0d8c1ac8afe94eb0edc53a4f85975a2e7c32e8b8c9f070a343aa4f818ae215ec2884f7f87e20eec2164f7d85363b3a7bdc58f0b1223327bcc5db1eef039c57a4f7589ee13f44094f73908e27aa7b8c0d107c60cfa7b7c0e70bbd3db61b2836315c93dae0cb81529ed30de4021824e9ecf06440e54f658f1601b424d86ee9ec70ba417681de9ec30a6c49c87529ebf24e43a84f5d9092211c5a24f5b8af615dc2364f59833603e27abc57b09a53d564238ba49e9f3d3c7a9cbd90ec62f1a7a8c19702a13d3e36b8bc69e9b1d8c36b4f359e6a2f4c3b18bc09e972c5c6dd8bd09e9315fc3e98f4780fa1a3a7a2c02b00520d027a1c07b00ee1a3a7a0c7f10ff61d4279fc849108a2d3279ec5db1bff37fc1a64f3b892a142a79cc19b01f5014604780509e6f0d6c1ae8ae49e6b1d7c3b48bbe9e5b0054172829d00ba003a790c0e715dd2a7e2e781750b912a0e32a864515052a6e4248b3c952f0adc3a94a9388d2123c5474a81802a2a02547c75114d61e42545c6ef14d3076c5344a8783e631ba541c6190c8e29ac0364a81819229f61a0833f058a084253cc52d0a4a186424f85c894eb0d9c539c1f3065929c62498a6d8a5a11b2535c751057a1d62534c2b9041d29961f8835b04460d2452eccdb0859290e0f886d88037295400d4a23947e299250cca3b1431284651a8a10940b29745024a01948a28024fbca5913ed27be53089ee93d729444f549dd946e27724dbca2d136d26ae51389aa934329344d0499d949226724bfca2912fd2586518896092bf290c4af40839446020a4aeca2312b9256e510895a8073009c01c402f943600ba4a7c01d129d299e0158f20943b0b747964051804e0142026c0270099013e013804e808f021c0234045810e0112024c0870091011e0188046808b00c4022404980620122041ca1d0105004e009808280230044041400f801e020a00dca930035299653e801a943329e400d4a1194e6006a502ca9b00352806541801a93ef2a5c00d49ef953e006a4f5ca8f0035277653a801a936f29b400d49ab94d2006a4d0ca8b00352676543801a92ff29ac00d496194e2006a4afca8100352576533801a92b7299400d407980f2006a03bc077003500fe01f801a807b00f400d40398072006a017c02f0035253e50c801a80f701ec00d403b8076006a02cc94f00b1001e4a780069257253c4954911929e244245ec94f117901be4d5806e918b277446248a593ba2292450c9dd114122ee4ee88ba913f27bc44f490d93de2432472c9ef11c922e64f788b892b328044d04945940225fa48fca01123d242e500890a91c72804471409d93ee0272481ca051205237650288dc920f28144a248df9422237a46bca1111ad232650888c891b7256446d48d392b2234a478c95911e124064db890091a326dc4684905936e2672232c9eb08c9075e4f581d688cb257c232490392ba1192480c96108c9237e4ad846483af24140eb48dd9206075a46dc90703ad235e48081d6813b236c04e48d391be0272468c8dd0139232646b809c80df234c03748c591a201ba02cc8c900b1230e4618058914b231402c4007914a001a450c8a1000d227e44f80069e071e647814c538066314a627c035189d36c61b48db09ab3024c6ac4f338f2a3462696c38d1a593c561c68f14860b) (ReplayFast.packedGroup 6 0x11945e38be521ea11bc40e8bd1103e2e7441d883d06a22b8c5708a9d14c2297c1c6838b162e2d941e3830112f60cb41978a6510b22e2c0f081ef03ca02c405c8b4d0c5618dc42386eb175a230c5ec8553113e1e0c25a890300da145484ec1470c4d091e5f290f508de20745e8881f173a20dc41e8351048e2ddc258856516ca26ec1c68b1704461bec4e389cd192e25ec63e8905171616e426e85d90c5618bc2c186590d8e2eea4ddc3c709622bf40738a0b171625ec4cb85dc92f70f1c65c8ce7220226ea2b2c81f173a20745e884b121ea11bc1a8838b07122bf458b80e70446010c1a6897b09bd091e2328bc721ea11bc40e8bd1103e2e741a884991716091c5b2838b07122bf458b80e7016e088c1a68e590b79091e40f8b9d21ea11945e384991716125c5f2846f064a20745e8883b106e20f41a88ae314c20f1c5058afd071a2c5c1118565014e02e487b81e114d20cb4499892d213a246c60682a505f60d341a4806d048e03741f783f100822d340968165076543de375877b21e3211c5ec509d95c22a7452f892d126a30346928ca3069a0d2407583f70b7218ac31b862f183a2eec5f985a9096e1b1c32c85d8992b1dec407456586a21592505c0b70acb26442de446597ca43d4237881d17a2207c5ce883d06a242741c4838d16ca2bf41e38c9508ca0cbc4998c430aca1b5a493c5a90a2115965f28a0b06a2207440f8b9d21ea11bc84e838916ca0e3457e80e7078e20f45e88c9508ca0cbc4968c0d218e339c4a98d2503ea08f45708a5f0ee6249c2b28e5316ed15961a8881d103e2e7487a846f213a08f426a80490ac9282e3b490f08bc3119c269456586a2207440f8b9d21ea11bc84e838916ca0e3457e80e7078e0cbc49a8cdf21ed158e2d486d088cb07d40f680e7078e2b8454e8a5f014e02dc05980a9171617342b18a0b1282273488090c706961dcc1fc88c3183a227c5f984b50dee15942b58465133617822b1c0e715c22a7452f85632202281c4de86d6a207196c7b751018c5621622b1c9050ec61dcc02c88c31302227c25a85e11202158c28c4c9597ca2d941e3846f06a2325419650f786a2041a493c3c7116e22e460e892703520c14219509d97a22b8454e8b17044607cc36d89b9138631ac606891d1e961be41a6824b096212dc68e80eb01ce427287ac325103a2f4441d883706a22f9487a838d07162c5c5b2822321ee0f1c1968933125a246c6288c0d06920fbc1f88b4d22022f1c74f875b0ed2092437c8bdf05e61e4c40851018dda3ed41018a6907560ecc87fc16907d943e60738afca1ef07840f990f6986730cc49d50f78dda2f1a87ac83d15fa43d440f8b9d01ce20745e8883b06a22f9487b90f8a1fb2d941f88b4ca1f70eb41d982bb07d943e641d835106620cbc0f083c70dda2d945e3838903e62c5a87bc92d126a349466f85dd020e129c25880410a1e2dda879c3ad05760eca878c81d17a2207c5ce883d06a22b8454e884921de2c5c1c4838d16ca2bf41e390f10dae11bc87a832f125a24c46068a0721e543d605380b70b9e2e2a879c3c721e21b5c23786d903ea039c5708a9d14be2164315853d0b922e2c05b8639065e22fc499892d21ba31446928c76a1e3270c621893714120cbc42c80a7016e18ac2e68b8aa1df387c74f822313720f1c6358c0d0df20d341a490ed830a3c0a875cb65162e43a61dd8f94a1cf1f84872cc891059438e10586eaa1c3338c4f250df879606a421950dd8696431c1fc88d894f3429c31f90490c4629e431350db8322072286cc20b0f061e0419e834102e601b286bc84918422cfa86acac70022003c5004c1383da304a869c037183a4322868c9c50fc5433e1be8d16a19b18bc6b350cb832603d2864c56703122fca863c34b05ae0d32862c4a90bb9430e054832ea18311cc60a4cc38b9a173c0bb8cc2a17f1cb4025850ea17b2f6460d8bd0a1771b8c3728556a1730044009803a9fa30dbc7e850b7805200b42e95021811a021c81050b5862e1162859c0a718e142c618b8814a15f02dc6b78c5598aa0cba856ce690bb5360e0f08d82a15702c444f4d2f9a5e20b26b2c3691ac942a62748467093d429e31f85cca14b19e433b8fdaa14707cc1255069811a41a27fbcff703e62b22850c47b09b919568508091012a195436850a181220254367509f806e00cc2ee509d91b222d4023509b80b2261a60cc331183222fa84cc3b508ad425e2fd863f203d42567c5882ca1270b5416c824ca1230dcc847c1af086142363b687e2a117087437c508988d2421e2a2849ea10b188c82485d0a1071c5467f50818962137283fc8b91185419e83384dca0fb1a740c086a4a0f7163c29f87e09fdf07847f750798952176283bc1ad02c21a7a83ac5ed0b9141ce2f885cca0e324a418187e4a0df1bac377872909392fc65f8832ea0db12642e7506b8ede1f82834c08b0fc93dee0468f7aa0cf34944b94ffb86d23fea832c5910fc93e961db8fa4a0c7129c236504fa09e1882830c77b0dd1417e15d8752a0bb29a43ab505b8c62416605c85baa0af05f41a55055876e3ca2829c5911c1e057435150518086137a827c1970c4d41360d888c511fd412e35185390d3d41260b380a101a5365e7e48bf2877f0efc6cb5047808a1382822c7751485410e0638178a08314ec4664c118446304281fc5430b55)) (q (ReplayFast.packedGroup 6 0x240068823147e20844d0915d106227c4692915b136e27e46288f570cb2216c6ec8a27220a193a88bc9430699441669284251442286c0168027001a002c00e80650012176c2ec8d6b01d603a41a384b713ba1194462806f22ae38144a589df0816213c1ce87ad11ae1f5c0f281ed0b5e28a4524872d0a19193e32c8a2114360034005801d0012208441189a1147e20c44f88c0d1a4a0d241a58229044e03ac07484650bb110d6327800d0016002421a8a048d1310fc3654435886a1a2443b4435801600240068435136e216c2128a21143600a4013888310fa22045228a0513ee006c8ae882d13e627e44f889fb1972314460689b5220a21244b088211046268451f9147108e27ac8b1829922d63ab48b080dd01d6039c5138603146e1644352915903423c0c0958349070e445a8b0ca2114360d2c80c91611e0645be25b86f6a033197c80c516b8012002c0068a0500c2019432b916b01062ffc4af516581d6176a8b1c3ab0ea60ed43ad8858a20b00340058009140a1a262089104886b00a4015834106861a2421a88768c9f193c8b14a5194a220c28b1ca2d001a002c004881b13ee208c51f915b805200340058009005620848ae834113420dec1be897f135620bc11180e714a327c4518cc0d06992346452894907a11a26014802b068211241a1464f801a002c004915b082a193c5118689140a444c4af800d001600244248961029a4594314464fa2b62344005800d0012206c4fb8359082a05ec3c98a211436018400e8065106227cc4fc89f1192e31446068d2514a228ec8b7862b0c9e35a480a8687144e06ec41089a11c0a28c48b1819e946338140dd817b1442286c0148027001a002c00e8009032605340958a31070e25fc11186fd06921004232516f80160034004916b140945b63438620a2d700340058009109225848a2868722d305343115167829a18948b2c74f0765294640d817b0f263ab48ac8a4d0f8229428acc00d001600244fb8359106227e46288e0522b2289c3018d19146d45664fd8cdf13e23494606800b001a00244fb85d5148a0d645108a1b003a03f40738dd90c2e431c1a685dd0cb61354111846511b202a445a8049020d23468ad800d0016002440d89f706b210543c988830cfa20844d0883113e234944688a191d5a17fc2fd89ab1ca628da468c359106227e46288e0513e2349460689fb037e17540bd8a2114360034005801d001245948ac89ab01ee039c05b819f218e177409b88d108c9456601480270c1228dc25885dd0dfa03741119159025545961ac883113e2349460689f3192e288450d8029004e0074365862b1ad24054513812d22c7037486384650bb945865108a1b218e0d2c462894b1092102a8add15b0f9229428afc22306c6331a8aec35106b23d14516515b81061f1c528ca51001a002c004884714093f8e1eb83aa87e70fcc7f14d0386e242ba3cfc79f1a0545661c38a28a2af00a401381c70c1204b28aac5370a7216e28a9d151085e05740ac85baa2a3058c0af85ba885727ec4da89f91cca1f9421586a4a29f1e4c432514d85f234743f1514b8b221a92479c8f302794426016802b2211452614c8752a28f003400580090c5618bc74d8a18a28b0024005800d12bd450e006800b001219cc4af5141878e281289fc3fb069144f62db8330a27720bc4fb51398c7e257a89bc00d00160024892513586de44ce0f98dd0a26306740cb83aea25f19f4041512d81ba0684095512b8ef61bba894c1af085e255466c8956a24f00340058009223144964228a04a1a30c0411190d10df1448e4c885bea2430c04124511f860244761118248899b01fc2664a73878e29ca41fc6cd107e1b2288dc4b11b7544664248a049bbb02dc6ee8dd8937f11fc0f989bea22f088c4bf5115835e26c61e386a513622162889c84714a144463b4801a993b32742dc510fa02a07d40f680b9221b120423c8c14a217211453051098eb61da4883c6ef149144164248a30a20315dc31350ff8322073287bc7750792216287ac5eb0b9942f60fa86d897eb1e0c3c0806c9377033c19f495380d2019c3c74917876a0d0a456c8ad0bb920f611180e70962010c6d4899b133e246c4788943049a0424215834e8acb1cbc2894465896a12dc5fa4247a1ea11bc40e8bd1103e2e7441d883d06a22f942328bc7048e1d6c375891715fa039c4a983890aca2c5c5bb822309320d345c5893b016e25ee64b85bc92a72bf4237832506a22b8c5308b65071e0f1c0ff820914162e2c24d849300da27bc06385cd0c8e2eb248bc465178e20ec123875b0dd607845f28325103a2f441a8838d07162c5c5348b6504460f1c196892d181a0d241f783f1169a0ecc1d58903858a43fa123c465178e2f9440e8bd1103e2e7441d883d06a22b8c5708a9d14c2297c1238bdf1206245c49d8953138e27944bd838d07162c5c5b28223078e0c041a68349217a299412487e3049a10cc06e80e901d60fbc1fb8b4d03c207943c9879b0082068476786eb1e563df45f9812d057a226c036845f017e27ba4bdc903127611945e38be521ea11bc40e8bd1103e2e7441e835115fa039c1a68223162e0e245b283c71376282c5bb84991715240e2328bc717ca43d4237883d06a2325c4818afd12f62d942b28b77093236545c5497b878e25ec5058b8a9207339c65c824717be) (ReplayFast.packedGroup 6 0x244fb882f13e6339c2148a3b1fba27c46068d9f13fa22c409e834b069203a448a822b03aa44e2259c417075508ae41789f11a4a288450d801d1fe6196c2ec84650966244c115491587860cb4155842c827b442c25484290c1e135421a8a3506a628fc006800b001227dc4178a3b13e230346cf89fb136a34944fc8c5113fa449c42d8a21143600b400e802b027a03a41a388bb0bb2129c48a89a108ca12dc5f9806f123e277c37c914700361e548a581ed14921cb4376514b9962236c1e18286a28f00b401587d70e661eb43768745149207b446b4915948a00b4013800d00160024390850d0b061a743178a04917720bc4fc8c510bae1bec8b9413d886a28d41a9910b147e12a4522882f13e6339c7ee89f1181a367c4fe88b11a4a325c5108a1b003a0d342ed85dd2066196c47a88cf027a25bc45d89150b72118462784ba922b288400e86971f920f0c6d3832c917702c44694429886a28d48858a3f09522914006800b001227dc1a9882f13e230346cf8d2509b2289c5108a1b0c0628dc45d83f722ea10a400080e9069a176c2ee865b096224544674429905e27f445889fb136a27e469b89f319ce288450d8429116e451c5f944298b6a288450d88e308523fa4764914a885306b421480bd065d452e47185b5001a002c004914b017a4504197514b80aa0f14197843302c2452c1825175864a10d411e839100120034005912712c222ec1f784a909b2289c03180610052009c8ba80dd025645c60e6818b22e145d6004800d001627dc21a8a3506a620bc4f88c0d069a088c8b9c821149922ee2548a45001a002c00489f7086a28d41a9882f13fa22c44f88c0d09b2289c19280610052009c1a580dd22ba22ec11e83910256268e0d081cd031e062c4d1515d878a06b466b48bb886a28d42da800d001600248a0910b147e10d451a83530952291441789f1181a0d2c0748d9f13fa22c44fc8d3713e6339c26c8a2114360cbc2168265017a238447388d91176451e0229036934710d451a8353001a002c004842f1b1e0ed44d151378be2173a885c00d0016002450290c99046442a857c5f11d5912a689b8a610012003400584a91046288a48ac915045541061778420985b0a6461644a9895240ee89b915c9ed719cc7b544a9a15e28ec34984d9144e10d451a8353001a002c00489f72082182451b883113e627c44fe8ce7181a22c47ee8d9f20760fdc1328431036623ec47e88b90951367e1a98d9ea07710d451a8353215e28ec006800b001227dc26c8a272082182441889f319ce3f744f88d2513f234dc51b8a21143640ec45b8bf3095a17642ee855d01d21374270847b08e201148649139a2820cb2864ca211436007480ec1ef203940ee21a8a3506a642bc51d800d001600244fb84d9144e4104304883113e6339c7ee89f11a4a27e469b8a371442286c00e84a9116a22e446c84ad0bb217742ae80e909ba11ec23888c311360f0c0f4832c9fbb0f147ee44a9906227cc64b800d001600248a0883113e627e46738d37065e0cb40588a2114360074254889b03ca07a4022903a8953288400e8471095216e426e84df0a72451c0224cd7905e335c217503b983a455481d5041864a10d426c8a270baa41041c8800d001600244fb823d2191363e1a983f11b1d432621a8a3506a642bc51d882f13fa22c44f88d25181a27e462889f319ce32e426c8a27064a288450d806300c200a4013800d001600740048a0507da0f1c197832d017242dc09681a1085e10cc6d383fb07ee0fe45308821134231dc5f988d9183a248c31b83050ede216285bc5d5086a28d41a9800d0016002406e80fb03260d2c0cc83f113470eb44b0463d914a268c31e50af89b2289c006800b001217fc89c90b6a08300a40138009026204d4353c18d01f513668208a450d4e18ac004800d001610d451a835309b227dc50290af143245cc51f80e7078e288450d801d1ade27cc4f88ce7181a3494861832d0696431c1a681d5216e17746ec85fb219228dc862889aa2e700b401485eb0b951a9e004800b001a10d451a835309b227dc8b986a7147542be1e390aea2e74104522800d00160024016802912be18fc2e8517187da0eb2820c00d00160024502800d0016002426c89f7086a28d46b789fd116227ec4da89f319ce32e40d7869306a60f1c4ca832d1e52369c1fb83f91e7206bc5108a1b003a37dc42c86a50aba410226cc435146a13648b5c3fb22bb206c5305027878e02dc3178ff89fd3196c81344d9886a28d4004800b001a28141e384d9148a06bc1a98fe9085e28644aa915d127a310451f515d8bde3ab226cc81f147e039c21a8a3506a600340058009140a0f1c8ae85fd0c0e28ec51b80b714160cbc49689351a4a337c26c515d886a28d4004800b001a28141e38353005245ac315899122ba28624c8c0b7132235d28b5c435146a0f1c40f8a3f01ce0d4c01680290ba628ec05b8ddd065e19644968935181a337c1a5810507f60684530887b0d9545863b48858a2bb429c4af515b820e36d41a65159910e1cbc4215157a26e29828a3c1ef183945164178de79bce177279cd147148910d679c843522154416016802b0e4e1bc279cc00d0016002450243d387a6193e45289488a2f314c2ed446388c6145a21ac0090016003421a881b13ee208c79c91450d0e1a1404182cd0016)))) (q (q (q (ReplayFast.packedGroup 6 0x30744c2892513f234dc03182d103520c1451d824308fe138c26f869b0b2f156c2cb4a59885210d451a8061001a002c004903b13ee20bc4fe88b1122610b4157842f13e230344fc8d37027a28b4014802b149a28dc23e853b09c6090c5148341070226ac080834a946f00340058009207627dc4898a4d086a28d42148061105e27f4458842f085a27e469b8a3703522862526c00d0016002481d89f7085220bc4f88c0d00c20d220d4ca21003a06a460e8925005200ac09e8a2d0682018c81d82fb086a28d41688305047a0e5c2ff8a4d034e29120d4c2fb086a28d40d681a9148a17fc5134a4d805200ac09e8a2d0682018c81d84351442286c00e88bf183a236447d8925060a08f4121839701fa42bc0d99037147d28de006800b001240ec4fb8429105e27cc48bcc97187d244e09e8a2d005200ac48b48bb835e37dc254c6a50aba1652041c9f300cb338c73d406380c62914006800b001240ec4fb8435146a018417d8429027a28b4016802900560d041a18833076a27cc4fc89f113fa338c69b8c0d11620d2c216842f060228a41c089ab01ce040451185eb0be628ec51b8065149a326c524847f1ae61f7c271406585f610a4006800b001240ec4fb8435146a20cc4f98c9700c6291409e8a2d00c227c4606834b005200ac1a08343076a27f4458842d060228a41c089ab01ce288c2f58a3b085e03fc2f98a3701be06a417f8349044e00340058009207627dc2148a21143600746b385bd0a7a11c460a4063801a002c004903b13ee10d451a8061085204f45168029004e00ac5f589f113fa30344588913076a10b421782f3060206840d78a29144e0e04095827501ba08641a74061827a28b4014802b122e0024005800d086a28d41f88961140a0fec53083ef00c2018c52a91130f66019443f808310ee3dac6164065801a00240058435146a0fec53088211342018c52a8a05222601945248741104628fc81d89f717d627ec4da89f11a4a27e462889f319720fe41fb8a21143600745228f3910b243dc3b98c7711b201bc4c188bf13be06b43d686a50dee12c42ca408390fe12a443b4065805a00ac89540638fae00340058009207627dc21a8a3505f604f45168a0517d627cc65c8ce307f62984016802900560d046bf910900c63ce451386090bfe0e0451b8a3b1ae62084524873d0dd9018e004800d001604f45168435146a0fc44b08a05207627dc4af884713d62fac4f98cb91afe18ac014802b06861f5c1fd8a6107de018c03280fd14b2450c74d8791010622ec3a940838f8e1f248b380829d3740ec014802b027a28b41a08435072e28d41fd8a61005a1bb4396903b05f6208c74d86149aff442442c4a59801a002c004903b13ee10d451a8beb13fa22c44fd89b513e632e42148a451e7206bc42c86a50fbe10ca4d1c1a11afd244e09e8a2d005200ac1a144d99356039c1a742fb827a28b421a8a3500c200b4014800d00160194004802b05f60fbc1f883fb12c2298426c8343076a281475686571e72268c42c89130eb6441a4d1c435146a0bec1fd8a610852281c66c882d10362962489c3b5001a002c004885922c2211c3ad8a5513d6257c3d989130d0e1a140418c2d0532187c3aa4913a2c622ee1d2862289b310d451a82fb07f62984004800d001622ec43f8a0500361a4c006800b001213644fb8429105a27cc65c89f918a227c469289fd116204f4516802900560d0c1da8435146a0fec53083f907ee10a45108a1b005a0034005801d0012208c41091090b9e28fc4d08859147618e431b8c7717e623644628c1d11f226a417f866b086637640d948bb801a002c00482fb09b227dc21a8a3507f629841f78429027a28b4014802b06860ed44188a0513e632e48a188770f26211c4f587b30036442487388590b0618ac36344d9886a45ac51a42fb88520bea254c67b225d10a609e8a2d06a23d1217dc13d145a10d451a8029001a002c004802b095224ec49f893d1286338c64b8c5112aa27f44168a5906820d0c1c18385076a25fc4d5842f085a0bd418082fb034606a452a8429103a268426c8a4911763ab450c48bb9442286c00e86fb0df215a45f98c1d09021b5c2a085b889b300b401587230dd912a6006800b001212a44aa8cd9227610a41a444a98696037409e8a2d086a28d40148027001a002c004802b06860ed421781a1025a26ac0738a050012003400590c9144510a609e8a2d00520034005800900560d041c1897f04462074526413da2ae206c09e422b8602419209ec009001a002c8938961095213645138435146a0d4c192806300c200a401389f7105e27c44fe8c0d116204f411583ef085245c40964429801200340058435146a27dc8858a3f06a620bc4f88c0d064a018c03083ed216d08ae25484d9144e10d451a835300c200a4013834b01ba268c096413da21628fc2548a45001a002c00489f7086a28d41a9882f13f626d44f88d25181a13645138325085228ec09e823d072208ac45d83f7043e0d2245dc435146a0d4c8858a3f0952291441789f319ce3a547ee89f1181a367c4fd89b5192e288450d801d17e63fcc7e48c1d043645541a688bb0d3908ae01480270cb63b0c89685da827b0034005800913ee10d451a8353105e27f445889f1181a04f41fb8265228210b209eca29086a28d41a9910b147e12a4522800d0016) (ReplayFast.packedGroup 6 0x24c047807304760d8c1af8359154e2acc52a8aaaa3630f0419740db824a036a8d7c4611b7546b61e78cb0a35708ec13a51a990562b6a8d3c0c30c2d46961e3832ea347056484dd09b0b2946864c28594a31f01cc03880750c5e463c563519f8ed235c28c2c659230946763b19196a337053c3135199847609e2870c59108fe1f8487086d6a32f18bc6b14e41812a024c3ad87631c8146563d98ad29aef024c0488d76a327338c4cb519188b610441f5518f8ce63aaa8c6c091011e01c48c447a1880e1e84432518b88de1ba28c4c133026a027c07d51879a4a35aa8c2c6211d55460e06785cca30314442f085129a0f024c0488d069fff1e0424887510afa11b26b0c319102129d60f98d6114e9079e4f88c0d069a03a40738349030a27e4628891b0df212c468e846511b2079c45a8ffea2ff2184335508797de421a3bbc8471972325c31785b9202a02e43bb8858a2fb0a6c3ab517586820cf40b99174a2f70cf48bcc3dd07be01b28bbc341067a1bac37681730aa645d6164806ca2e7228c4f04c2f8e920b1c6178ecea2e30a643e48752a2d70a641d582ef0ea5459e1d683b302ee0aec036516387060e14026515787b6051c0bc514b8d06052c31151478aaa05dc036514382ca054a8a0c5a90bf61b1a6e2c7731b8944ee4948302a1eb18fc87a513996c63ad45a5512f8b52222c368512d804a008c36f49d799ce32e464b836b078e28dc80a8847196201847ee8777856628d429f805913ae1dda895c82d18ae36ca880d1010c45343605c910f1a1a16ea894caa30022004c00789aaa24f0d4c1a451138b1e18b451d510f835a18c434f510b82e6034a884c7951655441e88283490696088c0738af29f2b2bfc5948b2d16363e5458c5105987a2e4a877c4fd1ab9436617f88cc843707d410d4feb88de17440d7882f13f6337c7f550a588c21762004c009214942e600490b897eb00245fa50d380124362661c00919853f6e0048fda9ecb00247b24f6180123d827bec0091ef901e600480789e8700247a14f5f80123d7a541c009150501de00480768077002401d407b801201ea01ec009007900fe004803e8f1700243c54ecf80123b3a49cc00912713ae60048eb898bb002462e4c678012319a611c009184501b6004806c9857002461550c982ee05ac1d750b786aa43ba857d10f0b7540ee1ac80e7132a37641a590c7228a0d3486986f520f540de6038f329feb154c24f4feb814e10a27dfc7951f513e6630180d29ed73f4c45f4f458c0604b279cc5450a5d3ab6160831e9d370ddc8944e7d82d20542713c2b9053935fe1b2882c99430ae41a14c1382da1162530c171039529661ac8cb094ab0dec73e4a4d860242444d54a498cba396a522c84b13d528fe33383ff10c928ee32e869c946f0f1c42c4a35890211e46094a2d83921b32514c7b10e1d288663b84b50a32240221ac4d9086a286c5104a278bba159c2ed44358db2290c21a4a219f7e2fcc12482af1839286e1108ff50df1268e07285db03020412489c5db134604123f6c245020d13660f8843583ce3052214c0e70209068e05b81a2883f1cc442142fb8d6a142a125c7c52291086e1e68cb083531fb436641a388fe32846be413d88ae114c404888c80c706bc082406190a2397a016c57d10ed00ae23f80298c5e16e2013c621003b15fc3a8400b85ae002a006c1d50659002e168842c80130034005800900c6295400e8a49004e28a4882877b22262812013c00d0012002c01389a100c240ec4fb84291821009e00e8a4900c62954016802b0e221bb200ec00d0016002481d89f700c629540308429027a28b421a8a35004e00ac41789f113fa30344588913085a10bc17981a913ba298451f801d0e6628dc13f82190702136200ec435146a10a4030800d0016002481d89f705f620bc4fe88b1122610bc0d489dd14c228fc4f88c0d14b210b420f82af13f626d469289f3192e288450d801d12fe00a417a8a3b149a068c5138609148a069c10d88cf1186196c29d85410d39086e006800b001240ec4fb8429105e27cc64b89f1181a349421a8a3500c227f44588913085e107c21682af0352277452c8a61147e25fc17a8029147629340d189f9123604f450d801d1172239402380bb0b7a1b5423c824b0436227a0d1c061085210d451a8a211436007407381a31bb20d3c2ee8567043623647cc900894c30bec21a8a35001a002c00485f70be626ac0d78a4494b30184006800b00120bec214834b01be03a451385f714452936006800b001240ec4fb8429105e27f445889f3192e018421a91531469107e0068009001606a44ee8429086a28d4030903b13ee20bc4fe88b1122610b417989f319c6018c52a8a4d043228dc20f897e805340ec17d813d145a10d4014802b0c06389a51bc02700561ccc13c41a9885200340058009207627dc41789f319c6296451b8dc5035128de006800b001240ec4fb891314b210a421a8a3500c220bc4fe88b1085a27cc67182ab0db106a62148435146a0184006800b001240ec4fb882f13fa22c4489842d14b22934168842f13f234dc4f98ce300c6288400e8a3702ba307449281a9060a28ec11f8fea94b300340058009207627dc2148061105e27c46068349144229642a0801d085210d451a8061001a002c004903b13ee20bc4fe88b1122610b4157842f02ba)) (q (ReplayFast.packedGroup 6 0x339c4ca8849117e2abc44b8d77076a430a8cbcadf1be22b8c6bc8ab30ca62b5c44091859c9235fe1eb8d769af307843298e99159e03f46f88ae30bea2b1c5318085084a06bc411881b157e2b6c1ae80e7105627c44fd89fd1a4a337c45881051b4e029c6bc8aab06820d0c1cb83b5047a335c2198d7f05a60fe4491903b91b212dc8814d798bea2b1c56f8df115c6208c40d8adb105627cc65c835d157e0f446bc8a370dae18ac7f54d798ca62b5c6f88ae315be390443c8adb0bea2b1c41589fd116227cc67383770ee61dd40d78085143e07cc1e389951af135fe217843305a60c126bcc42f086630741698925060935664248aaf00ea01cc0389039014e412419783b5078e0eb42088ab287a32aec3298ad71be22b8c56f83d110f2390445d872f1af122ee6f88ae30da6025404988170f6635621e8cabb0bea2b1c317865315ae37c45718085143e2b6c41589f313f6325c4da83d10eea1dcc72088811566252460e8985187e22ea4a4c377016b02d46b343d18bea2b1c41589fb136a27cc65c8c970c5e194c0428a1f232e1b6436b885909020ac442485bb1aea02d460e88a5130a252445d83d08ca717d43eb8df115c635fc329881b1129194e6bf8adf0ed21b5c6678df115c621f456d882b13e632e48fa885910920ed41588aaf0822194c4118091012637c4571841108a63a645678adb105627c46928c0d13f239944f98ce708de1f5c3698095011e2afc8c2903b0e7214347298ab6a07717d4563808500e601c450f807506f640ec81c51f59afe37c4571887d15b62b7c3b486d708de17d4563862b0c5e2aec2e880a710460d948fb4d7f95be1da436b846f0bea2b1c6f88ae31bea2b6c41589f3197235fc559836523ea18ac3178abb0ba2029c41191f78bea2b1c41589fb19be27c46928abf01ce041434b8dd8a3eb1da46f891f515c535fe74c8acf1bea2b6c2fa8ac715be20ac4fe88b113f626d44f88c0d13f239944f98cb90ed21b5c6678a63010a287c0d783771b4e35fc55b91f71bee4584352855d079645347bd858f117e061c86e51f786ee11bc2fa8ac70c5618bc55d90751fd62afa6bfc5f5158e20ac4fd89b513f239943b48df115c637142c88dc721ce1a8c352879b0c6a35fc411865f157d47d64248859155e0ed46bb51f38f3a0c0a8c2c4a700e601c403a8abf09a6176423591849bdb37b455751f19b4e1b628f7c1d50db147b68b987ae9d07024c048808f14b20cc41da80a71d06114a8f5c1e11ba547a632e8dd8a3cf338c36b51e59c1a21928f1c5650bc214428f0c4811cbd477e2a0853b0d49409e1b49026a3bb076410851db86ea20b28ecc76d117d38de1ad82230df2273c4a1913e9133024c047827f03b209f243dc07100b621ec00a829b02a121ee039805d12ba053c14e45f59be6024471b80950bea2aec43d8ab70bf6226436451c982ba10ba6f6c84915bd3756053832f019e2aaa44ec89d060921ee8e48ded1be22b8c43d8e8715b620ac4fc8c51104237526f6cded23922b7c43f8e30a3af276445f4deda3ae10946f68ae31c9e472443d8adb105627c46928e370bea2aec04a8091104221a456786c9096217fc6d48aa29bdb2b5c8e4885b0f3237b44474a9389262a4a8ebcab32392220c6f951c99c6e2b7c04a80910d9a47243398e309c6f17d471b8aba8beb2b7c2fa8e30a3ab18dc23d85b8a31f207c8c6517f8122023c02d81350266027c06c45f58bea37f286cc35f069d35fe5318085143e22be17c90d88cab1dc417f87e28beb195456f8d7f1d0e21ec56d887f15ae02442fa862b012a463c3648609156e20ac4f88d2513f2314442d8693096235ac2ee81870dee298c04290130f3a47422fac8af0bea37f64108ace915f195443d8e5f15b517d632a887b15b635fc23785f51d0e20ac4f88d2513e6325c048808f115e16ec2ee80a701ba04b22fac65510f62b6c6bf8085143e17d4304882b157e2adc4f989f913e212c42388c9718a234942ec85dd0b76061c04c8c771ac7313c37d46559afe03f45318091011e021450f86551d0e182c3048adb156e37f46b18ad71cbe20ac237847f08e227cc4fc89f11596325c7328d3718a2303469285bb014e208456784b11ad6177406e8187013204ac8bf87930dfa38141118c4f112e161c45a9046a2ff0d4456b8659159e298c0428a1f10ee0fbc71e875b0aba395a71ec6e90dde09a439e4d639bfa35fc32a860b15b6182455b8e3d1ac62b3c388900f1595358e6fe8d7f0caa182455b8adf22fe358a6fecadf012a0244315918f0d99358e0498095102a1d6c6b18dfd159545fe6bf86550c122adc74384b10c162b6c04a8091011e1e4c73786f70cb2271c4e68c510d9a325c48289f90c56177441885bb01ba0d44053812a9c7b2b7c04a80931c7a205a6bfcaa322fe37d46bf8adaa2ff37d47438aa313e23494606869315b60d948bf51d3a0720d7405b83c71866471a8e8c8a3135a19aa809c56b202545fe531808501ce37648638c41144e0624453c8a722fd348602183731a41473e06a83428abb15742b587e0a39b14b431051cb860210ca8e4c07300e201d475551c787f631028e2c0b71545470e6068c40a3831d746e951bf812e25728dec2af085946ee41591b998ae1b6a8dbc4b5096e145c37c495798a227e44ab51b58f2a457a8d9c14f076135066a085ba94ab) (ReplayFast.packedGroup 6 0x46422fcd17f0bf204aa4aec95d14ab3a2c56d489984fa226411d498b87a22b2c3958093011e36624aec07300e201d4736903912ba2a8c6b7837113e6339c4c588451ab22b8a4c5c5f512ba0f44565807500e601c47369039154638ec2e884991052173473b861692bb2b0c6f68e4307a22b2c6de81ff12ba030c52a8cd307a22b2c5618e431b7a07fc4ae8ded018629540f0807500e601c47369039105e27cc4f8898b19ce30347418ab29b7b01d403980711cda40e46f68acf0bea2b1c72183d11596298c049808f010a36f40538dd504fe09d4393872d04322b5c55b859106b2439c41789f313e2339c606832f069a0d241e083c721d937561a88387156620b41e389f319ce37526dece431b7a0d44669c3871566262e669807500e601c473690390bea2b1c6f68acf07a22b2c4c58a370ba2173423784990be22adc4178abf13f227c42588d371a4a137434a8d6a9b7b01d403980711cda40e46f68acf0bea2b1c72183d11596024c048808f026a09fc2f886030e4e2afc55b882b15ae12c44f989f90b2232e469b84dd131636f2736ce4307a22b2c1058e6d232b033c88bc381068139b61e88acb1c86082c6f68acf154620ac4f88d25222e1bb43968e6ca22f0f445658ded159e2a8c41589f11a4a1264736cab7108a2b8c4118e53157d2b0e74283d11596124c4148e430bea2b0c2e485d11cda082c06786ed0e5a185a736c3d11596124c56185d10b922afc00b8ded159e390c039807100b601d40698603024a2adc26884b1105627e46288e6d0e4e2b5c7998ad314e23aaa736cded159e390c049808f04fa399e10c86fa95870f4456584931bda390c561872d0dda39b43018aa31cce38ee4c59117140d262e3158845146e212442c8ae315662abc1da898b1aed2b0e5618ded07a22b2c03a84d114e238ea88bccd91add36661058d989d2f0d6481c4e4f86f60cf2721caa71d162b6c6f68acf06c620b44fc8c511b760d8c41689f1181a088c7218e77157d390e25383d11596025404784b1156e126428586031be336945514ded908a3a5a11ac1d904692aae88b89ce9177221c7d143d19be22b8c40d83d08bf317e407d464f83b608421eac64f07a90f4645d8adb07a22a8c2fa807300e201d456f8aab0fae1da444a8e43207237b41a8838722662a9a6f6c07500e601c47219039117617d455587d7112a2b7c3b48adb07a237c45718ac7012602440478085143e37b42088453076a46a44f989f119c632e46738c0d10b21b6431786330c6a07840f981f5114a2a9c47382750432393a8c2c6030a15393e1ac834d065e026405e4e43917617d455587d7112a2b7c1e88aa31be22b8c1be8e491af310446834aab91762b6c6f88ae315ae22045598aab06ea2a9c7218d3c95572b6c56b8adf155620cc4f989f9192e31447218aa71af21c6c5678e4f1b75433630185cc9c87325c56f8ad715561ccc6bc4dfd88fe07842df80a7068935e66f88ae315be2b5c6bc876315a61b4c45d8aab0fe23d043fd9087156e37f41e88aa310a2212461f8aaf1576033c71cc98b0ba137f645d8ad715be2aac3f88df115c635e43b18ad30ff61d4c7a0888115662b6c039807100ba016c03a903907da0dac1e3883313e627c46738c0d10920cbc7558aaf0a5a0a6c43d895d075a0fbc1a580a71c8535e66f88ae3117622045598adb105627cc65c8849155e339c55587f10ff60f442fa8ac7010a01cc0388a1f00ea35e481c836b078e086c51b88470c5e18cc31a8ad3065e3aac4528f410ea6239c296829b237e02f26bccdf115c622ec4408ab315b620ac4f98849155e338c55587f10ff60f445518093011e01cc74c835f159e1b6486681e1154e0e0413a884704762b4c653c29b0ea52aae5558df115c60254049875b0ec646544094aab95b637c457188bb11022acc41589f319ce32e467183d1154617d4563835f15562164315862f0dae2aec2378d78955737c457188bb11022acc56d835f105627cc1e38aab194e37f45534ca799c60f445518093011e0e0471c827e91772b6c6f88ae315be329c8c28ab311762a9c1ba88331be22b8c45d8aa706ea37f66fe90cd84463af4727c22313f2314437c85691be22b8c5318085143e079c72748bb86be20cc4f989f119c630341e88aa3070217d456388bb0126024404786d903c209d410c834d01ba04ac05380cf219a2aea653c5f5158e2b7c45d83d11546298c042807300e2287c03a903906b2329c55983c7105627cc4f88ce31972339c6068d250db228dc0fa862b0c5e18cc31a88bf114a1b5c1978abb11ce11bc05380bd0b9602642f88abf144e4372653cdf115c601d4039807120720d6456f83d1154646441c38aa723ea329a8c8c0930122017402d919108b947d667188bb1c3d42de64b85b89c830e0430180cf183d35e66ea85d0917737c457187691c822b5a329c769216d0f461e88c4313f237c4571882b1c8d0f466f88ae30bea2b1c3298ad715be22ec6bc887911022b6c559882b06ee27f445883d1155e3fae1f8903c87a30f446f88ae31176194c56b8d79110221e456d85f5158e2acc8dd837713163fac7275197878e29626bccadf1be22b8c72086d891772b7c3298ad71be22b8c531808500e601c450f80751af22acc4408e4111761b5c8cb903903e607d40f68aa70e621ccc56d8ab710560dc46e2847313e6))) (q (q (ReplayFast.packedGroup 6 0x3772378c089209917e65258a888beb0d9c74a42479036091a0eec2e503b90f460ed8e268487028c86540958a1e15bc289409380b6004400780131341024602d8011001e004c508408f8186029203ac05b19e501ce0088fda80e318bc02fcd31106501765f28ed31735016e02e8425012a090c55b83d11596016c394872d0e4a1c5456d8aa71f162b5c5678301105a27e448d805f044609240f086ef08de126427e807080b7016c56f407180ba01d40398071012a40e41a98adb157620bc4f98425072225ec8bf91c480b7017403a807300e2025481c83d1159617d4563805b078e1d6c53186eb0dd22aec042c1e108de18bc64e887880bb01d40398071012a40e402e808506ae2a8a042c05d06a2090c55b808515b618348c7405d80ea01cc038809520720f445658243156e021456d8c7f15761ca455985f5158e01741c58aa3016e2b7c02d862f0eb61bac37481e108de3f1c708405d811e021456d8adf00ea01cc038809520720f445658243156e31fc55d872900ba016c709875b13261bac49b81e1041e384400a85f91545023e0428adb15660e2440e8898810b090c55b83d115960214553872d011e2aec02f8a62811f2acc0428aa715be17d456383d11596090c55b872d00ea01cc03880952072024c048808f00b618bc3ad882b13e627c464b8ce7181a2b4c3788aa3070e09fc13e81e104320cc405388ef1ddd1bc603a807300e2025481c83d1159602dc70885bf03c211bc378489987a22b2c1218ab70e5a024c047807311312b4e03a807300e2025474b4085810a2b7c2fa8ac700b61d6c5318abb0c5e0f4456586e908de34c403a807300e202547cd903894c7090c55b83d119fe2b2a042c08515bd0ce632d85d8810b0f445658243156e1c9456b807500e601c404a903906de1c54567882d13e23034111834d06920614531808510920ce255fc4990ba10ce6781915e812b37d456d8095067202541a88243156e0f445658093011e082c396827e86730d8c5534095867220741e88acb04862adc19c881f157e2b7c3948e1313123494569805b0eb61ba404a808f00ea17846fd851095a70ce440f8abf0bea2b1c32e8e8886733a147188ab319520f445658243156e1c9456b8ae30e2a2b3c039805d1c8e1e4c3ca8ad300be1d4c6bc84990dde081414e841107ae341c6bb83391c7135e655f8e470f2638c45598ca915b60f445658243156e1c9456b883313e22b8c38a8acf0f2a2b4c02f8753181a1cb455382231af20df46f84d7987a22b2c1218ab700e601746bc829d040a37cc37784fd2319391e6548adb07a22b2c1218ab70e2a2b3c396915f154d2b8e1e88acb04862adc38a87250e5a2a9c56d8acf15ae2b8c721c79922bd32a656d8adf1952384a71dc0a7067d38c66fa8adb0bea2b1c1e88acb04862adc56f805b108a20bc3ad8ae313e627e44108c9712362b3c709872d0e4a2a9c56b8301044609240f086ef08de12640148aba99d706bc0738ceb0209384e02d875b04862adc1e88acb0dd2384c24c8aba9c270f4456585f5158e016c317875b231616e26f9c015040a3ae26dec3c710f30d4c196424395be37cc56d824300be36f443c8e309be73a1c56f8e310486017c1e88acb012a024c41589f918a237cc4098711159e12c437d882b13f231441e88acb0486024c02f80951be6204c3938aa70e22088c5674df39caa090a6f6c3fb0446449a121cdf30486391a6eac4af17e5090e4108acf15ae17d45638591048611bc4118abf0962321c4154daf834e36ba6dec3d1159602540498e5c9b3318bc72f4d978b22439a637c359065d2abe0f08a588487090c1e88acb00be1ba252acef90fc10dce0218373049d287e53483aa90f716443ca8e351e65090e1e88acb1d0a2afc43d8adb0e461cac3898ad7154e2b3c74484b10bea2b1c2c88a63010a287c32e8799180226bc4f1897320a61a8c3f287e109c2137417b830105fa14fc0218243183a1bf48148c5102fe2854432487b9d320f44565887b1b2e20a426a873d07a22b2c1058e4d1d0a2afc5678d9707a22b2c41484d50e7a082c13481e114aa2b8c03a807300e240e441589f319ce024c0488a59076a2b7c63783c7155e2acc20884529b2f3a1455f8acf09620f445658727154e0d8c6bfc8331ab3088c75d4a558bea2b1c32e88331317461c4f8495d802a034a43ec79d1b2d21ee377805f95be1d6c02dc95d157617d4563862f00be016c32b807300e201d443e898b1d162b6c69c8a0710b2211c4248eab076a2b4c5578e311afe10441d5887b17f5262e4c58a55140e33647458e1294ab262c2fa8ac7156621f44ae8abb0c5e211442c8ae31c8e0ed42fa8ac70c5e0f44565882f1ace27e44f880a7123630341a181e104162a9c4108acf044609242138348931717d45638ab310fa257455d862f07a22b2c1a8898b10b20ed419e820b14a9262e5038cd923522acc4c58a5586b62a9a43ec07300e201d481c8a5510fa0d4c559487d9ab201d4039807120720d54553887d1c61356603a807300e240e41ac8ada94ab2954724807500e601c481c85f5158e257455d862f00be016c32b807300e201d44228847105e2b8c5698eab13e632e451b885915660ed42088d77075a0eac43dc87b0a5a21a43104cd3816e0d5c19745f980b60364048808f00e217e2561c3571c2121f64c5887d0712) (ReplayFast.packedGroup 6 0x4ace03685251ebd4ac63a9877d12724abe8bc90caa55b06640c983b2a5570bac21052a98326028c07d52a791163e52952c66f17394a8e200840317e54a86105837b068906960d2869f030e042294fc2210f4e1be2937c01124dd4a762a585510da14a6e3b48dd298e70c6438e827c83cf088c4fc8c510df215a44f88c0d03ce0d341a48d1d097206146395299a2023a743135297a166174294ac815101e0b7415b87270635421e7af8939210d4a4e244850d0a8611b2925c06d248e492a73bc1fd1ced4a466468830a51f15449234d4f8b52353a872c37506024392946c5f123054a2e1038344a51313840208274a50f248c181528582b21bc289bc0cf226d43968728dc69f630dd47d8528387ce1432940c0ef014949fe0f68896a4fb173c54f80d2a4f70c3413a52798a5a1d4293bc3c7085d49c69369270a4eb25bc461527385c22052938c19d0afe0bbc937c00f002627ba936c57f033a0bbc008526b902e203c161831aa4d3243446152678f72220443b52658a5a47e2931c16f03914986009800f0022288a66accd52471165e26f859709c5497e13e827b057e0c7a92ec06d0936172292dcb7524b3211c5b84ce186f2010c4198ce1020d31ee1bc804318f5495e15f831ca4ab15bc26552538bfe481c2e65251898617a2361c051026204ac361860ea31b19d48c6524f9bca039c70888990c5e18c4316806303ea0f4a850d155214149363d18fa89bcf379c415524b81960cfa924c8090ff60b2a923c3e307c201b2922c6230c42051c921c52500d933b62168ced065949061b2835f15d548fe57a837716b9436e36890db0d8d48f66ce8f7aa47707fc37652398602424291bc1fd067948d63de8010a46701342854297852e0042918c8070d9548be1ed83d900d9309e6138348a45b0cf47118342a37b0ad48de522b851e0eaa914c35106823e1a617c0c32199016e02d8c2ea28f016c8a3516380b6458a8b3c05b22cd45d602d9174a2f7016c8bd517780b645da004c05b00112fd602d8bf4a1a7016c8694cc380b6330a7b2c05b1ec93d8602d8f609efb016c7be4f5f80b63d7a008c05b0021003e02d800e8027016c009478b80b61e2a767c05b1d9d24e602d893898bb016c62e4c6780b6319a026c05b0099013e02d804e98c3016c630406d80b601b2615c05b1855489e19683310db6057c29f88c2a44b07d436c82b50659488e02d8073001e004c008803f0e1d488602d86470c8a01b290fc16f137548761628214a4370da48615219858e0d0a816c05b002640b2752c05b0d0a1a1c75252178bea307290ac05b0416438c376855322e9484e6358dbaa4231b2c367854d0b5945e602d9178a1370b24163834491f716ec34f902b02b203fc0d880bb11c623ea3f5c69d20ee426a0d4c7eb035140be02d8013205d483e1058340a41b027c07a4979833a25e24a3c4af0b0a1382156c355044607cc36d89b9138631ac606891d126e1be437d8349069a286c124832d066215a40c282ad084e057c46c8946a417005c00a84a300d60852904c5cd0ba217ec24f520780b61924325806ca3cb196434291e517c938364328e0d0df147963cc91e519ed48163228626a4072814900c84513dd47fe5d691fd908a2eaa8fdcbdd108a2f7a8fcc7570ea20ba414e508d85fe42328fbc05b0022003c0098960a3eb21c43a851e387e247261af8e56a38f0b9c14e51c582ea0cfa8dfc05b0932407c37486ed153e1554163806ca353206c833d067166546464e689050cba35aa20fc389110e107a8c7c57508d614ba294c0190a520a7a8c6c05b0a4a01b4321918b8282188a8c3cc1d113602bc09c88d2a2ff07fc7b151098ebe2caa876c47f09b9432e0a383b0a1730a4c3a94a638e66298a833c845166141363ce8464a05331dc72b4fff8446089c0fb4feb87920bfc2164fdb93fa22c44f98cb90796472442c458d8b1a11f426e4fc7917e453446c4f95838e1b3a77cc04b0c253aee39988189d4f105420990389d3306640524e97a3c63a5602d826d00993a2e1c68c1e9d1315b481f4e8790223a1615b831a9d07016c35a81c51272205273bc22f04f539b616283aa9cc3016c2968525028e053c0368c2f00f139763d18e369cab016c39785a90c0e4564363838b071201342b285111c9b119c6ad4e4988fe347a723c5470a6138e61a98dbe9c632d1c5a08b0116862ab453786529c4f2d040f98b009c272c6c58c83bb1f2937ee0cc841a9beb18a4310816b02a137ce03386569be32d1c3b48b409bbb2c6c5738b191af30d747f54d7788fe3982683c05b001e42e251acb81165228d45d84cf3965a44245944ca983062e7a64ecc330c5218840b58c7f8a9a195a619c56d0a8616ba571c3e70c5218840b58adf8aa2195a031c0b706d2018a56dc1cd039e05b4025813095af05cc1f64ad3896211fc2c88acfa0ce35aa489c0e7016e0d5c620893b1282325c66f89050b7618ac4894acb98663102563c05b0022004c0078a049577134c55bc50f0a22152c2514ab3908e2efa553c1e1199d2a8e1e387691d4d2a26025827e94c7012c13e4a4b85da01ce02d8072946b2bcc8138b5a8eef0cac3bb497b86ba471a3e7c76721791f3602d816700d919463e680810f9d193632680690ca11dde010877689b3008c26c48ef804628d241ec35b1079119601b84648a37146c7ff489986ae)) (q (ReplayFast.packedGroup 6 0xf9c99d801105de1d4499f5343911620529a0c82d17c54cfe7ae8b4b109e2f5a99ec019093a01a42a29339a6724cee0ce81950c494ce600a81510c4d4cde79f92fc888f059c0a842a180fe111c04082a108454bf68028b4aa4272e745e88cf916ed0a8697e8447010201fc00a868517fe1884880851d02a2019c0b3816902ca0a84909933589fa1732992cbc5264a2f72999c6d716814c966d98bd6a427006424f86e52426208440d93250e794cc679989c5938a3afa997cb2916422cac7998b1ca64b077c435825f04b6117420d52fd888e006497e86e5264a1474295906f093a1c54396872526514cb6098813302da0362995cbb116862d6c594905515e53fee5a38b5f165a2ed47fd8af6a6533d74993cbe117ba2f5c58a91b5179d4c96223808100fe2ff42114e039c062e72991cd6b17294bf6223808100fe006400a84a307ce01a40a8870708454bde97b8b7e8e0f1a1431244478102111c88083a70e0e1b94909c7270e224c02383c447003211bc383872f0e621c6424f854522fa2ff4310867f25d62ddc58b8bd917ca2f1c5ce8bd109623d3490989b8a5f7020403f8420a5d31b6c7a68b2b03e62c3a383c707088e11bc97492fb0aee4bf2975c84525d510f6220843d10294c861be89baa5f7111c38392e90c4214ac23792faa11f2d745d9908f15e94c7e62b8f4ea5d344040a3807f00321a145fe851d0ada127c27e85010e66208c974931790fe1b1a974c06d082207342e68e2323124124100917a8e0f111c00c87070e5e1c8c2504707888e006423793170e4a1c4424e854522fa1c1c97486590cfe19c498e9319258a2dd45cd924d17ad4c765f192ef97ca2e2c6cc8bbaa5d3111c98b80190e4a12742a287110e4e1b9404092ef0c49335e1e38cd68e0f1c9434287bd25d21c1a98bc44700320f9c250871b262d4c3e9878b32a63702049805319908a2f3a7dfcfbf17c94c5e310867f0d0a209a98ad1bb17894c3e5f18b17178e07cc8dd52d38636224440a4fbf97c62c5c5e38f530e0344d459944478102111c88083a7103a1c04372872b26011c062238701103a44041d18147074e4b4c1cc801508de4c3c33f85770ce245f498984fd0a021cd424a85cd1f7e01b2989d2c5260d48de1c19236a60f2dd49838bdca6230e0c19e530f888e1c0440e91010746051c1d392d30732006400a846f0c421474295849f00da207c27e85010e6a17347dfcfbf04024b14156cbc515322b745e78b15055a2cc2986cbe5173619745dc530b95c22a7458b8bc717a2194c59951e597be2e5c32e8bb49f7f020403f82cb064210f42218f312312034a380c44725a600648f28729093a1c042a2867f22fa3efa984c4b117293efe32c87290e263efa983cbe517362f5c5dc8bcf23223cca701cbbb16ee2e2c5e8862f1c053efe9628b7517ba2e6c5eb8fbf179d4bbe1d39300a3cb111c969801909460f9c250854b09d21c7c39a91e525dd4c1696292eca607212c5df51e5a2fa0fbc9628bdd179e2c5411191e4a60308e40ef52c5908a43c2223d2d300fe4b1437284472202126424d83a70746051c0ef806d0e0a4aac16583130e79111e969846f088e15dc338917d2601111e96292d308de1c0427e84e909f21c54977852b088e4c0697692d5105627cc64b884525eb2eec0148b8aa5df45f432885808e034ba437292d300321274383854522fa189432883a70e02077a974c6e5010200643108623104a14741d3849d259f077c3968238a58b4b4c00c91012602147430f856d093e13f496784478d8e1b2422392c4a59f4b4c88083a707464c0430f80190a3a127c0a3806d0a5611bc9778739259e07ec165831325924ba49668b30a5d34ba441552ef8e424bbc97a8bdd17c22f5c5e28b31162a1d7489a5301a5a611bc97e52e993e6338c97452ef84024bba97fcbd510962f8a97ed17d25f74bb497ad2f525d14be65eb91c117894bde3178baea5eb310c4fc882b25e721145f152f1867a0d0c1c080d4a5df1c140ef52ed97ca4bae4258bd69e0f3c1c5c552e9908a3d3a973cb91172e36cc5ca52d390364b4a972d2391162270a971c84717914b864238b94a5a74b4c37292e12202126424d83a70746051c410873d03be01b412d82caa5c34b4c372868501022084970872d0472077c1d38622a5c3006424e85450c414b7e5ee8be117362dd45e7903717ad4b765948b21165e2cb4595903716394b6e59892d9908e2caa96bc36b18214b564238bd48e0f1b9400c849d0a8a152c3128581074e133c38381dea5a74b4c1d19100a5a71a1443588210e721cdc27c92d309fa1b1c57152d3a20212541d3814700da07ec165825b03bd4b4649d89f310562be461a8b98a5974b2c59752cf83fa2b8c8808495074e051c8bd806d04de0b2a966cbdd16c62f5c5e2836b22554b2e5968b2b164e2f9c89552c997aa4b1e4238be0a58b20d444752c3828e05cc1d852bd801e004c95e92c19092258295ec013001e05d40bb92bd105e27f445889f11a4a30344f98ce7192e05ac0b8862b02ae01a4017895b129e00e4683916707de21149378821104610440498a230122257c3238643143243541a583491882304407480eb044e08a44d5902f08ca04ac2ec83810cb640e448a9008a57f313c1a452bd86a20d6419f89b6a577051c3118683256d4ae6422926ea56f49bc95ac845158d) (ReplayFast.packedGroup 6 0x18a47d2c52b27dd34c61f7846f0722106c6fd818f02662c1c9f289551a622ce45828b8516a23e9458f4d31960e4f944aa8ffb1a623e245a494011625504e4d089f712fe50461b18c10a81f502432b5389802e14b49c4540d8c8601b2a05c82b17c54e6ea01882b13e6325c42485b91711448e03c939a86db2d2459783c1170e2c4c57c8b2f016e0db4891540982ea05dc1a1532fa65e2cb2a03cbd716ea2e6c5e78f3317b9501692392a0a20b441480294039cbe2ce2a00cb611f4a2cba21fc43f08821b3a9ffc1df00f14ff65a4884f17a94da64158e5f13f22e0c5c28b81160a31449b44cd59cbe2e145be8b0515da2d441bb8cd49f2b220c7ca53c98afe004a9d9d33f05424f2430c93b3033a108c0ce93d18d0a4fba9e4d3c9266d3c661488f1900214f26150933f27924f4424585c709f2154485493fd082a104c9f8d3f10f8e4fba9fed22127eb21c49fa53fba7f62d2c5dc8b6317c22cc457d83b71d354fee4248b3f166a2ba45a48b1927f30f1c74d53f787820eec58d53f59fca47d499c861d083637ec9f9c0a500ed4fc668593efa78e2b1a995c88121612c1e7c58f3716c12b969f2895526564fa44168ae513e230346208b06a7db304458053eb979e2f846088b14a7d321245a453e790922d029f2c93d19b220b45898c3d17994f262a893c8a7c7491c19f527385de49ca21ec43d067d4f2684493c9093d4f8644390b0a7bf2b1c75293dd8026004400789eb26da26729edc8810f7a42c29ecc07f032a3a7431453d796fe397c5e14ca39382310c65189f9105616e45c353d187ce356c9e4c0172713270c3144a4d9712397c5f049c382d606540a842a185424e249e489c30dca4ce4526849326ae4f0c9e893ab24054f469e19339188e4914311807b05260e8c3a982cb0fea1bfc3e953c390e64f42526d38913864ce49e482a127864f5c0ce93ab149a12349014a4da7ae06749c4933927864e7c52653d7a7864e249e482a1239a4f366239202a78721cc9e4841908224e244e193390dca0a841f791cd188e188403d8a110a4a4e7c410906f0e5a024c816897f24030d7c6085091a2f20d0a4e1c9c3279a4d5c9e4920127864eac9c482a12122122c9015091a6ae4224526c7510afe4ad493849c3a79a4d5c9e4920127864eac1cc9389054211bc208886d10ea1a14339809117de1d449ba85252112208427e8093133a00bc4ad90d507de2b1c84889f70e5e1cd400d897f0ed2194c36b90391386460c4588a4ca1232b1c4ce83ef212217329eac84527a74c2c5ef5201a6ae4f249c482a1239a311c03c807b158e48049c493c927a349149e7c29310e21d4a9e6d3c927120a841f3933b233618849e6875110ea49c42bf801322494f361778bef00f1446688c8960a737003c8168013143219cc9cd4f1b9e36003a9dad39f276a12729e5d1cd143201ec372846f0c42188c292939f02a241bc27e84f902ca27dc364939aa7934f0c9ab842327864e249ab8bff158e4e249ab93c317fe4f1e42491f6a123004c86a800f237620ac4f989fd19c622c436b87690036205439982f312fe07cc81c918301a226ac0369091216202429e2c6210c4642249b09334a7874ce49c453c198e22cca9dfcbe3277b21145f052d197862cbc36d8ce325a14eee8dd93b996824ede4248bc4a76b01ac8fc53b385de1d429d8d299029e4e5a9d7ca4513dd4eb662393830c414eae00785772335366656390d51b3228629d4cb4910922f829d3cbe326fe20b29d2d2471c5141465b88b0f17922e548288af4a74721245a14e8197ae2f3c7408b14a7433e2488250f1a1e22f9208bc11704e91a262208688a73f1514234849ca20b2d244268be2960f4414583539da48e0d0a9cdcd9921a941462589050944b3214512539997b21d7c5ef53979ee628129cacb3b1bb22ba29c9cb53169e2d6c7998b5ea723281450c8a011b3227da9c7d00516994e364258b5ca7134cfc1509299029e4e0c9ab938926094e2e44888150e6d4e2620b8bfd270f004c9c2cf73158d4e0e74e846900f54e067138b18a6ff0d64599537d9a3e2f429bdc849168d4de623384ca8f472f5c3d18bcea6ef0e0419f537589f2152c2d5537384260b2a9b8cb7126474c8c5e4536f801e006a9b6c82b26d7315c7a653698446306a9b3cfdd1f854d965f3835316c136e66dc8be2a6c7078413a53618142111a7a7cf4f17c94ca627c854b09490a86150935700224ce4994535f8dca4d6a9a2cb59078e2c9a994d32905424d5c9a2532985424d5c00882e700ea4ca437281dea5bf3d7496f535d96ea2f5c5e78b9b206e2f729abc19d26994d3e1ac912a9e6b3cd49ab8bc4a6534ce403e93290032005494c8151088e01a499a849ea6530a8400c9329269e1b949aa935b002205340ce86251d3a149414d849d0ea61c5439287d2a6b70bac9acc29503bd4d5620b841900214d3e99482a107ce4d549a7535797ae1d745ee5355833a004420b9350a6a749044165351a2fa4c1298fcbe5263e4cf29a7d17d0c4a05349a2c011082e4c1299ecb1723b62d92994c2a1267a4d1437287150e5a1ca439293291d3a4ce4008819d267200449a6c1950c454d2e79f9347909a2d2a572cc1115c94ce617782e70ea54ca699c934724da1d449945349962e2f8c599836f162e2f446088be2a68f18940a0801100ea0b9c0ef53458542))))) (q (q (q (q (ReplayFast.packedGroup 6 0x488428084f90e6a1c7c9e783ef082e104420c8d0b039a3c6400790d51a0e2b1c048902f003626747a287690dae4b9489452dd84864b4640d930492271c8c397849e8487244c1218493091a1b941b693c927b2119c23482a10aa24c7c968864300da4c1432180170c56105c208826b002618a41d383a305962084190827110e2208c978858101f64b7406c86b90d7e04b4964935313f23144a038847170635a457a52d18cae051c9688628a63f090c150855106da244c234846727924f642499305082e2c2c00985710b4218a40b5865684870db448993c927b2119c23482a10aa2090c9eb863f091616cc39b931f26094f26234875726722fbc1d38629033a4f229ebc2a1048618ac237938d99464e345bf8b851b662e0a9c6cca327ae397c5ea8db317b54c7e20b80130d0a1f2c2c0530397ba4bfe4238bd2a5a34c14135c4170d0a004a121c91308d20db41508243244234c4150824308de0db4489846908ce18fc32385c70b82488424593d9260a005c1f784170822208c5858013039a03ec4058571104218a439d83a707460b2c0f0826b040e04b4968931523762d648cb8b269a630a4c3ab424385421544252871b06da244c234846726522c2c39984fd08de34c457186290c860e9c0368c1704853a062c0801284870e8c1d38e81254e090c4134e81a5fe209c98f940126060b8416581e10db626e46218c6b13f24e3474091db108e2c3a698c36d122611a4233932916160674982933917de1ed40094b0b882e106400986850f7a1602489c36d054215444899221161634c484794190e2e4fd2a0cc2a112262c2c2a88d31211e0db424f872127ea4882a0bcbc727f32f7c71f8be4a6bf2eec5f18b6517ca2ccc9fc8afca11f1c9c399849e9a63244c585836d1a62423c206840f282e126439e93051d424ada847cd3116160a8448992210c7e0db42a8941709321cf4412908f26be10849ecc19d27b14d7e040807d26be1a3c4598078a82f0a841b6891324422c2c6988739260a423e14986ff0ea534c61508913161648841b6908f0dca34c41ec83170596505614993049a630a84489908f0e22126431f8b0b1a622244a0a8827099b50042668420a82b02049ba9272a11f0a844898b0b2442171c1b6855108de127c38d9415081a103c1ec8317211e0e64156941705263c649b95417a5fe3efc7c4930313e6338c9744243848617a2a0ac2a10aa2127c38d84f921522c2c489863f1a6222449399401104d503e3ab852b257150062108199033a17a2847d09103c20ae410083b1029e3a6e4ce91bb13ed2c2e15089132442171c323863f1a620db42a883ef082e104420c81cd16161b9424c909128021c5c39385b31046133c8478f191a16003c04890d51a0e40e456389f700723a6a847d2c9105627e44f8908f18a230340278273265e04bc9b28ceea11f27e44f889fd18a230344589407265e4d941a5834901ba0864096839304ea0bcc423908ea803244c58584992802208439e54018542244c1b6922119aa0db41508d3112261064585849900a218fc2088647039a171c2a886e521220e4409a882325921c441f7846f1f1227e44f88d37181a41444238cd797362cc461a8afa96170a84489863f06da10443238419039a105c91085c71a6215441f7846f2152127c28084f91046500416282b91616503ca0a81fb04d2500c09a8d0b2252003c04890d520722b1c1ab81af19ae27daa0ac8210e71503e15c82c5040e503a585c7331616503e19f83b1072e4aa47a25401a1225002685c6850f8e342a585c3990e361ccc1568391026a2c1c58582931e321ecc3aa852b001e024c8178c1113ed500620c8411082e0fbca00940305263c643a987c7001e024486a8d0720722b1c4fb8e9b878e04b474d5403a5964d94966d2c91e6a4b3441691e7908e27cc8f38bbea8030e6438d8733055a0e4409a8b0b19ab0a4c3d9875296172c1c96a882b13e6338c9748bbd18222c2a489c2a11a620db46ad8d5d09d21c54392891319a94fd698293cfa6720a4c3a987570a561f4a66ac46f19aa4ce47d293cf0a561d5c9f2c3a70c514f3e99c88270bd24da60cc8d069e0f4af45634cd58c564bfc72f8f0692270a846ad8d5d0e4a1cb438a85010dca34c41b6855108de208c9b489130c864f3c03649138822244ca0783910832104420b862b07de195c0a381710c524624295800f19aa40b29b4c62b08de4c9c9b492d4a767397c50c50ef908e2d727d2c6190ea215fc3e94d318b8243ba1b6d337267e0a84489881b06d9244e30c88750ea10db699f93b30dca0a842a8862b08de208c9c48d310c8618fc6ae90ef0a0213e438a872d00da4ce41f78fa5122606640c78415072204cc58393eb06da3a9e424940292274ce41f7841b1e32220c7ca91f50a563a9c930800f2252244c50c4fa59f4a106c923843f06793e960c7886b0d9d34c6150933f27124ecc99c8d310932171c2e0922127ca20849fa93fb082a3e948fa53fb87de106c6fd93fb031e04b4139812ea7eb4cfc99c83ef0e7a01443d987510ea614ac15b9375102a22049fd83911bf604c274dce9b22514f96150933f271234c491085c7276612642a8882127ca1cf4a0293f4a7cb4ecc99f86e50f661d4c7fdc2bb068534c699f93b30dca0a842a88d5d21de140438a872d0e4a503c99c85510c5634c420a865702d6) (ReplayFast.packedGroup 6 0x323a9dacc31267e2ffc9ba80230dca1ecca1d8753276a188c4348815252a0c5c188829ca76b1ecc3a9943b28f251ec7b249e982d227a2138c387025609c42294d5989623562785c391025530c6618867300464f2c99f4d99a05a00446cc4c318046090c237882310424cfc5ff946b276a13f4280872d092e392c9e5865910d221bc30f943b0ea6448c007944b05ba01b4a3a8c13014a03747ac81c123120d446188be11e162e6a618c0dd0cb251c45db8b99170e00a461885da982705cc6095471905627c4606865901ba51c45c08e45160951c641589f11a4a51c2a3ec0c527394f2e5ff93b5092e188c9e5886728761d4ca3c806d28f7512ca0e547980ce051403c829ca8ef3e5c5625475a80251d4874cb4916262f345ed90e916c151d6a3794730c5e3a9aa39c849167d51c62ed8071171d51be4248b38a8db2e3c3178b78a7972ffc12188770f92003c00893cb158d392e7258620a76b4e7c9da9333002151ae39287b328764ed2891c68522462812a34c45508b20e1c76e54679d3a51043428876a8cb46ec36b876d24d349a40fb54639a86058472f5461845203a4232545f9bb22bf262acd4d06be3152a2ec09f0075516e1f88b50a7772d4c6ec8aeaa5fb18bc5d84a8786f60d02011ca8700464bf49dd5451a6661494a1d8753051a3d02999c75105d21d5a97ed4190ce65094310862309fa13e41f386c903164f12011ca8708de008c97e532597ce20b27a8c28d28b201e2011c023275132866a58e3e80472a1c99f8ca1264a1cdc01184e909f2342c7a8868708de5144910861928ae4ccc56354578f923e0aa28ca87267e3284992873709fa13a427c8d0b00461a1c7a8849508de1734a28806d28ae34f2a2cc22d03bd515e2378ce3289638faa2acc6f164d514e6378b2c9c7f003c71f5451818e20ac4f98ce31c7e513e3e4944da87601e271fcac70022267471f801a9ea3356c25183e700d201ac3138f51002a47e29f8cb891662365457d4023950e008c9ddc46f25fb4efc99992fca74307ec0ef48ab9e8a04c41c381cc84b701f43e94023950e4cfc65093250e6e2b8c24a84f909d21404237882304b618ac2e392212752512c9f8817b00461e4c45593a1178a296c56e8b9b179e2cc46bd8359237627e466381e103da314410c82290dee119404b80770522077a9d0d3a9266720ac4f98ce3266522ae103834306824e741da835107024d4c4f98cb922062d2c5b18bb911562bea881d3a110b1008e0bd93a9054a1d4c7f2942705760ae415b823b00ee02941a18275012e03740768351105a4eec4f989f10046338c6738c0d1a4a4ccc5a58bc515322b745ee8b9b179e2ee45988afb0dae431c0f683bf0ed6119445f910311b1512e3e4828d0ea550e60a5807684b74cfc311862119424c94543873709fa2b8c24a8501048611bc2e693c528721f34050818b03261e4c3a7807703f6219c0ef821904be096c099845b275220ac92089f319c64ccca24ccc7179d4cce99993a1909237c2999c84926654c963908ea1264a422424f94250ea2481403487c5032e5072650d33f150e11bc39c93252892171c91088210e724e8437f875305763282a24d33f150e1cfc39c84fd264a209424a846f289220849d085cd0192034437f8f431fca01b2a24d33f150e1cfc39c84fd264a12542e686ff28714e869d092fd200a27cc6f88b412702338c36f53259d42356c25183e700d61d5c827829723f14bde79a846f07ce188433992c9271a20ac4f98ce3264a1b5c97b5447840e0cf2a22c88f0d9a062c0e45443867e09a41a154418af23a72a1fcdd915f550f61fd8b34950f2a1c99b543b852e1d4aa1ac2910ead50ce827852500fa509c311819b0cea0294a1a92d2a84f05040a5943500d94cae1118cc69e9f4fdc5634f4180da0a7406380789d0b18847a7862695cb422439d87b10ea12a1e99f87b31d0a15446ad9221093e13e4995933f1d0a154441087b31ab6423ca008a83267e1544854849f09f2342c121882110461ecc6ad92211fca423ca0c85c708de21dc7a087530c3a0a3415c82bb06864fdc03b80a501ba03b45438b0715ca2d241f88b60a7ef003c81791f7205a40e44ce93f71fa13a1699f87b304862ffca1984f91d0a220443b90b1102a1a1c188875300220a72543cf871f1227cc4f88ce319ce3034a13834b07e22d645818a8716353a16a19873309f213f499f87b30ea21d4c29283e70b9a50e4434881505ba3a12a1cc623278a1f3405094359fca01da4b0c9a1142225fc4b089f706be50d2a1bd361068550d61f88c10a8672084a1286590d024ea4a18c82b13e23494a158849285f2cdca16cb3b1ad62d0aa15cb9b179e35ac5ba4f4f832e4d82353c13515021a9c0984c7997c63d3c57e8c4306ca31e2a14c4fd09f21b1aa13cb4127021b6aa12d089093e154431043f596960fd45b1542383e62cc2a10c3111029507e342868727bd50760078150a837491c9908edd08b1506631f8d5aa8032d2c5f08b1516c60d8c1f893eaa7eb2f0c5bf92f71cbd4f5e5c1807117654c7e5ba8bcf17c22e6c25892411d794b961f88b589bbb377459252dd8cb218a21b6c37f067d090e1b6824327924b72150c6710b01090e121836d0542154448992dd25ca1b94389906f2442206c9e752e5a5ba0a842a8824312260db423790a90946127c31f86470b8e)) (q (ReplayFast.packedGroup 6 0x8b418783ab066e09d2a5bc5cd296a034427c8495262e45e40369415075552d6a5880c901a21cdc24a917900da0eac149828f240619cc9d654b18192034424d917900da328e1d58293051e4e5a18fc02304860c7c2a88d5b1aba45e438a87290e4a0eb40a794b4863f090c01194b1194613f42508615063e1c4c30794cd299e3a843a887c129950c7e01182432962328c27e8615063e20e430746158bc6188218fcca309fa12843728023048652c48cd831f1082182c75c431f8486008ca588ca309fa128424e80690dca01ac237831f0c2a530c9824615a99a466c8be94c500f6532a18fd4a30c2a466c8e7873d0702445c0538123063e52daa69d03713d50c7e8be9333007a0c7c13a4ca38046090ca5894d3194553663178b82a9ab2acc5e254d3a336206ca685391908a2f12994c01104660a5437f82f09947008c12194b1233611bca69939122fa328c9824d9980224d647b182df1029328e6cc8243004652c4237919b29a653549c8932917fa30c43108ca303c25362651d3f50db646ec6518b8717c218bc5db54d980221efc9ac82df29af21a440a53f5a7ea2f12a6acd990046090ca58919b08de32848be92f7260932864fb807900f601dc650536d93d64db450254d38046090ca58919b298653469a89202a99b053433a8624a98719cc3104d998046090ca58919b1b321c8c389881b29853666011824329623664a6694cf90424c12a66c6ff0ea14d669ac8010a9974ccc95b54c9829a531e00893849b331b9401182432962466c6cc8725093a01a48e794c7260a466c8be9202a39f0f5c86791cea98f30c4392849d0a961b94011919b08de1884437868510d2448c40a929500220b7c0ef53178ce64c5aa62c7b32565366601182432962466c6cc94c3a60a53068be807b297152fe33894bda60a52e63a893330fa5366601182432962466ca5a849d00d2152c2378823099e52e46cc94bba59220ac4f989f9192e34dca52884729653666685933322fa01dc6cc54b9848652c48cd873d0dca4bc4778846f0ce61894364814d074a07243ab9117014e52dea5b884717c2350c5c454b797aa350c5c154b58dca1cb424b917921220eac1d687cd05260a3c4fb897f13d626848da801aa96315141f391790dca0eac1d69091029e1f34149828f27053d1e0408f46a9073a142e6547f979e2f7458a8b630f3238daa36c83b28da0b1419f50eba1d62f92a36c83b0681513e6e58afe8047008c99b52fd9d0a4a6474e807f26c138ce99980271c6543ae5a68bd121d62f7a011c81b004542064248e319c622c622b8d46d17350a8e5ee862f1769090697e8bce822f0d0c19e838501a9008e99b8821266e4ea41218117004652c49cd8499104648842e385510dca11bc8408727105609044fc8c5109be1e4c15194b728d50a8e18b888108b21154165939d054606ec1ca44df910242c443b857126e90a8e3df87b30f7a00441514241a80220ac4fc8c511a6e52dc1a18849166e2c045a18b19166a2cec25891970482137a840c243022e008ca58939b0932208c2e3855108de1cf431594b5280a20ac4f989f9197234dc62894b326f642046d1947f0782520a840d44f10b21f644248b371686420459d54b78576513c3c987531eb952d644a882b13f234dc628933f296652d44378a82a96b21dc3c9944ea9672f3c5cd8bdd1772398c5ba539b88de4ea4315939aa963045c9d4863f0c5611bc9cd54af80ee4fbaa56c8491602457c5a154ab86c612c46bf54a99016116aa53c5ff230505760ae8432a94b2f5c5d9802917054f5e9eb8bd6a94719bc3104e4fa48e393aa50c0a70685028e051803aa2134424596549f96962cfc3178b38a93b066c0c986248d5f1abc356949ba52a1d4aa4cc84d108a2d2a09ec13d04de1162013c52b004d525e18482caa92b0a5c9ff401d8a560072a49cb3306d62d92a48c2c107d5523e59c88491711523634a87e4822f045c99b548b9e921882a44c52b0ce218829ffc75314964ffc3e9548796a22d8c0148b56a6132f245b88fad26121372a42c6230c4e1a1474e44ab813212bc2558c4ea9072cdc59f8e631685520684f86f918ee08a4037547f963a2c947318b28a8f7013c1c98274a8eb2e4c6ec8af29ef33de45ca54718fca0abc3f0546b979e51465cd8d1916e93cb60a0806c9b47212459d4117822e1a1c0118c311e5a208403e807f0dca11bc8b686230a8a062c0a5942700ee1e4c3a7882310ce077c98082190e5a16b43668da3105651444fc8bdd17722f3c5cd8b751a6e398a6d1cb73176e2f345cc8bdb0b2212c46d186fca8a320ac4fc8c5110922cdc5a18b3b09621bf2a27c849166e2d0c9dacd1916753cb6343807f1d3a1882618c68700fe45b431185451d3a1ecca134117804630c424d81170ce6188c99f8bff289e321e007814504e3512c03641198f6621da08bc0231862126424d86e504864cfc5ff93b51042208c725873d023209c400787c928965144186875300da17347968145022d09c612180230dca30c424c933f276a208c72588210e7a04645ff846f01f609c4311886f2876287600d8a01144627dc4ee89a1105616442588c8684e34d840a885cd02d20594138861682332ffc44a944f001e1f24a2594510ea621dc0ee85cd143a187c08bc6170232045c052544fa89e4fba640cc8114554f2e4158c8f8962) (ReplayFast.packedGroup 6 0x1c94a0794210a8a187c9cf86152842187c1d986af0526066c03b806d02e60292357d4210c3e009c1d9829305321d3c03693ab07b64aec0b98f430d5e1732a10c627074a1d5aa07c02700461ecc339875326ea0a4c959886907b6526a9ffc6e5191630c41258023048611bc39e84fd09f2126424b8027224652e430f8615004e0ecc149829900da0f6c95d816f02e6223c3688f430d1e4ec60cd80a4a2471a1c64793b12245323e343814f185a4eaa645cc310496008c18f824308de188431192450a8a14ac1498c8f281e423c1d58293029a311c1ec82c527fe05348b8902d17ce322c71f540f991e0c7c6188023248a0a4c311814d0c4214ac121846f0756311c1ec82c523724ec67be8f63002146e64fb89b7133a25fc84a81f32371323e18f8c3100464914149824b04861b949d887270e5a0eac310852b0c46053492282930ea6292c3c98c4707b23d449d093ff142240b4049903913ba208c1b5882d191e288a9d8c023186249141498243075630c401186210a56188c0a6924505261d4c52586e5063e311c125846f07b24ca450889f7136e28144bf8367276212643928a1927fe01c4433942914014ec603c87530e7a1ecca0753518636205298dc22d05e14b2e7638d99a0f2314a618d305263636640118243290a05349658c310e6642245fe80110f7e0a54116830f05e130c6965802326363664125831f04861cec27c8c31290a051c237941f0f7e0a541d58e6d07da4b3618594d69cdb1efc44094209863008c12193d7051e39b461852cb80464c6c6cc824b063e090c39c87370a0252140a693510d0a004414a83ab045a051c23792f7092a01b40fd830707b209d41a892cd25954d4623793d7051e0eac1ec9402a637008c9d68fcb233627ac9a880231b324eb47e5919b00f211bca0f502196562e0c6818af49b33092c37293b120421c9c9828c31804630c498d86850ce621a49ba8d98a63718849eb8e9d051e4c6a810d02126094f5e31086230a8a051c036502180464ec4372824b063e090c2379485029a408431086850ce64d64008822d0e7a126420492c9264e48a442393d6a04352140a3882303a61b94369846f0a8a3a7403680810ab20a94147932926020eac10c823d0e5a0ed41ec92c917ce20b44fc89f11a6e3144606932f069a2964019834903f20614484902111b20fdc16d86f916b54ec69d88022a7e705341d9424ba99e008c121824b0dfe3df2125d4cf0046092c4108ea10486508ca5885450c3e0eb41d982bb00da05cc95b819b27e552c68cd9202a847008c41093cca83746ec36b876324554db65ea8bbf16563f445874233a6b208cc0085351909627ba994c28f03bd4b864228bdca5a72f4458b8b77173a2d9441e8afc9a2352cc688940684ab0954178522ba8462c528e5cbc5162a445e89a8b309a6734cc51c4f6591163c32766d2e117350a8e1518b849947211c5b88bc91a322e5263cd4d300352a1e03683d9245526ae5e98b5d23962c3a30ac29b07650c7e0118243063e18542a885c724421cfe8bc8ecd2121185630a8839063e17340648a870046185439f82431356509440d881f1e861854011831f0e7e090c2e689ab2112206c9a84ae59a4a211c9b849ab8192034440d89aa950f0c7c30a85fd214e032406882431036008c39f89ab211253424d5c49522f201b491592028e7f1b9424d883b22f51856011831f08de31e427e85c51946422424f9425233601ac2a58ae513562a1c9cb904f0c2a208430b86ff0d1e020474d873f03fa445a39fd2d30e7d3a6e1eb9320950f413c75088210c2a1a3a4d5c6590e7626ac54381e103fa3a6a543c73b222e185c3409304935745f44fb899d140a280441591bb13e607846718a87222e1b5c50889ab10a237da572c31f18f213f401185c51946509432c9089209e466ca5385eb0ce23d94994871d15ca19cc98253298e7e52dc4fb89ab1bb6288a7b2c31f004631e427e85c5194617aca53908923365094a6193510cb25372651c6e50936424263cc31f0b9a034463c82430046328c7b280c926525094844904f26da01ec41288210d1d4db68be94cea65311bc24a917900da0eac1d6828f05260a2c0a689f7140a01ec9ee4f6581a21b9424d87110e2e20848bd917900da388c44683ab075a0adca0d4ca398f20c7c2e680c901a2460c011824308de328c7b28545092a413c3108659265227dc03c8a0500f626ac95c89a100f601e44ee882329b64982994c023063e11bc12191830b9a03440648c7919463d942a28495009e1cec8279329299645f45fe93049ecb45e403683ab051e0a4c4fb936d1339328e99486e509363d948bc8ca2a65311bc9948737092a32848bc922b00d94ca63728499093645ec8bc806d06a20eac149828f13ee27745028a011342006c4f585910f2a1d7c8734c79863e173406480d1014e460c0118243296252d463c871b0e3a422424f9425209e528c2a5932913ee27744d5897f1446039c67053298ce24ca400888090622436a63cc24300460c7ca5a85cd2962032463c90890e7e509482786730ce2480ca5bc1fd045e4d6263cc5cd29620324068918308de12548bc806d07560a4c14789eb275a19cc4258c78a96b1734a5880c9230652d4a5b90890e76013ca12904f2946196433894cb29bb27dc4ee89ab1342288ca6dc0e71d8d532e0fe8011052a))) (q (q (ReplayFast.packedGroup 6 0x154438f831f189a008c23490512936005c314816b1919467622b82c108b542d641c8835242142a60b58628880b101487e4f0b80a23c2a847d0b500d93a9e7538a4ca0a33134119831f27353136626881b063e08cc2a8824308de41448478657028e459a847c64329a601b2828c62b149a211c50e4f9ba2f2045a626c2330aa2090c7cd806d028e31327cdc24329ae08ca7bbd02d00224eca740d46900d928765ea8e5f1705137e2d082a0863f0c7c40d871f0466137c3238a1d0046005c2348629191b054403f94bc943b08cc12194148a030b0417844dfa60a0c7c391872f211208cca659220863f08cc9108551048611bc26f85010e6e122c011831f191a43cc0a78ca1051e0eac91794028a0352fc2808a1d267e34463d98bee943b090c38f94bf0466154426f90a90a0211a4688922109161cec18a85c1104618a4954863f0b8e34c40a68e8100261efc1458a1d05e20f7410c825f04c24b24098882b17ce4c7c4f88c0d108e0d347bb8b949a231ef443b88070b011406a5f8243046617042a884df104618fc91085c70c8e11bc011831f093e423c1cc91670a0213e4156814f0c3a05349548d311a2207340968b0723720a3c1d583b5058a4b249b681df04324672688ce6d27b64f7481644dfa97e08cc31f8551048611bc24c84931046008c26f8c8d1a224b2441589f91a6e4c22646d2211a6218748b344df8466124c18f84990c7e090ca5f85c11046008c37292210b8e191c2a8846f0e4e459c02892a9029e18740a68d3109be07340968c8d051e077c10c8f9b1f124b227cdc9f91a6e3144828884717362dd467c8bce991b25fc51189dd13ee26844db8d591f35137e26f94b5091e1e4c3de828f0126498481689dd1a3232347c454d9845a4e82a6bd30529a752ec69854699a624c12740c315245e51a41d588070fe20a2c74054d1807e00ec2f454bf84664884a5f930508d2532e6989336a97f08cc12194bea98748bc1498efb042652d2a5fc023282b505498292210eae52ee30e90f2a96b0c5c91782caa82b5054910549b8e461cbc252537585761d5a38fd49b103e1c7a989d37b17b9244e91783ae8e3f1c7c40d949a8e3f244ca4d82330aa252d49ba8f472626129438f8fa526094c4ea4d881d26ea08cc91094bb0916244c7a494bf262552ee119861b048652eaa5fc2330c322fbc3aa829300454dd6a5a82330c3250649ba9436a96b244ca4d82330c321c4ca5a8f490ea24c12a5dd0f3004552d6a4d8713122608cc30c94be9227526c40d93050466526c39185510e5e12949108913296a305aa5bc12d072d526ea4d933f0466186c2a8824322cd526ea4d82330c3211bc00e9333286e004ca5b86870c564c744228a4ca96f526c1198619266600740098687182e4884a5ac293266d52ae14783b2a93708cc12180230aa2525e30d9166a92b035453e54378ce219d400953099842211c9845393a7262d72a19d4d91765508e1eb837f22454b46422947ea2470eac16e8454891f48bc891806c8467123c11984690a8a4b429bad3332609123e1198469091e1882991ce7d286d4bde5b88b0f18f62bd2918d2310d914b96165924910161b32966d2e51681123e119848f08d2151499f52bb861a114c12f82f0891f08cc23485450c4e051c82792bb0d0a1a04339801326ea4c8c24792f70916208439b448f846611a431381470a8a4aec3408673209e1a1400993751042123a8cec82b13e627c46718c0d28362e446d28af0891f4c8c32c846f091e4b34244919d17c24fd6415936b93e23494a15519da7ea4dac5ea8b73170e46745db536b90564dac64552cd8f7e4b34036448fa6461efc245848f0e7601b418394d6a64711bc2468493092201b4991882129754c8e3df92cca57708cc2348545260946461ec91238516525a645cb7118124c8a50ec28b04aa0b2a357c35f06c62c0a2a2d04f004e4ccc009424ba3223462119c24b10364c1412580230d5e287462386210c4649140a682c510361514489852b0046480c1199494943b1abc125881b0486008ca1194b1143a090c011831f0a8a187c1f39089245e13f42e68c3182e643ea50ec2430046092c18f872928424e7c2a2861f076648bc149883921f605cc66146af8046090c357924505260eaa357c24b1036090c0118efb2935092e61880230486322c357824b143a11bca10854528464ec46478ca0943b1abc1258243004630c4645942308de28748cd8ca0943b090c01192bb1915092e12180231862322ca118a1d0496423c2a2919b0c4e0e943aa87b32405092e50e8243004630c464594230d5e092c18f873b09f2448aa11d17d0c3e1852891c46f2842151489187b3191e1d4c8dc829307b601b2891d4210c3e0ecc14982990e9e01b41ed8173237250cc9d54a1d9862008c1218efb191630c4011824329361ecc95d87508d5f322c618824b0046090c23786e5004e1abc393872d224650842a294210c3e185450e93b1a842187c30a83b305260a64036817324064ec49d55123a9564ffc50ec6810ce6323c50e46af8dca322c618824b0046090c35791230e4a508ca55c29b1e2e077aa11c0272846526e95d94b0a8471ecc3438681191e50ec51189f71342503e4bf94ab13b9448e61886af004e1b94645824b0046090c237873d0932448c9ffd4b92577187c1d646af991630c4011824327fe) (ReplayFast.packedGroup 6 0x28dc9228659252e2e2c3178d6b254a3082a7bcd6b173953d63ad8be729e220b44f88a0f29e73a3c32c92449d1f47ec4228bcf1d1e2d8aa78c82d13e632e4315940d1b2e52fe5f28b65146e2cca6cbc845179e2dd45ee8bb90f32365a91ad2350c49511630d93ff8bc617229a8c3d925af0af41d55235911e1b1c3049444a1771b943bd9304a05b115422c81c107293b1606583969d4718bc5dd4d59a442188a19ac33516e92d9e64594f3105528d620c8417001e2c2a383c14707d9166e4158c8b146a52fc42394f0866b2d9c3178b6a846f0cd439287270dca008c377859b040a08dc20b841108321c1c630d3ab188d1c1e7408c60846f008c377859b040a083419a87250dca1c1c8bc83d71ab2201c2ab823710d2188a11bd1790a3a0f5c102814f029a0e9411b4d598dca35641d98ec50a86189a6acc14f029a0e9474082378e4a1c9c11b8c610f7e01e41788521101642ea630c013012640b4817809113ba208c5f58d5914451c1e88283ab029e051c14f8e8100da01e4290846d104613422cdc0230dde0cd439386e514d23a8c107859b0e0e2204382814710d60eca383c20f002a29a4630841708220e8c585831b0e0e1ef42b6881498c307641d98147029a1c148dc80110d0a31828dcc7bf06220bc22cdd3510b353a8e3938a690dca0b1410191b31d020eac585c3ef082e10645854e81a5ae2ff2585c093205a504481746c380220a7a19ac7250e4e1b9401186ef03c22c2c4409235041a081491093ff06760cd48dc886b0766208c95486c31d022f345898b7316c23a8c41e8af89d0320ac74094f3908e52fc5e794f196ea12c45cd4e819d022f22a5fc9f918a2211c5e78dbb162946e61d2886923714ffe882814f0c3a208c43583ab053e020403c84d108d948d6440887f0e4e29a491a92211e4e4d4643583aaa46b1c9c162886b143d2c2e58592c898c31ef443b4b0b80461bbc39386e5246a0834102935122f20f5c2a685471d8a20ac4fc8c5127fe105c20c831b102a1e4c63087bd1616024c0078dcb12fd4ffe39383b3029e186c0a688770f261efc3de902f1b96024a9a8d105028e186c036854d27fe105c208887126a14ffe1d588770f7e0a7a91ac7270dca29a49ff94bf041e48842cd81771e4e01b4208854d076639b430d814d246a21da2cdc3b10756051c20b841126aa01b418d87bd0b362052a5fc72714d21b9415f82c5040637cc8d98a1f07de105c20c941300261ef429388150ade3e729ffc72714d2503415f82c523663e1c1d583ef082e1064664902f1822024a9d8c7270fe229a43a952b587660bc40a680108dcb008c372930529e24ffc95a94ef13de52fc00e93b12672067493753ffa7fe00749d89339033a51a2a78d17d053653b4292852b0ea6080c03687d3028e4ce430a53ffa9de52fc4fb52b5a60a1b94a78801d27624ce40ce92b4a7630074a5c852d0c3214949d893fea9e34c143728023105627e462891fb108a2f3c3cc86f9043253bca5f94c1140a1494295829b03be080c3a9924500da1f4c99c90c8a97f053ca718c470c524f3c99c85250a5601b4a5f800ea9df14b423687510afa52e2a76d17d0536077c295875305da1f4aa75d2210ba153a625f846ca9cf188c31081470a4201b2a72cbd71c562f72a71c14f188e43cc1d68629244250340bb94e18a8e195aa6fd2211f3317447cc85c8a9bb503463d4bf997f201eaa6bc3d91e2e4ca2a69c6c7089e1b2263dc6cd0a061b2a51aca35179d1b9601187270e4a4c14a0a94bb18f649bc5e88be316ee1b9432c8683173a262e4c5882a8dcb5054a5d926f029a1b94377820d040a188c31485250a5a01b48b394bf13dd1b96a0a94bb24de0534a6986150dc9534e1f793488dcb1bbc53486e5041d31ee63d930529a61a0c413524b86fa492a63dd30529765054393802318f651a40a694d70dde083410286230c52463491085250a5a459c32b89f7297f0664a5f54d7a82a52eca3486ef029a29a43ab94d70a4a491453494d700da536e0bb83b0a9af0b141d85469801e40b263dd3050e4a1c9c01194690dde0784106820518f6209aa69d4bb282a4ad263dd4bb282a49144228bcf162a2dd4563814d044618a463d85250a5a2bec036807701e252fe0ba80a4a8d351a498254bda81a4912a5dc7b722915036320940ca8d34c6441589f1181a1c9c0119468a93721145ba5469a82a1bbc7c381e114d221143a98b1516621edc1118a59158e0d241da814d07de0ebaa0ac52b0f6a1d42a01c63f0b914f6e1bc8afaa76717242e880cf0c2d4e6e00a814f188e03248dc8645041a424298fc64521214c268799220a5ef0b1491048d783ca087446b52d78a4e01ea94ac527002537ce0358df2a42319745004ec59d8a4a528dcc6290a8e45e4882c3ad07620b9c14f5051a16201b2740cb0f04464bda38fcbcf162a2f845b192d716611c1616283ec8dcb0b141d74023863e207418f88210045090e009814d0c5108ce5bb8bbb20ca2f7a011d3370466090c01192212976008c11994692441008e01182330aa21c7c315846f07ce2b8c526864300da34c496240238466090c74092210926008ca5d82331d020c7c249802324421b9438f86291a62053c3829329272d3a0618f87150e3e08cc2a8862b08de4e7c314816b1d024412646c7bf10ed31365b083c7165d0c7e828881b0466)) (q (ReplayFast.packedGroup 6 0x31443338163166248ac2fa4163962a2d8c8ed89fd116227ec4da837515ba2a6452d832507ea53c457d8df7035e412c21781631d0542ae011813d28061cea42ec13d0e764c141268e1510ba4c6270ac77d0a4a169424a86450aad2176982824d0cb221743bf92211ab21f346a58fe10ba1217609e873b260a093432c8e1500464d2c422885d162a38dc5b190ab0f6a1edc563840f029a548ca618d58a15748bc32c90ab2282491418b82931fca4dca8a0d22f228148c6044808b0861111e31191cd29fa1744a138446a42310c48bc83ef2a4d42ae32c917922824734623924520ea3f9490890aaa283488414983ff0ea938562fd863f195a45049189489239a1fec3f8888b02ca062c0119503039250ec2e580c3007d093612693188ef3003c81745f5a26a0dd48ed89f319c6339c19685f50db60f1429f8fc28ccb156c37b43ff8c3a0ec2157c5250b4a155a126c13d27221994157824d07fe3854a3b43ff9dd60ffc126813d260a1cec9a58845184a20ac5b189f319c6325c7f08f9106c627e462889f319ce338c54c8a5b0e8213543eb87791e021df429285a50aae18ac72f922788f2079c6dd477994b62cc49158e1f244a1de2780d52307de304242fc0a106850ffe12682af027a4c1439d91db13e627ec67189b51fc251dc77591db13f231443338ff713e6338c68089fb136a325c1ba84250e8213543eb8845184a489c598910f1f223a0c1ff885f07ea1bdc3be85250b4a155c315869d0ab63c02741c9f1141e21344fe88b110ca543c3d483d4849b0d8c982813d0e7616a4a89824d0cea19c4a8c950d1d05414649c9050aa47491ca928bfa9d074d2c4228b63158e222c91787b7062210347418458aa33211456e550d8fae3bac212882d13f231447fb89f319c634043a09518849b04f441689f912364c1439d824d2a4620b44fc8c510b52544c422950d16c554a68bc9527875a54961d581472a09548e775882d084a27e46288ff713e6338c68085a92a261d043eb9519908a489c59883f51821477e4fd89b513e6338c0d791df0d4a545e29b86d6855f0abc98c55138efa008c55442af855e19964228b14855f20ac3329519027a1cec1b182ae93a7165435242af93f227cc671891b09aa211456e8b891772274c52181f1055e44724e9c9f918a2199c7fb89f319c6340464b865d0cc2198c8089513119d1996415813d0e7616a4a8c8659260a27cc4fc8ce3123631447f089d31552545c42286672a1a2d8c1fa83750cc954366e6951c8ccf08843d586f887eb0fbc1fa917907563bec1d6829304221f341a1466593f231447fb89f319c634044fe88b1192e1964a87950d173619945c48b9b2a42199c8a988ccaa1f27f445889f319c6543aa90cb8909022934a8fc5410dad545e2d4824d06ea0de4558951715410936045808704460932a8ec5a91116546c3bf90b0aa3701b40e294dcaa0b0a4c03650ab85263f9460b8a2295531df429286410aad274e4fc8c511fee27cc6718d011236339c32c87410fae2aa44228b31171248ac1b790ab244e44d450d86db0f261ea45b1853f2a0a274c3338b9a9fef00dc01a86fa95532aa41b78ff6aa3304f49c855178c124a9aa8ac5250aad54362f9950caa2725bc10e5505911616a42f995050d8e1dfca0654038bf6500a7f0c46f1c320c7a1eacc1d07aa3f845f955118572193aa87d1bd148554364f88c0d13f2314411186fb069e129c06e85e8a023198c808421d800a087425c86faa6cf12043b986d693ab06b4352477986de1de44ea88c701720cc2855c1f306de20b44f98ce30db611e44fc8c5119ce44d484592252155489e0f9836f105a27cc67186db226a14fc4fc8c511236286c4fe88b119ce489c3d489d307fe46f49b349d386de23644e992250ef1489e0f9836f105a27cc67186db08f227e46288ce7226a422c2fa90aba44e42ac198550b831654260b281c8aa0f18fc8a05505911616a42f9866f216250343635503995a16a42fd863f228248c43fd818b02ca008c0e4850b0236172a2f5c5eb0b91540625f803ea9ff148403c54fd81921742a7dcdcb160153e633a8622a17721245a6413d827a42ec9c754f58cde17cc2f452438eb61dc43b786ef183a07fc1048157248647e2a79c62902d62fd2a78c60317d9434e10590d30ddd53ae3ad8c36a08f22e4823534983c232c2952c0d129d542ee09e934a8213061c0c081089c8718fca5346e586c62c0229cc6e1063d04f637286e3260a1e045fa813d028e45e4a0490c8827b1b949828bf50f061e0485d86e1027a1cb49df814702ae1d6c7c489f313f227c465c8ce71cca283c72194bf254a53cc5708a5f153a2f9458b8b6526922ccc5ef8301078e21e474683f907ee1f8c0f7855f0a722332a5fd22f2193365c3134e439f1227cc65c862b02ee503444692a51c864d241f7902d21920b7418e4e43908a2f3c58a8e4317b94a96a5f88450e3e36e61fd8b62827b4efc0a3875b254a48bc09e92450c4e1d3429589132262103495b4d978e9a0ec209ec73d02ae18ac0b88647281a06d4446882b027a27cc4f883ef081e103464b8cb9181a365c5708a5f153a2f445f28b7716664dfc5ef8bbb24de216480a8db90692385c2ac83cd030e08a411390089b2f21146cb835916614a963ad8be7105a27cc4f88cb91a4a53c4a7a8bd117ca2ddc5b28b33078e) (ReplayFast.packedGroup 6 0x18740a7943513dd343e5f283b5108e2f645b28be31716343caab875b05922164a5e8ea2aaaf2f941da884717b2473462389ef05362e2c5f1953122fa1d4c0a685250fe21fcc1d99179031e2ccc3668bbb14b24c7431786d5146d343e5f283b5108e2f6431581771272540caab91790a8e45f468789eeaaaf2ccca49882d13e6325c6738c3f065a2ddc0f98733162d53860b18be51e7e04f40b194e117ca55569629553988e47344f7829b1df60ec40ca81472aa324e4a9854e197ca2d945e38be321e22124a708b4caa9f058caa6cd3917c553863158be5153a297c57087d729c21d6c3bf893907ea05d45c5882b13e6275c6e98b3303c20d0aa70d5472a065384a98954913de14ac68754e1829a53846ac954b85260ec2a70c14d075a0ec40cc829b13de0294314817529c15526a98926f13de0a648d955478c86503449c954705261ed43db926f029a0ec2aa3c2932a063f948d989eeaa831b6c6498878aa270b9c1d6550f8a3a155c3f48580a7eb0a2c1d550c986324d34a89952f2a1e01d40e290c900d91ac635881c72465412e22c84550d62071c1a8804d1062412c28553bd8b5231ec363818b0c1207229d5c01321a94e2e49c87b71f05452e917840d08b143261bd820704e942761b592969f8735ac4ee408d811a02243524163a60a058c9de4d3b9efa45bc4fb877f127214b4910909c82c704f40b193908877314c37d416382c64d2a133c63f294642242f541639a763f0c13381630e6621145e7882b13e627e44f88ce318a234947f09445285610ec8a08a051efa18543f490c1829a54c221dd54727ea2114133882b13e234940b187331f8643245e789f319c63f844fc8c51288a50ac4fd89b5181a339c59883ef10ca1e4c21d938b140a311c8a593ab081a2f9c5b18891244a43029c5c29b18ca3d843a9852b00ce1d6c1fa86d90d06078403a9358a1830fbc56e8a9914b6025c0a78c472296466c66093ab0a4a16ac939875b1272449c36b91ef02ae11f4860443b97721ccc09e862b24421a743bf831505263f942c18a05102a4e2c21d91b2a88b14b4a9681470c8e189a864cfc302c61ccc09e93352a8243249108525240a5524a2293b2a7eb3f0c133813d02c61ccc31f95490bd621149fa45eb8c7e17aa55ec08d010e2af425884e09edf12c47b75549863e422484e8938a1934cd4864554782c61ccca4d5545a45e549a864d2212a524abc03683a7254a432418f4fc39f864ef2a89d34d06320dec445924708a94d362d395129f871d0409e81630e661f5c4228a5b15ba2f145ba8b89269a11fc6eb882b056627cc64b8c3f28c615047e1426784ce4ef2940c0c32501550e11486f8aa830fd499ac77f2669099e1339304aa7f0f74a23553d8a9218829a6cd4b269919a60c486688b2f1d8c3b9885715a2293c5b88b8308fe18e46818c1d116e26140228596aa7701ec2985539a81a1b340b28622aa6f48846ac86210a4a1f342e85531a82a54c4008426982ea5024134833ea4cb0064932553583fa4bc2a99ca11012254c63db943aaa5f222c659426784ce4d2aa96c52d08da377c7af552b83f60a4416555258a5a29aaa87c88b037e32caa61c849166d099e32c813d02c61ccc133875b0efe0fd441589f319c62114a5acbc5269b2dd46b98b8884cf04f41339390a24b14948be4d8b8a4a05d4036426782c61ccc1338d8b263219641fa9335052601ac89281fb1fca4e84a5a94c2a24b19641fa9335062a0a4c0359503224a053ca7191b30c520f64162852b112216ac9398e99018608eca3d4d8b8cb2540c31f8cad2912311c0a694bf2249099e0b187330cb2099c41589f3192e27e46288d8b269a4912a6dca190c5e28029a6c6592a064d3414d829929b6195c2928629029e4492a6dc175028e18a429591251d33538c74c800ea69b536c9a68656a9b7051ca6d550da69a4abaa81c52d282a52ec12154e980da45e40ba8344a7b747140365373828e18a29a6c5250ead4abe957806c9b1737cc8e68c471b162dbc5c08241187d362e14991251fca362c9d04267a632008c32c81630e664dcc13394bd155219641498315182e4d349ed8c47224a07ec7f281df29871e4c10c8be7198d52fea5d8010a7b718ac9ed534da45e4d340da53db908a403e5ba900f17114d3616591b303c207ec6eb89dc84cf008c554933522f201b413381c519652aa62d38aa884cf4d34133826f22f54cd61ee831526694dce32c87f1217252f29a6d52922f24cd4036940d028e0ec4173934d08414cd61498207059543268bc90c8a4f31a7460e855b130a17d20b1c1632779476ea34814d21e635628b7cf7d24f227da8a0c14f29c633041d986830532003a855d17d1df614949174e838f5245ba42ed0a5090517d65f98595034e1a820b1c13d02c64e421fad2212489093629694e882c704f439d9305049a38543eb885d07ea1d6c3bf87fb0ffa24e491085f50cce058c58691351651058e09e873b0cce4014910875b1e023a0c0b190952097315c7f04f01963244d45804e83828e52fa333d221254a034499a45f58bf61b440b690a687eb4c64982824d2156008c42e813d0e7638543eb8163084a4d2c426884514b62b7458a83f5166248ac1b79135105a27cc6718ce70db64894198832d0a7e057c1e943f5a9e24f6c78041638e8221146128a5b15ba2c545b191db13f2)))) (q (q (q (ReplayFast.packedGroup 6 0x3d4747930d0bda17a24b6c13d272204f401587390e6e4efc012897126323bac41589f313f227c46718c9719ce39946288a0f108a2f7467d8bb90f323f4c5b18b3106d6331c56e8a9914b63f7491288bf12da4c3421a88651d0628fc1fe88d892db13542ea8e8f0f323f4c330866311b225b417c948c92e34c644b88659183125c69c88eeb108a2f745b1882b177227cc4fc89f119c6325c7328c51141e3f8467d8cf7268e25c49868e8e92e308645ee87991fa62b7454c8a5b09aa17541fd88650f3e198c975824d12da18ac62392452406081c14981de92db16ec72f8479097225b44b8896b11460be411287e311361db405788be804b00ac447813d277e1cdc0128e6b272221145b18b310e023532735c5fb0c7e390c85385c901a213e486d40258056009432c93bf183320ac4f88a0f1d1d009698c813d27224d2c7df802b027a4efc39b8eeb004a311c7358435105627cc4fc8ce319ce39946288d011fee47ec97588450f3241a467d8cf7239a2d8ca908b31096a0864901836b03a60a6c0ef92251fba078460c4e6b827a00ac39b8025111e4efc2f986c709de53d45f380dd105a27c460688451cd62d8a012d3bf0c5650341529235086a20ac72f89f313f227c4012848108f2325c7328c51141e16ec7fb8e8323f621143cc906919ee2d8c5988a3f202a02e445f8897044a236291ad3bf105627e44f88c51141e30348fd884519f62d8c59884a706d653d474780dd218321841a54fbf9f7e4d2a825cae910922bea7dfc13d00564efc39c8737105627cc64b8eeb1f7e412c8bc83df0b4648d42929304a0974c1462391cd240607f414d92f125860d0a7dfc62b0c8250342dd9179040e52820b1c1632609360610381fd281a539c9e64d0f8c82168c3634435908a2e6a0b1c24d02c6311c63d8623248a5224901818b07ba081c95b935b1df5058e3218641281a45e4103829323664bc2015cd0f027a058c5e38be317ca10d43998d81105627cc6718fe11f7e3cfc5f18bc717a22f945bb8bbb105627cc64b802b171627c4692865929ee2f945f1882b13f2314433f868324de103496294450f6e45047be89ee9f7f058c5f28f3f02c604f45e38d0f0cb210d43998b771b022f8c41589f317ca2f446718b651f7e22447f089f11a4a412c599949329ee0f1c4238bd90cfe1a0c937830f0f6e0a6486089390c8e4a5a860c815207e1d52825cbc70e662ddc5b28fbf20964ecc910933521e1412e5e3865916ee2f8c5dd8fbf226e2bf46fb862b27fd3efe5c5847f26393d4e9bf863f294e53826c0c43502c6343c3998b7717a219bc5ce8be30cb2262a4b3c3c7252d10d60b18be5086a3cfa380c9f319c63f84a014435827a1cec26a8163162e2f946878659178e2f445f18a5f15c210d43808bbb1b0216d47a98b331f7e07cc1b791351c2a20b43ad87730eea48bc4f989f913e2008c6718c511a4a1b6ca22904b173a42948d68966a09719fc34195489ea72f1c5e883d712f220ac86089f313f2338c6288fe129fa41d434785770afe4b14a228c6513dd36066878659027a058c5e38bd117c62e2c317882b13e627ec67189b51fc2211c34f8bd91b022ccc1b794349b0320ac4fd89b513e2349460689f918a227cc64b83d712f236040a3814f127254b4a9889ee9b030f5c4bc8325084a19641d683ef081a0d8c111926f069e19fc0be88fb17391c0621a8163027a1cec5f28d0f17c619c433a888b0b5249bc1888f53162e2f1c6c087009ea70c443ad8f530f6e4d0a6c0c6710cea49bc2068bc707ae448c8258d81094e27e46288f4a886b04f439d84d502c62c5c5f28d0f0cb22f1c5e88be314be2b843eb8b652a9e4cf41ba89b313e627e46718ce718a23f8482284351776554c9878afd29e229cc599530f9bee06bc3198635261e1a8aaa9c65914be2b845c593670c5e443c34e930f983a26142ca855f0cc910d65f1933d13e62d945f294030ce219d493787d717164b149a6843522f2554a21acbc719ce2c5c5f18375153a297c5708b33261e10d44eb5553a69a0a641d892af0c3e051c9c54d0f82c62f946878f3eaa8f180c8c1509ba1360c7aa70c36515f937f662b8d7a9a1f058c5f28d0f1bfa4b146239553239a48bc4f78ea38efa44926fec16317ca343c6fe8b8b24424b141ec877f0526540c7514dfd8c56058c6fe8be5027a2f8c9bf9435978e2f8c41589f31666245c5bb8733162e44d40f98853196137f60b18be51a1e04f45e38be307ae37f4aaa90c197a2191c910882b13e627e46718c511fc2211c5ec944512720a4c751cea3076137f668783d702c62f94aaa81631716343c1eb8be5027a2f1c5f1862b21822eec41589f3192e50d41a88363162e1ccc5bb8dfd1bad50d60b1813d178e2f8ca1a873316ee11fc0385435827a058c5f1873b09aa2f445e3882b162e27e46288a9d14be2b84038847903ce3d2a89ec21103b65432860cbe52a8e4b122fac8bf183a23644c281a713a510d60f9913c843b22fc60e843512d6225c4c285f50cbe0872687c163027a2f1c5e88be52a9e281ca708f3f17ca0ed44238bd917c6343c1fa877f058a0b041ee95031666524ca1a8c470c4643044f7543597c620b44f98ce717ca211c5ec83f50efe540c035863f112231c419680a703e62c5c3998ea30c5214ac2d588150f261edc663926f1d32086499480769d47) (ReplayFast.packedGroup 6 0x4dfc4a4d145096a2186627834c909714b423684a70bb21bdc32c87930e0329ac1fa46638cc609344f7466b8536077c10c86f926fe1e4c1a483ef1d9d198e0a792808cc31da4317882b253627cc64b8cb90b760cac42c42d797be2f1c5f293bf06f64a6c0f0866082c700940728bbb00562f7c09e8bc717ca1da45e88a9d14be2b849df873709aa2d940b18b33292635341e38dd113e627e44f881f519c632e46288d25282e3f8451b862b0c5e18cc31a8c711716230c60e80a71182172c24186030bda11849af8b9d0bb21bec16b903282c700940728bbb00562f7c09e8bc717ca2f449df87370e7208f40b18afd035e20ac1bb929b13e627ec0f08ce319be3f844248b4d0cc62e743358b8b0852029c98f85d08cd720ac4f98ce3035e1da41bb89fd116247c44f88d25181a27e46288e65153a297c570862f0be64d9c63b8df70cbe3f1a331c82b13e6338c65c81af0ed20ddc4fe88b123e227ec4da8cdf13f2399452f8ae109aa17543318b8b0bda173c83a80a70c56042c8b091df00920f2c83f466386ee1da431785f326ce37dc45f88c30aba269445c866d05f701240d24163804a03945dd813d178e2f940158bdf277e1cdc39c838110564a6c4f981e119c6325c65c8fe129e22e2c3179161076a31241a240e5a77e20ac349802b004a2f7c09e8bc717ca1da45e88a5f15c24efc39c823d0e6e27cc4fc89f113f6338c64b8cb919ce39946288d2519be505c6678fe102c62e740728b3303ea212c21282fb15fa0dc44ca89ad18ee269c5c5863f0bf6172c05389a30cd6376217dcbe5070e071c304804b026a0beca018b8a85f7029c59985bb10aa4dfc63840e5804a2f9409e8bc700562f7c4f98ce3199e078439c8663004a058c5ce8be5027a2f1c5e8802b17be27cc6718ccf03c23f844fe88b113f6337c4f88d2513f2314473286930ed22a7452f8ae1277e1cdc26a8739047a2d9444788491cd62d345c5936718ee0bec57e83770be61c042ed85d901ca0384430865503d64132430c8bf183a23644c2879d0b26439a380c69309aa196408482a51b4e0684a6e45f38c722522084c8bf183a269445b866b0092042217dc3810c12012c2f986590bb6176406e84a705f604ca2f9c6090702343c8bd4163827a00945e389f319c63f845f2802b17be333ca0b89f1181a32e43498769277e1cdc39c866f0be6058c599884903ea2d344259305049a218457e89ad171618fc3808cac935b340c42a8d68934f269c4d68c1d125614dc3f091f30fcd218659985f3070e071c025813502664dfc05380dd28ba0d2c638829b07de36b2425cb3314be2b845b29493078e28dc638853d02c216dc8184163827a00ac0128be5178e2f7c6718ccf03c21ce40b1866386f6198668b8f3e82c704f401587370cde00945e38ce31fc22f9439c888f109239ac0b18b4c804b04f40129390813f01bc7bd9070804b4efc012882a80ab551c06794f121364882012c02b013e00948fd884513e2283c4fc8c51179e4c345cd879919ee3c4c6f140258056027c012813d277e1cdc39c8661105601548fd866313e627e44f88ce318a2283c4258845179e2bec5988bd70f3233dc1b88fe110ca08649a5824d07de45045028efb05360ed49a481de8cc74c643cc884517722bec59883711ade27cc4fc89f119ce31446068cfb094e218477580b71a8638446b486d50d2a439a330c13d00561ce439b93bf004a027c02a8845166235ec09e802b0e721cdc9df8025013e01548fd8661108a2f3c3cc804b0bee27cc4fc89f119c639946288a0f1fc233ec43284a725d64d2c1f7850b049a45042c18c3324061f843ad917c8cc3211452d8a9915ba2f3c5dc8b310f3219841ac8cc7105a08a411389f313f227c46718c9719ce3144606922519f6404425388611711015602a91fb26321e64422882b13e627c46718a0f1fc22194975934b07de09341eb91411df6281202acc1925c24c641bd83250baa135411e8799108a296c54c8add17722bec3308663105627cc4fc8ce3192e39946288fe11fa633ec67b884d00aa2d2c5c485ed2a7e48842e4405586ca3814114900b119e01544b7946508f212e260cc04b12e24c642fb865925c220ac4f989f919c631447f08cfb193a37aa4b8d1372a8e4a3c990409f827a027c9c84701a092172a04fd319004a00ac09e93bf0e6e1ce4422809f10562f743cc89f313f227c46718c51141e34947f08cf710ca0864975934b07de1c0471684348e0319bc126914124060a6c77d90ab2742451c922409f805604f49df87370e02027a27cc6c909f2500a04fd3bf013e20aa334c22d24f5027e0158eeb108a2f743cc8add14b6009409e93bf0e6e1ce44f989f913e2338c64b8e6518a230347f08cfb19ee129c2b38971166219a421a95210bae30643498387038e182402581350266142c053809f01b2160c2dd815728e218f2334cadd15321a4c2ea94f501ba25b4114866892e319644b84c1995f60d94860497186f621345a58d811a2d1c06380882a92db0d641a540f58536077a012c02b027a4efc39b802512da4e4498c884517ba2d8c07a8b3106d635344fc89f118a2283c6068cfb094e3a3c430c659261a21842f68cef0bd103d6415884517ba27cc4fc89f119c631445078fe119f64d1ca7884a725d603d432c8e8e81eb0fd403583dd052654a41d891b3032a)) (q (ReplayFast.packedGroup 6 0x37480585db1735402e80585db0ae1402e34e94729eef1ecc44090cd2162167ca2593ee9d8b00943d984110cce1d44a62852507b6549a109c0ef04263a9ea0088492702392e58c919716691b56a009145212a27cc6738f8b28023ddc75393e70daa214c424832d1631084e0779095042627ec4da80251d8a53140a387b31c9650543a994bb0c4614b414d831b0cb21a1c3398c8f10d2205456390d529b63ef2762c025281a3c9c3d994150ea228d42a395268427009439d8ec50cce37cc109885e855f004c157485f8f663f940358e4b282a1d4ca2594010a5a40a442f93f68427009439d8ec51be6199c1f287b31fca084c0359249051a1ecc434941528024734311942727ed3b163d9887f0b522a5c40a466799aa0092139c00f282503be01280ef04e624e43bf88230c8e03447df86670b9a422439d86270c4205a433990c90c2d09ce077802304e63b147dfc06725493b160128ec500d65312762c06d266a1ecc76282bb18553b161038fe50ea20d0c29680c9223109ce01180ef004a1ecc39d8e15280653c4659806704e622048669247062e42c441181cb0b3e140c22e84590b9e20ac1a883ef082603244f8902f181a441a659c66700d909ce01280ef0f66417c13942af801e4462139c753057248b2077c025055e1fec3ff89390efe1df407783e304e60dec659816d067d193e00780131d8909ce13987b3219a3efc80591dd0422193c3ac852b0022104c8dc500ba73a059c60988730c453efe1f1817108ba11641a883ef27d621249f68b4284e71044a9440ef804a09cc3d982af104620ac4f98cb919c61df43bf89390ffa1ffc3ad80ef0e663efc86094b523e60ed49008019099e342c0fe834322ea3a140b3825f0e9a402a900d443018a3a142969118a193032c9bb50c1a09a24e27dfc3df2a5221cc13492449d8b49847e1809281df009413987b3055e208c41589f319721df43bf89390ffa1ffc3ad873b09aa3b1486080ef0032128ca0091f3076a3efc026861321913efe0658fbf068547ce42c91459092527a7dfd1dd0c9e1d642958fbf02d2402e311868710e60bc400840ef904620ac10880ef009a184c8a2852d1d0a189c0b4900aa28b128c864c50b17fe134a077c0cb01de14b43138169068543060ba81771f7f3efc19f40ef819627c46929119028a029431180dd01de19648a24fbf86a23dde41689f918a227cc671940127464f9c68086d710923fdc5568b39244e2c02762c77d0efe24e41ef92af0c9e45d47628342855f09cc01287b31f7e3ddc44090cd2a620abc3998319102a43040348bff0b55430686490c0a19b105442fc68710ed0abe0128f7700463efc39d82af10be432403392650f6608443a9829d28fa01e242fcf7700463efc39d82af248e009444082730f66414403685831016167c7f2882b13f626d4866806d248e1ecc3a9944b0572217c06a939ca19b0df422e8455034206ec2098ac70026003ca6d86a521a9432620895230a4a392a7bbcfbf004a1ecc7bb90c900d2019c9328753105627c469290cd22320314a3c91190c46029432c868101ba45162ed91419b462e6a866d5310d0e509c31150c99eee3efc01290c9218353143d98fe5040e50543a9875128960aec86050c9804a1ecc0118fbf0e760abc0368fe51eee50543a9875128960aec15c90c18a5a446442fc85f001e1a1c311502990e63b5c3114f779f7e09cc01287b3218201a403381472a524abc61683ef08321d4414d8c610a5614b45028a19134200bc4a7895b14222674a6d882b10460d7c4fc89f114463ddc6288c0d1a4a11e481450c1804a531499a8fbf00461cec157806d004a1ecc0358fe505260f7460c9527182e2684508897f07de480284dc41110ee186c5fd507188324d54009800f14313efe13980251f7e41c439d507da9862dd2838cdf9209b05dc134501181de00ea805c39706893efe3998273004a37cc3d98df902ea05dc3a9864f068537e66f994c484e700943d9867310fe4d3443b8f13282a4ce43a98df90822491ca8e83d10e760cf413990c89e271ff449c877f2a7137e643f87b30ce621dc8fa93390ea614b476b8623281a37e4149948e9daf509c1d3841a9bf318aca0682bb05720cf46fc83429d0703348664e6b98a239943ce86f905a21f8a716c3bf117d378e3ce87d920fa2fca6d6c2931832305c4f74d819b3e2362477c0b111dd35a60be81b299ef3a142e84cef8db223bc36b48bd917a25a2624cb1906e22ba260cc2932365301e9208cc693eb314c67b49e5942621924d6c4b518a5269e0a7807a934b180c2e44275858a0b0413a484b819a429a331c7990db226e46718c6b13ca1bdc76b87e085af301c67b4163828e27d4957413d8a3a148426940e58b5e142a015c20700d9009609e802b0e6e1ce49df802517a22f1c5ef8be50ed203945dd816305ae2ccc3308b8b0cc62bf41b88d6f1ba221244f989f913e207845a68ce318a230346928fe1260a19ac1268b9d109627bc0a789a5245e149490249a5829e46cc1d682e70526103c9108c60849b09344f7814f22823304207840d24dd198e9df882b004a04f401593bf178e2f7c5f28bd101ca2eec39c873702c60b5c59986611716297c57089f313f227c46718c51181a34946678fe1109207845a693050cd6198c5ce8c77109627bc04b814f0186029406e85db0cbe) (ReplayFast.packedGroup 6 0x3a9e3398c7b0c4605949de4e4b81de4cfa6fdcbc9149e2d745d98b0f15ea41149874df9979e2e2463b8bc50eca2b7454c8a5b16ea52d4a1584b11a3211fc3b3865f0df60b64a3188cc9b2f2d745d98af5163f06bc214425596c62d2c5988213876e4272077c0250f6603bc10987fb0ffe1ff449c877d04aa305458f8d878822551260ac6730c8607143664b1f804a43340ab88230eb62c7c32c8685182a4fbc20984fd105627cc4f889fb19c632e469289b528ee361c1da91f315322f145c48b311736176c0748cee9b0f115422c902d02ca097c313874d05e113f60128823182617442e684fd0c2e1cec0e08cc9870e116a60ac17102ee37ec22c4b1fa19a21dc2098b1f17fe4fba58fc16b0c5214ac563827380224af212ac2130efe009412a82730ce652f2139c0250426095449c8147185a1ecc3bf875b01de1f5c139882b13e632e458f86850d0e3054647801301222b1c81c801129b628da60ac6870d0a18ac7938619075a319420b826b1eed2c7e92286291e4e365a139c213127209540a380250f66208c3bf875b01de191c1fa8bff0c4e19643438c8f0a5a201c0489039002209cc1b5899d0e6644cc8174273905627c46928272900f105c7be807884e7024c93080111f85095610987fb004a09543398f1284ab09cc109875b01de20ac4f98ce304aa527c42494010e6652d2139c273042624e401288230eb603bc403865928621ccc539ca7310925002539cf01168128464248b3713e23494a1648078c46050436ad3c50ccd09ce109877f12721d6c077862b0c8e503412ac25509aa1ccc36a4255905627cc65c8c9719c652d483e905f27ce21648128c3f06562c7a109c2551d8a00943d9825511024334a988213004603bc78782730a8a2ffc3338673100e1ccc42f8809158d217e73685030b91202600791f7207240bc4ce83c11fa1201e01288810f661cec76b83191029199e6fc862284e700944408f0f0f664334a98863f0c8e48848288ed70e66167c139861928ae4fba139d0cd10ee0fbc209938904e5095610980ef004a1ecc12a8823100e199c39988090a8a2ffc4bf86590d0e19cc647953110562774a99895b136e2804017899d129e288c50289f313e227ec1b583c719c6339c69289b5065a31c49128dc520f207b483b902b182920263d9863f2442191476b83151029201e01280ef0426095440388090a8a1a1ca9886730d0a3c3c3d9802314221ccc7a7953107ca151403c885f201e5312508c73b0b56205418793ee90131ecc5414807804a095478787b3042603bc43b933923ea1d4c29690290c7e488415b881514e63b5a12ac213004603bc01287b3100e28441f28cc90e76361c342868710da54c472585452a2a4fbc03c825500da031c2e8425590123c1c14682549c971a1c34292210c32515c1574d879422201c1098023004a1ecc6c391cd0c4654547534d87942233240778025105627e462889f319ce1cec404821300461ecc32392210c8a3f946c390b11c962f3c5b18b4b16620edc1b58d892a5a0cbc0f09119284e4322725c02501de008c1098a1119921cec32287b324423f946c390b1105627cc32389f918a2339c40493a31092392c58c8b352a5a07841e3836b2232509c19790c9814e029411d80ed28f542c6a0a82ae9c9721247254d878426488450880ef105627cc67383e51e0e07845f3902516c62d2c6c38b30a04b338c9f386d91092214c52c8b18a01f051406385cb02f2180c0e74f07851a4922753d4271bf34d842e84cc981de2844539c7331d4d284601282130f66199c3998a110cb21a1c3409531105627c46928a73191e15144ee89a11ad6288a539d0b9244128463d9897fa1720fd2333c21301de009484a8f8b0cce27cc910924519ce323c2a28bff0d0e54cca9889b7133a25fc5398a04842700943d982130e6628446fc8881063220547878cc91daf3b5c34285aa9daf1ecc43b91f5282a4092664c7b3110243343398cc910ee37ee20993ee9bf3009478388231422084c39980ef105627c46928dfb228241f46fc8659216137e63d988230e66183c43b91f50ea64ce4292852d205237e40ba93fa9bf7084c39980250f663c1c41589f3142219cc9a6887723ea1d4c99c852d1dae106c6fd9029231a18ac7f29119014a029c82f900f1789417e64b85bb28dd3c1e50882130e66009443f882b13e2349483e8f0720be19643409141216342c4860cd6b179d42c66b593a28a8b14b42a2505f8f66208ca0a875122821494296905f0c46509c64390b0a0bf14b4292861d0cae05d40b8905f01ba02940cf90b1aa62446282fd00b1ca22f3a805ce5127453c1e435802499ab31048254a1184261ccc01287b31422220418c8411102a21dc3428673204a1d42508c0ef004a1ecc3eb900b105627cc66a8f7d10ee1a1434386732976004c563800f1421335620b84192a6233544399415298a3c1c922500b8f661f5c43f882b13e633544358f7d20161d4c14c92450d0a1a1c647801314222b1a805c7b31efa1f5c3158f2707560a6480586850d0e004c7bbc00f1eed402e3d98f7d0fae540ca718f769423536c5084f77940a28464ad89b714322844017894f13ad084e07780250e76084c7628f771102531493287b3219a54c441187531f12471c14e947913e227ec43b8e6d062201e469289b50cb219cc2c18c13014a))) (q (q (ReplayFast.packedGroup 6 0x11643ff87f510160c5c43b909b1966187c2ab42f5979220ac4f98ce3161e41144f88d2513f2314448d8a4f15a22cac974836f03e644d48d68a1b0ee6307402c89db12d2120c2308c770f5a1bda110c025043a22040778823172a20ac4fc8c5117921ccc5b88d190f264cfc20888770cb240b210ec2f51e9e0bd4012821d159208843fe873b09aa3a9c315882b13f231444238a5b15322b745e78b6317122c548648a4c8ffb0bd4012821d0d2608844118733105627cc52389f91a6e338c2cb884714b62e246eb8b748b2f2b3455e8ab485eb009410e8ac90442208c07787d710b62efc5e48ad1151a293c5ae8b83172a20ac5eb89f313f227c41af8ce318a234949b38c7705ea2dc43998ea7161e18ac1118a1d0df611e40f342f58962346423f8d730df60b643d694630eea475a10ec0250442208c41589f313f227c44fd8ce318a234944da82f50e66165c10e8f4f0cb2211ca3b874314b62a645e78b6317122ee458a95210bb6443c94f8a4318ee03ac466421d8b2e0bd43998221159208741928e4b1e9e00944118399108e20ac4fe88b113e234944fc8c5113e6325c671874314b62a6456e8bcf16c62e245dc8b152a420dd494f8a431b9631dc3c9887707de454c1ea4743908e2e6a2cbc2f50e661354110882b01de435217ac221004a20ac4f88d2513f234dc41180ef1e263d3c07780251046088441589f91a6e27c46928f1318a227cc6718df8844308745648e4b004a0884339863f195a541ca538621029a051c39d81c90d9a1ff43f9854310ee45e403683a7040e4b92110c221004a392c10e88230b2e1ccc7a7882b13e627ec6718cdf1fc253c41cb8f6d2162211c17a45978e7620ac4f989fb19c6337c7a78fe1276648843228847040e54fc848835107020bd6053900e8443009410e88231c9603bc3eb8bbf17922b445468a4f16ba2ecc5ca8bd7105627cc4fc89fb19c6314466f89b51fc2165c26a873329e22c3c6fd923f15ea411432f865b035e0bd431586330c6a174460e80a717e6041411085d70df50bd60d789f319c641144fe88b113f626d48ef86a50b2a260c4c288d9183a0bd486f4597972a1cec9d992210c8a081ca9f909106a20e040538d96843b009441180ef0fae322c2cb86590ce61d0c26a8733043a245a738c0110026267248bc82b13f626d4a3b911913e51d0e0128c8b0b2e19cc32c882301de1f5c48b45979916009456480ef0fae165c399909513e639c4753862b0e862a12738c5970e6613546458025104603bc3eb8f07043b211c5e2909513f626d44f88d2513f2314448d89f319ce338c7c588472836296c54c8add179e2d8c5c48bb916622e6c58a952108f21f3c94f8e7118ee02c42db80b904393c1e84a89f30fae2b4488c45979916009441180ef0fae1cec11e8f070d26165c7a78fc3108e2dd27e1c82b13e6291c671884714b62b745c48dd7a96a548423f876728c618f22cbcbbf17922cac5688a4f17062dc45ca882b1bae11fc25889f313f207d450e946319c6325c69b8d732142165c31e4f13977e2f245d98b8316e22e549b884b108fe43b434a8a1c9917322c3998f129917009441180ef191619cc31f862121123f0c5eb8b2b16ba0f1c84e4c8b804a208c077882b1e0e196482f8c8a9e0f0094564882301de3c1c7e1c847178a2d8c598836b1f853c1e41589fd116227c460689f918a227cc6718bbf17922f5c5958b5d17662dc45ca8d1906d61e4c10d887707de40b432d8f0694871d9c52151b98c364c2288ccbd716562a345278b5d170640bc4eb4917905627c469289f31916245c19a8571108e4302883d02d20bf211c9b5502d93e234949b84ac9804a21fc0778ac909aa1ccc82f902d1056208c86a8f4f13f2314439984d5108e296c54c8add179e2d8c5cd8b1506be088c37d84b503cd43564fc8c51177e2f245688a8d149e2d745c18b0f205e2874864c35f244d40b639987fb004621fc41594f113f60e5c7b68cdf104640b4858c5d114fa0d0410092209e2703bc789505f81de2b243998f12a0a3211c38f4f139e261d0e84a89f918a23d3c4238bcf16622c546e5874322693c4e5eb8b2b1d8b2d741e3936c959300943fd802310fe03bc5648f1320a220ac4f989f913e2338c64b8c511a4a208c7628f4f1bf3291c2b888471bf22ee2762d02f1d8941460128823276540bea198bd69e2700945f380ef10463c4c7a78fc39f8620b2789cbbf17ae2cac5ae836b1056086c7894ac981de18ac817882b13e6325c7628f4f148f211c5c48b7508fe293248bca47122e2a165eb8b2b15a22a345278b5d13ae2e0a523ca4715922a145e28b7f16b2275c5934917908e2e2448b8b74a05f1cec012887f1c9603bc9108645054a3c3c41589fb19be3c4c103953f21220d441c0902d814e40a67e89025908e403e5b18bb917362c7c57d4fd19b2e2e52789c9fd116227c46928c0d13f231444f98ce310fe2f9c7898f4f1f87211c52d8add179e2dd45cd8f7793f2314425886fb1a321e944f88d2513e6338c3a18e510dae11cc6294f1397922e545b88f1309621bec1a38e509e9f211c5e24f1397922e5463b8f069e1f208c0124f07977e2f245eb8b2b15a22a345278b5d17662dc493b8dc5224e08a46d74f018f261efc0498011001e004c9308d1913b9373ea0e80131b9d3b5e94a85309d8b2efc5c18c3f16e1) (ReplayFast.packedGroup 6 0x9840bd8a8b0eb60b2415e82c71cd6393c59883590ff6114c0d081bb0d4a2bec1df8f7a8ff72b7452d838704be2bec9d087fb012e2812545c17b00fa4884535861d0a5a191456e8a5b1fca1d4c50283d1012e4e9459883590ff62bec48bc0ed011d1fee073834d218e089c23285dc84c348841898507158e512c14682f10592098495d4507882610545634275804a03bc39c87370b3622543fd827527450c7e189845284eb208c18f87930f924f1c48b91cd0c4645b40a581410a4a1d243a7807700da008c0fd8313059611246c982750a0e172248bc31f0f924f1c91082a502f61e4c212823d105627e44f88e6518a2349448b875b10921be45a38aad167608a43f194812275245e31589f31972440c1da8ce324420c4c011952b122e1d3c16581e126f6333c9f3491793f231443c986290296317c03b431f863e245c8e68623209e062c0a581410a4a01dc036942705224e8418982c9150b097c22949178c5648843228a6b0a5a34fc152817b084a08f488189170eb60b1c727884921ae4dec5178a6f155a2cec58c8d7b079e27e44f88e6518a239ac6928f7b18ee3b2c3f34917a2060ed418982a502f601f4212952b0ea601dc1e88097274a51cc9bd8849168228bc5378aad167637c458c8d7b079e374c4fc89f113f607b46288e6b1a4a26d42328f7b18ee177435280e70de10c7e36a92210c8a29ac29684d3122e0c7c2e382c7273a21245a08b191bfa3f8248bcd3f0c8a16bc91083130c56440c1da8917057a4fbc95d82f104c329841309184922f29ac296943b28961ffe00792c08ff722542098415088a1104009800f00e600444ce803900364d8c94d459b8b364cfa3f8c04b1bd51cee97c8bdc8b9718fc65685fb26c2172a2cdc0ef004a1f1c295859b151e193e2aa86208b3714ac01287c70ea10bd65c48d75166108de4f98ce3109237c49f38aad16322ce459a8fdb19dd03be01282370b362f8407782f51d4903be01280ef0b3608dc393864f0e762af43d9877b0ffd1cee11b80250e762f82327c0250ff61fc43278dcd0fff45c4a81875328d20a6c69d464f8ff650546e6460f8f7e104c43b459ba75208de07787270e4a01440128917150a196434286870d0219cc545860f105627c469287ff046e1e143c581470c9e105c1d69179245e05bc0b9859b072204d2327c0110c9d1ffe392877b0ffe52fc3274a8b804a19cc34087250e4e14e454582370f0e1e2c9108b0b953e17440668616950b03bc48b80250e4a1c9c6cb8a851b9a2af611b87850fd222cc5858876950b009407787270e4a245c55e8d970fae1ef46e6887707de104411b882b0dc61e2c4f981470c4618aca049051150937363fd82369b2f1ecc3bd91712a061d4ca0a829b104634ec930800f281e024a69dc41929c601da55ec02519662af411b4cb38f0e1e2c0a38d58957b1ecc3bd897e922f009448b80ef0e4a1a0432c9430951719cc34087b30ef61d4c54193b31515245e0128917157a21dc3d9933e9917188c3668acd83160594a0e4abd957a4cfa564c20d24424eca55ec0ef0a7200943fd86ef0fe2220441187250e4e1d4c3a893b107a20ae40ed852d298a01e4a3c80c5014a500441580dd13e2349455ad07d2016450248bc0ef0a72009448b933e948f061c8e849ff8a3a01b24edc5470c51261681c83c123ed245e3d9877b1015217e31185d1032a4d82405d339066b1d4c1e886ee85eb1ffc96a40ef81de009419a82f51d4a4b243ffd4bb1272051c61647fd9d4a1efc20b8d3b2372323a17ac0ef004a0cd45f087fd29c60bd43fd87f122de4b523fec0ef004a0cd45f08417083251a439dd2d50e0314ac10e90a917fd13f62958700866b03bc9d442f590ee1ecc96a422187823aa210ec939282906d632c869c823b18ac31340ef81de535408e8025043a208c07781b50ce6392c208833504421ccc41589f918a20bd219ac88110ee1e4c5e48b95105627e462884fd1a322c3c3998b70844319cc4408a470c563d943f985a70b42433443b862108263b5a0dac21d004a392c208811d105627ec4da89f11a4a27e4628882301de08843a181b50e76135417a865928ee211c52d8a99179e2c542ec84b503cf0d8c0f342f59102211c5e784fd162906d63a1841111021ccc0da8a4704820cd46b589ff1a31088641589fb136a27c469289f918a234dc4f98c9719c622043eb8bc915a2293c5c18b9517ae2ecc81794a51e264d9c2dd847f0e6631dc587904509fa196434f91a30d3904761108f4f0442009410e8881023a19cc31f8cad2a0e188484482f50822053443b87bf0f7a211c56342f5804a2204411882b13f2211c6288bcf16ea2e6c17a8d18823b34f410e80251c9610443fe873b044222046718fe1108e2f3c58a882b13f2314427e86850d0e2b1c8dc885f023a1d6c1eb911689fb373443b411d804a2204209831109fa115422c8f67023a17423fec221004a087444088230e6620ac4fc89f11a6e314469285971c9610444238a5b179e2dd45cd8d1909621e4c3d286fb10ee196496547f596ea33e45cd42f58f2643343334221804a0874440882301de2f245ca82210ce618fca83862116e2422441589f918a234643c990cd10ee1044333422181de009410e888117ae208c5ca8bbf0b6a1f5c42d882b13e6338c7f082210e76135499f841105ea0f5c74d8bfb1dba)) (q (ReplayFast.packedGroup 6 0x27c2e58667046e4cfa2e5c53909f24cfa281caad11a113e611b901f0c46140c279825e846f191c9108bf51fb20ae43a9409f804a08dc411805501de14e439e85b109a213e404f922089f3188c333825f1eb909a67818d1884bf05045fa8a712a2a509a11bc0550a7201fc3339221267e04e62958a6a813f08247ec933e80ab03bc012885b0e6e04e402a8693013e09a452d8a9915ba2f3c11b8793104620ac5cd89f913e231446928c770df21bdc12f84b50452314c99f85db0f922b1c0bd91d0846f2f145c48b4b15ba2a6452d882310ee20ac5cd83ef13e627e44f889fb19c631446068d2518ee4cfc4279521046e141c5b1835f23c60d241a58479144208a4075900684d3009407787370272015439c826904be20ac411809f09aa27cc65c84f90b964cfc3e493c7037e537463d83130c5611641da91028b970bbc2cd44f98d2634fc9d14269804a03bc39b813900aa027c34984d510ee09a49d1882b104634fc8668413278d09a601280ef00aa4cfc11bcbff0c8226b204fc63f195a50a463d818b0b95015609c80ef0e72009402a8bdd14b62a6456e8bcf178a2d2c5dc809f171220ac4fc89f113fa39946288d25046e1e4c7e986f90dee38141148823173612dc25a8c530bb6197c55e8bf284bf1f1c99f4237905627c46928c0d13f231445c48b4b15ba2a6452d882310ee2e6c63b933f149a2ffc31085070a2a2d8c8f18479096a237a04fc055169603bc5ee8739047a1cdc01282370f2620ac2da8bcf178a2ee456e8a9914b613544f989f913e2338c7328c51181a3f847e986f90dee208c5cd84b7096a478c6298229013e100c72b896d06ca2cc4a788afa813f2f1456e8a99013e23643b6896309061b5a11bc055178a2d2c09c80ef0e6e0094411887717360fbc41589f313e2338c6068fe110be191411b850716c60d7c6208afb0c0653c42e78b31014e0edc6384237935a4cfa02ac0ef004a208c02a882b13e6338c64b8cb9046e1e4c12f842509f1097e8a286d4846f03bc02a8025027220ac4f98cb9274627e4628933f0e7221dc13483ef239a2ffc3118621032a4d8429293c70ff64ce43c882c705923d441a18ff7012e2f9c11b4055a67e20ac01280ef1046365c02a87c9278e05ec438879302721ce44f989f919c632e461c8cd50c5647343118621029605040c585250e9e01dc03683132742097c22d4cd5884a08f488193a3109239945a08a6f168e2ab459f8df11cd6333c3f187e105620c0c2c48ec8987327e462880250f921e4c07787390daa18ac8e686230c42052c0a085250e9e52bc03693a104321be49d146d5a7ce27c460689f918a239944f98cb919c6440c9d1884910a63fdc68086d70dee2d1c5568b35167612dc23087e3084e472202ac02501de208c6cb81390e6e1ce443b8c3900aa1b5499f4055905a4d4c1a8805517cd30e6209859a8dab27c460689f31972338c1f793e70daa0654311862b220621244298fe1166a2cec51b835f18822c64a788ae88dab27c460683ef278e1b54173933924424e243ac82c7187218747a8884901ba2cd459d808f06be33526cbc07f0daa191499f87c7135b14ac547459b882a4f1a1f4c4b7135904e641583e9179e2f14012859b11062d8c09c8b8916962b7454c8a5b01de2f743498739047a27cc4fc89f113fa338c64b8ce718a2303469288b110462e6ca908c7706be0fc48f19153000a11e472f9465244a18f21f4d3a3004a166c441813901de1cdc1f4882a9b272fac04843e98d2613544118d3e857730ac15d83e89a7f27c46928c0d13f2314473289f31972338c4248ff7168228bc5a38aad16722cd46f88b3b1cd64d9c36b8c7706be11e48e483f91146261c2c987e705fe109c7e386392205317e0c78199026530e64f88c0d109239fc59a459ba67e0094433859a957b461c3b68dd305561f8a542c00f002244444ce48c9856223422cdc0ef112a04e42cd8739004a23245e78bc516962e24415850713e627e44f8882319c6339c6288c0d1a4a2e6ca908c77149a473431186210a4a2af4a1381410316052c3a6879100ee30ac1898a8527412af65a58add1532296c5639361059a2a2c5988359244a3f7c45f8c1d11b24a8c075896c95170dec9f14a4d905627e46288b89173627c46928c77181a27cc64b8add1532296c3158df304c229340368479209a2cc4857835919620e6c72b48c981de225409c882b13e61fee2128ce3192e32e427cc849168228bc5a38aad167e2ce4a4f929b0cc24d9c2dd9103077f0ac413ac15f11a109a63159103076a098432b826928e64dec4248b411672198458c42618a4a30e209cd33f01de1cdc09c863f195a17ec130818b09f1098631f86d4827316d42cd80ef0e6e135439c823d004a2254212882304ea2f745e78bc5169620ac4f98ce31fc204e431186210a4a09843c987c9158e05ec0a0806d054a027a130c6210a4a188c8e686d50ba21724a1387cd0c060b1c727904882732f3c5e28823105627cc6718fe113f626d44f88d25181a27e46738b4b17ba10942da84d5047a488432282a50b5e09843c987c9158e05ec04fcb9b177220ac4fc8c51178a1bdc25a84b71cca3f4c37c89f115ba2a6452d8e050452314c627809f11b204e448489631192120c05681f7262909869108313054a1914315850717362ee45a58bcf1532296c535852d09a6) (ReplayFast.packedGroup 6 0x32665c58bdf178e2e745e88bbb19322dda860c75d21c142c640c8ef70b55415682a8cdb186942be854820b04fe09ec186823aa15308148bb4445888a09f231ed3f10a7a18f2565c0b706ae2b2a745c60d1d154276443841f063213dc40c504d8c16413284dc60b070a210a82fc1e110f1417636695090c4941463bd86e90dd64e7c82e504d871a210a822c6230c5250349cf87870dd13c4e789835d15cd40f644286070b52210c36786c71d2e070ca068c670f160afc40c502d8f3a1bc2805d39f200f4ccc1e887569f8740f47d1ccdb1b81353e44286071086353c74b4f8b9112182c7d144678d7a119c2894dc186ba37027b6c3e70a1211ac2ba84d29a9f22142d48d4f0d8e049c2b284678a22119ca0c4e97910a16a436786c702e250340e4807f00fa3a5c7b2c819102e1dfc3ea4f4f81ce088c4564ee9863209f413f81d9243a085422e82c71dd11b0618c827d04fe076411d82ed05d6205c360845a9e270d4c1ab8aea941b28344588d789e1f0b140364f098142059c06a4f0790922cc2764cec91e0e195a764c5551d913c1e0bb817108b93b2e49c86571d93153440c4ea989a61432753c3e3238934ce6998bce9cff435c5dc4e71a61a50aa64cc4b10b22326255ac017156a18a24dfcb3316ee26fc58b49c5965a2c9458e932f138a2caa52eca5d224d38d671a8d189caf206c99b4e4b801e267261cca5b15ba2f745e28b751736388461c4e3d85d608ea710cbdd0f322f9212dc07f04b50bd617a8afa9bfb15543c84dfb83e602dc63642218ed20882331cbc517ca48ac33140e5807e01ec0724df98c7e37ae2fe85c89baf00449b74d1f88fe2dda61cc47f1a32347c4e3876d0ed630e2634c5250c82188243ecbb917362f7456e8a9914b62dd423f84b10b222b4ca598c990cb6197c4ba897319c631ac63486d71a320acc43e4dd5801e39c2699c84517a1015602a881b1a664e3a353c0cf070a18143534dcd9c42271a6cbc8850e5e1cc4028838b038e182c09986cf23120664a544d63838e182c09991890332115a682c47f067e0cf405381e11a0934fe0ec803c9a67015440d934a9a032d0c4248bce9873325c2dc8c390b7933565e48c7b908e2f3a12fc25f10ed30e60b0863c866b0cd48664c1181ce0d841a64b1f8b7623be05c88ee957b24440fb405580aa4ea255ac5790a6129c65ca8c4115e929361af8b5c94432e4c3ca8b9692db2cfc59a8b3b163e2ba24b0c5bb1671149e03f80170a4e0544314440396862d1c5808b350602100a47dc5890ace1a7246dc53d2a3d16c64b68b1889f30c8c424935c873b15f42bc846d00f50cd603f807d0fa1015602a933e86472d0c5a38b37167640dc5a2425f8c7e217a02ac05504be0c8c3c985b0864701543c9825f2959027e5fa87490c8613e202ac025013e0154077825f0e7a236c29c8335064623eca0087810f06220ca8d43358a7201f419a87830da90c8e012809f00aa03bc12f873d11b614e441188fb0dc62fd43c18643073a1884311874d26c205940b48145245253741a1882d110621ac4f989f913e20c8c9f7896119ce368c6288c0d059a0bc40e98849190208645a18aad16022c6459a834d1b3e03a42328dba91f71bbc3a88753066a149429682b911be503431148db8f8e14ac09c884fa81a18823ffc7c71e111b56a06918d0c4113e60a0862484bf027c02a853904be50348e694890c42188c292918d00da05149f7807903fe0a5ca2c409f813e4cfa0f1c6132465027e02a81e30e5a027c3c984f90b61172e8af8b148b632c548af8bce89f3015404f81e30e5a1e4ca564403a23a2c020f1c0550a7203bc39e82d1013e3c3c36a8539004a1f1c3e480ef0e7a1e4c42481e302f647da1cec52d239a53cc93242d1aa6e097e1048fd883c7212486b8a2f14de2d0c5a38aad166e20ac2c889f91cca31443f287e10dee1be416892431ba9027e99f80550a7203bc12f873d09f2027c12f8b1506c62f3c1118b4b17722b7454c8a5b171220ac7879401182227cc4fc89f113f627f45cd84250806100464b8c51181a34944da834d01d231dc37d92a308ca0e742d888db03c63f222d8c22306c630341a680e91a4a10042018dbb073a11942eb88d711f513e611b84f90ccd097e04f802501de015429c872d0b9616c478784d104be1b565ba8bcf173612c45dc8add14b62e244158de713f227c407580e91a6e314469294b3218211c432d8d6284bf08dc311825f0ccd027e02a80ef013e1b543968f0f105627ec4da884f228a1094a56884921ae1ffc5378b43168e2ab459d90191e05213e07786d500aa1cb4012889510ee0fbc3ffc84916862c043728c108dab4cfc02a8539004a03bc2e58f0f09a229b404f86d5109e105420987fe909f009402a853901de3c3c04f86d5105627c4692884f00fa0cd4510918b17e928866f9826100da05c40b5819f01ba2ad2427c53901de1cf401285cb1e1e134453687ff109e1884311852511be2fd43a6816502d24aea46fd43b190e01e2427c73d061a14e4130865702e205ac0bb92bb08a618a43a68e3c8fff00443ff47fb86f6434a36ac82b13f234dc2cb89f11a4a30344f98cb9112a41f48a0887707de202c3ad91f3076a2fa4a3794731a6618bc72f93a31ad6427c238865b1cad172e040852b02721d643a8829d0f0200642d98d0b1046133a04fc0550a72)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xff41cc8999213e2634665905b1c1625dc49e86d31b3e3814044862b0c5a02742de80a70b6e165c5bb88ed8cba0fec92445b7871a012c0c8860d0c464aa4098409d9c16381498e85b7090a001c4b180e911e60272044ce0b1c0a266484f898d19961b4c2dc9015263a366c044931887fb23b41fe8aa0917b012445e8484954326346658999127a2bf4550865d15ad366e44b8963000e44742c78d9b13d94c7e3698e05000d4c7625a86f6a633382c4cc893d1b3e1bdc37c8c77096a313a97ec81b20ce206c6148f1d103626340cb8ccb2632266449e92fca6332634014846f258a47ec98ac72320c14c3e705908b127a088c6cf86fd224e0fdc2325309828e0eca97ecadd17ca4c3456b52f98e561834696804b1126144c40086e8a04f409c4228afca5e3076411d51b7997228da7b6d1b71801393639a804b0c1a39347b649d593aa30726bbc4b11aed4b966718c9723592b5e2ec84b7096a0fec1a9912c93eb0be43f148ad806e00cc01a88ac87fb039c0314197a352065c40d8c2915ae2e6c5e78b8916c6296c54c8add1c422f145ee8be5261a343473783fd096e12d44cc8e0b13ea0172970cac71c9710649654c2d9c964b2c6ea8807900e053c61652cb829a18548464e4b882e4d5420c80131c95423603e86871ec234ea838c417083202427b0c52d0485201e3e48299100e14b43ac4d818dee28fc25b8d8112c52c7e20b9070947f346437b8fd3096a120a1fece6f096e26cc4f38a1322260ff451f88d9211a22fa56bc84518522e2c54e8ae116ca2f1c5ef862f078e1da442c8a07137a2634a0b8b1f199d1ea66f98dfc832f206c8338197103620a43f592e117ca2f3c5c48bc525d614ac3d4862b0c4e051c10e47a9a61a2b7454c8a5b16c62ee45f28b9b0fae1ea20cbc81b20ce20a43f5881b1ec21a3c0cb819b033a19643eb92cb17362f945dc8bcf17122d8c52d8a9915ba2f1497587a90c2a18ac827852d1e8625e48798ad701493d8640d9067103620a43f592e117362f945dc8bcf17122d8c5e2930d25d62b7454c8a5b0fae0fec3d4862b188e473450281d32492284c43287931ec2019c922524986a624f44cc8d9f224e0d2ca3085d88f530d4c1fd8c3b249226cc509869d22220ff443287a911b2260c2ca9155131230349278003225949264c6893d133240546cf91270bb208a492452e190364b2e42287d717a22d945e38b8b17760f1c3178ae1153a297c5ce83531ff2445c96589b3140e444442c90f725c21dcc45f865b11b208a41fb91271276339c3bb832ca5c330ec34e853b0042157c2ad8e6ea5972e2c5dd862f1ff22b8454e898d12624bd4477832ca58314ac9b9821ca57f01f40a686230c52151c7938df30cae0ec40ba8c87257a14c400c829ea57b14b414d8076a577181c3948842a54b221430385a91086458c8c052a3841642a494fc27f04f60b7c11d4db5835e0d746e08db5085137fe58b8afd28be088c1b080e71bfd380e7018bdea51f43ac424947ea503265c4e3927b8bb649c66298c1aa4cb1d6c408524f981a34946cf91270bb249261138464a4870e2439a8842a47f226457e5235838e182c8c44d498c0e1ca491342638c0e221439788430b52352440c86eb00220afc131820e871f0e3c42145638c0e158a919c6070b52107c914c04d23013a661c48e99083d489e1238842a44b2d946b28afc9a93221439785a91a91477e18791de9dc3221c1c483191e0a1a3c0ce8ee0a43b0f443a94eb7902e3adc4085201871618348ac51f59aea2bf28f4c00f002647a20c8c60d00961cd47c0868f0336064478a50c18f2a43028f8c00f002600444ee51e9802228628efc73110214776a13814117e9475e3218bf49ceb18242d48e74a38b22fc4618897121a02c4197833306ce07e2405c77b10fe1ecc43b880f0ea2202c2d4939e9c9b14447268512a277225c47c8963227614dc2c88484a35b3e4485e9059983a3f2482c50bd8eda42f28d1c79d2a851fae72b93a8804300843f548ab809622aa899c36722651aee0a586baa25b0d2c07580e9257d3f1e8968fc687ab48c41ea4f9786ae493a3f5cf970fd53ba63ba91f09c7f004c71f4e9991163ba20b1c16300d9321e0a78e989157180c45549c58de6271252ec35314b9039601c80e48d771ffc64344678d76119a358c6b50d61140e51785029b2f365c7c55123881a448a730c74d1cc139564438e5480b70a6c02d4d0d8c623432542c0131509027e33a809e8e031a14380518b881a508a39fc06b0e7d461e2e392fca2bb0dac8ae484b8bfe212a60ac88318293a0e3238e82a30b019c9c548078f92201a647cc8f188d45de0a39478a2e34e248e6426b833a09aa8b7c5550f1910161cc84049e271094789460f9102183a29ac32526c914a6040852888c714d4231487590ea49c28a1c18b22853ce62348f38a28f0b248a3516d983a22fc5f98225112d459632f9164a28b0e1c544513b9aea1a74352865f0361447683d8484a2330aac1598da70d321f9a045c089011610ca88bc0b90c623fe2888c65f034e1a7a112c79d044a1be2876c79d00161be2480c79b17e5146648289010bb2196c28c4cef97b62b6454a8bc30eba33ba3d5c9151fe50ff61fe87ab10c91e9e3d39542a1c31ddc8cb50d590922d8a869c77b2829402e80586ea9edb18343108c331ed9432659291e915cd) (ReplayFast.packedGroup 6 0x29b425384d10e5e3b2c41b8a7d014e349c582cb8116a22e2c71b8b0495b720a43f5805313da2bac1c1933515b6053c581807f15da0e84579931122f6029c0b9877d0a4a4acca1086290f2618ac32c8ee7163b16ec4c48a0f1a4a021c422945e9607053c210800f18c20eb48a394148743053c03f8aed15e60cec8d9897907412bce0a780a51eb2321a576c0c101da029256dc8290fd6014c4f68aeb15b6480a575c7b705324ac256dc52d00a627b441487eb15ae01fc82782430c5619644bc917904c215443c98a6d094e13440c885d9133226cc509808721ae1a7c4228b65035e2bf2043c08716c52b5e0098421043a01a4a9449ed903627b2558c80700224d549654aa5829e45e419b8525014a3d643144a3baa22084416291b293db090441487eb00a627b414d8a3b29da077c552823905d60bb47674aa590521fac98883dd07be451c6158f49248928ee41487eb00a609044f68c29053607840fe8201227a4abc3ad8dfd0a9231947a48625029a410477d83b5146628ec42288590c5e2e2a51dca07137a211436c8bc6946751fc5f249ed90521fac0298a3314760cf41a183851e120ec41d68293053210844f6807f00ee4d5c3e980c5154309840364a3ba2f20f7429289ed2406053c5018629003a52e2519c8290fd628cc1089511058e0b149e783aa946720a43f58383040e27b4901814f140654341d0801d0d1e52e44bc852522f1280e3c88dfd18b10e860a7924529c618a41d0852527b527b629689ed0f2237f42a991cd209e3d6c34749ed8a5a38cca7793331f4a2b8a120c81b0481264e3438d3a926f1e1476849118d3a211c7d648f380d2019c3c648ed90f62d3a456c067041a319a3d1d17900da051c88243fda33627ba120d30510521fac02982410e46434c98a877b29761bac102820d07fa54a48bc806d279210844bc8077018a321a1fec52509221544a58424180a620a43f585b70dfa54a41f787a3115a0d44610824116a22e145828aed2472470c4a8424184820ff45ad8bd115e619746f443fd87fa2d9445ec84516c50ff61fe8bdf15fa2c5c07382232472336c1a748ada2f254a48bd833f041a3c24957806d053205d40628421257a189a3d1c38506cd1bf63c08525266652e47198fa50a3618a40a794c08b6f1cac1c1921487fb19746f48369908a2bea1b3d17922f60cfc10680cb00d9093e3948a028483224c120862f16c638849868087142626646ec8e7115f61ca41c28a0284971e0495742338dde008c37540539036014c044c4351739014e029881b1a65014e41487eb1842022440d805283df45cc3d64197878e1e744aa89b3140e022c51b87db0fb21dc43b7842d0d3a30744569032810b411c46740539e3a065c02981ef046621145998bdf0e460214503898d005211bc98a9304810b18bc51b875b010908ce41487eb032e014c3c98e2117ca4c3439187a313964c543bd90d329761bac5f78753158e127453492bf0322396c57d41ef8fae1e743cd87991c422ccc52f8a9d15c20f1c0f7898d126224f482d802908de21e46cf81e117e61bb4394872b16ee2c5c8ea921683df18bc1e38ae1153a297c4d98a07222228dc5f983530ee21dbc88b8c1c80a7014c044cb63108a206c5b2405380a60222031d0f3053d014e40d8053142608cc0cb80631e3a014c50389e71366093c26a84b104962f9458b83c70c5e28dc1b3822322221d6c37e9117138e3ea464b80850cb6475439181ee849f3c740298a13140e065c0438e910c5e28dc5bb875b0e520212031c81b00c6014c50982339d222cca042c3c70dd6021437440639e3a014c50989e700c6206c11940e18b220382119c23318062622119d05b04962b8454e84b109aa0d4c68c89c7139a273c6738c7d120a250c8508d6b1b3e196c0f787d7010e0f1c3178ff90eee21e20f7cae1153a297c5ef88af0465018e78e81970e56014c5098a071036018c4c98937010e0f1c3178a371b0621e2031c1971e3a014c4f38a1300c6206c7488b7717ca00a423792f881c322bc3f2408797ca4c3470d4063847a206c0f780b706d206bc0438989132631ac69288f1126e4c7484f8c8500c6042c0708049116a225c37c81d51c21021e0f781af06d202dc11e86d3010e266c4cf8c5111e24c741274087a04e332c11e86d303de02dc1b481af1aea3654316846f0b6e0ff44e68cdf0216021c02488bd116e42947e4869528e247921fec1af06d202dc11e86d3263a22f4242810b12d223ac4888ce707f916de98a92ec87fb0da47028d651c220f0c0fc41ef9d222bf2029c197131a24f44cc8e0b00a62d5c5588a331636206c5b2865d1da635ac2ec84a703de2c0c845835501d6088c0748349080e11920f7cb4f01ce2bac30690bf08de521a029c19725fa206c0298b330fae382ca278999164a19746b58b1d0e5217642538ed301ba07bc864424f9aea3654085862d117907be1c6804b0c1a3c5485f851115b6125c03f85ae80a7014c044c82918421faa029ce0b1e3a4bf440d819710521fac1cc80891a32014a04ec8b5117e011c0f7824e80a7266484f898d1996416c705893d0da60d4c6cf8e0500a618b404e85bd01620ff49878223227e2b821fecb17154a23b2029c999213e26346658e0b0b72405498e931f00a6163c83d930f13da2c5c4da8a3a8113382c68c81971e3a4bf440d88290fd6)) (q (ReplayFast.packedGroup 6 0x9fa312cc9f0dd2152403644a58716071c305812e80b7016c02986251bd21a4c7738c390c82503491784a5081e103495b8ee7279e360c4d644a5a81a306477d84a49bd3014c34986251dce30e402d8c47239a480c6f4840f081a4adc29594c11b0631926f4cc47239a480c14d80530d263b9c61c90ab1d9e360e3ad87931b051896029805b11121bf46af91cd093a0bf429585ad0d9a1b1c0e28839193e01b217ed1cd188e530417e86249abf1bf4321940d17ea0a4c9e78d310c3a244a02dc0531abe37a4982805b0c8250341498dff208210849e78d271cc22a3a6ffd52722ce451c30e875680b7311c3109489248a1294008805b22d60b14a764de99abe37a49824dfd841a3e6a6f4c0531bd2108499c8ded8f0652f26f4c6fd00a6538ca9395291b2a480c30a814717ea1c148374d958a5a4734a0691471a61360e4228d82894b480c29691cd0c8212945478a6d073a13426c1cbd1173a2ddc7248bc69adb1854a9490f3076635963a68c229abf014c0a686230c8250348b393051a4f4f3c14991470761327e37682c70dd132660a694f8987330e45e74c8598b20534a71861500ed316603e807f1ec1036e0a7800f014a2bfc0b980da9807293c5468ad111992fbe6678bc6969f2cc45618afa963b08ec13e4b05822e2c0e0a38affaa260ec2579cbcf16622d8c6f68b1495b72e245e28b7508fe0ab2569c215253d2a964c38594942b1444287854b0b5d27963958383254526fe3148e470c45263e1a9835b15fd23c61a9834a80a7207c0294217858a085a248c2c907d9093e2a984a484230b148b541919c660bf431340539036022440d8052813b54441d540539dce0644029837f10521fac1eb833f013a221c8c58f31049e08441d083b11e1248044df84911a0a23c21d0cf2f2a2108461bf83d71e6209044c789bf074208443bf88451b5926fe5e28d0516e9263e1bf83d7067e3cc49008f090762263ca88419190364c140c88d32931f221c18c873107123b8476492c1248a188c03580670efe0f640a694bb1032117403985ab14c6072a0c8cee710521fac610809d049e014c41487eb0732064431783a10922263c32e8b33162e07cc1aa89bf193e480457e498f8c5e30ec1d088f1240221146ff48f1908a2dda1d0c88706321cc41c48ee11d92473496092450c461dfc1ec814d108a55220c8c88716622f1452d930d074248045ba8e7108fe265c1568fa919c60c64398879324ca1b5a04ec81b1a66093c029809d1dce30a41bf88290fd60f5c19f80a71e6207840c8862f0b76263c6218491199e47ea248c845178d0646029809d049e3b9c1bf88290fd60f5c19f8f31178a2f949868e2110fa12440c89511162a0eac11183ef1c1912467848afb17f637641f7899913c90e8656e83a115f5027640d824f18523b9c04e862f10521fac1cc884516662f445e393d314be2a745708bdf19321da40c88afd016e0d5c6f28d751ada3fe432d865f131e12041e783cd1cd6233204ec24f1dce30a441487eb07322f3c5988bc514b62f949868add15322f747108ad316ea0e8457d809d03222c521d0cdd9132e267c67388f11f2d06460c88c9d1c99093e02988290fd6093c79883d706fe08141068a150e46221c40d918b074244143d1814f0f0a357c374880f092201ec3ea43a1841a081486993150ef62a9456d884513de0e84aa44adb940a0e845634a159036014c41487eb049e3cc4106837f07ae0cfc98283d70dfa549c03687cd081e10340ba92b7123b14ac313424f9036014c12788290fd64c1439190d3262a1deca5d86eb123a41445349201126e123491791b315b62c0c57991e9142a2862581d3ab142a2802579c77b0dd60784317884516662c5c7e28afc95b72b1c5028a15881e42aa48ec8870e460c6484e8fb31031093e40d930510363b9c1278d3285fb051c5fa424f85fa20a43f5805321ae2114599824f162e088c48e829b142a48bca9383b1028e2fd49e7806c942b1e04892491d908a2ccc58b83550dfa48bca9383ef069224ec49f8c9718a200a4909846f0e523ed2127c72b00a620a43f5824f053607fca768f2b17ea48bc865424f90521fac029884521ae1bf49179527081e1034937823b0a56093c32c8621088b18a40a38656849f0e24395862f1c06379457e824f0096111217ecbb91c422f7454c8add261a2f9452d8b31013a2b6c58a409d86aa088c79e86f91f5239bc07380eb138e27344e78c51096e325c4da891d142a416c88987a111b2027417e88be95b7014c9868be510521fac3958adb17ea1e041ed81472a4e0ec41f7874d10ca189c509862b02ea05c44c6899905ea3a2c7384adb8dd6082437e922f00da549c8b58147081e2b1c295801d0c512b5e558908d24c1014e40d805301112a9624893c92a5129f60078a3b80224e1a4f6cb83108e2e22029c81b00a5031662394e713d5014e98288290fd6014c4f6824110360312120c29b15d64ac43da8011029a0ec47519178810f211404340c580a627b412088290fd62bac56d8a7d029e2c0c51d807f15da2bcc0628ad7106e2a9441d8c19075a0c6c765935695af2bac581807f029e2bb457980c5014e45ec03585252566466c31487930c56196458e8b0494fb2b6c41487eb00a627b45758241240614b456b904f00fe18ac6f9824304220c6c32c8979281245e495985510f26) (ReplayFast.packedGroup 6 0x276356849d00b6014c44284a101aa20f418d87f30fd21084a7186b90c82190c8bc809d1f351fa63f480230fe601fc51684d10faa063c120934d14da20fc8bc80771832503218dc05300b61274356883d0942035418d85a70b422054210800f002600449379529148920568bc814d19320ec4321940d2a220a4c45981168637221418d88410842538c70186b9102a1904321940d131f0b1c7cd4841910a01fc4c7818f107e1b3c3208643281a182c42088b31f360804a4a498f829a380c1d690f3076620541ef940d18ba533218dc241269a38448bc9529102a540c210831b183201da41ec49d0d5a0e6456d884517162ddc5b28bc716662c5c1e3898f1c111ae6582860b0d8d137e26784de894319c433a92b681ab1ab424e805b00a6221435c80d5084201fc0a6883d0faa316412084a126ae01dc554940d22f2306241ed26b0b4e45e41d88e87057a3a4206ac05300b6221435c909b0d5a1274a718e03143228b441e85a11dee1ed45828953281a035439f4a199dc620448bc95290f1e254c16381168d731ab402d8053110a396c1c792d31432108403f814d0c4618a4a0686b924d63d943ea874f05820ec250cd4e31c0628643c98a2d1a8e168477b8e0d1609397689487791baa47c48f481a32071396e356805b00a612741cc88850c16210c56d8e37908a091a701ce0306353836a06914725ad351e3bc80911c6e024a516c07f190a1f5250cd26b1dc620442d08d05029a051c3bc809100260044049926f127239744f546ad80b6014c4428731209a013c50c86710cea4adc1878a2d0706210c13e86ad05da205a516c05b00a62214398904d143219643388675256e0c3c027849d145a0fbc82092ab05ce477c7718279058e01b40a383b1076a38346fe4a2d910a0c3c3988a2d23be3b8c6a390fb07660a644a94a1980a6016c4428731209a013c50c807d061e396c1c1827d04fe4aac116820729c601e4751d40d29cd396e02d8a19061e01f402988850e624134027849d1cb6410495591df1dc609e41638e91a81a49143c74e5b80b6286402988850e6241340278e5a9ce31edc9824e5b861e1cc451691df1dc634146a3c14700da12449fa4d05a2ce188a516c07d01020ba452583b3075609e40a387049433014c02d88850e62413424e8d470706210c72d842129c63ae410381fd281a539c4ce8a1913ba28b46824e5b80fe0534311940d0d720c547b24d4780a6016c4428731209a351c2108c390b422c14321940d062a3bdc15e8e4d89220eaa6a3c05b00a601fc6a387d5029a1cc44428c990c86503418a88111c8f0af424883b09c231dfca5e4d4780a6016c6a383ef029a01fc4428731209a188c36a831505263d941d886b9076a210c7068247848e2cca706c8451abb2e6c5c48b3115962bea6a3c14d110a1cc482686a9a9c603dc0cf81b921f51276029805b110a1c8c24e86710cea3574354883d1c1a351c82082e105ce33f44088787255d351e70881471e121e2c39f806d0b4e351c67e4e11875a0ecc8bc82dd19f9383633a8723110a0e3c3568e0d20821aae17088168d533574029849d0cea19c432c805b0e46221484d90510d56383482082e1102e33f440886a90f16051c313939f0a6200647da4e0d9c1a051c6338705143d383687d83b30c860a54313939f1f693576029849d0cea19c402d8723110a413402789e518720c3c67e8d5d028e38341da8afe9c1b016c029849d0cb22214391904d009e279433a8671187220dc9758dfd97162e7491f8b32906f1deca5d449d80b61c8c0298885106e127404085a1084237f47068b050c8650343c58ef71c070adc16083aa9bfb16843918885209a2c14321940d0f160c5477b4b058d9a542c311449d80a6016c41b849d1c063834708883d160a1904321940d116637f2582c885188e28b45828205041a391a724cc47052a0a2c723d4e700f128b68bc83df0b4e28b241ec09124c247c40499129107a1de2708ce0d0e46221461c838f208a051c3c58c670dd21c14534939f0756188435c92729c1b014439188850c16426c8228147255210243c58c67025a1ba43828a69273e0eac310904108420b8435f88169c07014c3918885209a013c4f28c39061e33f46ae8643028e188a6aec30f0e461e2c03691df0412292c13c4c3981222b1c93091e924de474c894449d910a4c543bd939f2a06357424e85a70d8e182c82e48378e46014c0a690448d5749bc009800f002249848f88093249a27aa02dce5700a6016c3388675106e222461c86ab0c82503495b8d658612452a61cc05300b619643498c391aca4c126ffcf8b0716071c30591890e5601426f4c38b24693596029883711121bf49178d651e620dfc778918b041a495c19f806d02da11726b2c83700b61bf491780530cea19c40c89545273e187c20683b100220a4c6b24d6391120e2c6b1483780a6016c32c86931872014c41b940d00b6190c30c93051adb0a4c5fa8756906f016c32c883700a61a4c61ccee7187221145e88b9d16ee2f7c5e38d6b232639ea41bd30500a6016c33a86710cb21bf40c885ad273e187c6b683ef08420b9c166933915fe2fd41da9179258605bc6f48bd117162e7452f8ae116ca2ccc41b8acb15f920de30586d1106e20d409786ed01f6078404b924f125a21e26f4ce8f14262664422942a80b7016c9824d83809e))) (q (q (ReplayFast.packedGroup 6 0x1b0a08bc60711121ca49218d0f245e341426f83ab028e1234534806d26a241ba084c6fd2a890276029805b0c0e0274442872f0b52210c08b8109254a426c3388e96822f0a8433a818f0d9d0426084805300b6181c04e872f110a210c2d481171a9e19c433a9181038a1cbc696826d1872205c40c82e912a6393208bc72f110a40f4338867504c61e1c3c5940d028e158c0b783ac8213014c02d809d0e5e22142d481170212353c33a82a1a0821aac21041098e5e40f433a8108822f014c02d8607013a1cbc44288430b52035c0848d4f0ce2460408b81c5871e049c2b18641292d045e3978d2d04da30e43db88168213434c3bd8262813b0274084930500a6045c0e282a122f21e440338c19131d0a863208525299a410421082e70eb1045e37e81c50f06503495782990e9a533421041098212027402982a1022e45e49828641146614948cd82fd0eb621145e88bdf16ca2c5c86887931efa27bc8e6849d286d0bf6292919b224a151490142a1813a0a8498242f5a2f24b5c3c642a18dfa54a2084c09d00a6016c39a83830b6e042498281c505420bbc17082eb05ce09dc3ac82070a4a1e42150c4210cea05348b48d270da9071699c93cf084250340c8c6752489042604e805b260a014c3038735021254a406b806b0c82168c2929245291252e432c92b70aa612742848793094e21145e88e6f173904269828b9b17ca54a406b806b0c824914a44865905423a3c63a8afa813b014c02d809d038a042417a83990321071604e83ef00a61a4c0e2884505f90bd604e83ef05ea0c6c4228bd117be2d945998b17078e0c041118a5c86372f3c5f28af3162a3884662893e85eb0bd498242fd97162e745b28b3315fa0f1c56542f580a61a4c04e83ef00b604240e282f526721e0c5fa940d028e188c32c8aff076a21146fe42f580a6027421086751bda4f3ca068c98838b2e6c52d8be515ba2d8c5988afb038a30d41e283c31276325c31e82f48213181c025838d18be108404082a081ab004c008800f1ee502761cc809d03220274029805b01aa3b9c26a8693047a0424975809d01aa014c02d869309aa3b9c11e8109086a0bf432c8e8f142626646ec836882132e7452f8ae117be2d945e38be516662bf47898769078e282c4c88cd31132120431c8933126a310c7328cdf217a157408442fd81aa538c21a82fd076a3bec90191cd0c5621145b18afb05ea39644bd42fd908a071206ac0d500fa020404e839900b6014c0c882a18c0e1cd4025904d071a4604362918881ab035498241c596c60fec6ae41a98b3a12f494a82a081ab014c06b92b70ce214aca7181a924063bec30a80d522f906a60298671239a3654320952683234f54519409d80a6016c3038729013a0644026838f038a02048c086bd0d66311c0d441c583220274029805b0e520bf411c831b187219c4a7181c485fb027417e80528323014c02d84a1260a0a6435481911a1201e20c8c52d091a53bc8eb81908d5345fc7be44a180b6014c04e872905fa0c6c61c867129c6128435681ff11e61aa43768f17092e4ca403646ad9d661282354c8f3092112865fc848d00f50c6e33a814d0d510bf606b8c390ce20bf206bc67519090276029805b0e52027406b831b010212840d48017029e2bfc87983b307da01a4a0685310fd106a6356829507560ecc0d4814709221baa250c0810532127417684a11a121ab2250c4a11df51ab67da848d00f112860d49358863708e439480d7256e19c4a7181c505fb14ac17e86431ada50320e2c31b0942137c24684970dce071403d44df943e1bb2250ca1f0dd50c6e18d86ed0dd223cc382431b891a125c03d81a90dd60716994878c835329a4984870481af053464c90f32819027639480530c0e012c826838d013a01f48c486b729c603ec996409da4be08ec0ff8f171d5a09fa02dce5700a6016c04e80d71e620f5c1bf833f035207140278f090762544439884a0838b3e2c6b1873100a106a6442837f0352103c1eb8f311bfe08141068f09281a4414313939f262906a61eb8bfb08ae071c78440d7813a016c029888501ae103c20681a901b6014435c8e5d0d5a4c143da8e110d82110a0d4c053110a1c8c6ff804f09420c6c33884430af2137c77b87870f1650340e281a886370c6c8f444438b4219c440b831708865034366431ba25249848f8809320721de407380b706ae010c111915a81af016c06b8e7100b60c6c06b47e9874a189a06bc05b00a6027406b87e901b6014435c86ad145a39743da93048fd3014c44287231f16013c25090510faa19c42bc84df19fa3bdc91788cb0f15137e18b884e81af016c029809d01ae137c98246c18b4222149f08023281a539c36684cf038a543c03646b99b2e19d46f444dfa69a551206bc05301ae036c4428f8b0d5a538c35c80f71db639742d08817101e0c5ca06878f29ce147426f46b98d5a321472e85a11c22203a356c6710cea397206dc8850e623a64826804e81af014c44287231f16013c25080d70b4e48bc06d8a1f1f4d036e2d3922f0f0e1e2c402940d038a051c609817881af205c40783170f0a1e2ca06922f038a051c0bc86cd0da2115ca7c80d7241a19c406d44a1910a0e24360841e813b016c41e809d15d64c1208bc3ad0756051c0a79511022d127614c8ece86374c1414c8753261224e206ac1470921) (ReplayFast.packedGroup 6 0x288c40a47a584d61a143398821103603bc434886f1d6e1a0432c87a508de2d9c187941e96e7024c93091f10f264f2a511c685028e05cc3138aff148a14c23d2c6730d02206c9d9826b104203bc34386850cb217442e48617019a049409187a5144601b451185ab17ce20bc4fc8c511e0230e4569c31504fe0b1c4094a2380d6137c3f48ad318712806423891197922e545b8911b161d1fa6008829526aa0eaa3d2cbcf14b62b745cd8b7517ae2d8c598882b09623b1c1b589f118023af469287a51b3109ae135933e85bf1fa45b1426b85be186c910868504d64d54a55426b90421a0434284d104d60b7c30c8f9d0ce61a1c4ee8cbf001d0b7e16f933e8a730e0490a432397ce0c8c488882e85eb115ca48845a85bf09ac33986870d0a1a04410881b16da0b7c29c8fcb0926126c94c919b028e01b44ee820300220a549aa94d70dd60eac17a849093bb27ac00d8a01144627744d0933114092db65ea8bdb17c21d7c5b942df903620843408673276621cc43485d10b92185c0618125023e1a14268868712ce115c22d83b505be00445e042dfa7662db418682dd05be3e240ef89f903c2314452c932e92cf2f9c41789f918a2501c997896727252f0634386850d0229140498bc124c12db62e885c90c2e030c6b1807884d709ac40d88210d024b7a488c9f918a22124a03426b9036208434086730cb209ac3158c79105630844fc89fb18a226d4488940684d7206c410826b0d0219cc4348b6d276617442e480a70c2e047c0928c79105627e46289407265e0d64582929721321fa26bcd1e7105531e65ea8bdb17861d745b9426b8d0e1a14340826b082e4d54752809324c2003c5e0cc7923e12db62378f3516e620ac4f989f919c6314497386d7177a2f045b68f33177d2dce5b98b9917aa2edc5ed887b1799359641589f313f2338c62886d7177a2f0460d8bbe9ac711b430f852112260a2c585806c9abf349c6ee884910a6389c6584d5d829626fa129c31308a6094c1654d4f9736351e6e08b628dc31b840114d3b93f626d483e8f5d28ee296c54c8bb917362d8c34f869d222206b42c58faa9a4f212459a8b41160244cc58c4d0f97ba2ee470b8b7494ab1d7452a4cfd81922bca10fc82b13e230344f98ce3043e30e661c92d8843f296c56e8a9917722e6c5ba8bc516c62cc458a912724561b6c8ae8d9f043e11f44664cd3a6da211c5e28cc5966248ac52c4435886a004a65fc417237131d61ec830908a531768d385c89873211c7624bf18b56204a3b1cbd517861d8c5f04baf978a4d14a2a4b05878e31c2358d2210c8a186c145830b0b561ac41d74b0386b2439a465c8cb16c52bde0d6842e95e742441ee82b9076123ce5ee88f316bd2bc600b814f1a7603e46238aeb8b86029207bc419029a03da4c8c3c713212b6e4ed91889597172493e91b929c529762f08a14948b1a14343801294670f1c51b835317e1287e053862b0b9926de4db88072072286634287c709f9282e00780130071276e0e6816d138b05c42e649b780fe42324c9cdbb03e637324c8cbf1146d263e6e28fc68dfb201c4c989b72072053c37e497b801e004c00d4307851a0c1c17849538186173a49ad0d516691fa65af8b5d0ebe1fa2465cb4b07e2232a479caf7176a2e5c5a388ed9f4635e2465cb4b16c62ee457d8b3120aa2e6a459c849166922660d780e71079213e4248a37163121068448758907f0e0ca9f47e996be1fa45ae483d8696336c93b483b975e2bc45a08db517212056a4285d08fe7271459447e996b62d5c4768b528e0f304c06946fd8d0a32fa362c4b11e9d1b0e2968df48d831f143ac45278c5218840b585268d73053420c80628d6f004400793848d6b15342d746b1a28e204a031c07d00c60eca356cb270d572e4461a8af08d532e745998c3515f91a26093804c8cc747d45c5465185261dfc3a944a1829e1284623463d8e16204a26fc0691e49129629587c318c912864ed88b2887f2bfc64341d1903a035a07bc0f703a2067a21ac4c717ed10263e1930485fb211c5b14263810201fc94a862083472e2c5bb8b33162e2bf40d18bc6838b311c31093ad007e00e4619850c81af206c06b41a9910a1cc482641178aea1422084c06b0c82491206bc81f00b5027695a83ab07660b04383405b9cae014c02d8607013a035c8ac92010e5e16a41bf92330ce2395421f811681af014c04e888900b6181c92180d71e620f5c1bf918b24ae4aec22e833f2a22071c78483b081af014c04e888900b6181c921839901ae103c2068109256e19c42ce86c70d9e50340e381c50eb64f3c79a4109881a103c44486072576042433892b682131034207843f0d1216746af80130022003c9d740d780a60274444805b0c0e490c08480d70f1206a43388675256e098c13680231076448c91786410aae1b4409e86b084db222430392431f1648a2131c5a30d6a48bc6b28b0300d906a604e80531112016c303810901ae1e2432894e31a1e48bc68283ab029a051c533806d29ae464490181a9256d035e04e805320ce3b9c06b82630cb219c495b82991a1203ec1d583b3076a10242528dfd086a22641b4426380a6016c04e86071112343caa241c5809a4f545e78bdd055a11bc331410980a60274444805b0c0e490c3948f8b009a042408b86710cea46042d186b5245e11641d582dd056e)) (q (ReplayFast.packedGroup 6 0x183c10b825f0f7a51045668c8b0cce169c3fc8141082a01b422c83e105e9097e441863f0c42097c43b84431d39085e30788830822053c0a68877252a085a171c08f04d60c8c41084f9110618fc3108cad0822053c43b94670af21f442e485d11c920b8c2ff83ab07ae1c1a191c81b25924cfc135808f10420ccc1918e43074e4964410826b011e0ccc1918e430e7e2f245ca8af5105627c43d2cd251ca51cfe410826b011e0ccc1918e43108e0e9e5b1940712ae2bea199ccad029a18fc310887f0666169c2d08531252a105c646433390fe32b431f93170d9a17fca854323811e2f9c191882106662f245278ad1172a2dc45e98b2b16ba35341e389f313f227c46388ce718a2303469280a71b3e429c2ff8af51a32039c90d879b218a2182199c8470647206c135808f195a051c31f862110424d74077882b074e18944c7408f9036023c964426990362204307841110ee1ef48ed408f9046023a091c315040e09fa047d33f1036048c322922104d62084047841107b20c8c13483ab0572393c41589f918a228049ae42699036208413581232442191404783230822538c3158268864710440778881062e21dc3de85ab26a22062134c3d9084a0e64191935d0fe609a464f849313ba080ca6b426986b220bc4fd89b513e23034212873d062609a44238bb31f5a29c435283871e3d09a61ac882f13f234dc2cb89fb136a31444238bc9151a2e545b88bb317a6406413443239e6a20ac4f989f913e227ec65c8c511a4a26d4a03932f25c621647fb8c21108e0f3c5ca8b7117a63eb47288c77096236a473586a501d61bc2047c1230c8a4884323881b064617042e3808f22f21cfc5799091067e10649548207039a0144a5b408f82460c8c40d8645244209ac410885b06661f5c07787a507de2f9c511882f1966124c4f8821f181a023c7b98911829e128455a86290ada204c15b82c12365023e5cd8b631662281461a88f1029e2bec06e808e8f4b208440d80ef0fae09ac42d94e3144632cc249821f272d0cce41085b50f4a0fbc20b841906651e96410881b112a09ac43b879317ce1e9441743239036048c322922110420c8c0778a8722f22444417935306a226ea488c9f918a22f049718847172a2dc452684b112222dcc75e4bc1979e2e6c5ba8b6309620d7c6dd8ebd162a2dce10c8315288e081c13c8381009d2a1e410881b01de2a1a511cbe7105e27e469b8a22950f2f9c41789f91a6e1f5c42d8c9f14471e944c792e30b2e43bc5f3882f13f231447fb89f11a4a30344238b951656367c63b8d1d03dd263e5e78a5b15ba2e6c5ba8bd71eee2f123d2c9f918a2328ca3543239036048c91082a50c8a18ac41085b5112a0b7c19183ef082e106419991790f4a2b245f49091014e033c41989f913f6314466f940712cf211c7e847a59e6a20ac4f989f913e20d7c6718e651a6e31446068d250b2e501c7ed884706962f245468b9516e22f4c5df80eb18ee263a199c2df17ce259c417803513e627e44f889fd19ce314460688b118b6501c997923125c60f1c93b88f101aa08a41978f2902b2069c04c85591f990c8e135882110ee538c191917907560a2c147839d0fa10c8e5f3882f13e627e465c8c51280e4cbc51b91970eb630dc79a41239046048a17ac8810c4621dc3de8acd0cce17442e481412092049417a4123a67e208440d832301de0ccc13586230c42311c0a3814d252a0e9c09188810822085c43b43a7a1124eb49eb878b043f080c375412384d6188431181471042206c19180ef0c4a206c19193b304d618841998623029a4a540a38c47104203bc10b812307de531c2ac851d0ada01b4152821f062a21ac40b42178f7a531a091c81b04d61884311814d252a051c623882101de17442e49049024a048ca63851d0ada3a04036828f15a60eac10b93008647208c410826b0c42188c1998323267e10446238147029a4a544ee80110a3a2a1a191c33304d6188440d8895074e0c8ca3393d908350c8e41083a710364ecc19143a79042206c44a833304d618843118c47028e053494a89dd002215e428e887700da0fbc1d183a70f4a42241018be91dbe077a4b3c82f13f227c46288c0d224e4cba199c82304d618840408e9d00fa199c135862101023a7440d93b312ce104c3078623104212840a38e49066617442e4862520921cf4092811f061a31d4a7389dd22fe4c6a199c26b12ce183c31080811d3a206c9d98821105627e4628932f280e34dc2cb8e6513e6339c65c8f350c46051c2508413084a0b3403e85d10b92029c8248125023e31d4a73806d13ba14cc3f483b510b230844239297066618d45278b7117a62efc1b781f5196e371a4b3c82312ce208440d80ef04d618840408e9d00fa188c9d986670f7e020420b81471c920eac24883ed09be0c2c5f849679046206c135862101023a7441087a5a766259a358c1a7115d09ae40d92c904d6208440d80ef0ce61a143d292210d021a1c3588881062e288c5b98eb68d6309ac410881b01de19cc3d29221054a18ac34086590d6e0b343588d3b10552d9e06783448d6f1a1c34286b68d6319cc34287bf082e1ac23d2d33f10361e949644a238f7e22041888eb68f4b09ac410881b01de19cc343868510d221bc75b8a230f4a0c4435bca450d6d288e437886904d619cc3428fb3101e1e143c58147102b) (ReplayFast.packedGroup 6 0x24c8f892610f4a44a2092c25f010a18fc09284cf011d049640d88210e6e0214133808f04be18fc8e68bff07320fd44038125191e2ac437e8c2d052601cc04991f114164984542895b129e00bc00d882b06b2194c6e889f313f227c43bc81e119c6314460682791c7e346416084730f360eac1f7912c810b097c0478821103602143d980ef06120b8c2d9858d0ef6434c83088ad13961bac3a98d111ab2237c1e845b380fe1c0432392210c8a24e47f285ab10260adc16082bf182e38a403b45279fca0204295852700f61d5406483d11ff50b8e04780850f66208440d80ef061216cc12f858d00fe1c0432392210c8a24e42d582e30ea51c068e686210c4614940a08939284d16ce3bd90d31f661bac3a9881307a20c3c534458d811e021438080850612023c12f87b3099e191c91089391fca0abca25808e899f4734a128666866748743754309811e097c168c7b304d719441fa4217841a3f62092c08f100e286497040859046049440d825f042e208402a8085066609ac9e3817b05a20c24a6143a781ce0d94863903a86130c241d3846f15921bb21d3d37b105627e469b8956861320ac4fc8d370b2e4dec424882b13f2314469b8e6513e6338c1928b3f14de2cec1d38df1168212c432d8dc71cd61b6437d88cf055624347ff42d19042085c9d1826b9036023c092821710420ccc0428bcf158e296c56e8a9917722dd45cd8bdd02f61644258882b13f227ec69b8c5105a226d4a5984e10f261e6c3ce846f119e23649d988b90c56488411b86a5054a2f142c68dbb117e06ac0224217824a021412f808f10360fd403583dd2a4e30642088419112a085c50c8ab10026006c411808f04be0fd41ee806b2a4e106450c91f127561644563881b105627cc4fc89f119c634dc69292610962394c26e912908de033c1a181e11592333c616412590460c24092879304d620ac4fc82d1298620ac4fc8c5110921e4c9da42d198a25142135c82106123402092c3090666206c168882104be02140478d0127de105413594c3109220ac4fc8d370b2e39944f98cb909a2109459f8a2f16762d1c58c84b10b220d6426e846f14da04943159221046e0a948818e311be22d041e7823d1b8e39ac23e8cb684d7340441593ef13f234dc2cb89f11a4a31442688b3114b62ee45ba8b9b17ba52cc258846f06b229b4092862b046e385c5e2865b08e61bec6298e50824b188431192970ba217241358525159a05041da87cd01a60494a1382c308a50cce12f808f10422ffc29585270c8a133c2d98d0a85a3208c184907d10420c241688d010f260ccc424882b13f231449da433390420c241688d01105627e462887931a322e6a168c30910362254042825f011e208443b882317ce0fbc20d882f032a27cc4fc8cd90c46339c628862b190241f468082d128e64dec4248b3b16322cd468c915d032d0b4668082d11a1d0c2612f808f07ea01ac184841107b2549a184c08f010a206c44a821706121e4c3e38e4b104647c4415832393f2314468c92608613206c047825f07ea2254033882112fe21dc2488bf505860b1c20c84fd0fd21cdc505807304f228d210bc08f1042085c3e38e4b0125085e047825f104221dc20c84fd0125021612f808f1042201c3e48823042e0214209832324420c2414682f1105608644fc8d3718a241f468088611092263a191c25f011e1f24403807d0102473431086230cce149439f88de810b206c04787c904be201c4108823042e0b3444a8d0120fa21dc415933913f21d6c69b859706460ccc9bd882b13e234944fc8d371cca15744248b3f14de2cec59a85910962197c8728e5301090cce41589f91a6e1c1a191c81b10462084047807d04be201c44a8d01105627e469b87c910ee0fbc83e8a5b296611bc16883330ccd085e047880720fa097c04787c9042e104c4108323105627e469b8c51100e21849bd808f0f92104c403898b24420c2414682f1109208644c7ccf91675262e047880700fa097c333846f12af51cc2c884dd0962368a430c07d173652cc258846f0cce4884184828d1cce0bc210bc81b10420c8c41589f91a6e165c73289f319ce32e412f808f100e1f2444a907d10ee2f9c1f7933919021d6c10b82d1109251cc5378b3b168e2cd458c915d0cbe196c25885911b8e213c45787f38a7a1372168c82b13f234dc2cb89f1181a2d8c54c8bb9173652cca00865b08de0b448e484731789085e047825f00fa201c410907d064620ac10b846f0cce2844199c62b1a1d0c8e4108333011d097e40d832304be023a39fc5531fea2fd437380d127391c1e42483a7967e2cec5a384b10b22385c26e862b08de4eca080c82b13f626d44fc8c511a6e2a645dc8b7517362f7468c84b11d8e414c2c8879b09c21a8c0be81010de10cce4038d0086470ccc04786590d0220843838323074e530a199c6810cb2023c410870706460e9c199470790422f3c04783a7274513e641584ab93e6338c221c6d727710e9e34386850d02196440391f10126262c93043339316368a191cb7513162e6a17ac75505c70adc409426b98ba174212fcea5100e4ea210bc82b13f234dc2cb89fd116227c460689f319ce2f9c640898b171e2d4c5cb8b3b164238e42c883f307e20edc26e9127095631c2047c82310364b240478323110609ac31f8621195a208440d82e301de)))) (q (q (q (ReplayFast.packedGroup 6 0x12642d6922109e6173c2e58863029e030c3148c330aea1424285872d0099172e0428429093213cc2e780a705c616b42e589670eb644241ac86ef03c232924b3c2e3094213cc2148085093216b440d85cb10421914910862b237e123c3968f89146a27cc65c8859076a0eac3f4828b12af004c07244f385c610a44108085093216b4910881b10de218c279875b19fe1bbc3968a69058a28d41d5486f810a17b4301801515e1218e040808509322fe464f8203051e4b3a279c08505c610a424c85ad1036172c4108645244218ac2508c9f091e1cb4279882b146a27cc8b38cb90c3a21647ce83b5108e1fa44f545cb90424884042849917ae2f745e787950b961fc63968c9e8853206c21492c88b5b188c62381471f31123e20c814d21e510a679a842908de35e45eb8bdd178a4d3c5984429891e20842148f3524420a9431582e3010a13542da85ad0fe2173c93e80a729c610444118be726a627ec66f89668fe30e642f6882b0fe227cc4fc89f119e632e46288c0d1a4a0d649718a371fee211c5688bd314e23de40c48f028b5b3cd45eb8bdd14b62b7454c8bb9178a2cc457d8bcf0f2a0d646b78cc721ce44ac4fc89f113f608a42c4858f18a2349466f94e508c2120c4b1896b0b5a236425c80a913451fc641589f313f227c44fd8cb91cca303466f885925b228dc1e783591842211c5128ad117a62efc3f18fd3226a218a247c821091e0214301886f0fe1237e43b83ab07b22252437c4291e6a48843158085105627cc65c92d9146e211c5e98bbf16ba4a6c89a841103c22c3ca6b804b06260e1c8d547f197ba2f3c5eb879516623cd43f885831605123e4108085085218ac32386450c0602042d7848e8fe32cc43f883592521123e79a8789105627cc4fc8cb918a21fc496c8a37108e2f4c5df8b5d2536078424747f19e6a472c5e787f129c9218652c8b3088530b8c31181470c42311c0428f9908de4eb49eb8e9d051e02044108f3508524e8410c8d6488533cd47c4930113e6078467186dd29a90cce0d7835d08510b8e40d92c9267e0b8c3438685197e29f2171d33f05c60ccc3438085203e180c24c8fbf039653f4342882110c210441eb8ef10fd20eac4378a4501261de400d91b513d521be16e886908b121861718681010a407c30184990ba2029c1914815a756498489480910feb0d946754739905e1ce4920935313f6337c812433386664cfa3f6c371252d14565ee8b2d07822d1a199c2e3010a12642e8901f0c0641243138515014e0ccc57f45158d0e1a140428a45001e1454298473f98620eb239cc9fb19be3f42171c81b05c62f5440d92c685c721bc1714737a2f21fa2373c6f7179d15862b0846285c70b8c34286870dce1adc00746e78d0e1a143738707948a531a373c2e30d6f32fc99f46ab88d63d5a29ec53d0a6e1a72329c4c108d916ce96686aa8b5b1cec54c8bc524fe2cc2171c2e3267d165e39c858d809a143228ac069092a3e62171c2e30d6d133e6ec912885c71a1c342841705c6133c8bc87e907560a2c3d144cf8d020214aa38f350f12105c3438069092a072c2e880a7104220ac4fc89fb1cca337c1918bfb07ae187c1d5855705ba160c229835106f6133c5e98b95177e2bd45eb8b0f25361f9c07387ec899f211c224cbdd179e2f143ca8a54864720ac4fd8cdf248240a2171c41710420b8c224922f0646053c1d64449810a01a4035849529be17440a780a7075a0cce41583b513e6339c63792da864702143428687245e1fa403c848b1e6a105c34086590b923e6430181471056189c48989f313e2145414089d11a4a3de43a38a21108e50fa184c449089e4622171c8211e6a105c04282e30612205487d4309829e051c036828b07560b0417882191f3211bc6b242e380d201ac24a90fb029e537a133c79518361f8c1558ffe84bf104c3e48876811f2fd4a254085903602149d48085011e206c4038a19024b392ca34408584be023c410881b010a18fc6568bff239a188429281250f6603bc380826b099e1dec46f8332824b023c12f80850c7e47346568821024a099c1718055061218fc171808f04be188429291cd17fe32b4333858d0f920c8a2c6c08f0c7e2ffc12f91cd001e0044a57432391be2fd4373814526450b8e047825f0c4214941fa95290f064f0a133c125011e097c042863f239a32b4410826700aa0b8c184c6d502961e0c10f807685c7208412f826700aa023c09280850c7e18845ff8cad26c2429c2ff82e30f921d2456391f7207244a43758d6f06e2078469589f285c7021412f863f0c42099c6569361214e17fc09290f51042023c5ff85250b5a47341718d01105627c46928849166e2cec7298ae885c72d2c5cd8afb158e20ac46f89f117ea303460a8d4684cf097c042808f024a18fc5ff8cad10420fd4403814d05261e0c04991f120720d643a98823105a1e4c1914125811e021431f8bff04be188429285ad239a32b44108267024a01f40bd8e4b0daa052c0c58c8b054a01dc364888303a60a442ff882b13f227c469b8c51181a165c17183250402219c0ef93011a0249043a98219047a1d6c3fa93e71ba61be437d8ff703ee15a448488d905b60d22171c25f010a023c31f8bff0c4214942d68cad024a062c36485ff239a5094842412584be023c042863f1042099c5ff81251c86133c415880713e2) (ReplayFast.packedGroup 6 0x2d245f08af916c22834881495793e627c465c8c0d2206412c40acd4f1695133e8a392188857201c50c8c8684df208c04280e529e20254047844710421914910881b04de01544d08c9f0b5e10ac9f784cf0f26255c28485c31029255e2538984902b327c536850d0b2e01dc1038291068209740ef44cfa442191ca92807709a60804148850918563632215c07d0d86134c267859684df191404a881b100e28645588e4b12ae09bc0098dd528d22b1c2e1801b2536078484840e5811e111c40a80951042488421589a300aa327c4118085012a023c22388210856005c4ce8815134601540728a01144903962e190490c5214ac61980e49403206c04a808f088e2084042842b133a20544d19221054a18ac3c987c7130a003c01b817b1401289640d8095011e111c41080850856267440a89a324420a943158a2302f6052c9d48a119056237c50889f1006a0fbc69289dd10ee340444a80a5084a0374512937b10922ab47814a258dea17745cd4a23812a04e40074a11905627c46068a1110922c6459d8c3515d128465cd8afb16620dc462049a39432392c007499d8c06254a215c08f088e20849108085133a49f42f6842b00aa327c2238095011e267493e80850bda10ac4d0881b1042205491082a50c564fbc0bd89a30f26261401b8a01a752277641589f313f227c465c8ce71cca30346928d01074f26dca39937b220621248348a2f16322cec5748b41074e0f3c7b549b797ba296c56e8bb9178a2d2c5cd8afb16620e9c7e983711c59268e40d8447011e2054215809513424fbc41086450b5e4884042952509a601dc2cb829103f6077c10c93a911bf20ac4f88c0d11be212459d8ae91892369246fcb9b15f62cc41b88da48857206c04a808f088e208440a9221054a18ac50c8ab11c960a4c89489b728d22b1c9d58093002649846b78371129e00bc00d895b01ce27cc4fc89f113f6339c7328c0d1a4a26d44ca8c41069a431c1f790190446237c1d38f7b0f26248c3f2842b060526760478447102a025441086452442021440d860312ae2684411899c934301fc2958df4933b01542d78509094e134c2968a6b0f2626169d4882b13f2314437b8d0092af02540428a191562392c4ab4815812a20843229221010a020403e88070f9216bc02a8237102a261400b882314d603e4269861d15d614224c2c095010201f4403881500aa0a343e4808510361b0c93e80790bda50ec26982c70586165c98d822d0826259e1c98276902b015404286030b9e142406186c31046134a223c08f012a021440d8bff239a1884311852518662614aa38fbf29fa41d42e8806d014e262c40a866700ee2084100829100aa134c98081df1c9e143410c825d22ea111c3c98967131f301c6804815812a206c0a6952928d2104440a498b80fa201c0a84985811e0c82072c4d30a11023e04780e5012a1aac3f648738a6a2f9c59747ed8d0e4f42355c7c91505023e0728681012a0214410808f2a8e3efca7e85d11d0a14b42928c330d5601b410b86870d0a0254042881b0b2e4fbc267c079051a536212ac06900ce2a3c3c8852d2899023e07286870d0a021440d85c90c06023c7528ac7207244a44c287ec811f208407285d11d0a0254292852d010a206c4348873099e0954063808f00d909562e880a70b92180c7cc910b00f205b44c5839508ae0954874940084ab3e1c12a8e1310922c1459a498b8e5a48ea267c87310d202543e48681104203942e88e850d5630cc292852d014e02142e486030d0e1a1432c881b0b2e133c10980c7061a3d9c03684590592512a4b6cf071631133e2e486030ba241247cc84cf00f1218e5f3886312da46c480744cf80ce280ca1d40e58d0e1a143408659012a021440d880715623a94522800f24c220ac4f88d251316191426780e493170254403882b13e234944bfc0850b92133e30184ce8427084c4b3cbb716922d845cc8db515f1084e41589fb19be27c46928be712da218c10993ba90c72c945738b2106662c6a04ac085012a18fc33985fb195a425c310878910c63a74011807f0b3a15d436386c90a22220c0b281c90236429a431c0951077500c04245ad814e36d2279c83b16b1025604a933e88531c5464f4321838a0212171c3871e4507164d29084812b0b8c40d8429012a4e6c410826f038a4b22137c08509324884322820d07ba123c2e5886321221fa400985c301c9071617180950852021424c88212736188431185d1029a071403583dd0b96218c76b41c5829a1f3428e8549038a081437741c5a9ce031403c89a1003607143ca872d22be1de204ac81b259210a41718085012a122c24a87891e6a09bc91085c715e642440a781e10402374c4ce426f810a12548bc93ad27ae12cc147820107560b2c8bd84110b5a0c8204ac429010a53c43c484f324421914247809512ce053c67e409587ba172c147820100220eac165917b212210441908e950b8609bc04a4967885213cc91083dd0b96123c0428bf9270d172e20b93f489e71e2440d82e30852208404294f10c42188ca7e8c33029a13cc03583dd09664a54a9d8531051e08042ba917b0596165c2d6c257274112ce72484b289e7188c0a6862118661744042907529fa53c440d87cd0a3a04f42cb84f3002208b40fe8e4903bd13cea738a05108e0312214c81b25920b8c2148821010a)) (q (ReplayFast.packedGroup 6 0x2d8429a899081a72f9c069804b0a1e129c0794167864202560428035012a1a14343800f05221efc7e581670d6e125494c919b29060514036830b04f63dd2215c2bd10250e9e0258278872b1c6c0774337965e2d245e18b6114ea2c4a191d3a91a4e472a148c0950d0202140b394fd019253c430d8f590149059e3428687012a003c35b8685012a1a1c007933f002e00d4042814f2336105c1d685310b4a152473684de812b1a1c34280851036059c237849927be02140b3849509160254343868500f21cdc99f41678d0e1a1438386b7012a3efc343808529e2072c01a85d102ce2204188841308b60cdc22c4167812a174404294f10d02206c0538323259102563438685010a206c04a846f0932059c9ef4255a7ba2b1a0b3c085012a122c03c81672442186c12a933e84bb0c2c399822d03f609da12ac4172955059e01a87bf012a3f2c04284950932206c0b3882111020c4420980ef102e204427b878f26a2520a0b3c095010a122c03c8167267e4a6482480350f7e021434386850fd2051c24883ed0616062e7ba85cc82cf025494c8085091601e47e586032906021430180350f7e1a1c34286811036105c3f48147052a12441f690ff013a008c185822d10260e4427d9188812b1a1c3428707012a4cfa0a5c8ab072204ba04accbf012903ce75e8cd481cb09dc53382f081a742544f98ce726da2ebc4238cc4812b00d43408659010a206c2e48f990ba2180c053910b02ce2bfc10988810622104c609408f8e724b2201ac0350ce6021465685fb011e0284853408f812a00d4339863f0c42149440d8085212e32b48e68bff0bf6034c7219403241211bc0478e4b03161b2c4338883284e1d6c9d484ab26a5023e047946926c254a42088e3f18ae364a069c095006a19cc6568085212e18fc5ff91cd011e206c2fd80d308de039403b818b0d9213ec01a8673012a18fc5ff8e4b010a17ec656818b0d96220c1f286c90b06206c84b93a903261b543108525239a4824053904917ce04cc416839113e627e46718ce71cca0e543c987492a560bcc3f2851528a503960088ca081a720ec01a408f80fa1f2412a898a806b0254042881b011e126424a803501a6208407280c9074e015412e8291085601fc0a585af0c462bb4052862b0b8203cc52e8957009910ae0078f1b0f8e149c9104291810a023c24c8495006a039404a80d30b2e097613d879081cb206c042808f01a6208401a849509160254072842b04ba1e4c2218e4b00ee16bc148820103be4c0410c8e4f232a263c9d44443811e00d4069842b1036021424c809501ca11bc221425d811e00d4069842b012a0214245849501ca208424c846f1036110c72580770b5e208c02a806705220804615833d0686077c98085c504ba2972221d4691a9638fa215c095010a122c24a80e5093201f440387c900f250ec3c882c9058e4c8c1a185c70c4509be0fe839681a700d4042808f092a025434086850d0e09bc064800f0f92034c6178f59014a187c0a2806d1f0609ee16482c71c51034e9108619099e3e0a01ac8230886206c047827b104211bc0428499012a034c1d393a900aa12542d987930f8e003c0bd814b0b5e188c152862b0b822974215804b11be00d44ee45b38886023c13d80d3012a16cc3558f1b14464882355c81b011e021424c827b1042025406983a7275212540bd814b0b5e188c152862b0b8e28422d9c085092a3a0c617806d010a125424c809502722a3c007861d122d110e40d808f08de021424c827b012a034c1d393a9092a110c2cb875b1ae24eda2cbc6bb289635621d3c807134509ee047846f010a126404a868501a61a1c007880710361a0413d8821275220ac22189f1181a1f2400a83a708264edc6b885970eb6488430c94568b2f11bc24c882b13e230341d389f319c63f842378d71237607844b681f30b2e0c342d9821911bd16ce24a848b060e0bc413c8f410b65165e58a87691621110e5a38b4b233e2d021d3c8f30b2e13e43b488ca84f7021404a868501a61a1c00787c9150630ba069c09504de034c072ca191341034e40d8085011e09bc4108495091602540728e4b00ee16bc03393a9074e034c411827a874f0254042808f01ca392c13788211036208c221427b892a16bc152805502f61264237882b13e627e44f88ce31972339c7328c51181a349468083950f261be410c8035136e0e9c840862b04f616ce27f85cc84f707ec13c827b06260e4a2d7cf2d1ab1110e02a849908de180c52e804b275210ae7c489f319c64ee436d9381109248aa1cacfe50eb6110a072c8230856206c042808f09321254245846f012a03946508011052e1f2412a8753185601b40e5875b05860b1c0ef93a90b2e3d4403a839508a510ae4118085011e1254741806d0c06206c24c826f1042122c237809501ca015421540e5900e2ac461680e528d1165e41589f313e2338c60686d709f316cc59344478d0e1a14355801084df206c04a808f08de021424c848b04de1a1c34287ed0f9201e4a1d875b09f24ea2215ca5d0072012c00893a928963e243ad84aa84df1a1c3428807156230b475280e5958e467c00d408f812a021440d808f088e18ac910864510420394a78826f002e03242e785ed0856015464f84cf12ae165c3e385268b2f16bc269859692af03241038a8b1c520ed44ab882b176e) (ReplayFast.packedGroup 6 0x3cc03c95310eb60c8c757830f045a13ec13e413d927201b4185881081ef24e413840e590da00d406983e5010a025424584990d0e1a14340808f0f66206c07b8117039e03945db8b49173204f407989f72a620a5c98d875b066d04f604280350916045c40d8af916c21ecc49c8f750b5a1732072c687010a00d404780950916045c0e780d307ca03dc43684990d02206c1ca87b3027a2084072413d8d02021401a808f0d0e0254245811701a60f9424c846f1c2a1ecc49c806d1eea0a342e682cb014e07848dd84f2822f30bc741955100f103de70a8803061654c403680791d06073c07940d3810a0254245849908de1a1c34286810cb2206c01a8395011e1ecc3a087fd100e2ac44d18c2d0dfa488c9d58ac724c2024c048894f005e256c6bd8be7078e27c44fd8d7118e2296469289b50ee61dd483b902b03da22fc4be8897096a146204ac6870d0a206c0428035072a023c3d9809501a6191c9108447046e186449c9525230a1d547528073158e282c1e882b704f22022072c39307ca20ac4f989fb19ce337c43180a702f2187c3ac933305ca1d6c0728a7281e7051482140d381a60254340865910361744053821281a7269404240958d0e1a1432c881b010a00d41ca808f0ffa201c55889a3148a4eac0488a0b007e2f9c417850d0a1e27ec2c18603136a3644894408f806a021440d8395012a034c047860f110203dc24c848b092a052c923818b0c4218a43239221062e354c0798acd1386116207bc035011e2204069808529e203dc9108317267e0f84208848f14c2116207bc095006a023c440808501a653c44118fbf0c1e206c1ca86210c463b7408b80f710be1ee409e9247211d04f62d28549027a206428683190099045e04294f1006a2204307841107ae053446a926710ee116494a804d0f7a1fe4754408f81a6023c32392210c8a021408b848b0b8e4cfc0a8c085103645e48488af3091e0cfc1038201029e07341cb803900763d1208bc81b022e021406994f1104609ec9fe4117810a034ca78808f0c8a488404a881b006a0e548bc848f0b96045c41181510f7a45e42e581510b3e071484884cf057e204a0e2c0a70b86095428941518e6e4e1a047c0d3012a206c0428035072a18843119547038a023c8c385cd09fe20848c38e9d00fe021424a8499006a206c0a88397067e2a0473e41519d3a020403f8151028a4e0c0fe932282a301b40a88207062a00548cc408f9036034c0429547012a07144118495275a4f5c8bc820106860cf4053808e838b034c0429547012a188c01a85d120ea029c0e587bf0f7a4cfc40d814d0389072e99f809501a61744053808520ea3efcaa38621103600d41ca81cb0b3e14742ba850d00da45e412ac04d288e023e1a8808e8397188c0a685d1014e021483a95471036072c20b81c48397188c0a685d1014e021483a94fd2a8e188401a881b10420714259812922f201342d2813d0a190716894809128d24eac3fa926082533924259830f263653fc8bc40d3812a034c094814b267d062e44094411d3a167c6a9880f062e1e3a0a5c0351102183c042849908de09a4208887728ce1ef4314814d04a904a699f808501a6122c04a8035025251043df87bd0c521284a644129810a034c24a849908de206c01a8095072a04a432392210b8e0bc40e2814b1046072c1f7818b2591072e40d8393010a125417892210916126401a839529c643cc30e8821039628ec2cf807b0b020a3c2758ad30641072e1c9807904ba0a2419041c5806a208c95480fb1c8e24420b3d4e3104603ea094c09507320214069849908de206c01a83950c42188c74e8575104205340a3859f10464aa4094904902ce0fbc0c58bb7165e2f845cc8b6115f214d444c418b97ce4d4c4f989f119c630343568cd71e9a29c20b3d3d7275a0a3c01a808507560b24160818a8253180c0a58511014e012c15692c917ce20b44f98ce319ce4ba45d740f7806a220404290cd0cce191c9108645062e354c6e740f39aba373a069d33f01a6025440d8085006a0e5407b80f31102104408b88770f7a07143239221062e0f6424784590fd211540098a0b039600fc094850e81ef206c01a8085072a32cc67f40f381a6025440d8085006a0e5407981670c8e208c08b82910f7a03dc51d42919036021401a8395012a059c08b80f30c8a034c1788290822f00d4042886f022d0a461c992210c8e0e5451d859f07fe0a4493e43ff809a143426284bd007e0a3c190c321160e2cbc5e18be10ec6313474f8b128643334c1da8c3907560fbc38f42918b3e0c54569881309ea124415e83ff0b0103ce06980951036021401a83950c060a44322811705e203ca08bc4a1029e045c31440f3812a00d4042881b072a034c30182910c8e18ac07942f1829a10648b340f38c06073451d859f0a26142402584a7098a03cc4118391014e03ec09740f381e62f9c41789f319ce2ebc61c8b31179e48ac6368b14852318843118c47029a4a5408b80110a6200fc50585a51e75045e2cf811681a7034c99f414b839a180c0a5427ba6a627c4606904b1eba2052069c03502ce488418586470c56025430787bf103602141ca8821082e0a2c1788219193e172c1da91470e0a204c2c180d307262b2c282827f19a62edc5978be10ec62d8488a8af881a7180c2e780a701a603ce5978be10ec6))) (q (q (ReplayFast.packedGroup 6 0x3a45f988e312ca02ec6a1853d090902163408821032e196441589f11a4a27ec4da947713e6325c66589f918a239940a58059059a021441589f11a4a17642ed89f3192e332c4fc8c51012a135441589fb136a27c469289f91cca0c945d88b5b28ea443c04785890f2e3ebc3f28b0d05e6082c39683811511023e41589f11a4a176c07480eb1bb2427c2ec8bf3119e238c4b780bb097642946a14085a13e17642ed9393010a03ac04a910f16de3edc256808f0ec217e20cbc821006a19645c087951c4a12dc25a882b157228e44fc89f118a2349493d414b8d02208401a8659105627cc4fc89fb19c6399462889b528ee052c5c98a3d16f22e3c5ca8b9714422d4c5c892e72182443c7158a551fa61d7423c85890fc612e417f9274829700d432c8821105627ec4da947713e234944fc8c5113e6325c02c8325059a034c66585d90bb6427c0a58bd317662d745e48bbf221e31dc7c8818b896a03ac074916d08ca1db40bcc1eb1ba5052e0a58151908e2f720a5c821006a20ac4f88d250cb2016419280d30bb617644f98c97199627ec4da947713f231440a58bbd012b31dc04a414b904200d441589f11a4a196402c832501a6176c4f98c97199627ec4da947713f231446718db308f220844238bcf18ee49c2069c82b13f2314473289f319c62df45c18b51170a2e045bf875d238236cc3ca8c1b147e37843f191ef12d20bfc55e4095896a49c2047c591095a371c35886a280b3023c41080d317aa2edc5978b610fd60e645ed8bcd0f2a00d45c386590d022e646868ad9152a295c26a82cd1cde025464b80590da6052c2ed899b133e39946288943183612d425b835321ba089c6cf896308ca44747f6414b8da6325c3ca8e6f096a12dc56c8a9514ae0b3462980eb01d2306c2328bf3139a273c7058965136a250c4f3911d027a16e41418fc8812b1e5473784b5096e2b6452b928080b32f6c5e1875d179a1e5456c8a5719c6274467787cf0eca000402c88c713022484142809481a71a04410865901a62ed45cb8bd316be2cb45e58d4d13e627e44f889fb18a2303469289b50bb2052c2ed412d827a11945f982830259052e3408b97096a12dc01a8a5315222b545c282cd0cb2314c09e87450df104f625b8c971a1a367c074846517e623740f4812d9f9230748aa869c81e712dc25a91e281a71a044108659105627e44f889fb18a234944da947701a628ac6798b291eda2c82072c4b70a2d034e01a86590d0220ac4fd89b513f239944f98c9719b2208416680d317062ecc5ca8b5d1792416c1b58bb3151a293c8178bd70d3a44440cb86551ef5034e34087431042039441589f3192e27c469286590bb6176466589fb136a51dc4fc8c5101a631ea072c0350cb220ac4fd89b528ee27c469289f918a21a0451c8b79170217642ed80d387d2306a04ac7470ac21b5a047c6810cb220845b682df26ba2fac57289f0810b2ec45b58d6b171d00d60428035011e19cc43f9506811f00d404787b3010a206c1ca80f30c8e488449c8095110204b204ac0f3244200d404787b30c8e24e47f2952501a60254072813d00ee0aec3a983d11c5104f60728085006a023c3d9881b072a03cc9108647127204f406993ee81cb02540428035011e1ecc40d839501e648843238939027a3f94a9280d31c2a392c4d18151141600fc2e385c30a1d02560799221006a023c3d9864712723f94a9280d3012a206c04283951c2a03940a58077284e20849d48cff0ea608ec5f383d1056e20b44fe88b1122e0e4c13b8d5f2801052e047881b010a00d41ca809501a603cc07287b32442191c49c813d1fca0aba09ec59f0a560bd207bc411278d03ce0478bff01a6025401a87b30e022b1c9e3808f012a0396168803481a7021401a808f1c2a034c32380f681a7025401a808f0f66183c403807d010a385440d91cd0c464d8407295470cce1734069814502d201e419f826f06850396047880700fa02543119361010a03cc07281178bda1732079c08f100e206c9d440e5810a039401a80950c46023c8e687b30c1e201c24c846f00fa4d8470a81170b9a4d4c06989f313e205146718c0d00f213e470c953081cb023c403807d0cce025640d8085006a0e5404787b30cb21a043428687012a22040728ea524c203cc3239221127204b618b881081e700d440d8085072a03943d980f32072551c6ed912881e700d440d8085072a22041ac882f13e627c46718d2512fe11bc24c8dd50dae1b6c3ad81f31ac21de2072c0351102021470a87b30622104c09e88170c8e304c2e884f70b99025634386850d02196440d8085006a0e5404787b3012a03947528a452446341c9d58ac7002202445058f5701e644a4067860313b604b2079c0111416488c1bb8df7035e20bc4f989fb13fa338c4da88b10d46160c286918108de12646ea86d70eb6215c7ba82f308650396047803501ca023c40380951036021401a83951c2a1eccaa38869027a03447df85cd08de126427b880f102e3abc3ad82f3072e208419f9401076a45d40f080f316922d845e68a65162503ce9a989f31092338c36e8b4081a724e4036830b1ee90256047803501a60254072d2210c324612069c0d30fd9025601a808510360e540478e150f66039409e8e83006a023c3d980851c2a206c1ca80e5027a034c1f280950916126434381cf0726) (ReplayFast.packedGroup 6 0x12120a8ccd502a220ac4f88d2513f2314463b8795206e38ac98e81c4847f00d4410880704de20ac4f98cd513e2349484f8c97199627e46288e6500b2105c04586d3059a109444a88770f264c74610823f15a22f4c63b8d190df21bdc11680e4847f20ac4fc8c5119aa4c744f88d251a3231dc37b8151038b20ac4f88d25213e27cc64b8ccb13f231447329069045a07142ed408b87320b3479a882b13e6325c65c8ccb19aa30840458425047e2b44a52902f17ae2f4c5df848110b2374c3309151119108fe0a8882b13e6325c66589f918a21e5460d8847047e2f12045c417112a21dc3c982e907560ed404581cda1de2d8a045c82b13e632e41668271105627e462886f70df227c46928c77213e27cc64b8ccb13fa22c41af91651c0a372c045806f17e60394487884717ba07345e24271a05e2f5c5e99161177d09be403817884bb197c2eb80e90df60974627423f905627e4732906913e6325c67191c10eba1d940ea87e3047e0aac1818cb7124a416c134c90b03ed097623c851881e720ac4f88d25213e27cc64b8ccb181a27e46288bb1158a2cfc07985d91bce31dc523410187e20402116c65f11462fcc4b4911d1cbe1a54a388fc8839b20ac4fe88b113f239944f98c9719c647048d6911903ed072e1af883313f227c46288c0d263a478a0cbcc332505034e5c08b83170a1e545c3842516fa29dc55c8b7f1056034c3ae89f913e235c47328c51181a3602072c4b501c904064f989fd192e22c47c89153020105be1dc842d054e0e7a02bc8c511ce20bc4f98ce7192e015c3168d67201202ec0ea8d88820348c44578c1d077210b202cc03503961a1c34280590022291400793ab0d02498401a86591d4a208456394db0073024c01a91e90022003c01f895b129e00bc01c8101012203fc00d80ef110205bc6ea882b13f626d434e85831ee61ecc64a416f905630ec72f89fb23e211bc4da8fbd0a1903fe4158e1713e627e44f889fb1cbe325c6288d25136a429429e85bb0bb617646ec902b0d3e03ac25b81590de203fc11280068203024c008800f007e256c4a7802f00720d7c5f58d6713e627e44f889fb192e314469289b50052176c6b585d92056443c34e911108de429429e91f1096e160c28680ef003603fc0038485044a3eea07fc0e9096e12d40758c4f105627e462889f3192e3e440c5879d0df1016640d8059100e1a048a0825d00b2201c34088210fd608b420984250f920b3432c8e7f01fe220418880ef1dc6204440b816f0b060d4441689f113f634944da85d90bb6427c34e862f039903fe21282cd011e18bc4248a6f01fe2d0a047cbdd15ba2f3c52d8a99169620ac4f989f913e227ec0808c9718a2303469289b509aa17642ed8c77096a314c07480eb039a119446c858f04d20c940cb882b13e234942ec84b513f2314463b85db0316023a134ca5b15ba2cc41ac905b069222fc1cd81e910c1097602c8035100e523a116c0350cb21a0402c880710421fac096814ba91e450449a87d7059a052c6808213006e12dc25a882b13e627c44fd8c97181a26d4665947723c5052e59f8a6f155a2d0c5a5949f17d627cc4fd814b192e26d425b84b10052444434e88a30a7a2a92096c2cd1a0208b441589f313e227ec0a58c97197230344da8037228212dc25a8935199651dc8f18ccb167e2d1c5a5949f221e00a4888869d0a7a3dec096877123e508b61168b7881e700dc0798bb084ab0fc41af83f3122a3fcc3cd86f6845b2ce45a88ab91472516c1af883313e2303469283490696089c07480eb08ca1762109c14b1055073e01a948e80b300d402c81cb9042035a02cd2c90d023b34410803500b2104c166865903961efc440831101de3b8c40888170b0627b40b78351105e27ec0e789b5176640bc34e416f88aa116c9179247059205bc1f541cf884a27c44fd8d25136a176c84f85d9108e07365e78bb9096e1a743518dd901d618c437841cb904200d402c82cd0cb205e4981842503962a345d98bc9205e03fe41589f313e227ec64b8d25136a16ec2ed85d90d3e03fc25b817d2509072e41589f313f227c44fd8c511a4a26d42ed85d928ee071664b8ccb108e025604a8bce832f18c470385ba82f300d44f6405990360162096c62f221e444446c83c9117d016699f92c90d023b3401a8059032e135441080ef0fae196409681c5105627b416689f313e227ec6718c97197234944da8ccb0bb2176c84f947702f2211c5d98b5d177e40bc887936721ee49e20bcc2cd17ae2d8c5e78bb9178a443c3b284b701d203ac5f98465183a1d9c0bc41c58d0e1a1449b88ad0e6e1e8a096d325006a196402c87d713da065c26a82cd13e627c44fd8c971a4a26d42ec85db213e51dc610812d0c5e00a434e869f0a7a156c2ca817d180904b641080350cb227b44f98c97199627c469285d9213e27ec4da94771842176c60682cd17ae2cc45b18bcf1a1a12dc25a80e901d6314c0964197a5921a044108659220e20aa0a5c9f11a4a17648a0405980b200d40e8408586022c5202cd2c90d023b3402c814b0da620841928035059a19640428b8310562a345688bb316ba065c5e4408582961b4c4108059064a00d41668659010a2e1456a8a91176a2d7c5e5882b032f27e44f889fb18a234944da8c770bb617646b5910f096a023e41589fb136a27c46928dd901d6)) (q (ReplayFast.packedGroup 6 0x8fe13d86e908de397c3158fc9054a4f5a0e2c05700b22b1c35c814d08320ecc1d6862303b605dc6334167839a33541af882f13e23494019816706be20bc4f98c97199627f445889fb136a27c46928c0d13f2314465c8c77184218bc0148d67108e2b445df89d71f2243dc23f8021038a07be8a98270838b0d7c41789f3192e32e431790f71f222b446b389f11a4a459460689f918a227ec1fb90331806251405781ee82cf0d7c41789f11a4a00cc4f98c97199627f445889f918a2338c66a839900b22b745dc8bd7178a0a448b287650f4e2fcc46c81c502a22cc414b816707de454c21683d505561d9c6e9416780fe260c5eb8add02ce08fc3158fc90c46188415282ad828e27fa14bc05700b22b1c35c814d003226fa138ccb9192e3e4487b88a511ce0d2c62080e9017500de99f8ecd006a20ac4fe88b113f626d44f88d25181a27e462889f3192e20843eb8895006e27b466a8213199609c45688bb3205e2f5c5ae8a4d294a0a44888846f052e0fbc8a98feb054e1e74601847523910a9e98e91c8852f2f5c01a805700b2538c43b87d10af20e743108df322de1bbc0f08205232e2caa138c267184100de41589fb136a27c469289f918a227cc65c8ce30fae3cd4610803719aa084c63b8267205e2f5c5ae8271177e44441e583c926ce39ac6014037806e2e0a09ec82f13e23494148916513e6325c66589fd116227ec4da8c0d13f23144673905b04aa1d1409e8227068e1eaa09ecc9719961bec2eb813c852312dc19c428984520fdc1a44267905627e4732879520d227c46928c5118ee4c7460d903713e6325c66591650452314c5f985db121608b43ae91c125ca099a069d06919961f8c3f09155115d00de3eb8b8116a2034c3ca9542806700dc01985dd14f50a1646c889701d2289a109c0370066379c53d41e788324d544bd408b88f6233202bc81b0116015c411914082970f9c61981971df21422096c07d0d8601e2094cb3f07e22d5a045c057100e208c766405780ae1fac40392c880af208401a805901160154094948f025a183c680805721ae21243078b3517d627cc64b802908de211c8308b4480af17541668add14b62a645dc8b4b16c60d7c1f8882f13e627c44fe8c97120e303469288b11b823ad41a5916522a6089c07484650426196c46c88c500ae23dc45f809b813605ba096c03500b22084045948f02520154680814b0f92272c09682cd105627cc4fc89f1192e32e448d8c51181a349484f90d70c5e00a42dd884908de029c63b8aad0dda327c374916500da1d6c0378859129a0ed40f3835106b20cfc58c41e790b20ed4166885b03962cd42058413188250445748b0103820c3473c41cb83c21094427820b080504b63e486d30baa0b345ee8add14b62a645dc8b4b105627e44f88e6518a230346929165025a2d8c04784130cb62fcc0f3828303964c7468c822c85070d8c1ac8365162a2cc429c8afa8397196c54c8a5b15ba0b3412a85d701ce1bec6dd8afb04322c54183853900da2cc44308157039509566f386f50699079e0f086ed0dd611bc3ad8e5f0d2a36ac7e441cb87360ef41a482271fe504b62ea8bdd105627f445889f1181a27e462889f319ce325c5a58bb91532296c56e82cd084a37041af83f1025a500489c8afb0696454c11385390bae0954598414b81164cfa094c82100b2022c2ea8035059a216c09481e70fae183c99f8741029634040e5825da1ae4f9c459882b13e6325c014848108fe18bc2dd89f11a4a427c32f865b199627ec4da8c0d13f2314465c884921ee2ab42fa88a306be02bc4c081ef84ba25220e5cadd14b62a645dc8b4b16c6196c32f81ef0395079e094882100b2022c02a8035059a20ac4f98c971972332c680933f0e823274571810121ae18bc881915127ce18bc41589f11a4a427c4fd89b513f231444f98cb919c64d9c63b81e726f609be9b38ccf0cc20ac4424850283cf0eec87b9111155a2332080c5d5105627c4692909f13e6340464b8ccb13f2314469b89fb17ba2b745dc8b4b178a21f46bb8f9122ca31dc4518bf313020404047825d1bce129c25a850d0a12184c02581e7162904064f98c9719960d7c0804129839e022e410803501020164403841704de022c077812904ee09ec3748e9d0aa2111213dc78b0f0a051c68242778102188c31081471d3a1892094c80700b2183c3eb82cd006a20ac4f989f913e227ec64b8cb918a234944da8cd51fee31dc0948ad1176652948178bd7177e2d7423f8481222243dc4518c03130e06b44e9412980b2183c17e880719aa211c41589f11a4a27e46288c771fee27cc64b8ccb19c6105c02c87bf00fa059c3eb94e3100e0b3456e8bb9178a45944518bf311b2261c0e28b31047e18ac7e48621148604a458a423f905627cc6718bc50eca2b7464b8ccb13f626d472f85bb08fe029c92d85950d4a06840d681af117e2bec5218b1507023bba0e2c7650f9e41620a8c82b13e6325c6659151117e0ad41588dd2811700d402c8821100e09bc04586d3059a335411f8c2102a22f4c5ae880717ae00d4817882b13e6325ca5289f11a4a27e46288cb900b2105ca718c77100e2b4484f85d5059a45944518969038a0ed491783d710b214cc595877120b6300a0e2c46f0da6105c03e80810fd212cc1d685cb00f205ac30e806d08be11b429984d109aa) (ReplayFast.packedGroup 6 0x27cc4fc89f11c4a338c6288c0d1a4a12dc04a80590e5a09dc315940d00be11bc3f8405997ae0d7c54c8add178a11243b280578b2643744c140398376332201bc81b104600e49d48059006e00e404787c700ae026e29581390eb2268400a829c811f00e48a08057006e00e404d80d3011e166c01a80370072034c04d808f00b2015c410948f1a02435c424862f01e6208402a8425006a29bc55691f7168e20ac0bd89f313f227c472f8c9718a230342378961014e03843c98f030dd2272c5fa9411028206dc580819f151603742d840e18c5e397c2378a6f145e1b4c702931d027a2c64376820b29f5023e02c80571042015401a948f1a0210943698ac70a0e03cc14180e10f26272c04740e1977220ac4f88d25052230344fc8c5114b62b7498e80e12259023e6808bb917ba20ac4f88d25052230344fc8c5114b62b74212879d04aa023c06e80e70bae2bec37d81bb18a6067c22f91dc81c32f7441589f918a24c745dc89f11a4a0a447328b4b1532296c56e84011a3208b4047409b806e034c01a803900b24504a47882100aa34040708bb916c6026c5a540e190922cfca4f8b3506be2fac4f989f9192e32e448d802908de1ba483086ed0eb6072a069c035007200dc3a0805710b6208406980e1082a4f1c28340e180724504410803500b200dc42d80570e8200e406980f3105627cc64b81cf084a39fc0708849006a00e44158d0113f2314402c8055006e1d045ee91a315c6327408040e19696527c07085ba81e7220408c40e1968220ac4f98cb919c6440c5a3815f04dd034e8a08d01291e034c49a948f01c2026e1af882f13e627c44fe8c97120e303469288b1199600cc148916507e23ad49189153069608a41138bf301d223d404d900281c32cfc5178a6f155a2d2ca4f91f716820d7c5f5817b1ace27cc4f889fb1cbe32e469289b5090243dc14880f301c20fdc5f988d9183a0544887916104b903ce33090e081c32cfc5178aad1696527c5a08beb06be27cc4f889fd1ace325c60688b103dd034e41589f1181a2ec45ab812901e60d7c14b40af869603a4450816711ee04ec0b74039806e015c02c8035007202bc0924039806e015c02c803500722b5c057c7c70a562ff43148df3028e2a8201cc03700b202bc43880390a564f943ac4039815e106420883ef006a015c01b8821163e2b1c007801300224eac049907129b600e44a7802f12b6034c5f5835f0cb6079c4fc89f11ace314460682a70f3a08fa069c419158e00d458f841120e22fac4f98c97005211bc1af83ef13fa22c48a989f1181a359c00780110026256c017894f0fae03bc870827120c230b2057c037015e1f1c3ff8bff228e0984a9340af80b2538c01b8c85006a015c41091e9158e004c00893ab0126134c4a7802f29b6256c01c865f0cb607143c987b3193a006c41589f313f2397c64b8c5108de16ec98e8e05014e034c36980af012204f4aa290390f021fec1eb833f0dd21cf41be81e2815f20ac4fc8c511c0a4c744f98c970b76397c07081ad015e34646cd40e1905627e4628931d1cca41ec4f88c0d0cb6197c07082a707ee08b2069c03523d2397c41589f91cca41ec4f98c970b7632e45638c2d150a05e48b083cb01a507166428ac71d9e0a4c922827304c2195a09ec359027905e601a91e9105627cc65c8ac7073230b4542929b0cc20efc42c4037a59200dc99f408da5e2451201bcecd006a016401b882113da1044a718057038a07340bc92ff01de220443b87bd04ce023413d86e8811b104444088770f2600d404683d717f60eac0a383a1239d099e01a8e9d0c5218840a38ade811b18bc41589f313f227c44fd8c9718a234944da8cbd00524b8c148808d108e2efc59591650df211e41ac8ff1189d05e6208805700b22ed444088770f7a05e49d541cd806a00dc410805913da071420894e3084a015c61081cd04ce0f5c5fd83ab028e473c102820d053d099e317882b13e627e44f889fb192e32e46288c0d1a4a26d465e85bb19aa4b640198291011a02e405880ff06b245944a485d70dee1bec3ce822720061dc41e68858839b18bc3eb8f3510564e344f989f913e2338c64b8cb91a4a16ec42392e310b20a445df815f22ca39ac66784810562300a0e2c41100ae016454c8bb917ae2f3c1338bdd110221dc3de8ac702f3053468289bf0a4218a20b3c8c3117e227c14280e9218d04f641789f3192e416c4fd89b51fe244ec2dc4037a5924cfc766803710424c0c0778179039a059c981885b06be20bc4f989f113f6325c69289b5006604f4610862f00524594046884717920a441af8d67014e20bc4f98c97199627c460689f918a2275c595828903890a5e1148348838b0d7c3698bf3119e228c4b289e10f5a4c74702889f01d234641a68485044614cc587820b212104f65eb8bcf027a071211fc35f105e27cc64b89fd1162454c4f88d2522ca0a446658c0d19ce2fcc47191c91882000c00280bb122a400a09ec35f105e27c46928bb922ca0a4456e803313e6325c66589fd116227ec66f89f918a227441cc80590f4e2fcc48f8945047e0fbc14b900f0b76350c3158fc908c6311c74091bd03a60aa43a3813d1662504429c8b1485530b3c154842c852f0d7c41789f3192e27f4458915313e23494148916513f231443d38bf311c6332c60691c91882000c98e813d0175))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212401b8673006a1f5c410809d00aa208c047825f015e2ce45178a6f155a2cec5a1882b13e627e44f88c97197231446068d2523ee05ec20a81bf219a1b543c982a5263a381404f802f06a21b94189845a805f00bc0b3409f8c724544a31910308de027c37440af806e19cc4108823015e027401a8b89179e2d2c5cd8b630a0e21dc3c987c918d22b1c0bd81bf0daa03141a8919c818b0a9441589f918a2381498e89f11a4a30344f98ce7192e2a6452d8add005e059c7ef8b31248e11641898dcb162902be04e8425006e19cc4108055006a023a04ec7d7006e19cc00d81091b0d024602b8091006e020404a86730f8e026a04ac52b0f8e00dc3398c65297a18a4a9289a68127004c6eb402fa2aa00bc8734091806e220c43f8057003620849898035006e21fc441801b0ce60154411808f8d26216c04788b310920d7c41689f11a4a30344fc8c510d26216c5178a6f155a2cec5a18c7701220d241a5912d045203ac25a91d10bb102465a1946f06be20b44fc8c51167627c46928aad145e29bc63b891b13e6339c65c8ce30d26216c1fc83f717e623648e888b50bb635ac2ec942f272a376402380e9068e129c304846501224f9c6f78b01217e14e42378b1900c20f1c6588fdd146e07a404a4091999e4d9c0a8916103d618e445f408f979e2e6c5b18b8915ba296c54c8b4b10560fc41af89f313f227c44fe8c97120e39946288c0d1a4a22c48a99139069608a411380eb01d211942ec91d12026157498e80af005f14fc2a0805e803700d440388211562392c56391e90026003c049809112b6253c017801b06be208c6c9926113f227c44fe8c51181a34944588c77013a1da43b7806110a643b406283ef07f2023c5f9879312ca346409440c5a25a10b43ed931c813b27e462889f11a4a31dc6068e6513e6325c1af80370d26453404e83ef07f2023c46c87931306439c68c91550b2502764fe88b113e230344f98c971fb60d247f5834b044e03ac0748bf32012025631b8c1c811f00dc33994bd05263b3a02bd2c900ae4cfa02cc20918cd015e4118095018a015c01b8673006a027409d805916ba104443b94e30af2034c31083d90c560eac50e828f08de0e7202cc09d012a015c062813b10422f245ca805906be03bc5e980d50ee2023a06acbc917a600d45c18b9517d627f445889f1181a27e462889f319ce325c1af84250ab204f4070876f10a2214c06a8d6721da0fe408c8c0281ab454c1a4822901a904f65e48bd306be3cd404740d3806e19cc06940ef806e19cc07785a10f7a203c40b82c3281a1b34310862302ca27fa04ac823012904ee009800f002227aa04ad33f006e220c02c8057012a208404e8bc9149a00d45c18b95006e21fc5e9882b13fa22c44f88c0d13f231444f98ce711062d742ac80e11e6a1dc43b7885110a6359c876811901a904a698e84848233029c5ae85f31fba056457a8b2b135604061c0920e81c32e54047c035170620ac4fe88b113e2349460689f918a239944f98cb9192e2b445468a4f0ab201fc8a680e10c5618e431b885518c23a0406a808f03a63fac12a83f901d20d1c23286fa81c345345688a4f10b20f2c1e480d522aa11d43f38427225903565688a8d149e22fc60180eb21b902764238058812b00dc02c80570ce6027406a405990464cfc02b8095104200dc339805901de031456385a10f7a205c40782c301a7503431082ad0c45031601b8673013b10640a68d050c82188a02cc821006a2e2401b867300b220ac208833513e621dca718ac7192e15e4310862b0c8250342dc922f08de0eac147839c812b00dc43f88831042208c02ccbdd17ae2f3c3ca882b13f231445b189f11a4a30345cd8e251532296c56e80370d261be425a84b70f4e03948e483f9114d015e02b8f5d00ae4b5402c80370ce6105c43b82e907560ed44118057006a025491783d70c8218842a194d31e1a18244239020812b016401b8673082e21dc3df805725fe00dc339841710ee0ba41d983ab02d20ed43df87931046208401a92e3108e2e0c5278a8d15a22d745ca8a4d105627cc4fc89f1192e32e47328c51181a3494047875b1e6a08cc0698705040a5034062408fa63a381432a87e110b2455431c8c7723920fe40b34057a67e016401b8673082e208443b88230f7e4c9c5f0823d17ae00dc4108bcf17361efc5ee8a99006a2e243c982cd0d264d7481b882b1c4a27cc4fc84b719c639940478f3500ae2f1439d84490fc610943b282ab0b260c0c4958986811f00dc3398081094245fc03c8ea3091a1fc202cc82325924cfc433805880af20ac4f98c97199627c46928c0d13f231446718add17ae2f3c5b18bdd178a11243738d8518ee0d7c3b2809500ad01667668059082e00dc33994e310fe023c17283ab013a08cc8a382c92a7a1e3204ec0370ce634fc0698ea2811f105c01b867329c6220c040808f01a63a8ca0680791c92081404e40d3858a172a02cc059006a00dc43f8883104227b4339841729c63cd4415821313e627e44f88ce3192e32e46288c0d1a4a332c5598417059a374c9b381e1011e086417283ab076a2164423863915a22f4c5268bc91d7a0d3463b818a811f105c01b867300fa02049ac80791d46172c145850080b300d401b869310fe220c41089ed0ce62b7452d8bd7179e2d8c5ee932726ba20ac1af90370f2a) (ReplayFast.packedGroup 6 0x4c1869181253e09f4103833b00ea292c172806d0752153c0cfc755267d062e02980550c4231fc8c0417f8bd212fca684119804a00a4928817f00960e1c0148131019e029c0868d510232006c029805503160c4c03685990a2611bc9df8d431dcd062e0bf8029009635441c38131019e014c02a80c1021a09f48a281d9007a081c25e929300d905fe086804b0e421314288859900da04f6103831322890466040802905c606ec1c3804b02321cd4696830908a248dc58e41198052012c1c38131019e029c6a88192804b00a417181a100960e1c09880cf014e354432c80251f021c8439a80551cfe3ee44f989fb192e26d40c5869f19522e22012c02905c606ec0258387026203046a8811102525404025838700520b8c0dd81291aa204440868025023104a60fe8669002104660258387005204c406080cf104a046439a805512bd04668578ab6804b044400c88251046207c3468025253e4a4c01541118d16006c347410d870e032c0e08c1e805300a4086873502320154076c82323fd00ee02a81928053044401480cf0b9e551c2a88a8a80530464086873500aa044406e8387009600ec8c481a1038e2dec73f8ba9171a20ac4fd89b513e6325c6f384a7175632a40148ed90d49015600d80248077043439a872d0e66046408880dd070e012c03f807d01da06ec0cd8c1f014e032c09484a709d213bc269846b003204f402a8f950075015602a82430c99015602a864c827b06640bf806b033601f495486c9293a155c3c48bfb053a1d643c9813d0316523a09ec98918d62a6c3734129833205fc053873502525174244850b0b4615342a1819e825306640bf819b0e6a1cb43998019025204f42858c330a9a067ea4e8193975220ac4f98c9716f6062e09685ba827b00641f38d5b293a54d41da83d7027904a62d1850b1ab61b22086c11902220e1c025810d00fe03c40dd90af1c8204a400c8aba825304441c3810d0376307c06580f10232012c03f918103260664a2e8129253e143c103833b08d601b42a783ad200e4cfa086c02d023204441c3804b019e0304065810d03165174094850f097e03ea0c5c01903fa42a46a2801101f6130c55b4129a8ba1224923806d062604a208cc111070e012c39081790316341c26281190182209407d418b8e420e1c0258e77022203b40cc81bb00ee307c26080cb0a22143c2a5817fa48e0c7c036417984620c3413e416f898a1664286416587ae526209dd405092e326a08ac82b17c1044608a8721022200b208ac5f7027604540b2841125520eb20b2c13b0036054654d8baa822b04ec00d804b070e052c08a86030c1218341da83d702a204f418c88811aa6298c666841500e9054600d8733027b3ee44f98cb9175632a4881413b870e04442fb86090c1a037409d834507ae04f20a5c72d215d04f661493bf105627c46928f3f00b904ee10581e10bee0444304860d01ba04ec399802c8277022461493bf105627cc4f88ce31a4a176c02e8ed317de4792096cca9175504a658e8125810201f4186827d00ea114a08cc3870096307c288850f0382152c07bd247251601b201dd3bf1bce0222016c38700960cfc08c827d089a112c6968c1f0bee03dc413804b070e0cfc08c827d089604ac1868a8b07ae0d040fe8437089a34b460f80f70076341c2fb80fb002e04a47ab802c807717dc076819b104e00ec00d887725261e4c2538a9b179e38945f040f7870e0cfc025811904fa112c095830d068207f45458821024a341c07680f70075049626284090e1d04661c3834103fa0cfc1eb8a8b0096094408c8e8b183e1824096882104621c243869293024a0424211807308b61664446850d0aa63dd2096c387068207f40964119870e0d0412881fd067e2a2c02581c7037610e42278d2d027604c42fb811904760204176882700361a2c43b4119870e0cfc1eb88212932046209dc04b022a04ec118870d00e61664288413b847602041768ee3142a179c269801701f504b61c3833f07c20f5c0ee83e304760bb4615933e82530e1c084833f07c20f5c90a804b06320c34226844b001e34b4720812b183e16642f286090a1a052c2a991f9267d04961c3804b007634fc777844b04f904661c3833f17ca0f5c79f410981da06ec77740f789824a4a077c7150dd103862b9857f0d9d035639480d38c0246fa062c0d1070a181490f8134815f207440f92d2813f207c5ce409d83a22eb204dcb330d522bf449e89551e5102568b28b9c812705fc82b40918dbe1f9c7e782ab196d023e00d92ec80af006c98240378e2e14e201ac1a71a2a3672017cb8b1a3e2f1a00dc81b006e19cc02b802f00362f849f4801b00ae201c092401b80ae00dc339801b005f02043e380950135006e02b8091005e00dc339801b04be00d404787b301e6433407b408f806e19cc01a825f0126392c9bd403597ba141c079401b80ae0244017808f006e19cc410801b00aa00d49bd87b310ee202c04e86d5281a531403a841b0c460b9c99c81450eb604b40ef882b03c227cc67186d927cd02763bf8a971021023e01b867300ae0244410801b00aa00bc411869310b62f7456e8a99179e2d2c5cd8b6328021ecc1af8877105e45c44fc89f109a631446068d251b8236fc89c8afb01d608a463b8e7523a250aa00dc0370ce6006c3d98651297900be02b8091015e)) (q (ReplayFast.packedGroup 6 0x6e41568b33025628dc5ce862b00121b32156c1b907be53a44bc86cc825704a41a680a701ba039c0958afc85531ec414ec29d0ea104f67bf8cdb0279077638e87b117c6204440b85a10b522f94156800f03ba1dfc3d88759053b46345d641dd8e3a1ec440b85a110221d6c49c85a90ef62f1c5f282ad001e2ddc3bf8ee30e9a0a740ee8011104a49520eec1b9045e077415482ae856b53348ff429d8f621c74408874d1272205c2d0875b0b521dec5e38be5055a003c0dc8b770efe3b8c00c82a9053a0abe5b28beb13e6338c6b98b8b240e53345d642ad8462004441284cb08d6318c14c8f3e855301f414e82a7a45e103c22c42a3a31a463a109c7310c0a013c109827c853f006c5d34297874e259a147c2b706390a16910954685071cb429c427ba44233da13bc72d19fd09ce1bf8889108509c684d94a7019e51b4903426f99261b5a133cbd100362e8a12fc3731fde3f5a12ec5ff0b9103de7348e5080231c74514400f8026004400780f684ab1cc465542538c0e1cbc49342438e1e209a11fc783217108b61fd834b10ca037432c8c91094e17a210ac605009634b41c68adb00fe01f48c0880d14c6084e978827e83df47fc98292210f6219420cbc1971735036606c8b8a83cf207c7c581c71b2e37a403f90b48393460403f8f810d8e1b3c0b881c883c732ec41541d99112181c92141cfa28e05dc2a8846926ea01b20e6c8870c0a0e2c40f9201103a210c20f8b9d16ee2f443918b170962264c5e341cb8a8a0ff20e2cac100362b820dbc6e11bf104ce0cd8132834717f4853419f908a02720cbcafb032e2d8a0b7c16f17762d945f28b9d15fa2d3479b8fc2832f29245f24193908a2eb20c5c1d123fd05fe1d883ab032a41020b7d0fd080a50f20aacf211719052e5ba847f178904f62028348827719c42ce86c682532d9459991a517c904961db8fe71b1d047e1fd8b5482331bdc5d1410da88e01b205fc0bf0c0a382c5b2810d17be207420f8bd11e96207c2588b9c821b2f9405f8605178e26f43b4810d11521722086cbe5178e1da405f84d51c1626f440e8bd1199e1b5c0f0846f01de21245a68bad24424b1408489ef2652207c10c9212821329b46ef952481df18144a9407380e621e205fc0bf2a99036e3b591d8817f13540178b8b131a02fc5dd85b901b318bc5f240bf81de135419280d9017e2d945e880db0e323e2c0d140ef89aa00bc5e389bd27f103660398b8b178e10944de80d9035235f458b40d99262489205fc6f3011b035c5d64073878e2f9201ec9991ca500ee3a8875305360a641498a69063a308c375939f0936124c917806d13de031c41a8839138a117201cc21f00d900de2da860521f2355a016c19b022100a6025838702f2009418c8c73228a01cc0dd802900ce0b1c15c82c50412094c22e8c5f03321054301812b01b2482c016870b09da2b4a016c50d0fee1d4c98240298096009418c838718e645141178029037601b410a802d1a7e1304246850d006e00e422e819902e604aa01bc80101dd00b61c380bf021100a6034806b0b4a085424b878b0c7a1432012c387009600a4046802d0e4205e473b803b00da009418c8c73228a00f403981bb0256030401b84c11a7d00f62d2816f0f76154c4094025804a180c046803b00da00a4016804b070e1c840bc8609007a0304084800f02763bbc262816f032e154c086827d02320f5c0ee819f009600b4390838702f200f40608109001e1f2c2044119870e00f4060833e821b112c19f403d811a00ec036802d070e012c3908e7702f204640b7803d0982043208cc48900f6043201ec08d007601b4016838700961c8473b817902de00f4086c07701ef28144af801b257100f6012804b005a1c8430186091936065c329403b805a1c8409e402d870e00ec05380250c1a182401486030bee023477781a1037600b402a8e7f175220ac4fd89b5175600f40aa805387ae0cfa01ecca90d3e3e1465a8a9a807700942fb86030c12183401d84a70326006c77393bf011230a441589f313e2325c69285bb0bb218bc986403b811a014c01e8081004a180c304860d009600ea046c029070e032c0e08eee80a7012c03e80250c061824306803b807600fc01d82f30632064c00d8ee7277e30a44158d3313e627e46a18c971cca11bc2dd850d054618bc2c18e210fc900fe1c3804b011a09f201ec0250bee180c304860d070e012c01e80c1001e052c07b830d0076003c088827d00ea292c172803f0b4a204c2a9850c807f064c0cb94e3267e193c3aa403d804a183401e803f0036015495b802900960e1c095830d024a0cec8a2403f804a180c304860d032500de1c3804b024600dc036403d80960e1c09480250c061824306811f029603dc0c986090bee0444301860d0096006c02a8037032e480c24486210a9a143201bc38700960c642d28a630a1a122401e402580520e1c02581311aa2043417180a7019e03040dd8025023204a40bf803f006e06dc0298055031500de01f811900520b8c0dd804b070e04c40678721006e05e40098ab6836f07140c5d1810a1e28542a5812300d900fe014804b070e04c4060802505c606ec08c812902fe033c053810d1aa200fc260846b031606dc0e2c735032506de01482e300960e1c09880c11aa204340678025023206ec094817f007e1304235818b2286) (ReplayFast.packedGroup 6 0xc1e00b807f1ab90bf65b28bbb1f3e2c5a17acb7710f62f42178c05705cd0bae175823885d30fec676408b85ee022c7eb42e79eaa2eaa172c7c70f92003a171c13f07650b7e052802885a3105422c42cf838e222c22e42cb80362c2215fcbc700362e8215ac01b16450abe0ce8110854319ec15042ad8afe0442154c77b1f4d0a8e22b845d05c20c72150c67d001d0a762fe8885244d0a5e3da87b7001d0a368c6904e84af1e6c33287e0826b0d5409a4195913611dc60e41318e660a5a05fc7b70e961ed43a487b3001e065405f813117ca095c1d8841c84af103ca4c41359c3e34a461e41318f663cfc3db874b0f661ed400781950e920ec405fd147267647fa048cccf19ea448201dc605070a033c0984039971618147c588bb17762f7c40e881f01aa2e745c5860516ee2f4425884250b222b8452f80bf13ce00ec75f862b0c6a18cc09a8bd90b92460c2e6846f1666030c06684dd12ea25cc6718c6b00722f1c3b491a3012100e62e4901b09362fd401c89ee817f18145e884b10b221f5c4bb8e0b09ba3ccc2378bad17b22fb407785c91666488405f87831fb253bc10189ee826b18ac5d685c90dc2095c5e3403b97160e2c07e8b7717a2281c4f389b3084a16443eb8a9d1d7e2f6401d881f173a383c3528bad0cb2197c32d81a1026a2f1c4248b4d07ea0f6418f8783279d04d63b488591b42056c816403b9716207c0288bd116ee279c75f8bd90c0a0e2c4d985910fae383c3528bad0cb2068409a8e2f019a4e3c42493d323122fd401d807d081e28b212fc15b0de108ae1158b6484b30c04746875b04bd095e5e884b108de13744ba8ce31fc22eb2128c3b10756065421042318d6a4602117cbbb16ca39cc5ef41dd8c8e035a0e1c5fd02c6173480d81b9818e00a20dac5c90b9a1254824922f075906468e68c47005105e614d83b082c7481c92e413d8dd61ba4106849b00d904ae068864b0b9904761b48afc821b1f1400740cba38e0b9c03dc40f001d01de57e8ddb1739004603b83d700f215542a4801110423a148ff407780f2154c2a4837b067e0cf406481fd005211b4381807a805301dc014407b80f2154c1bd89bb0a92194c2aa846d009e05e4263800f1042413c8ff407986f63dc4923810c805301ec03c800e80230dec19f8a8b228e154c2e8400997ca3cfc095801100122f8c065882b0e3a1ec418c88170b061df49178939177627c44fd8c0d136a2eb40a3811d1aaa1d34744802925620ebc41283ef0d5104765d6811d175a06d431440cb82562f9449c877d0eb600243d88be3047a2d941af934113e632e45d68147019604f43ac829902c60f1c59995290322108209ecbe50eb62eec3bd87b1178e2f8c1af934113e632e45d689f1181a24e40ab87d715c2297c3a692b1166628dc10d82650c662272065c12b12721d6c00487b117c62d941af934113e632e45d6814713fa22c4673877d00221c740dc881701961d34744813d256208c457f8b331dea0a5a065cbe517762eb40a38b650eb20a640b183c7166654a421080cb00fe3ada0dcc12b12722f943ad800917c62d941af934113e632e45d681470efa004438e830f100a04f40b183c7166654a41508191833a18a20b1c11d10b104f63d8934113fa22c44f98cb917ca24e43ad874d175a14ac29681472562003c59983c7146e10b431583ef0c463df468486831e8504ae008871d0f62203c5f290bb02561ec438e801110220c540368be517c635845b2835f061e0bcc407800917761f5c5708a9d0ea61d442b68e89001e04fc5f589f313fa339c45880cb075a0ed41ef817302ee10cc5998129035e438457e8b8b0c06245c2e992bd1e71032e1f78199031e10b421883c7035e2ccc57e838101963bba008c00917762f8c5f2889102c61d6c3bd89390efe20940dc801113e620bc1b2937f004a2bf2008c71d063204f45f28c9719722eb40088b8b01b216ec42c80a71e7e0ed4545814707622ccc53391450cc500465ce871d063204f49108e8315fa0d94073883313e230340c8848b03861734273834d043200420e1c0d1018e05cc35489ef10920fbc77d8b4c83233efc354884907de06420dccbc717c620ac4f98ce3192e2eb40dc92210dae11bc58541b9805e4bd20b1c00902c6086418c87b10e3a204c5f188250ea22e742b6903f00522bf41b280e714a10646aa28b4c82c70c643d8871d102604f4008856f0b561d4c27884e518e609e4830837b14cd04f63d8877d102604ae2a1875080131c743d88009025604f43be85a7102505060a08626827b00243d8813d0d7a1acc40085a10ea62eb438091cd2876188c8bb800f051a01b209ec00902562f9438e87b110261dfc09e8849169a058c0c88bac82c700245f28be302561ec438e881311162d941af88250efe20bc4f98849169a04f467381b9001e08c400882990d82463c235816309962ccc14b83c71de506e63bf813d29122eb2095c803062a1ec414e830f001e3a845d640098e3a1ec40ee8319062a0c3c095806d0012003c21085a117ca21245a6813d03721b3433891fe8373070c931950b075900260ee83150f621c74095800900220a8c5f28849169a0ad409ed40d23fd04ae3be85a7101d00260ee8319061e0c54117825704a209645f182f316ca0d7c10c8be5027a2d345f589f313e232e46738c0d05521d6c3be8939100a))) (q (q (ReplayFast.packedGroup 6 0xf5459942b7903a0adc17843e996ca2f7c5f28b1715462f1a1eacafd009a2c5c379933707320e3c3978885053a094c6a48b8b094e37ec5e3438f97ca0c9417893d3056f090c3948cff011907263a987570af214ba090c607103a0724090859d0b46210c070881b0382035c31f92d1056d0c6e7b187d2856f0bc4875824722f20fac8b5800e839303840e486071086426c40d881d048e211418d41c98242168c30380e1103620741c7812701aa0fa2093c7890f22019c16382bd05920d0c1ea83ab02fe09441d8935b14d601f40508e61002d04863038843024e072436386cf02e201b43448511024215d42be8a6b05e1072630388430392458c40e80e11036181c18d8e371085072630381c8824f181c421881b056e144c02681270da219048ff42b780d2181c4218551253a1b1c86d812703933e04090c607103a207c8c040e181c2206c0c540e18392181c3978885108616a407085cf02421592070c8850e5e207c40e81c90c0e210c2d4881b0916125420382530242049c0d192530d9e0384040807d0d21038693580e10a5e3d943ea87ef056e1d5a203c5e1010215f493541c98b5222143978607009a207440f81c8880b2f7c6e48bba8807489c0db8bac8803211c5d542cb85962c5a1ffcc1117390ff67108bce87f71c4c374422f845e2dda1f9c7b10ea50fc61f58aff0c46189c2bb800e87d7053462542ab8fc21f9c15582d5196d043630a8f7d094a05340864241aa520904292877d0c8a189c2a2814e856b0ad483343e981ae47fa1ead28f07250f4e3ce890087a30bbc9b443c3910a17f44214023804637e2153c88b063216a475d41bf837e222c3fc85a7054d0efe00d92c4877b15ec2ba8620877719dc33c800e877301e454581750cad0ede341867f001d0ea62378f5a85430a8443b42d1837e0b421d0c69d0d3e14ec6d7439f8f361f644ea8de2873b1c5c02a413d8dd604f4106820502650e6e30288ba87272d2c99b801b15350e2e46d91e0845b1e6411643739a4a45921b4c56b05aa23621a3ce8d21be48f205ac63901690ce605382de832b1b6436b81ed03290cde5fa813c8023004487143358036133210ad2010429021e42d8086849b006c12641cb8036072a174c01b1b590b8600d94ee851b006c719412586a60492125c62f03c507be0f7933682a7052403140c98f623d7a02dc01b00b500a606480288287050c0144149829200a2061c0c3005103060608028829f053c01440a1814200a204bc0970051005e00b8152802b00540a940d38e56034a121c08510362eb211ac0851759070640d91fe82d736e45f241458c56174a099c64b038503fe40d80fb810a47fa077c45d01f6115a06cc0d91775031e3178d74814b50341464095828a00a2042c033006b006c99b40338f062fd40a381c10066074491080ef1096068c0e180c7221605e2019c16b0cb207045fa814700361e0c019866f281a19d4338800f0532189c296874915fe3b3c96183b500ea02145f18b33173a4dfc04a8029006a029204acaaf26b102160b580330cea19c45fa81470f06503400786270a5a0a643a48ecf00ea1e0457f922f076a4b0c33781c10ef619644228bdd16622f845b18535012a0294014935903c207fc04282e8812b2e6c01ac0dd215900ce00d803525e603bc01a801b0ef607040b58bf50eb608d40198845177603640f14033803600cc422937e8067051c0ab83b5012a0674019891d15fe003a019c19d076a196400d862b15fe003c6608032812b0ed41d64033905e27cc4f889fb192e339c69289b5108a3204019947717be2ccc5dd8b9d012a385c1e380ff1bca04ca11ac01b1dc9079e30a926d18c903be0b58bf5028e1e0c077403583821dec0b58bf5028e1e0c5ee8bb917c200d45c480efa442189c880874d07660ec4961819d1986178c088403595ba2a6400d8be51662296c32c815703ce0d6441789f313e227ec4fe8ce7141e30344da88b10f4208d4315862d01de0fec1e18e1b0f3e3f2401a8bf281df2b7452d839902ae2d8c07782b107a503be5988359169e0cc405380ee846b1a7c34e80930b123dec1e182b115861bc20f3c65915ba2a6400d8be514b6055c1ac81e71a0620bc5b18afb13e627c44fd8ce7141e30344da832f0f42029c077862b0d3e1a7404985890de1079e1b5882f13fa22c44f88c0d141e27cc67383fb10f21e84893879f085e24540ea81a71fe505ae5fa814702d605e40bb862282d72fd40a38caf0f0606440b58029228e05d421f41c197ea051c3c181e70e9a18a43c181e70e962fd40a3878122f22bfc00d8979001e33040e0891d0af63bc47539409046a0dfc371824283cf092ca8641c1803600743c092fb2a5105ae0c8852b0c5205ac0a7806d0a3600a20c6c4071a3a2192099c5d90b721a7c34e90a50362156c47c896b097503ee170925681df07048ab40cd819a191c2e640c5903e0e2c0e38de90266079a01dc0cf070a0144062803b103e1a9c24d89bb1e1e0d0201dc03b070a1814717818d01de44dc07d4323a1122a4c7fa875086430d547e0431f84460d54851429f853e47ea18ec41108ad0c3e91085c90b9a4a6424a87cc861b1cc41c4841f110e0c64300821301023ada185c3830c0a033c8c1937725ee0d0217acf35108a0bd2184c1fb04fd0bd65ec82f517bd065e0cb8bb8860f0c1c314938324f9) (ReplayFast.packedGroup 6 0x18bc31a8633063e2ccca4983c7053a42f44618b051172239446080a70092120c2e980030bda02f45ce81af1e523b0c2199035115d0c7e31986350c5e18ac2378b7715c2297ca788afd20ea17441bb81af173a029c774810b118622e4460804909063a3434a90a485fb35c45f1425984562f7c5f28769178e1d6c5bb8be304b22e2c06c8bad05b23ff437442d98e2a015212ccbe50ed22f1c117c75b210633fc02a8bac84572f945b28be317be0c7c5e3822f0eb64e6417e8b33080e2f943b8875f0ede1d6c5dd882b13f626d44fc8d37123639942c88b6515c2297c54e81e10416083458b8375060208ac12c82490f260b6457e8219175a0c8406c8e170d4a0e7c0c0856b23d90c8606784d50ea2488429585d1251a4de423786e1173a137438784b117a10bf65f1882b13e6339c5f283c720be101a117c31f178e2f8c5f28b65175a08bc5999493078e211c6588bd903c209e60428232845f0c7c5e38be317be20ac4fc8e6509aa0bf45d6839d0a720c7c5e38be317762f7c41589f91cca135417e820b17ca2eb41ce8dc705e627ec4da89f1181a2d945708a5f153a013c57e8279035e08bc10c80c50c6a18cc2ae88af030e062486c431f97c62eec5ef882b13f626d44f88d2513f234dc73289f319ce32e426a8be516ca1b4c3b48849175a371c20282fd21ca2d3417f919f08de00bc239847d25360c8418f92c486430bfc3b490e50b222b8452f8a9d06d60f1c51b8b0503da18ac31a80a7117e230c2e988971172430c04c8afd008a17c42708b9d0ad2176c32f88ae863f078426a8b6517762b8452f8b33232a2bf40d7822f018a18ac31a865924d2074c0c8430f8b9a173c0e7849e856f1c845e8429d8ed244ca0a0c17702e6050429682de846b18fc64c4221803207220e6c2c502e601b20b7c1ff041201b404a8d58824321140cb409197ea1baa01dc03b056e00ec0488b33103a0274300816f16ca04843978be5033f0f1c5e38bd1162e07cc6de9541126611bc48d8c51063e3d2c02084a70a1d04860b78b65007602743008bc7103a2f4458b809116662f7c180812082df2f9401d809116660274300816f17be2074424930a82df1cbc44392268123207440f803b01222eb4057c38501ae0a140678d23137502465ce819f16ca2c5c1ad8bd104462f1c01d80af1776297c54e804d15fa06bc0738bad01ae18045f2816f01222f7c0e685830b4a167c8bc822107de0d3c4a08cdf136a0ccc50f86a48443549c1d583ad061e0a2c0a6800e839b1cbc06b86010aca4604288849501024bec1de857d22f2380c128842b24410246073835b04460c043b48a31012243444f1895103e21e741a3419f903e07345f28f3f1d36067a0e6cb9d06fe2f1c5e88b1700762bf41b080e704460234300915917be2f945d68769146226e466786d703c211bc19e85c90c8a491a01dcb77162e00ec57e881f07d500ee40f8b17013a181401d8b3306aa08d45f2822103e607345b283c71b7a24cc628954108de17240f78bd10446484a110c2f1013a08d45e3872307362d9401d8b33162e207c5f28b9d16ee20743bd82a917a207845348223096208846de4235815e027401d8b33162e0d54302881f17762ddc5ce8bdf05e2164411a8b65060220745e88223096204845e380ff053a1bbc119846f1f0a2b3a14ecb1716ca0c040f08a6904921d4c48c879313ce08aa121c1cb1a62488211ac09d0b6a00ec5ef8be5271e0e6411a881d106a00e4985423585e2027401d8b33162e0d5440f938f07322f945bb8bdf0c0a2e74913881d17a24c2c1218223096208d43708bac846b173c37780a703c229a419882218ea63b54499412184460d540f98321200103ee2da809c818b2eec6898bde815f2c5c0908b77031620745e880af00762bf440f83e8815f04845bb8b17015e2f7c0c5881d17a22f940288b33053a1c8c5e381f3103e2e7425880fb15fa03147a58b65138e339c6de40fb97be20745e88b9d09620a743918bc703e6010c1ea8ce50db502be1788221178e03ec2048235015e006420188890fae0bc41108bc70242104c0e8829b22fa1d4c0e4939f0af2137c1fd916b0fa5104e20482f104422f1c09084130e26402c1fd4413811a10263eb82f104422f1c2018889046a02bc40e8243081229a4875917d0ea615e43e982ef22d6240c30a4409815e00641788221178e08cc377849b08120a6c0e4440984422f1c3eb84030dd61c4c44490ea846b02bc2018221178e08d410288350dd508d61788221046a2f1a057c2f104422f1c07d82f1015e2eb40e881a303a218fc2a280c2880f08cc5d640af8806222409080ae880704845bb8221178e02742fe881d17a2207c58b83e915fa00ec2018b32818b17f406243eb87d220745e843e98d8a2e72110cbe502421da4110427188de1b4c5bb829910821e4c3e2937c84431b4c1788b771e7e47fc0e8863f291237e440f846f21122e7436b94cd1372003c635829910821e4c3e28d1917a10486303881d056e0484444888507d20bc4599933723fe035c0d1812b1bf21254245806d2a5200a414982eb0402077a090c81d17a22c5c15b8bc702421cbc5ef82211666088c5f28769103e02341388afd07fe24ec67186d707ab2eb42378df8871f30ac0bc422182421cbc5ef82b7178e207458b8be504420e3a090c81d17a2181c09082731f16)) (q (ReplayFast.packedGroup 6 0xe45f280430e2222b413ad221105e27cc64b81ab0dd211bc97a41ab803609d20acc01b281a083413a823281f7006c07d803b0356010c00d940d17ca42ec42383d917b202140ac8232835703ec00d803903563f5413ac085260906ae00d803b17c620bc4f98ce7271e2ccc0f0832d076a06ac02b4263a442191c64f878707b2319c249821f057209660a783b081f7006c38b80fb2442191c31f881d0412319c021424d841209e207dc0fb00361c5c5c5824d00124c12126c01b17c618ac0218e5f281a11bc64f40fb8036027201cc01b049a2ccc12c937f06ae0d4c5f18afd16ca1cac5f280fb0071097e395805484b300ec58b836f17c509361a8801b04b20934105803b162e0d8c5f1424d849a0d1212cc01b04b22f8c2db803a84b305d400d882904b20834036940d0aaa15440218245848a1ba212cc351067a09368a38232848b1c4402a422f9be6098a0f9c14d188906ae8698837001e103c4bc8c8482b71c7402a40df8a5a194c1704043800610945f18bdf17762b8452f8be500861da4a0589f319c6325c06f8b8b01b2092c6e9884907160ac42dd866104e9037e5ef80030086502c4fc8e6513e632e46718be50ed22f8c2128bbb15c2297c0ad8b770b22037c599822b253644d46e282aa81bf2f945ef80430ed2000ca0589f91cca2f8c0ad8b771776371c4f989fb19be338c0f98bdf17ca1da494d86d71b8a11bc239913715fa42ec0f08ae1153a0f5c68b834306a20dec0538b17048a338408580df035613620f9cbe517be010c3b48003281627e47328be302b62ddc2028bbb1b8e0b542c889f3197227ec4da8cdf13e230346718425153a2e7494d86d708de4ecc3158e1710b21a940fa855d0cbe097a0adcbe517be010c001940b13e62eb44fd8cdf13e230346718be302b607cc3b4929b0dae11bca788afd03eb07845ce8f3f07ae345c1a1835106f6029c58b83ff01ce370a0f9cbe50ed217b494d86d703c211bc2e4864524423cfc9628293049a54a441281df1c9e0baa0adc0030086502c4fd89b519be27c46928c0d13f227cc5dd8be517be1da465c8b33045631446718be31ba607cc58b930502b607d45ce422b879e18d442c41f594be2b843b485b509aa374c0fa823d10922d345d68e65084a2a7436b822b10b20cac193822f0a6e3f4c29e831f0cbe0da416a9286845f078411e84d50b6a39942128ae114be2a7446182ab117223040248483214a196432f869907ea3dec08583131cd62bf415b9144845718cc46182ab11821a5442e415b97ca2f7c3b48ce317c64c146e98be50ed221245a68bad03c21b5c237824d0cd620945e84043978e08ac021822f17c6056c69e41b18dee2f420adcc9704562f940218bc70eb64bd423786e905b22eb2081c40d2666022e292954480c3325c82d404397c62eec5bb8bdf105627e469b8591000608ac5f29399011611bc27189fb136a27cc64b8bc70ee21dbc3ad842515c2297c03088571c2e1a9432c818102b6229447f81b10086040c58b85bf1716124c24d8bad02df05bc119406197be000c1158be52732022c2378be3178e1d6c5d6823304b201845c5425983c22f94115939917762f7c5f18b7710562eb45e3800301161b844fc8d370b2211bc271875b04b207840218b1721c609ea12cc00317c62bf412c827b94b22cca12cc37d066e0f8c4dd408b97762f8c5bb882b13f234dc2c88bc717ca1dc43b7875b15c2297c045862b10ae2eb406c862f0c6a230c37486ef0ba223041ce81e1090e2c5c0218a5915fa033c599408b97762f8c5bb882b13f626d44fc8d37123627cc64b8591178e385c352865917ca3cfc8ff808b17160fd411982c502b3080c174408b830210945708a5f153a16ec0538159114a23fc0d880b702062ccc27083d725420d0c2b38b1703c2022c7b4422b975a2f1c13d829d04562f945f18bdf17762b8454e825916ee16444238e1710560c7c37489f913f601541ce8e65136a1bcc58b84050aba1a9417b818123d90a7604290f084f72f1c1158bad053a2ddc16c86e9010a0bf403580d9178e08ac3158bad0b920a745bb860320ea0b642e880030a92153c902827b0c420c84824857b1de21632190d04f0222188218fc82b19121f9a14ecbc7175a2eec446800317c620ac4fc8e65080a1e4c14e9305010a3bf214ecbdf17c62f1c3159305010a151414e42fd8dd2327c3c6422b911a000c5f18bdf177608ac5d680d90926126c24c8b77105627e473284050f264c1414ec82b13f239946e382f313f626d4315808504661d4c01381db0572032c0368c13012a188c32c8d130342455c99b422b88de2f8c18f8be517be2f8c0018d39140e4b145dd8bad010a21641da8f3f13ce126c24c952716ee45ac2078e17080a003c32c879309f9000e5f1822b16ee000c5e3829d05fa1264977431f9cbe2e2a17ecbc704b309645f2429d96ee2f1c5f2846f04b32eb496282d9010a1ba2001cbdf04562ddc12c8be516ca2f8c5dd882b13e627e44fd89fd192e32e47328cdf136a22c44248b4d175a0bf40018dd3146e216496281e116660ed41e5829d171652842dd429d88de2b8452f8a9d29e20cf457e834306a206bc6fb80a70d4a19642ae81050a6e0fd40c3806b115e4842001c46f16ca20ac4fe88b113f626d466f89f11a4a27e473289f319c62ddc5f28bbb15c2297c54e862b01b2) (ReplayFast.packedGroup 6 0x2741788037007600e45e3872b01fe1bac37481ff0412124c24d806d037217340038bac80732eb401c8bdf17ca1da45e8881f173a027401b8bbb007601642e485cd08de1b5c4dc89c1181a337c63e8e6316ee122c24a8041019a34b401e806d0626224a020c03b013a00dc2e484950b9a029c5ce8bbb15fa0ccc5b280790d5221241f781b5169900f639a838d019a012c061830900d900e604e9305175a00ec01b841f16ca2eec02c85cd014e00f45a694830a4a14b40278afd035e049459980d100da20741c180410071013e20f830b019a030c1f2893900da0c54a95403d806e01642e6803d15fa033449c8545004e52ec061800f053605349ab83b2807b016401b85cd014e00ec20f8b6517ca2eec1ae881f173a0ccc4758ce7234a2ccc068883f04820fd443a92b2806f20740c586010c0a013c01d803d071200dc18c8255061a0bb41094037807a10940c585b51aae18045bb8bd1096218140278afd177600ec11e8a5f15c22f7c178859117ca00dc59989e5178e1da45d6805900e619647b78e01132e266c319863519c639941558cce80e718842928078807b062c302803d006e2cca01ecbbb0316181457e8b65035e2f443008b770b6a355c01d8be5175a016403982f111da00f45a689b3107e491432c80c480e72f9401d873103161804302804f0706048c5dd85b51aae2bf45b28bad00b217bc17888ed169a49141208f4719a100de5e88afd0b6a17bc30080371aae2ddc3d289af12a224b44748973013602340398b64813712c457e835717760c9401d823d14be2a7457081e101f62d940d783331b62369c7f4832b013610cc1fb83f900de2fcc4948c1d060a162c3f98e7281f712c457e835717760c9401d80fb17be07442c884dd17ca11bc19783b507822d345d680590ba241241f8408d811a16d43008d5716ee17545e88afd06ae00ec1c484d5096218443d2892d12e60cc419683b503a2221c18c830d037e11520e8c0a717762f7c2c884dd08de2eb402c85d0837f0bbc10941598f8e003a07dc41f0e620e2418c86050c02360a073c01b14fd02ce188888b038e0b3c22d914724e5027e41589f3192e405472f905b221901de00d80590086006c5e8823d17be503431f8be50036001c5e3876917160a9402c8be30c56297c54e81c510564a6c4f989f91e7e4b146718c97197242dc628829326ce16ec42c846f021223bc1da815f076249a40e9814e80b3006c0038bc70c5600ec02c8bdf03a2488431f8be517761da403b830b0c0a0e3440e8b3317a2027c4de89771c161b5c667846f03c2173c0538a3316ca0c4c40f8b9d007e484c5bb82190b2212c4944409f8036001c5e3805917be00ec0e88077103a0c2c599860517ca1da431f9221054a18ac0e289b313ce281c51b8b650626027c5b28bd117762f7c01d823d0c562a742ea803f16ee16440ac403f8e6a012c01f8081046101de00d805917be001c5e381d117ca1da431f8bbb24420a94322803b05e208f43158a5f153a071457e881d17a201dc21283890626207c5ce80e701662ddc39a83b916660d5c07d89b313ce281c42c90bb04560ed4149954502b20ec41f7858f0c3a1aa460e8a8f127e24943c98e6b06061f8a0acc69d0fc21f9c32f879d06d24a1a07dc9bd127a3c4466740b38b2238d4258879d0f36380432f88d912460c0c6e389e7133236a203bcbc717be2bf45dd8be516ca027c0d7835d0ed20a9401d8a9d01ce23b45a6883f166628dc51989b1107a281c50480b30b12163c1fc89bd127a39947e3405983a2207432380590036488431f80110083006c01d8601083e2d945dd831517ca1cc440f8b9d042a2bf4073835d11da06bc5a6883f166620f41f790fb2092173c245814f03f64ca413f8219008236dc1a640598036001c5e8803b24420c543228be50e622ddc40f8b9d002200e459980590c0a0e6c5b28353108e42ec5ec865105261e4c0bf8d19061e271c0538ce7025101665ce8afd009e0d5c073827d04322aac90940398e620c2c0278122802300ec1c18246800f006c0088039000e2f9201cc01b00aa097c01d4007800e004401c805901ae0bc4126922080b3006c07d80428073006c01d8043281a211c0d58bd90466087c16282e92175001e00d8011007201645f18007166622b4a068274800f006c0088059000e2f8a02cc01b0076016406b400782b2006c0038b8b04c64e3a003c01b02b206fc5dd842500222f4401c86d30c56297c54e81c50b6a21244178ff1169a27cc4fc89f113f6325c0308d25136a06ac1df883721a6003c0bd840f190a196430c83b70d3a1a7c03b8757173a4bd48aa80fd05020a446b590a5000e3e4c62781e903ad06fe00d940d0c82222c18b87871022206477b86bf217606fc8a5800e82b3006c19287d7002200e40e28b65078e05645c580d717c607945dd8643155e319a0acc01b0c8e0164633803b03c229645f14011803600e40e28011103a2f8c0ac8bbb00061f5c13d81e503de2e2a0f2cb3317ca2d9454e882f13e6339c870812882b3006c008881d17c62d9401c86d30c56297c54e81c5281a18fc0ac82a517ca2e2c59980fb162e07945bb842908de017a0f2c3c7106227cc5828a59192e339c05c81e523aa397c23891c481f75034104827905e10166910864700b1004600d80fb04f600ec3958011013909ee00d8be302b2)))) (q (q (q (ReplayFast.packedGroup 6 0x3c2cf8c9c80bb006c00b933703e60172047c0531052006c012837d00d6023c44682a307ae4cda07fc0c1202204ba047c06b002e17dc1be8829072a169401a83d703e604cc02e83b70a1215449eb405380a6005c4148395006a06ec02e80ff076e003c2cf808e81ff0f5c1be840d15fe0eac1458299052a1e8c19f814f02364a4a02ec3d7097e130c007840d15fe0eac14a814e80a706ec00b801b12e20df4414888d00ba327404784c3006a014c007408f8bee20942f480550226144202ec017076e006c414888d06fa00d4029c3d72245005e07f805d011e0df409f8052802b220400d837d07ae32d4208813b13d206ec00b801501820cfa029c01b0292014a0b1c2dd051d014e00d812d16f6359c0538053072505261cc8150827f006c1be81c71106054409dc3d70639023e30180cf2642491c24a85ce80bb47fc02e828507c24c8202ed1ff011e03fc012837d01fa04ec0b28eeb01ce031426a8425105e27ec4da89f11a4a303450789f3192e338c192813f0ae2332c4228c2529324c3458a805d0c5a18c41b9818d01d2052405d85bd214a058c46c86f112c6260c45f86a3090a07c4749859482c707cc2ac8ec3001e0684099414981ce031447088e511b223f480b413f9c76359a09dc00917c90326053812d1ace2dea047d1ff266e071c04786090192009407f8e430252491c09d800f0b3a1b24315837d06ce04fc0538d671dcd04fe1a2812f2a224aa41d8413ba48e07cc99b40c9811e0df40e386090252491c0999336811f19c433a800f0276023c5f2884d16960f5c064413b908a0022099c40d07560b7422940ff86c603fa094c5a30c821b22092c609038e0df419e833f041a0814060924b091212fc2d1846d0a8e1b22059c5a9254e02cc1dd40ff804a2c540128b090036211458b40e781fe039a091cc2b05360aea073c0e71539041e54f816281af221406b863f034617f42d48563027605b413690da81ff211454c40fb812a0b7a06cc29b0526052409f852300d9034e03e8250819718dc7c7401f818a007c83f80488063031400f803111990316a8c81c4813f0c641c38a628137050c036408d819e4654103925280ef122c2e4406783c24a6a020d43929f100ee254869e8073103c9f940099e7e4b148ff8009008200ec033917d00720234a06403b9e7e4b14004804123fe00ec04d801117c602145e38939018a3bec206926f0a5652242528c6517a201dc3c9809e818b0a6c3ad91471856522452591eb26b1026e0088be323fe4b140428f3f0012010449c803b013648bc1ec91470a4a154c501948907460e940a7800f105629b44fc849d0d82129c62887930361026e8ff92c5010a3cfc0048041127200ec04d80c5297a50dc064c299081a0eaa062c52d00222f8ca9293510f26103443a926f0c421f0c03b8bd1013f457c58b409d810a552c501409b829e0ec415e8a02808347fc3218040811b0f64174403b8cea103c642402f8a5a1514698940c801300245c5900523fe4b1479f842500222f8c5dd804301b200ec017882b1cbe27cc4fc846f192e31442dd80a70022010c8ff806722fa032401c8bd10cae09843c982970dee103c0a68c85033601ce2538a6d05bd019e292922f00da040c0f98f1905d100be21292c523fe40140048b8b1776004402180d900762f8c72f846f048a002406c8b8b00222f8c5dd882b13e6325c2dd80a71cbe4b1479f91ff00d20f6c0a3817900ce1094802804300761f5c54e8ae1178e00bc0398b33255e54a40f980cb052e167c21e4073905627cc67187770db2214c52c403b80222f8c52f8a9d15c21d6c0428939178e055c6e98e5f0496120415888d103da027a004d1ff258a3cfc008803b0012010c49c86470083051c1ed83f0801300445f1882b1e7e47fc11a92c50c7e5224007840d05320b343498041162e00245bb801117c600ec0428bc70eb616d42128a5f153a2b844f989f913f6338c65c8ce71cca337c36c86d71b8a0784237804f1666023457e807317be2aa449c81471225023631f825c80e70dc44ca821b2062307415588590b0e136c1958bf300b3041c0be810a809f0dec68b404180222f8c8ff92c51e7e00ec0428bc70eb644d45998e9b07ae2bf41bc88331ba627cc4f889fb03c2338c6068cdf06861b5c0fa80d108de24e42f5804280133cfc96291ff00761d6c0088be300122c5c01b8bc7226a2ccc74d8afd06f220b44f98ce30dae11bca018fbf1272010a01dc10300761494295922f03e6003a01dd17d048500de04282d919fd00268ff92c500122f1c396808519fd00268ff92c51e7e00445f1803700861ccc18c8e15001248bc01d840f081a0a5c007859f0a5620ac409881718ca27cc3ad84411c7a338c77686d880773854a934037a3fe00445f18037007620b44f98ce30dae11bca01403b80223d4c5f140378eb61da41538bde8023062c01d804117ca00445ef80d3178e1da401b81d916ca013c1a983250c0e47fc8538df9014e11bc1378128809f00ec02080370c0e2ccc1c1809d0256013ca9f9336809f481c03684951bd50106020818a80971ba4375849b03fe0824099806c802300dc2fe803b110a1cc4008884280832eb40208bc7035600ec01b863f046607fc10481c2808300dc6fc863f0bfa1b4c17890892912520c82794a3001e2e74138875b007345f40e54037903a) (ReplayFast.packedGroup 6 0x388c2e3839d0dd9025e3ce89f48053086401480f5012d04ee0a7862682732e8c6b58b68826b0f1457b4089811200e2099c06f007104be7ff86da8257008c0e040c5818a3e4a094c0c50555039e06280e7073d049e07380c50741049607380c507a5048606280e70329036e06280da823b0314073901c8237031421d4113818a49a2072c0c501c9043e07380c502cd040e07380c5200503fe07380c523a103c6062912c81df031465b40e181ce031445740df81ce03146f140d7818a234206ac0e7018a4722066c0c501ce3f1a05fc0e7018a1dda059c0e7018a1362057c0c501ce4372052c0c508c9027607386f0812b039c0629008811f039c7bd408981ce225a043c0e7018a2fca037c0c501ce2362035c0e7018a228a02ec0e7018a231202dc0e7018a01ba026c0c51149012e06288c680830314461403d818a307201cc0c5117d00ae07380c51e0500a60628c4e80470bc401c881b002201740118029009a5262014c04b0072010440e881f011e522402d85fd1bf2206c2a98791059200a43e9874905de549ca4140298072010440e804b103e016c6fc85530f220b0c164881b00ba008c0d185fd011e00441918a93007a41241f894988047207c40e805b0bfa37e409583830046154c015917480470e0c40f881d00b617f40958041011e52240d1881b004615141468273005214940fe923722f60c6c15d405d809600e4020881d103e023ca44805b0bfa37e40d1881b00ba04ac0358545051a00a4292806d04020c6c7f2406b903620742a9806d05920b1c19e837f024d017602580390082207440f808f2912016c6fc81a3103600444268393046a003c14c92c3009a154c03682c9013a549c73082ef151d013640e881f011e522402d8235001e0a6402081a310361514146933922d6040c3a985250e7e073418d80a0809700e4020881d103e023ca44805b1bf2068c40d8085036e126c0258233027a29a40e687530fa645ac99b4041903e207402d85fd1bf2023c0268085036e406c24d82a9009604f45348040809b207c40e805b0bfa01340d487310786035c1c18a78809b207c40e805b0bfa37e402680cd01660174843404d903e207402d8df9011e52242f085fd009a094c53c90890256413c01fc2971ebd00e640f881d007201ac40d803f002202bc090406b80d600fc40f8039103600440438c29112622f40448d2d14920472043c81d103e206c02d8039007e01ac39a8011042a0482035c03f103a206c00892d1103e207402d806b24420bc440d900507260a4c0ee803f002224e432880bf2976305c14b817f0c3a08e4956870526520b7c061812080d700fc40e881b00224b4440f881d00b600e430085cd007e0bc406a881b200a0e4c07f8297029a4d5c39f403f903e207402d80390c02025417880d51036021c8028393245e00fc2e6806b07e24124397839a807f0bc440f881d00b600e43008095010e035440d803f200a0e4c91781f32a4e1034007852b07de00449108d3120ce1d6c4228bcf178a04d458a403f810e207c40e805b0072180404a82f11036004407791a9011230a432e80a524420c4c01f811d109a0e4c91781f32a4e0fbc2068c35001e24f409c8a13229d029640d881d103e016c01c80d505e203bc0874087903e207402d80390c02025403c8086812b191466e4087903600e41789337103e207402d860106fe456406a83d71e6201ac1b695112442171c1d882c70402037c0a7403985e200e440f881d00b6021411980872442151401383210a4a01b405280d1040a03ec04a802d1ab1029640f881d00b600e404280872442009c19085250a8a08cc052806d1036083c99b83f5028e0abc30a408780720214119881b0572080c1628c1704b24cda01cc81b01e20bc4070877f299603c41788113052e1e4c40d8011103e20743a78e57007221145e78b9b16ea272404340e181e20bc40898297103e207402d881b0022488482785250e9e038403692c32931044e17880f110364cdc07fc81f103a016c135865115064acc0a3862707e205cc07040f19036207c40e8089185203c417a930681e3207440d8c29103e0224008949b00b603fc0788605023a292445e810fa66e01ae40f881d00b6206c087806b0a4a4814922828d06423d242bd855318ca17445fb80a0821f206c40f881d2a8a1034207800f135a14aca4540ff9036004432e881f103a016c315864501fe21341c98e8f2a8a0fbc432884507f903fe50b89b51c1e0a7a078c81f103a016c40d85c906464224a4540bf8eae1d6449c80bf05c60a5a077c30d083e0e2418c87b70c02084a070c5d10b9a180484440a582de08240ff802d0c3e01b40dc82de8083207c40e81c90ea6023c14b8041043e029202ec81d00ba0a5a059c1a92402038202ec60b110a207c40d81bd00ba1b2c8ff808f8c7e016a02ec67523fd014e8be8547044100d625886af1afd005e00b882506fa005c01a808f038e17dc4b880251052014c33780550252491c092805d29ea0cfc19e810f01de143c23383e72945023e0e385f7016644ba01ac03500a703b400b4035802e20a401a882500a900d61be8053011e491c00b85f700ba03c408980ff0236003c0998034823725c433f822f2495044e00b85f70036014c047924700ba25c41be80192152128c2848113266d03c607886830bd1044e0f98133076e)) (q (ReplayFast.packedGroup 6 0x1663b48beb13e6338c36c89f91cd631447328cb906be02ac42a80930282016413440ab8ed2458451b83cb0225023e0958ba90ed22fac4f98ce300621b644fc8e6518a2095c36b8e6b13e2303465c835f148214dc047916121ee28dc1e58113007a30f41fc8086811f1da40958ba917d627cc67180310dae14dc36c89f91cd627f44588c511cca0d7c42a80930282242c4ac80590162025c3ee85b5086604f434d863a80b32fac4fc8e650ed2314412b89f1181a27cc671835f217a2c140b080cc8063059c5d1400183c204ac21283b500022dec046922c803f04ac5d48dd303c2007c1e38b2307920f2c5cf812b17520ed4520882b13e627e44fd8ce3192e39946288e6b19be26d412b803116f604b473d8481000211e42dd803d15de02ac45b808706ee02cc17d403194820cf41a18351014e033c57781af02160414071808f0062236c352401f908a2eb40958ba916aa007c591882b253627c40f08c0d00b22a6c051caef02562ea45aa8365009e2c2472280a19046055203eca4116f604b424088490b76057c06b405983c20ed400080eb16f5007e0958ba91ba621145d68b5507822cf4208812b17522e7c3308b7b226a2c241e683cf076a2904193832b105a27cc4fc89fb13fa39946288e6b19be26d412b80cb0f2a2e9477d80db0fce371c29b808f16d2007c020817b10aa230403e848308be028c0a180a11156016457740db99c644d418180ef0fba248c49288db00de048403e813711a605f40c386a081971f8c83d80ee815f1da4053832b065220b44f98ce319721b5c42c846f028902b639691be81530be40958ba91a9a27c460689f918a2078452080cb013202b405480f715de2da41808b0905e627c460689f918a227cc671812b1752290437c86f7043212dc1d3872d1742024c05780e101b6545c87340cb8df21bdc0ea8d9f014902ee09f8a9a80cb18dc1b5805f105e14fc8db89f2800303f419282b102562ea45208769105627cc4fc8c9700ca399448d8b690196005c0bf8b55079600e401e89d9116e011c0008de11d1a37bc42388450abe424c11187ae8003032c158804d11ce044c00080bb10aa16ea05ac12b175202d4591832b10aa359a05acb55056204ac5d4882d13e601945b48c9714820c9400b8aef016a032c42480d682ff338c0958ba906b20d941af8b2315de2d5400b8eb082df27c469289f91cca404c2ae8ec121cd058e0958ba906be16d41058341067a029c1da8d670b7a025c2378c9b1745041e00d812b1752216c16580351f1a2da43c984990bf608fc08341598822220c77883d71fc60a640b182a105a205620b6c40b00ba252a0b3c82123fd00de38a94cf237e1804410803723fd05962e485cd092a06e4036415d948200f20a9ca4116f618dc01e409790a204ac5d4882d13f2399404b89fd116227c46928c5116f618e431b8a41030621148ff8093028200f432a82ff0f3610cc03780ff11f206cc6ec814990462e320a0c6f3024a021c3f0855b0231024e4fe88b113e230341fc8093085d04fe8ff8f5510fe1ecc06940b782562ea45bd80b7192e16ec1b88ce710aa0cba09ec3cb02b904c65d188211759040e1ba882d13fa22c41808855085904060d984328173016c49440b18df219547ff4089816202e404440eb86fa2d9a06ac12b1f71034e8ff82e700aa1274150406b9b7a2c8a02ad1ff05ce2a6c20c8417001e1f1c2ac841116aa0fbc520884723fa04ac410882310d62ea45d18b8d06be5044584806b1742034c14f882d00aa27cc4f889fd16f6325c60688b106960d2406a8feb22a603a40758227045212d408180ff1a5d034e3bd87270ea215b44074055a3fa211c52083ef23fe2a6c2088b550832105c007855902562ea44108ba310462e340358ba128222c241af882d13e627c44fe8ce7181a22c41a583491fd605540758227045201540438b2312160f1c0fc832c80d70d7c5f589f313f227c44fe8ce318a23034458834b0692035407480eb04524c74043806b121627843d687691ba23fac7ed81211ffd01f654d83ad076a078a03cc08100fa0442031c7fb093601e202bcdd915dd0156067810080a31c94811402399e2383a001c01b260a000c62c852d209e48841498d31059244c2001c14d00c6188c6ac801b21e6103c02b829301a60b041629147046a0664322807d00fe008c44887530f26000c0ef82190e120154413831b05d63d9485885ed0bd213c413f835100a22114a248be080a32f8c6638bd08007015c0a680631ab20a4c311801b21e6103c06991470ea6008c02883dd05820b1411a819907de01f416f85c30186000c412833500aa08ec12d8131056a1c7c422819f16c9000e00d8827032e0fcc422800280c7015c0ce819b237204f48274051829a01fc011805100c643cc1d992211ab2413c0cd813d0a62054c2a481db046504f60a683ad21e6149430a814100d9018e0318033182e1514149922080c700640118051029a018a028c14d033a35640288149193e01540ce814d1ab201440a48c9f073a173c2078623027a06640c78235104a10a4785813e829305340ce8d5903321b849ec84930066087c16f413f8b8210a430b4051829a103c0ce86231ab204f42e185c7193e015438a813f073a01441c88c5e827f05346ac86230b8e327c2e1864712ba0c1c37f8236827b1914579820d22f6) (ReplayFast.packedGroup 6 0x2e7c3f190650eb61da45b48277174100ae1cc8b0902562ea402c882d13e23034212822306920d340c2802b22bd00560958ba91756016441789f102ce2e8c0a880531d36005458480ed04462bbc6068da5171900560298015174e05445d5812b1752016441789f319c610045d2806300d6013a029c015174e05441cc816717462eac0958ba900b220bc4f88d25181a27cc6718425006e2e7c5bd807d17423bc4584822323fe208c5c6805326563c848b2802b069d00560a88bab02562ea402c882f13e234942008ba523fe208c2088b8d01e6005432c8056803f007c36b407d80b204ac5d48037173e1da466780b5049501ae0f08ccf1741014e1eb8059006e04ac5d4837d1d36032419f404d814e033c1998aee805347fc0148167174604ac5d48bab00b220bc4f88c0d13e6339c5d5805902562ea41f7815108222d54a0883491612086407a81e103fa01aa014d1ff02562ea40268ba102ce2e8c5d58059105a27e462889f319c600645208823171a05447be879305ca1ecc37c86f7263a05ec5d384b7154e00a2026c151003204ac5d4829b1df618541da816917ea028c029849b019a1bbc5578b22806f47fc4118bab011a04ac5d4803700fa2d5404185b50d26290402c882f13e627c44fe8c97181a22c48a98feb011e2c8c4788065016e49dc0268d68811f04ac5d480370106016403e8b55105e064c4fe88b113f2246c4f98c97011a023c584830102063ec42dd83b5014e0d0c0f08249044602c2047c12b175200dc041805900fa2d545c6882f13e230344f98c9700022e84046816307023104577408d810601f45aa8bab01aa04ac5d48b8d00fa2d54055882f13e2349404783f70119023e0c281890bb502360478bab010602343eb812b00fa223c42d803717522d545c680ab105e27f445889f11a4a16d43498a4110a218dc0b7808700de03fc47c8dd90c7203840a983c90201023e04680830fae04ac03e888f175600dc5d48b55015620bc4fc8c511cca27cc65c8a4100be20845d1808f0eb621640a083c90141023e5d58083011a1f5c095807d111e2ea45aa8037015620bc4f98cb900be11bc0478b2310422e8c4fc891b0dde0784105911f1611023e51b94eb232d02360958ba900fa2d541af8bab02562ea403e8b55171a20bc4f88d2513f231443498a41108e2e9454d91ff108a034c410879305ca2e8c648817b07ee1be463b80ff01c900de5d580b323fa2eb44118b8d016204ac5d4803716d201f45aa808f16462eac1e380ab105a024c4f98ce7234a29644f88c0d13f2314473291fd0d262904046828901fe161c3cd80a90fc902ee24d9178811f023c5d08bab016601f40658b54811f2dec055812b17522eac0a882e701762e9c41689f91236035c5fa864b07be0344047834281af2dec06b8649240e192c10b84930145035e5bd80cd011e1bbc1a1849b09260344051408f806e2da45bd807d16aa07841058b091a42023a066d17909361bbc19d85d0815701f40558b54819700045d5403796f600dc5d1808300fa17ec0658bad019a05440958ba900fa2d541af882d0f2a2e944118b8d0bf62eac0008ba1015a041a06ac001174103360958ba900fa2d541af882d13f231446e58b0900fa2d542fd8bab000202b45d040cb82562ea45aa835f105a27c46068a0f023e1e6470e8c91069608b42eb8b8c80ef01dc0b2403780fa2d545bd803717422eac00080b381762e9a058c821174502366929079096230042ef879b023501f603e8b2302562ea41ac812b1752059c5d1882d13e230344fc8c5123fa2eb40468793084a29045d5884910462e3498e82e70f8e1f24007817b02321be425b822902da03c2051d5050391026e177819d0afe003a046cbab23fe3d5404688830542127454d409785320a4c06c800f0a3e14a404d408d811a47fa03dc40d00f50236208815080fb01f4041cba701762eaa03ed1ff0fae2eac03e8ba1153605647aa407d82562ea45d58059084a20b44f989f119c630344108ba3199e078454d90cf0145013602688fe80b304ac5d480cb00b201f40418b7b02562ea41b2808d15dd020e0a8805902562ea4066808317423bc404b408382562ea4058805900fa03340958ba906be02cc5aa8b69038e0f5ca97882b01062e9a066c12b01962ea203ec12b175201f4065c363161101f60958059175201f45d0835f16aa3bc454d40b382562ea41af836516aa0094577407d82562ea41af8b9f025602cc5bd8ba9105627cc64b812d00b20c945aa80cb0496374c85b82b100f9032e02c83510ed22e9c18c8a9b23fe0f5c208888108a902ce095805917520d7c1b28b5515de3a6c0a840b186ca2bba055c12b06be2ea204bc35f16a901660958ba906b22c8a000c12b17520d7c5208769015600c4000882d188639946288005044e27cc4f886d70db2381437d8cb9181a07ac1a483f9024a25940509161012e236c02c85b509ae120a050c3cb084e00f429b87e680b31da40958ba9015639947468b090fce310c36c91ef00b22c8c0f08845175a03544f88c0d06be0d341a48427012e465405040ab825634d45d4408fa94e2bba02cc76906d607b46e8400182562ea43b48beb13e6338c01886d913f2399462882570dae39ac4f88c0d19720d7c520808f1d1a1f9c17f805911b6458451b801f084e2c8c0fb80010696242457780e300dd))) (q (q (ReplayFast.packedGroup 6 0x37bc5844031a3fe208c5c68037173e04ac5d48059000a2d5441789f11a4a459460689f918a239940b38ba300162c8c7aa8a410f261ecc7c68ba71612000432a80571c0a4c7468c8ba1021e2da4105872d02ae0242015c03d234100a63bd8d1a801b01bc4c18087000a2d5401b8b9f00b204ac5d4882f13f626d44f98cb9192e30fc87b8f91007606b40ae400ba3fe20840058037001a04b4315800516aa0f1c02c812b17522e7c41789f319ce0cbc05389fb136a27c469289f918a22e8c63b8029171a157c2b586a3035e41cc57740299746002c01b800d025a18ac0028b55078e01640958ba9105e27cc673832f014e27c469289f918a231dc08c8b8d095e045c5b4400b82562ea402c800516aa20bc4fe88b1078e00a4015800b086649dc169809300dd002e5208037173e00343198635005200c402088e5005618bc0028b55078e01640958ba9105e27cc673832f13fa22c44f88c0d034e06bc03780bd001602641a64031806e0034096862b000a2d541e3805902562ea45cf882f13e6339c19780a713fa22c44f88d25196247fc10d8da7174206bc55f8aef20e62e344108138805700dc5cf800d0c6618d4317812d0c5600145aa83c700b204ac5d4882f13e6339c19780a713fa22c44f88d251962290447080391b4e06bc57780bd20e640ac5c64029806e2e7c00686330c6a04ac5d48059000a2d5441789fd116227c460683c71962290434b843324ee369c13283f9026500360958ba900b200dc5cf800516aa20bc4fd89b513e230344fc8c5113e632e41e38cb123fe211c4228a41146e0acc006802916d200ac018809301620a2402e805b1352277c3368d190f5a1dbc0734031801a00145aa812b175200dc5cf8059105e27cc65c8a3700522da401583c719620acc4fd89b513e230344228a41024e0a24098402b82562ea402c8037173e20bc4fd89b523fe161434e88230cb62e32006c00516aa0f1c02c812b175200dc5cf8cb1105e27cc65c8a37056627f445889fb136a27e46288ce723fe3d543c987c10f660b945d18ba702f61da487681190df2003447d806f1212088c0fc4029800a2d541e3805902562ea401b8b9f196220bc4f98cb9146e0acc3ad8ce7065e27f445889f1181a325c8ff8a9b148200a401583ef083249dc09a842d1e523aac0d38265224e40342ac800d012a01bc7d0402ba3fe05247aa8a9b000a2d540958ba9006e2e7c02c882f13e632e451b875b194e0c943a98751012e0f1c65882b313f626d44f88d25181a07848ff8a412222208487d8ba302ae0a2401586590cb621dc0378895007201943b98b7b00a22e82015c69d0bb2156c09340299eaa452454d401f800a04ac5d4833f0686082c5848397006a2da4301906c802b1dcc5d5400580622eac54d91ff000a04ac5d48059174e208c41789f11a4a2e34208801f16f61bcc00a862b108e2e9401480f30f66196409c85db0ca205543018076802b04ac01b8ba900b200145d38823105e27ec4da89f11a4a30344fc8c51171a104400f8b7b0de600545918b9f14820b9c01480f30f66196403c8dd922ca04e434e85d90bb63b3c11d8aef013e156c25a80e905022c2407888d71b960b6c052401f800a2e9c095803700b22ea400a8b23084a2e7c520882f0c5e27cc4f889fb192e339c0308d25136a007c8ff82e7018e16ec411841101e602fc5c68659065a459434f83cd0189007e0958ba900b200dc5cf882f13f626d44f98c970c5e00145d391ff05ce16e420880f30cb214f2002c12b006e01645d48015164610945cf882d13e627e44fd8c971cca26d400f8b7b025a0184002858f00ae1a74352879b0f3a0604063809c800b04ac5d48037173e0054591801f16f6011402c882d13e6325c096884700c227e4628891b13e20e64520800500962c24490802b0b7616e41958a1b050e235c8d78088805729040958ba9006e2e7c0228059105a27cc030803d192e40544fd89b513f2314467386f300e2092c196802b023a118408c4045879a1dc4125400582562ea400a8b2300b200dc41689f3173e007c5bd8847174a19845d091ff082204b464b85b90b76031c11e806113f626d44fc8c511a6e399467386f3084a290402088b9121a0114002808903f2117c230832d02320ed41d683ab0f263bec04b814317ea1d42002c041118200f40028225090a03bc4a3906501be371a015c79b01bd007e00a8b2302562ea402c8037105a27cc65c89fb136a00ac11e804f00a61e743cd8cdf13f231447328425173e018c1e6885310aa007c5d080490b1e1f9c352869d0606060405c4049847a00dc02c8b9f1482010401e80ef117205046e3804916d20694056860315dd007e02c812b175200dc41689f319c6007a031c015164604ac5d48059006e20b44f98cb913f626d4015823d009e014c2da89f11a4a27e47328ce719c610945cf8a4118e20cb4053806310b218ac31981290b221a545b48abf174242f436b80af008217b4460885d1719018e3cd812b1752016401b882d13f626d45cf8a410ede1dc4428803d01bd014e095803700b22ea45cf822b0c6a0f3c3ec806a809f00ac11e812b175200545918059006e20b44fd89b513e230344fc8e6513e6339c65c8425173e013c02b806300a608ac31a83cf0fbe01ae77f8c7080c70f3449740578b1e41aa029c05914820994077404f806e) (ReplayFast.packedGroup 6 0x14b43138caf0cb24cdc1d983ad21e60a640e79147281a0edc236875100862e7425387930f6239bc5e8400b8036000c00e8845000a14b4313862b195e4cdc04d819d0eb22a0c14c8b8b00260ea472f400380364cdc001800b075a0ec40bc829307e2008400a884500120032010c19d033218a46c582de801b04ac00d933700160ec4149817907e2503461092210c560eb457f8845000a001c0218b8b16ca2f1c3eb882b1cbe27cc4fd847f0902325c65c89b50b7643dc05382df0332003c2ac852b25ba0082005c00300364cdc0068845004a002c8bc83df0a4a048c130813a8017006c001800d108a009400283b5166600b400d933700060034422802509be002c095891d0322006c4228b3316ca008c036817305be03740cd800f05320ecc1f788f1128627f49d3402385260b243a9400b803600344228b33266e00940118005076a002c01590f3014e0fbc16f882d01ba303a012c01b0011008e00d800d108a001401180092925008e00d800d108a001499b83d706be2d92006c12b17c200345b1835f0256006c0068be100064cdc011917907be1494902812302762e243158629002a359c0cd8338801b000c00d9337245e1494632800c804704ac5b18b3117c20ed4001801b02d6008c012802d824605dc557801b266e18549ad8cd10c4500960958be105be037464188f0804704ac5988be1076a42ca001c12b00364cdc01185250a561d3c3a483b307624ce41f7807b07a2026c1da9179001e000c43986230c5605dc0058705004a0b7c053802b108a2cc47fc8b888057006c9e08004804b006c99b9329004a04ac10c887317c22f945b18c83227d00960958873108a00145b28b3317d627c46588c0d184d008e314812b00364cdc011857f03ce04ec315940d2442026c1d983ad05320edc9df802d05be029c012884500122e2c7938b651ace03041bb8afc80470a4c1d882c90ead0076296801d0c4d005e00d9337028e18740118017029d00a64f989f919c6314436b846f0211008e095861d00364cdc0a6814717ca2f8414d8c650eae0a5c2aa914717ba01b4a9382c72652086403a84a505ae2f3a00ac01d00364cdc00a814f0c3a319200ac01b266e0074011806902ee05d457f952702f203ec00a92fb001d008e00d933700460a6c1c74023825600743158be1001a2d8c011852b198218a45cd86590ce22ee46fb8afb00520b7c06e85db120a0d7c674402981860092011c01b266e003c14c8c2b15fd007600d93370a5a00740a38017829a00fc095801b266e007400f861b002e14b43158be1105627e46288023281a18fc5c48e5f08de052c0848653179d008e095801b17c220ac4f88d2517ba2e6c5dc930d1c2e17645ba84a714da122c571401d8256005c5cd852d00364cdc5f08caf0cb200740ce83ad039e11b42538c0a803b32bc00c801b266e008ca928a83281a00740884023855a5034a1b802f05260b2417783ae802f14b400c801b266e005c0068caf0d060edc14c93330eb2451c00883ae802f14b400d9337028e053400f803f002d007e0a681470a5a00cc6b6933300da146c007401782562f7400d852d266e2f945f08bc5105627cc4fc8ce318a2005c536846f0aa21b5c036875b1a61005e25384c919f62f3a006c01b266e003400a891d0c4e01ec04540158256037400d933717c218ac00f807b081e14ac660801501f218a45cd8bdd0cb219c48568bb906b2385c598801716e9007e095801b266e03745f08bfb0766551459882990a8e18a432c83b717360d64856400d80364cdc011800d003e04ac053862b17c235045c4401f85be006c99b8023003a01ec657801f07660a641db401f8256008c5cd801b266e2f8416f8caf003a01ec1d681cf1812007a00eccaf00360054338801d010a1ea2012c12b17122f840538d40804704ac00d933717c2189c292852d05be0fc405383b5245e45e45b18c551661007e32c80730bb1005609591ff17ca4bac3eb8be114b615643da90d30a56247400a8bc50c5218ac58a86590ce22ee441589f313f6338c4da869d043a505454181570eb62e246e98d73071607c4015401582562f9497591ff17c24cdc04080150a5618a43388bb900fe19645cd90d3178a247410e941504c22a0c0bb875b1712549c00f8cd101ba03e476990ad132e0d646718b311ae600945ba401f82562e248ff8be525d6247410e817102ea05dca0a815b010214ac314862b266e434c5f0952705be33447ad831908de093c782805f08820d947778afa802b0edc960401185ca4102006c645244248bcaa5400b82ee0fb2002c01117c500065d5812b175200dc02c8a9b23fe002c59181671746208c5c6882f13e6338c000862b025a214400285d108de1b5c5d080bb003d001601b8001025a04ac5d48059173e00145aa91ff104620bc4fd8cdf171a002c0268b22800300043eb91ff10462e3401b8b9f02562ea402c800516aa20bc4f88d2522ca059c5d18c0d051227e462889f31972338c0058b23108e3d544228c7700de016c484896313be1eb47c68e050df24c7468c8b0900522e8487b800d03ee04bc36c80150905000601891ff10462e3401b8b9f02562ea402c800516aa20bc4f88d2522ca059c5d18c0d051227e4628891b00aa002c5918a41174e2254000887718ee2e8432c806f1bee008c09c85d901ca22d457780470506)) (q (ReplayFast.packedGroup 3 0x3609593be8013006c99b8003029a00140a78017228e211477d800900210016095801b266e000c0a681470a5a007c005800d000a2f9400a8621105627cc67180190f260a5c14f8043005e1da400986d704ce11bc3e284348033549455040158256006c0068005266e000c00f800b0a5a051c30d85451272010ca1b82990d821d645e887931056004e3ad852d13f200a4628806d0dee154c831400d80364cdc001801f001614b400c814d028e211400b81910a8a1d6c49c829f001a27cc4fc8ce318a21b5c237846d1eb6129c0098cfb05321b045e7400d82560452005cbc5108a0afa001c12b0016006c001801d108a) (q (ReplayFast.packedGroup 2 0x6c99b8003029a0a5c14f8013000a053c42280070016010c0069489001e019c7b14007829a051c00380108027000c00d9337000a053c0a68147002e004c008c0330021004e001801700364cdc0a68297001a00140a78147001600443ad87490c4249b42bf810d23d60c6a008d125004e01b400782111ec5) (ReplayFast.packedGroup 1 0x2f10002006c99b8003029a00140a7829b000e1d647678ca71cc214ac03d8420800f006c99b8003000a053c14d80070c3a00243ab40078256))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h64 h91 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2899,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3868,Z876,Z876⟩,(R u27 Z1545 27),Z2263⟩,⟨⟨(R u71 Z313 71),Z3299,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,(R Z3962 u45 45),Z1004,Z1004⟩,Z1710,Z2420⟩,⟨⟨Z532,Z3477,Z532,Z532⟩,⟨Z1181,Z4034,Z1181,Z1181⟩,Z1841,Z2627⟩,⟨⟨(R u7 Z695 7),Z3670,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1415,Z4117,Z1415,Z1415⟩,Z2005,Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u123 (R u121 Z3036 121) 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3901,Z905,Z905⟩,(R Z1585 u91 91),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3323,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z3979,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1743,(R Z2459 u64 64)⟩,⟨⟨Z567,Z3524,Z567,Z567⟩,⟨Z1214,Z4053,Z1214,Z1214⟩,Z1883,Z2683⟩,⟨⟨Z739,Z3743,Z739,Z739⟩,⟨Z1456,(R Z4133 u45 45),Z1456,Z1456⟩,Z2045,Z2815⟩⟩,⟨⟨⟨Z141,Z3098,Z141,Z141⟩,⟨Z954,(R Z3921 u45 45),Z954,Z954⟩,Z1620,Z2357⟩,⟨⟨Z450,Z3373,Z450,Z450⟩,⟨(R u70 Z1097 70),(R Z3997 u45 45),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1775,Z2479⟩,⟨⟨Z610,Z3578,Z610,Z610⟩,⟨(R (R Z1319 u89 89) u122 122),Z4083,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1925 6),Z2700⟩,⟨⟨Z777,Z3782,Z777,Z777⟩,⟨Z1488,Z4149,Z1488,Z1488⟩,Z2154,Z2843⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u61 Z3227 61),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z987,Z3938,Z987,Z987⟩,(R u1 Z1644 1),Z2390⟩,⟨⟨Z478,Z3412,Z478,Z478⟩,⟨(R u71 Z1144 71),Z4013,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1824 u44 44) u52 52),Z2579⟩,⟨⟨(R u6 Z651 6),Z3629,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1383 27),Z4099,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u7 Z1971 7),Z2757⟩,⟨⟨Z845,Z3825,Z845,Z845⟩,⟨Z1518,(R Z4165 u126 126),Z1518,Z1518⟩,(R (R Z2196 u41 41) u59 59),(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2903,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z3877,Z884,Z884⟩,(R u27 Z1553 27),Z2267⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3309,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1031,Z3967,Z1031,Z1031⟩,Z1720,Z2427⟩,⟨⟨(R Z552 u44 44),Z3488,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1191,(R Z4039 u45 45),Z1191,Z1191⟩,Z1846,(R u123 Z2638 123)⟩,⟨⟨(R u7 Z706 7),Z3707,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1419,(R Z4121 u126 126),Z1419,Z1419⟩,Z2019,(R Z2800 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3052,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z916 27),Z3906,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1590,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z424,Z3331,Z424,Z424⟩,⟨(R u6 Z1065 6),Z3983,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1748,Z2463⟩,⟨⟨Z572,Z3550,Z572,Z572⟩,⟨Z1283,Z4057,Z1283,Z1283⟩,Z1890,Z2687⟩,⟨⟨Z751,Z3754,Z751,Z751⟩,⟨(R Z1475 u89 89),(R Z4137 u45 45),(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2054,Z2823⟩⟩,⟨⟨⟨Z164,(R u61 (R u57 Z3112 57) 61),Z164,Z164⟩,⟨(R Z973 u52 52),Z3926,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1626,Z2366⟩,⟨⟨Z457,Z3380,Z457,Z457⟩,⟨(R u70 Z1103 70),Z4001,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1786,Z2483⟩,⟨⟨Z618,Z3602,Z618,Z618⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z4087,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,(R u70 Z1941 70),Z2729⟩,⟨⟨Z786,Z3787,Z786,Z786⟩,⟨Z1496,Z4153,Z1496,Z1496⟩,(R (R Z2164 u105 105) u122 122),Z2847⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u123 Z3243 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z3944,Z992,Z992⟩,(R u65 Z1673 65),(R Z2404 u45 45)⟩,⟨⟨(R u27 Z490 27),Z3432,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1152 71),Z4018,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1828,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3641,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1387,(R Z4104 u45 45),Z1387,Z1387⟩,(R u7 Z1977 7),Z2764⟩,⟨⟨Z850,Z3829,Z850,Z850⟩,(R Z1531 u126 126),(R Z2218 u105 105),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2907,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z3881,Z894,Z894⟩,Z1564,Z2271⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3313 u126 126),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z3971,Z1037,Z1037⟩,Z1725,Z2434⟩,⟨⟨Z557,Z3496,Z557,Z557⟩,⟨Z1198,Z4044,Z1198,Z1198⟩,Z1850,Z2674⟩,⟨⟨(R u71 Z721 71),Z3713,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1423 u91 91),Z4125,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2028,(R Z2805 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z931,Z3912,Z931,Z931⟩,(R Z1612 u64 64),Z2342⟩,⟨⟨Z431,Z3339,Z431,Z431⟩,⟨(R u6 Z1074 6),Z3989,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1754,Z2468⟩,⟨⟨Z577,Z3566,Z577,Z577⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4061 u126 126),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R Z1901 u69 69),Z2691⟩,⟨⟨Z760,Z3759,Z760,Z760⟩,⟨(R (R Z1479 u89 89) u125 125),Z4141,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2062,Z2833⟩⟩,⟨⟨⟨Z190,(R u61 Z3166 61),Z190,Z190⟩,⟨Z978,Z3930,Z978,Z978⟩,Z1633,(R Z2378 u126 126)⟩,⟨⟨Z466,Z3386,Z466,Z466⟩,⟨(R u7 Z1116 7),Z4005,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1797,Z2487⟩,⟨⟨(R Z627 u69 69),Z3614,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1375,Z4091,Z1375,Z1375⟩,(R u70 Z1949 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z791,Z3803,Z791,Z791⟩,⟨Z1502,Z4157,Z1502,Z1502⟩,(R (R Z2168 u105 105) u122 122),Z2855⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u123 Z3255 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z996,Z3952,Z996,Z996⟩,Z1695,Z2410⟩,⟨⟨Z507,Z3439,Z507,Z507⟩,⟨Z1158,Z4025,Z1158,Z1158⟩,Z1832,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3651,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1391,Z4108,Z1391,Z1391⟩,(R u71 Z1993 71),Z2768⟩,⟨⟨Z858,Z3858,Z858,Z858⟩,(R u27 Z1535 27),Z2253,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2911,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3896,Z898,Z898⟩,Z1576,Z2304⟩,⟨⟨(R u1 Z370 1),Z3318,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,(R Z3975 u126 126),Z1045,Z1045⟩,Z1733,Z2444⟩,⟨⟨Z563,Z3510,Z563,Z563⟩,⟨Z1207,Z4049,Z1207,Z1207⟩,(R (R Z1876 u5 5) u45 45),Z2678⟩,⟨⟨(R u71 Z729 71),Z3719,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1428,Z4129,Z1428,Z1428⟩,Z2038,Z2811⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 Z3086 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z949 u91 91),Z3917,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1616,Z2348⟩,⟨⟨Z440,Z3353,Z440,Z440⟩,⟨(R u70 Z1089 70),Z3993,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1768,Z2472⟩,⟨⟨Z586,Z3572,Z586,Z586⟩,⟨Z1309,Z4079,Z1309,Z1309⟩,(R u6 Z1920 6),Z2695⟩,⟨⟨Z769,Z3775,Z769,Z769⟩,⟨Z1483,(R Z4145 u126 126),Z1483,Z1483⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2837⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z983,Z3934,Z983,Z983⟩,Z1637,Z2382⟩,⟨⟨Z472,Z3403,Z472,Z472⟩,⟨(R u7 Z1129 7),Z4009,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1803,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u6 Z644 6),Z3620,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1379 27),Z4095,(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z1958,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3818,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1509,Z4161,Z1509,Z1509⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2862⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3295,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z3958,Z1000,Z1000⟩,Z1701,Z2415⟩,⟨⟨(R Z525 u91 91),Z3469,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1172,Z4029,Z1172,Z1172⟩,Z1837,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z682,Z3656,Z682,Z682⟩,⟨Z1395,Z4113,Z1395,Z1395⟩,(R u71 Z2000 71),Z2777⟩,⟨⟨Z868,Z3862,Z868,Z868⟩,(R u27 Z1540 27),Z2259,Z2895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2900,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z3874,Z878,Z878⟩,(R u27 Z1546 27),Z2264⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3300,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1011,Z3964,Z1011,Z1011⟩,Z1715,Z2421⟩,⟨⟨Z538,Z3479,Z538,Z538⟩,⟨Z1184,Z4035,Z1184,Z1184⟩,Z1842,(R u123 Z2628 123)⟩,⟨⟨(R u7 Z697 7),Z3689,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1416,Z4118,Z1416,Z1416⟩,Z2011,Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 (R u121 Z3037 121) 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z907 27),Z3902,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1586 u91 91),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3324,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z3980,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1744,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z568,Z3545,Z568,Z568⟩,⟨Z1215,(R Z4054 u45 45),Z1215,Z1215⟩,Z1884,Z2684⟩,⟨⟨Z745,Z3746,Z745,Z745⟩,⟨Z1457,(R Z4134 u45 45),Z1457,Z1457⟩,Z2048,Z2817⟩⟩,⟨⟨⟨Z161,(R Z3104 u122 122),Z161,Z161⟩,⟨Z957,(R Z3922 u45 45),Z957,Z957⟩,Z1621,Z2359⟩,⟨⟨Z451,Z3375,Z451,Z451⟩,⟨(R u70 Z1099 70),(R Z3998 u45 45),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1777,Z2480⟩,⟨⟨Z612,Z3579,Z612,Z612⟩,⟨(R (R Z1320 u89 89) u122 122),Z4084,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1935 70),(R u61 Z2702 61)⟩,⟨⟨Z778,Z3783,Z778,Z778⟩,⟨Z1492,Z4150,Z1492,Z1492⟩,Z2156,Z2844⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3231,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z988,Z3940,Z988,Z988⟩,(R u1 Z1647 1),Z2392⟩,⟨⟨(R u27 Z480 27),Z3413,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1146 71),Z4014,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1825 u44 44) u52 52),Z2580⟩,⟨⟨(R u6 Z653 6),Z3632,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1384 27),(R Z4100 u126 126),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u7 Z1973 7),Z2758⟩,⟨⟨Z846,Z3826,Z846,Z846⟩,⟨Z1519,Z4166,Z1519,Z1519⟩,(R u123 Z2202 123),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2904,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z3878,Z886,Z886⟩,Z1558,Z2268⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3310,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z3968,Z1032,Z1032⟩,Z1721,Z2430⟩,⟨⟨(R Z553 u44 44),Z3489,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1193,Z4041,Z1193,Z1193⟩,Z1847,Z2639⟩,⟨⟨(R u71 Z714 71),Z3708,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1420,Z4122,Z1420,Z1420⟩,Z2022,(R Z2801 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3907,Z921,Z921⟩,Z1595,Z2329⟩,⟨⟨Z425,Z3333,Z425,Z425⟩,⟨(R u6 Z1069 6),Z3984,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1749,Z2465⟩,⟨⟨Z574,Z3551,Z574,Z574⟩,⟨Z1286,Z4058,Z1286,Z1286⟩,Z1892,Z2688⟩,⟨⟨Z752,Z3756,Z752,Z752⟩,⟨(R (R Z1476 u89 89) u125 125),(R (R Z4138 u45 45) u126 126),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2059,Z2824⟩⟩,⟨⟨⟨Z187,(R u61 (R u57 Z3116 57) 61),Z187,Z187⟩,⟨(R Z975 u52 52),Z3927,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1627,Z2368⟩,⟨⟨Z459,Z3382,Z459,Z459⟩,⟨Z1105,Z4002,Z1105,Z1105⟩,Z1794,Z2484⟩,⟨⟨Z619,Z3610,Z619,Z619⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),(R Z4088 u126 126),(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩,(R u70 Z1944 70),Z2730⟩,⟨⟨Z787,Z3789,Z787,Z787⟩,⟨Z1497,Z4154,Z1497,Z1497⟩,(R Z2165 u105 105),Z2849⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u123 Z3244 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z993,Z3946,Z993,Z993⟩,(R u65 Z1679 65),(R Z2406 u45 45)⟩,⟨⟨(R u27 Z493 27),Z3433,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1153 71),Z4019,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1829,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3642,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1388,Z4105,Z1388,Z1388⟩,(R u7 Z1978 7),Z2765⟩,⟨⟨Z852,Z3830,Z852,Z852⟩,(R Z1532 u126 126),Z2250,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2908,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,Z3883,Z895,Z895⟩,Z1569,Z2272⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3314 u126 126),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z3972,Z1039,Z1039⟩,Z1727,Z2435⟩,⟨⟨Z558,Z3500,Z558,Z558⟩,⟨Z1200,Z4045,Z1200,Z1200⟩,Z1851,Z2675⟩,⟨⟨(R u71 Z723 71),Z3715,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1424 u91 91),Z4126,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2033,Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z937,Z3913,Z937,Z937⟩,(R Z1613 u64 64),Z2343⟩,⟨⟨Z433,Z3341,Z433,Z433⟩,⟨(R u6 Z1076 6),Z3990,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1757,Z2469⟩,⟨⟨Z578,Z3568,Z578,Z578⟩,⟨(R (R Z1294 u25 25) u58 58),Z4062,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1905,Z2692⟩,⟨⟨Z761,Z3760,Z761,Z761⟩,⟨(R (R Z1480 u89 89) u125 125),Z4142,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2063,Z2834⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u61 Z3167 61),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z979,Z3931,Z979,Z979⟩,Z1634,(R Z2379 u126 126)⟩,⟨⟨Z468,Z3388,Z468,Z468⟩,⟨(R u7 Z1118 7),Z4006,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1798,Z2541⟩,⟨⟨(R Z628 u69 69),Z3615,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1376 27),Z4092,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u70 Z1950 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z792,Z3810,Z792,Z792⟩,⟨Z1505,Z4158,Z1505,Z1505⟩,(R Z2169 u122 122),Z2857⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u123 Z3256 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z997,Z3954,Z997,Z997⟩,Z1696,Z2411⟩,⟨⟨Z513,Z3441,Z513,Z513⟩,⟨Z1163,Z4026,Z1163,Z1163⟩,Z1833,Z2594⟩,⟨⟨(R u70 Z676 70),Z3652,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1392,Z4110,Z1392,Z1392⟩,(R u71 Z1994 71),Z2770⟩,⟨⟨Z860,Z3859,Z860,Z860⟩,Z1537,Z2254,Z2891⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u123 (R u121 Z3026 121) 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z900 27),Z3897,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1581 u91 91),Z2306⟩,⟨⟨(R u1 Z379 1),Z3319,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,(R Z3976 u126 126),Z1048,Z1048⟩,Z1736,Z2450⟩,⟨⟨Z564,Z3512,Z564,Z564⟩,⟨Z1210,Z4050,Z1210,Z1210⟩,Z1879,Z2679⟩,⟨⟨(R u71 Z730 71),Z3721,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u61 Z1432 61),(R Z4130 u126 126),(R u61 Z1432 61),(R u61 Z1432 61)⟩,Z2040,Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 Z3087 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z950 u91 91),Z3918,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1617,(R Z2351 u45 45)⟩,⟨⟨Z442,Z3355,Z442,Z442⟩,⟨(R u70 Z1091 70),Z3994,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1769,Z2473⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3574,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1312,Z4080,Z1312,Z1312⟩,(R u6 Z1921 6),Z2697⟩,⟨⟨Z771,Z3776,Z771,Z771⟩,⟨Z1485,Z4146,Z1485,Z1485⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2838⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3211,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,(R Z3935 u126 126),Z984,Z984⟩,Z1638,Z2387⟩,⟨⟨Z473,Z3405,Z473,Z473⟩,⟨(R u7 Z1130 7),Z4010,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1812,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u6 Z647 6),Z3621,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1380 27),Z4096,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u7 Z1965 7),Z2753⟩,⟨⟨(R u65 Z824 65),Z3820,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1510,Z4162,Z1510,Z1510⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2863⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3296,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z3959,Z1001,Z1001⟩,Z1704,Z2416⟩,⟨⟨(R Z526 u91 91),Z3470,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1174,(R Z4030 u126 126),Z1174,Z1174⟩,Z1838,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z686,Z3658,Z686,Z686⟩,⟨Z1412,(R Z4114 u45 45),Z1412,Z1412⟩,(R u71 Z2002 71),Z2780⟩,⟨⟨Z872,Z3863,Z872,Z872⟩,(R u27 Z1541 27),Z2260,Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2901,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z3875,Z880,Z880⟩,(R u27 Z1547 27),Z2265⟩,⟨⟨Z315,Z3307,Z315,Z315⟩,⟨(R Z1025 u5 5),Z3965,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1716,Z2422⟩,⟨⟨(R Z550 u44 44),Z3483,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1186,Z4037,Z1186,Z1186⟩,Z1843,(R u123 Z2629 123)⟩,⟨⟨(R u7 Z703 7),Z3690,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1417,Z4119,Z1417,Z1417⟩,Z2016,Z2791⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 (R u121 Z3039 121) 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z3903,Z911,Z911⟩,Z1587,(R Z2326 u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3327,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1057,Z3981,Z1057,Z1057⟩,Z1745,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z569,Z3546,Z569,Z569⟩,⟨Z1269,Z4055,Z1269,Z1269⟩,Z1886,Z2685⟩,⟨⟨Z746,Z3750,Z746,Z746⟩,⟨Z1462,(R Z4135 u45 45),Z1462,Z1462⟩,Z2049,Z2818⟩⟩,⟨⟨⟨Z162,(R u61 (R u57 Z3106 57) 61),Z162,Z162⟩,⟨Z963,Z3924,Z963,Z963⟩,Z1622,Z2360⟩,⟨⟨Z453,Z3376,Z453,Z453⟩,⟨(R u70 Z1100 70),Z3999,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1778,Z2481⟩,⟨⟨Z613,Z3591,Z613,Z613⟩,⟨(R Z1321 u122 122),Z4085,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1938 70),(R u61 Z2715 61)⟩,⟨⟨Z781,Z3784,Z781,Z781⟩,⟨Z1493,(R Z4151 u126 126),Z1493,Z1493⟩,Z2158,Z2845⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3236 u59 59) u64 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z989,Z3941,Z989,Z989⟩,(R (R Z1661 u41 41) u49 49),Z2399⟩,⟨⟨Z481,Z3415,Z481,Z481⟩,⟨(R u71 Z1148 71),Z4015,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1826,Z2583⟩,⟨⟨(R u70 Z661 70),Z3633,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1385 27),Z4101,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u7 Z1974 7),Z2759⟩,⟨⟨Z847,Z3827,Z847,Z847⟩,⟨(R Z1529 u126 126),(R Z4167 u126 126),(R Z1529 u126 126),(R Z1529 u126 126)⟩,(R u123 Z2206 123),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2905,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z3879,Z889,Z889⟩,Z1562,Z2269⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3311 u126 126),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z3969,Z1034,Z1034⟩,Z1722,Z2432⟩,⟨⟨Z554,Z3491,Z554,Z554⟩,⟨Z1194,Z4042,Z1194,Z1194⟩,Z1848,(R u123 Z2640 123)⟩,⟨⟨(R u71 Z717 71),Z3710,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1421,(R Z4123 u45 45),Z1421,Z1421⟩,Z2023,(R Z2803 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3908,Z925,Z925⟩,(R Z1609 u64 64),Z2340⟩,⟨⟨Z427,Z3335,Z427,Z427⟩,⟨(R u6 Z1071 6),Z3987,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1751,Z2466⟩,⟨⟨Z575,Z3563,Z575,Z575⟩,⟨(R (R Z1291 u25 25) u58 58),Z4059,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1895,Z2689⟩,⟨⟨Z755,Z3757,Z755,Z755⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4139 u45 45),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2060,Z2830⟩⟩,⟨⟨⟨Z188,(R u61 (R u57 Z3118 57) 61),Z188,Z188⟩,⟨(R Z976 u52 52),Z3928,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1628,(R Z2376 u126 126)⟩,⟨⟨Z460,Z3384,Z460,Z460⟩,⟨Z1110,Z4003,Z1110,Z1110⟩,Z1795,Z2485⟩,⟨⟨Z622,Z3611,Z622,Z622⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),Z4089,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩,(R u70 Z1946 70),Z2736⟩,⟨⟨Z789,Z3791,Z789,Z789⟩,⟨Z1499,Z4155,Z1499,Z1499⟩,(R (R Z2166 u105 105) u122 122),Z2853⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3247,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z994,Z3948,Z994,Z994⟩,(R (R Z1687 u105 105) u113 113),(R Z2408 u45 45)⟩,⟨⟨Z501,Z3434,Z501,Z501⟩,⟨(R u71 Z1155 71),Z4021,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1830,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3644,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1389,Z4106,Z1389,Z1389⟩,(R u71 Z1988 71),Z2766⟩,⟨⟨Z854,Z3831,Z854,Z854⟩,(R Z1533 u126 126),Z2251,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2909,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z3884,Z896,Z896⟩,Z1570,Z2273⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3316 u126 126),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z3973,Z1041,Z1041⟩,Z1730,Z2437⟩,⟨⟨Z560,Z3501,Z560,Z560⟩,⟨Z1202,(R Z4046 u126 126),Z1202,Z1202⟩,Z1852,Z2676⟩,⟨⟨(R u71 Z726 71),Z3716,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1425 u91 91),Z4127,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2034,Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u123 Z3083 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z945 u91 91),Z3914,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1614,Z2345⟩,⟨⟨Z434,Z3351,Z434,Z434⟩,⟨(R u6 Z1077 6),Z3991,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1760,Z2470⟩,⟨⟨Z579,Z3569,Z579,Z579⟩,⟨Z1306,Z4077,Z1306,Z1306⟩,(R u6 Z1912 6),Z2693⟩,⟨⟨Z763,Z3762,Z763,Z763⟩,⟨Z1481,Z4143,Z1481,Z1481⟩,Z2117,Z2835⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u61 Z3168 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z3932,Z981,Z981⟩,Z1635,(R Z2380 u126 126)⟩,⟨⟨Z469,Z3390,Z469,Z469⟩,⟨(R u7 Z1120 7),Z4007,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1799,Z2560⟩,⟨⟨(R Z630 u69 69),Z3616,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1377 27),(R Z4093 u45 45),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u70 Z1951 70),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3816,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1506,Z4159,Z1506,Z1506⟩,Z2170,Z2858⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3257,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z3956,Z998,Z998⟩,Z1698,Z2412⟩,⟨⟨(R Z521 u91 91),Z3443,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1168,Z4027,Z1168,Z1168⟩,Z1834,Z2613⟩,⟨⟨(R u70 Z677 70),Z3653,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1393,(R Z4111 u126 126),Z1393,Z1393⟩,(R u71 Z1997 71),Z2771⟩,⟨⟨Z863,Z3860,Z863,Z863⟩,Z1538,Z2256,Z2892⟩⟩⟩,⟨⟨⟨⟨Z35,(R u123 (R u121 Z3027 121) 123),Z35,Z35⟩,⟨Z902,Z3898,Z902,Z902⟩,(R Z1582 u91 91),Z2311⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3320,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R Z1051 u69 69),Z3977,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1741,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z565,Z3515,Z565,Z565⟩,⟨Z1212,Z4051,Z1212,Z1212⟩,Z1880,Z2680⟩,⟨⟨(R u71 Z732 71),Z3722,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u61 Z1443 61),Z4131,(R u61 Z1443 61),(R u61 Z1443 61)⟩,Z2042,Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u123 Z3088 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z3919,Z951,Z951⟩,Z1618,(R Z2353 u45 45)⟩,⟨⟨Z443,Z3359,Z443,Z443⟩,⟨(R u70 Z1093 70),Z3995,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1773,Z2475⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3575,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4081 u45 45),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1923 6),Z2698⟩,⟨⟨Z772,Z3778,Z772,Z772⟩,⟨Z1486,Z4147,Z1486,Z1486⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2840⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u61 Z3225 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z985,(R Z3936 u126 126),Z985,Z985⟩,Z1639,Z2388⟩,⟨⟨Z474,Z3408,Z474,Z474⟩,⟨(R u71 Z1139 71),(R Z4011 u126 126),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u6 Z648 6),Z3623,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1381 27),Z4097,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u7 Z1967 7),Z2754⟩,⟨⟨(R u65 Z830 65),Z3823,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1512,(R Z4163 u126 126),Z1512,Z1512⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2869⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3297,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z3960,Z1002,Z1002⟩,Z1705,Z2418⟩,⟨⟨Z527,Z3471,Z527,Z527⟩,⟨Z1176,Z4031,Z1176,Z1176⟩,Z1839,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3661,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1413,Z4115,Z1413,Z1413⟩,(R u71 Z2003 71),Z2782⟩,⟨⟨Z873,Z3864,Z873,Z873⟩,Z1543,Z2261,Z2897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z3876,Z882,Z882⟩,(R u27 Z1552 27),Z2266⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3308,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1028 u5 5),Z3966,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1718,Z2424⟩,⟨⟨(R Z551 u44 44),Z3486,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1190,Z4038,Z1190,Z1190⟩,Z1845,Z2630⟩,⟨⟨(R u7 Z704 7),Z3696,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1418,Z4120,Z1418,Z1418⟩,Z2017,Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 (R Z3050 u91 91) 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z913 27),Z3904,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1589,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z421,Z3328,Z421,Z421⟩,⟨(R u6 Z1060 6),Z3982,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1746,Z2462⟩,⟨⟨Z570,Z3547,Z570,Z570⟩,⟨Z1280,Z4056,Z1280,Z1280⟩,Z1889,Z2686⟩,⟨⟨Z749,Z3752,Z749,Z749⟩,⟨Z1468,(R Z4136 u45 45),Z1468,Z1468⟩,Z2051,Z2819⟩⟩,⟨⟨⟨Z163,(R u61 (R u57 Z3110 57) 61),Z163,Z163⟩,⟨Z972,Z3925,Z972,Z972⟩,Z1623,Z2362⟩,⟨⟨Z454,Z3378,Z454,Z454⟩,⟨(R u70 Z1102 70),Z4000,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1784,Z2482⟩,⟨⟨Z616,Z3598,Z616,Z616⟩,⟨(R u27 Z1339 27),Z4086,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u70 Z1940 70),(R Z2723 u49 49)⟩,⟨⟨Z784,Z3786,Z784,Z784⟩,⟨Z1494,Z4152,Z1494,Z1494⟩,Z2161,Z2846⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 Z3242 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z3942,Z990,Z990⟩,(R u65 Z1670 65),Z2401⟩,⟨⟨(R u27 Z484 27),Z3417,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1150 71),Z4016,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1827,Z2586⟩,⟨⟨(R u70 Z664 70),Z3635,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1386,Z4102,Z1386,Z1386⟩,(R u7 Z1976 7),Z2760⟩,⟨⟨Z849,Z3828,Z849,Z849⟩,(R Z1530 u126 126),(R u123 Z2216 123),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2906,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z3880,Z892,Z892⟩,Z1563,Z2270⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3312 u126 126),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z3970,Z1035,Z1035⟩,Z1724,Z2433⟩,⟨⟨Z555,Z3495,Z555,Z555⟩,⟨Z1196,Z4043,Z1196,Z1196⟩,Z1849,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3712,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1422 u91 91),Z4124,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2025,(R Z2804 u126 126)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z88,Z88⟩,⟨Z928,Z3911,Z928,Z928⟩,(R Z1610 u64 64),Z2341⟩,⟨⟨Z428,Z3337,Z428,Z428⟩,⟨(R u6 Z1073 6),Z3988,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1752,Z2467⟩,⟨⟨Z576,Z3564,Z576,Z576⟩,⟨(R (R Z1292 u25 25) u58 58),Z4060,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R Z1900 u69 69),Z2690⟩,⟨⟨Z758,Z3758,Z758,Z758⟩,⟨(R Z1478 u125 125),Z4140,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2061,Z2832⟩⟩,⟨⟨⟨Z189,(R u61 (R u57 Z3123 57) 61),Z189,Z189⟩,⟨(R Z977 u52 52),Z3929,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1629,Z2377⟩,⟨⟨Z463,Z3385,Z463,Z463⟩,⟨(R u7 Z1113 7),Z4004,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1796,Z2486⟩,⟨⟨Z625,Z3613,Z625,Z625⟩,⟨(R (R u27 Z1347 27) u59 59),Z4090,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u70 Z1947 70),Z2742⟩,⟨⟨Z790,Z3792,Z790,Z790⟩,⟨Z1500,(R Z4156 u126 126),Z1500,Z1500⟩,(R (R Z2167 u105 105) u122 122),Z2854⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u123 Z3254 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z3951,Z995,Z995⟩,Z1693,Z2409⟩,⟨⟨Z504,Z3437,Z504,Z504⟩,⟨(R u71 Z1156 71),(R Z4023 u45 45),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1831,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3645,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1390,Z4107,Z1390,Z1390⟩,(R u71 Z1991 71),Z2767⟩,⟨⟨Z856,Z3854,Z856,Z856⟩,Z1534,Z2252,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2910,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z3885,Z897,Z897⟩,Z1575,Z2274⟩,⟨⟨Z368,Z3317,Z368,Z368⟩,⟨Z1043,Z3974,Z1043,Z1043⟩,Z1731,Z2439⟩,⟨⟨Z562,Z3509,Z562,Z562⟩,⟨Z1204,Z4047,Z1204,Z1204⟩,(R (R Z1874 u5 5) u45 45),Z2677⟩,⟨⟨(R u71 Z727 71),Z3718,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1426 u91 91),Z4128,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2035,Z2809⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u123 Z3085 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z948 u91 91),Z3916,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1615,Z2346⟩,⟨⟨Z437,Z3352,Z437,Z437⟩,⟨(R u70 Z1086 70),Z3992,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1763,Z2471⟩,⟨⟨Z580,Z3570,Z580,Z580⟩,⟨Z1307,Z4078,Z1307,Z1307⟩,(R u6 Z1918 6),Z2694⟩,⟨⟨Z768,Z3763,Z768,Z768⟩,⟨Z1482,Z4144,Z1482,Z1482⟩,Z2135,Z2836⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3178,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,Z3933,Z982,Z982⟩,Z1636,(R Z2381 u126 126)⟩,⟨⟨Z471,Z3401,Z471,Z471⟩,⟨(R u7 Z1127 7),Z4008,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1800,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z633,Z3619,Z633,Z633⟩,⟨(R u27 Z1378 27),Z4094,(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z1952,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3817,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1508,(R Z4160 u126 126),Z1508,Z1508⟩,Z2188,Z2859⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3261 u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z3957,Z999,Z999⟩,Z1699,Z2413⟩,⟨⟨(R Z524 u91 91),Z3446,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1170,Z4028,Z1170,Z1170⟩,Z1836,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u70 Z679 70),Z3654,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1394,Z4112,Z1394,Z1394⟩,(R u71 Z1999 71),Z2776⟩,⟨⟨Z866,Z3861,Z866,Z866⟩,(R u27 Z1539 27),Z2258,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u123 (R u121 Z3028 121) 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z903 27),Z3900,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1583 u91 91),Z2317⟩,⟨⟨(R u65 Z396 65),Z3321,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z3978,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1742,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z566,Z3519,Z566,Z566⟩,⟨Z1213,Z4052,Z1213,Z1213⟩,Z1881,Z2681⟩,⟨⟨Z735,Z3724,Z735,Z735⟩,⟨(R Z1449 u25 25),(R Z4132 u45 45),(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2043,Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3095,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z3920,Z952,Z952⟩,Z1619,Z2356⟩,⟨⟨Z448,Z3372,Z448,Z448⟩,⟨(R u70 Z1095 70),Z3996,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1774,Z2476⟩,⟨⟨Z609,Z3577,Z609,Z609⟩,⟨(R (R Z1318 u89 89) u122 122),Z4082,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1924 6),Z2699⟩,⟨⟨Z775,Z3780,Z775,Z775⟩,⟨Z1487,Z4148,Z1487,Z1487⟩,(R (R Z2143 u44 44) u58 58),Z2841⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u61 Z3226 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z3937,Z986,Z986⟩,Z1640,Z2389⟩,⟨⟨(R u27 Z477 27),Z3410,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1142 71),(R Z4012 u126 126),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z650 6),Z3627,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1382 27),Z4098,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u7 Z1968 7),Z2755⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3824,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1513,Z4164,Z1513,Z1513⟩,(R (R Z2195 u44 44) u59 59),Z2875⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3298,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,(R Z3961 u45 45),Z1003,Z1003⟩,Z1707,Z2419⟩,⟨⟨Z528,Z3472,Z528,Z528⟩,⟨Z1178,Z4032,Z1178,Z1178⟩,Z1840,(R u123 Z2625 123)⟩,⟨⟨(R u7 Z694 7),Z3663,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1414,Z4116,Z1414,Z1414⟩,(R u71 Z2004 71),Z2783⟩,⟨⟨Z875,Z3866,Z875,Z875⟩,Z1544,Z2262,Z2898⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
