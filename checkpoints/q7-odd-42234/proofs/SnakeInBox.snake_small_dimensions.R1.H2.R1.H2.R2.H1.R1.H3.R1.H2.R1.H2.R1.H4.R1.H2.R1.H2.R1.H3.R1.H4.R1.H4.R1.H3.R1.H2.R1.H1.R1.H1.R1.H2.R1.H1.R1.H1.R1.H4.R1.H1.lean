import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2158521 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8523735103) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 12886376500) (lf 1368103) (lf 1368103)) (lf 9371806279240076607646) (lf 1826911)) (node (node (lf 1695903) (lf 3195173) (lf 1695903) (lf 1695903)) (node (lf 7315267629) (lf 131955623329876) (lf 7315267629) (lf 7315267629)) (lf 360328107062231048) (lf 130307497681093)) (node (node (lf 100615582834835) (lf 12483338298) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447573) (lf 14966972619) (lf 130307900334283)) (node (node (lf 14832345243) (lf 11275477032) (lf 14832345243) (lf 14832345243)) (lf 105016045559987) (lf 8191327264458147414166) (lf 140203773485231))) (node (node (node (lf 1613957) (lf 17114734785) (lf 1613957) (lf 1613957)) (node (lf 127005875314855) (lf 117659958689846) (lf 127005875314855) (lf 127005875314855)) (lf 40686628405315) (lf 123710025195735)) (node (node (lf 10403094675) (lf 3211583) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 136354072559706) (lf 3288719399) (lf 3288719399)) (lf 128107668906121) (lf 60480052314150)) (node (node (lf 18143619768329) (lf 15704342533) (lf 18143619768329) (lf 18143619768329)) (lf 279253966913847318) (lf 101553901283135817486237712) (lf 59930565189677)) (node (node (lf 10805829787) (lf 14630920282) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 136903762026697) (lf 62129789599792))) (node (node (node (lf 6198790635083801870468) (lf 3326211) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 126456320278586) (lf 128104447402149) (lf 128104447402149)) (lf 125908377215173) (lf 9371954918371161194654)) (node (node (lf 46732801155093) (lf 3195229) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 139653412798566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128657491853515) (lf 9076843046387410583718)) (node (node (lf 6789122479188201341064) (lf 12080701492) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638497305) (lf 14698569875) (lf 16175177933)) (node (node (lf 106113677910169) (lf 98966247473176) (lf 106113677910169) (lf 106113677910169)) (lf 12953559197) (lf 121510733439131) (lf 17114800375))) (node (node (node (lf 1679493) (lf 3293455) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034107016) (lf 116561655005256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98531217785703672605851654) (lf 15101321377)) (node (node (lf 7822230220957683957892) (lf 3309947) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282405043) (lf 14832738501) (lf 136904835899561)) (node (node (lf 120407194820755) (lf 15033491552) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280873) (lf 990909030104334484) (lf 61030076833871)) (node (node (lf 55528357404707) (lf 100066832859176) (lf 55528357404707) (lf 55528357404707)) (lf 106115691372719) (lf 53332555767837) (lf 16712016057)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114783983) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 119858847760436) (lf 30239724216359) (lf 30239724216359)) (lf 12953575601) (lf 53332690034719)) (node (node (lf 139273) (lf 3211559) (lf 139273) (lf 139273)) (node (lf 11879686315) (lf 123159664394326) (lf 11879686315) (lf 11879686315)) (lf 119310502125765) (lf 128108474179749)) (node (node (lf 118209782161559) (lf 13422862408) (lf 118209782161559) (lf 118209782161559)) (lf 846777897163571364) (lf 16040845519) (lf 131407411765419)) (node (node (lf 14832345237) (lf 12215001142) (lf 14832345237) (lf 14832345237)) (lf 103916399648923) (lf 9076798001593970114710) (lf 9372026984762366017710))) (node (node (node (lf 319495) (lf 1974497) (lf 319495) (lf 319495)) (node (lf 1035927981531652230) (lf 126456051843126) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 46734412128323) (lf 123710025162959)) (node (node (lf 12013723795) (lf 3195205) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 128657893703776) (lf 7449468967) (lf 7449468967)) (lf 8560262138234951729288) (lf 135805726957799)) (node (node (lf 252219172996694024) (lf 16643981317) (lf 252219172996694024) (lf 252219172996694024)) (lf 7010591510958326464662) (lf 123709085556937) (lf 13429720636300764741676)) (node (node (lf 10671579287) (lf 15302008932) (lf 10671579287) (lf 10671579287)) (lf 106115557187757) (lf 136903761928345) (lf 16175177961))) (node (node (node (lf 368657) (lf 3227913) (lf 368657) (lf 368657)) (node (lf 128104447402121) (lf 139650460008506) (lf 128104447402121) (lf 128104447402121)) (lf 1026937276696404100) (lf 1843297)) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215841098488869093392) (lf 136355548954736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241787981) (lf 136904835916005)) (node (node (lf 7969822190145161576584) (lf 12483354682) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719541) (lf 6174711828) (lf 8855504637150434525356)) (node (node (lf 123708011454617) (lf 109961363914776) (lf 123708011454617) (lf 123708011454617)) (lf 1564735) (lf 999920078253867210) (lf 17114783975))) (node (node (node (lf 918828892453732484) (lf 3227925) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 125357748158536) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023060679) (lf 15772459235)) (node (node (lf 47830433718291) (lf 1106053) (lf 47830433718291) (lf 47830433718291)) (lf 12282388627) (lf 1695823) (lf 132506789159081)) (node (node (lf 981871590655615122) (lf 15436144742) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614182553) (lf 6308945990) (lf 110620845065368920025317422)) (node (node (lf 55528894308389) (lf 116559507521576) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 123709890977997) (lf 1040475)))) (node (node (node (node (lf 1089541) (lf 17114718399) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 128654940913716) (lf 56628003266595) (lf 56628003266595)) (lf 12953559217) (lf 69825498701903)) (node (node (lf 1187977) (lf 3178801) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 131955757547606) (lf 11879686309) (lf 11879686309)) (lf 128107668906183) (lf 1044961022799544484)) (node (node (lf 118209782210711) (lf 14362386518) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163456660) (lf 53331750412361) (lf 1071986469458493610)) (node (node (lf 2214846491) (lf 1573009) (lf 2214846491) (lf 2214846491)) (lf 105015911211163) (lf 119311441764505) (lf 1974385))) (node (node (node (lf 1368199) (lf 1144050660901912768) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 139650191573046) (lf 26940786663433) (lf 26940786663433)) (lf 55530505183301) (lf 140202699612375)) (node (node (lf 7748434236364146507923) (lf 3162439) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 126459138850916) (lf 12819243183) (lf 12819243183)) (lf 12175256455500821782594) (lf 128108608413863)) (node (node (lf 119307280507029) (lf 1187847) (lf 119307280507029) (lf 119307280507029)) (lf 9076653869361651826838) (lf 8855446076609906966672) (lf 15906726117)) (node (node (lf 14966579351) (lf 15704662122) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 9150593986187843141784) (lf 8892402629997261095088))) (node (node (node (lf 630813) (lf 3244301) (lf 630813) (lf 630813)) (node (lf 128105521225897) (lf 14631305306) (lf 128105521225897) (lf 128105521225897)) (lf 56629748359235) (lf 53332555735073)) (node (node (lf 117108525670547) (lf 3285391) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849705) (lf 7315628109) (lf 132506789404841)) (node (node (lf 32437673615379) (lf 13422878792) (lf 32437673615379) (lf 32437673615379)) (lf 106115288719529) (lf 117112149942421) (lf 62129856929871)) (node (node (lf 8265006124671624741008) (lf 123155503644696) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216672815) (lf 999919527894007962) (lf 16577781943))) (node (node (node (lf 9961593105864873607174) (lf 3277079) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 136352864600136) (lf 129205167055019) (lf 129205167055019)) (lf 1035945575462789254) (lf 59930162274341)) (node (node (lf 30238650327059) (lf 10200743941) (lf 30238650327059) (lf 30238650327059)) (lf 31339638464533) (lf 6375989319) (lf 8855486620552901755048)) (node (node (lf 4093911069) (lf 16107233392) (lf 4093911069) (lf 4093911069)) (lf 9150449853405433495704) (lf 119311441748167) (lf 132507192090799)) (node (node (lf 99517413531813) (lf 125355600674856) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 14832853205) (lf 745531)))) (node (node (node (node (lf 565253) (lf 2089201) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 102266795671606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12953460897) (lf 52232909938719)) (node (node (lf 1204243) (lf 3326257) (lf 1204243) (lf 1204243)) (node (lf 15906218149) (lf 125358956118106) (lf 15906218149) (lf 15906218149)) (lf 128107668906181) (lf 61029808136231)) (node (node (lf 7896026205551422750854) (lf 15301640197) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307581975) (lf 62127843418185) (lf 62129722712165)) (node (node (lf 4228112407) (lf 14228267092) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 119311441666201) (lf 62129722499121))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 252227970163589128) (lf 117660227125306) (lf 252227970163589128) (lf 252227970163589128)) (lf 97926681079912863791333380) (lf 140202699579599)) (node (node (lf 46731190509587) (lf 3162443) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452267) (lf 139653278580836) (lf 16040452267) (lf 16040452267)) (lf 129207314784459) (lf 131407143297191)) (node (node (lf 88520954912905) (lf 10201653272) (lf 88520954912905) (lf 88520954912905)) (lf 31339772813337) (lf 14698586323) (lf 15906726061)) (node (node (lf 53328528793625) (lf 16644186232) (lf 53328528793625) (lf 53328528793625)) (lf 106115557138605) (lf 122610379350227) (lf 1859795))) (node (node (node (lf 1417361) (lf 3162383) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 15705047146) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 47834057990211) (lf 53332488618016)) (node (node (lf 117110136316053) (lf 3162491) (lf 117110136316053) (lf 117110136316053)) (lf 8855234388183685070992) (lf 15906480331) (lf 136905372803301)) (node (node (lf 102814874558611) (lf 14362402902) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703145) (lf 121510330671253) (lf 62129856897071)) (node (node (lf 1351717) (lf 131951596797976) (lf 1351717) (lf 1351717)) (lf 106115691405495) (lf 53332555816989) (lf 16712130793))) (node (node (node (lf 1302663) (lf 3211553) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (lf 44535120453701) (lf 59380406452260)) (node (node (lf 84022336846697872777953286) (lf 12080685108) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 270246767524872212) (lf 14027448519) (lf 1925227)) (node (node (lf 6241624093) (lf 17046757502) (lf 6241624093) (lf 6241624093)) (lf 4228358203) (lf 135804250415303) (lf 140203773485287)) (node (node (lf 810742502202318980) (lf 136350717116456) (lf 810742502202318980) (lf 810742502202318980)) (lf 9371810785588751548590) (lf 15101305045) (lf 1810621))))) (node (node (node (node (node (lf 286739) (lf 8523604031) (lf 286739) (lf 286739)) (node (lf 25841275035683) (lf 109963242962996) (lf 25841275035683) (lf 25841275035683)) (lf 106115691421881) (lf 53332690034775)) (node (node (lf 1695919) (lf 3227941) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 136353669906516) (lf 4094009381) (lf 4094009381)) (lf 40136872591368) (lf 125909316706469)) (node (node (lf 118207768879251) (lf 1572869) (lf 118207768879251) (lf 118207768879251)) (lf 101716973625493) (lf 16040714443) (lf 130307900137643)) (node (node (lf 10805813397) (lf 12080021521) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 9076798002144061571222) (lf 140203773452495))) (node (node (node (lf 1105927) (lf 2040049) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 119858981978166) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 123710025195727)) (node (node (lf 12013707411) (lf 3277119) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 139652607492186) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443769540) (lf 131407277777123)) (node (node (lf 18143619751945) (lf 15704563818) (lf 18143619751945) (lf 18143619751945)) (lf 34088551759894) (lf 114912858317001) (lf 62129722662989)) (node (node (lf 10805829783) (lf 15033171985) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 119311307448473) (lf 62129655382064))) (node (node (node (lf 7379382255801213173892) (lf 3350935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289447) (lf 128655343566906) (lf 128104984289447) (lf 128104984289447)) (lf 125908377247941) (lf 9371954918371161129118)) (node (node (lf 46732801187861) (lf 3277149) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 131957099724906) (lf 1450033) (lf 1450033)) (lf 1679437) (lf 9076870068535266164902)) (node (node (lf 7969714099905612644488) (lf 12214255623) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119913) (lf 1744981) (lf 16175177901)) (node (node (lf 123705863954585) (lf 100065759117336) (lf 123705863954585) (lf 123705863954585)) (lf 12685058221) (lf 121510733373595) (lf 16712130791))) (node (node (node (lf 1417373) (lf 3326223) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 117661166649416) (lf 1400875) (lf 1400875)) (lf 98531217821735768159698950) (lf 15101272225)) (node (node (lf 7822230220957885309060) (lf 3342715) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550840499) (lf 15906480325) (lf 128108474212521)) (node (node (lf 120409073901723) (lf 15301640199) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280857) (lf 990910679573102740) (lf 61030076833839)) (node (node (lf 55528894275619) (lf 102265856147496) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372703) (lf 12839366271999406604316) (lf 16711884985)))) (node (node (node (node (lf 1204357) (lf 17114783967) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 123157382692916) (lf 56628003282983) (lf 56628003282983)) (lf 12953575585) (lf 53332690001999)) (node (node (lf 270353) (lf 3227943) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 125358687682646) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 130307497435301)) (node (node (lf 100615985488019) (lf 14227767301) (lf 100615985488019) (lf 100615985488019)) (lf 846777897163571348) (lf 8781650092566125297862) (lf 129207851638955)) (node (node (lf 14832607389) (lf 12482723857) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 123709622509781) (lf 8855513644349823500462))) (node (node (node (lf 581639) (lf 1974465) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 128655075131446) (lf 1384489) (lf 1384489)) (lf 55530505150531) (lf 140202833862871)) (node (node (lf 14161207443) (lf 3227973) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 131956428636256) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443769480) (lf 131407277777095)) (node (node (lf 252219172996677640) (lf 16644087928) (lf 252219172996677640) (lf 252219172996677640)) (lf 9076653869361651925158) (lf 132505178579145) (lf 16175177963)) (node (node (lf 12819095707) (lf 15435874321) (lf 12819095707) (lf 12819095707)) (lf 106115557187741) (lf 9150593986187843240136) (lf 16175177937))) (node (node (node (lf 630801) (lf 3326217) (lf 630801) (lf 630801)) (node (lf 128104984289445) (lf 13423345736) (lf 128104984289445) (lf 128104984289445)) (lf 1026937276964839556) (lf 53332690051153)) (node (node (lf 99516071190675) (lf 3342687) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524526761) (lf 139654083887216) (lf 97318524526761) (lf 97318524526761)) (lf 7315529805) (lf 128108608659657)) (node (node (lf 7969822190145161560200) (lf 1572871) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974313) (lf 5704810516) (lf 1957999)) (node (node (lf 7084274890716363292816) (lf 116558433779736) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 34638576148527) (lf 999920078253867162) (lf 17114783959))) (node (node (node (lf 253969) (lf 3326229) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 126457259802696) (lf 102816082665643) (lf 102816082665643)) (lf 127008023109831) (lf 15772475619)) (node (node (lf 30238650343447) (lf 1187845) (lf 30238650343447) (lf 30238650343447)) (lf 12550824083) (lf 5436465223) (lf 136904835670185)) (node (node (lf 981886983952629915) (lf 15704342535) (lf 981886983952629915) (lf 981886983952629915)) (lf 9150449853405433594024) (lf 6308945942) (lf 110621361574202983892762670)) (node (node (lf 55528894341157) (lf 117659019165736) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 15101305051) (lf 1040443)))) (node (node (node (node (lf 73733) (lf 17114587327) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 131953475846196) (lf 56628540137507) (lf 56628540137507)) (lf 12953559201) (lf 69825498701855)) (node (node (lf 1319057) (lf 3211569) (lf 1319057) (lf 1319057)) (node (lf 12685025453) (lf 136353804124246) (lf 12685025453) (lf 12685025453)) (lf 119310502125705) (lf 1062975421309026468)) (node (node (lf 6715326495144419672198) (lf 14630469637) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 62127843434569) (lf 1062978719843958954)) (node (node (lf 2214846487) (lf 13422362641) (lf 2214846487) (lf 2214846487)) (lf 102816351084699) (lf 123709622509769) (lf 62129856946257))) (node (node (node (lf 1630343) (lf 3162371) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 12886425658) (lf 26940786647049) (lf 26940786647049)) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 1220629) (lf 3211591) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 128658162139236) (lf 16040468655) (lf 16040468655)) (lf 12175328519692063703115) (lf 131407143526599)) (node (node (lf 119307817394327) (lf 1105937) (lf 119307817394327) (lf 119307817394327)) (lf 9076653868811560468630) (lf 8855446076609906933904) (lf 130307900350669)) (node (node (lf 14966841503) (lf 16107044881) (lf 14966841503) (lf 14966841503)) (lf 12685107381) (lf 9150593986187708924056) (lf 2023651))) (node (node (node (lf 630829) (lf 3260685) (lf 630829) (lf 630829)) (node (lf 128104984289417) (lf 15033958496) (lf 128104984289417) (lf 128104984289417)) (lf 47834058006599) (lf 53332622934096)) (node (node (lf 117110136283283) (lf 3309935) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766697) (lf 14027432139) (lf 136904835915977)) (node (node (lf 10404224882845128286226) (lf 14227767303) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288719513) (lf 121510599237829) (lf 62129856929839)) (node (node (lf 2617548835) (lf 125354526933016) (lf 2617548835) (lf 2617548835)) (lf 69823216672799) (lf 1810525) (lf 16577650871))) (node (node (node (lf 1302673) (lf 3162395) (lf 1302673) (lf 1302673)) (node (lf 102266259734699) (lf 139651399532616) (lf 102266259734699) (lf 102266259734699)) (lf 8486466157489772093574) (lf 7248584772)) (node (node (lf 47830836371475) (lf 10201636888) (lf 47830836371475) (lf 47830836371475)) (lf 32989107363876) (lf 7449731143) (lf 9150634525732254580904)) (node (node (lf 6241394717) (lf 16643981319) (lf 6241394717) (lf 6241394717)) (lf 9150449853405299277976) (lf 122610110881991) (lf 140203907735783)) (node (node (lf 125905692598437) (lf 126455112319016) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833775) (lf 121510733455517) (lf 1702429935492874298)))) (node (node (node (node (lf 1122437) (lf 2089185) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 12886392886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7121298999747529801888) (lf 69825364418639)) (node (node (lf 1543675923) (lf 3195197) (lf 1543675923) (lf 1543675923)) (node (lf 15906349229) (lf 126458467762266) (lf 15906349229) (lf 15906349229)) (lf 119310502109321) (lf 7382818886)) (node (node (lf 1253401) (lf 15301910628) (lf 1253401) (lf 1253401)) (lf 34088619008038) (lf 62128917192781) (lf 62129722712141)) (node (node (lf 6375596055) (lf 14362001425) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 136903762043033) (lf 62129789829200))) (node (node (node (lf 79791760533807327459983364) (lf 3227907) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 252227970163572744) (lf 119859250413626) (lf 252227970163572744) (lf 252227970163572744)) (lf 97926681115943859833552900) (lf 140202699579551)) (node (node (lf 46732801122323) (lf 3342667) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 128658296356966) (lf 12819226791) (lf 12819226791)) (lf 129207314800843) (lf 9076870068535266394310)) (node (node (lf 119307280490633) (lf 11274616839) (lf 119307280490633) (lf 119307280490633)) (lf 66524279136309) (lf 14295916691) (lf 16175177957)) (node (node (lf 53328528777241) (lf 17046683665) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138589) (lf 122610379350219) (lf 1859763))) (node (node (node (lf 1679505) (lf 3211535) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 16107700336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687883331) (lf 15101321437)) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827497320592) (lf 14027432133) (lf 132506789388489)) (node (node (lf 120407060603027) (lf 14630469639) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703129) (lf 990910679573217476) (lf 69826572574799)) (node (node (lf 29139809902627) (lf 136349643374616) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405487) (lf 51133398294605) (lf 16712130777))) (node (node (node (lf 1433735) (lf 3244321) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 125358553464916) (lf 3020251173) (lf 3020251173)) (lf 40136939708425) (lf 59380406452260)) (node (node (lf 84023517438318590189256710) (lf 12214255621) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101716973740197) (lf 14966989007) (lf 7449976939)) (node (node (lf 10805813403) (lf 10200743953) (lf 10805813403) (lf 10805813403)) (lf 4094124075) (lf 135804250415255) (lf 131407411994831)) (node (node (lf 1026915284316102788) (lf 139649252048936) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 9371810785588751548574) (lf 14832804045) (lf 15839494332))))) (node (node (node (node (node (lf 548883) (lf 69826438225983) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 116560312827956) (lf 30239321546787) (lf 30239321546787)) (lf 12953575613) (lf 53332690034767)) (node (node (lf 927837191354318982) (lf 3309861) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 139652204838996) (lf 7315234853) (lf 7315234853)) (lf 43985364631560) (lf 130307766132933)) (node (node (lf 100615985504407) (lf 1572997) (lf 100615985504407) (lf 100615985504407)) (lf 103915996881045) (lf 14966972615) (lf 131407411962059)) (node (node (lf 12684894365) (lf 12080783412) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 9076770979996205891734) (lf 140203773452463))) (node (node (node (lf 73735) (lf 2040033) (lf 73735) (lf 73735)) (node (lf 819750800968704134) (lf 123157516910646) (lf 819750800968704134) (lf 819750800968704134)) (lf 46734143692867) (lf 140202833862875)) (node (node (lf 14161191059) (lf 3350935) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 125359358771296) (lf 7449485359) (lf 7449485359)) (lf 7969930299079227113608) (lf 128108608643271)) (node (node (lf 252219172996694036) (lf 16107044869) (lf 252219172996694036) (lf 252219172996694036)) (lf 105015777091735) (lf 123709085573321) (lf 62129722662957)) (node (node (lf 12819112095) (lf 15033573472) (lf 12819112095) (lf 12819112095)) (lf 1423171021246398492) (lf 136903762026649) (lf 16175194349))) (node (node (node (lf 7379454313395251101828) (lf 3178761) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335497) (lf 131953878499386) (lf 101716168335497) (lf 101716168335497)) (lf 954875284611965060) (lf 9371954918370892693662)) (node (node (lf 83417800140907063963435012) (lf 3342685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695688745) (lf 136355146301546) (lf 62125695688745) (lf 62125695688745)) (lf 5167996997) (lf 9076870067985174806694)) (node (node (lf 7969822190145161576596) (lf 12214919222) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119897) (lf 51132995510293) (lf 15906676941)) (node (node (lf 106113677893785) (lf 102264782405656) (lf 106113677893785) (lf 106113677893785)) (lf 12685058205) (lf 122610245066907) (lf 16712130775))) (node (node (node (lf 1679517) (lf 3178773) (lf 1679517) (lf 1679517)) (node (lf 32438747488291) (lf 119860189937736) (lf 32438747488291) (lf 32438747488291)) (lf 118211393167559) (lf 8302034753247350751392)) (node (node (lf 1237015) (lf 1105925) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 15906611405) (lf 136905372803273)) (node (node (lf 120409073868947) (lf 15301927012) (lf 120409073868947) (lf 120409073868947)) (lf 106115288604825) (lf 1761367) (lf 69826438291535)) (node (node (lf 29140078370853) (lf 12886278184) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117047) (lf 12839352759550854397980) (lf 1121531562716496056)))) (node (node (node (node (lf 1204359) (lf 17114783935) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 125356405981236) (lf 56628540153895) (lf 56628540153895)) (lf 12953559225) (lf 69825498701911)) (node (node (lf 401425) (lf 3309863) (lf 401425) (lf 401425)) (node (lf 12684992683) (lf 126458199326806) (lf 12684992683) (lf 12684992683)) (lf 110514274869385) (lf 1062977070778040516)) (node (node (lf 118208171532435) (lf 14228168788) (lf 118208171532435) (lf 118208171532435)) (lf 828761849185206420) (lf 1712209) (lf 1071986469458690250)) (node (node (lf 8117414157133615939732) (lf 12483436602) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276715) (lf 119311441764553) (lf 9372026984762365821102))) (node (node (node (lf 1122439) (lf 1843393) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 131953610063926) (lf 26940786663461) (lf 26940786663461)) (lf 55531042021443) (lf 123710025162911)) (node (node (lf 12013756563) (lf 3293509) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 136354475212896) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443753096) (lf 131407277777063)) (node (node (lf 88520954929301) (lf 17046683653) (lf 88520954929301) (lf 88520954929301)) (lf 9076653869361651925142) (lf 132506252353737) (lf 132507057873101)) (node (node (lf 14966579355) (lf 15436226662) (lf 14966579355) (lf 14966579355)) (lf 12953559227) (lf 9150593986187843240088) (lf 16175177905))) (node (node (node (lf 368645) (lf 3178765) (lf 368645) (lf 368645)) (node (lf 128105521160357) (lf 14228652116) (lf 128105521160357) (lf 128105521160357)) (lf 1630279) (lf 53332690051105)) (node (node (lf 117108257235091) (lf 3309933) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783085) (lf 139654620758136) (lf 106114751783085) (lf 106114751783085)) (lf 6241755205) (lf 128108608659625)) (node (node (lf 1269787) (lf 1572999) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 50583239688212) (lf 62129856929895)) (node (node (lf 8264866511433774596240) (lf 117657945423896) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638576148511) (lf 999920078253801626) (lf 17114783927))) (node (node (node (lf 385041) (lf 3211543) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 128656283091016) (lf 129204361732267) (lf 129204361732267)) (lf 963883583378350214) (lf 128658297356515)) (node (node (lf 47830836387863) (lf 1089553) (lf 47830836387863) (lf 47830836387863)) (lf 837769598330101906) (lf 6376005711) (lf 9150666052579048063176)) (node (node (lf 1286173) (lf 15704580202) (lf 1286173) (lf 1286173)) (lf 9150449853405433594008) (lf 5839044630) (lf 132507192090855)) (node (node (lf 88253503491431971867082756) (lf 119858042454056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866551) (lf 123709890977949) (lf 876635)))) (node (node (node (node (lf 172037) (lf 1148553160883421374) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 136351522422836) (lf 56628540203047) (lf 56628540203047)) (lf 12953526449) (lf 52232909938767)) (node (node (lf 1450129) (lf 3244337) (lf 1450129) (lf 1450129)) (node (lf 15906250925) (lf 139652339056726) (lf 15906250925) (lf 15906250925)) (lf 128106595147913) (lf 1062977070777794724)) (node (node (lf 7895918115861830975622) (lf 14630821978) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638441930791) (lf 62128917192783) (lf 1071985919098699946)) (node (node (lf 4228128799) (lf 13422960712) (lf 4228128799) (lf 4228128799)) (lf 855787295844221098) (lf 123709622509721) (lf 62129856946225))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 252227970163589156) (lf 109963645616186) (lf 252227970163589156) (lf 252227970163589156)) (lf 55531042086981) (lf 140202699612367)) (node (node (lf 29138736029715) (lf 3227975) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 131956697071716) (lf 11745452199) (lf 11745452199)) (lf 120410416455883) (lf 131407143526567)) (node (node (lf 119307280507017) (lf 1187975) (lf 119307280507017) (lf 119307280507017)) (lf 1515577) (lf 8855446076609772716176) (lf 130307900350637)) (node (node (lf 1318945) (lf 16107315312) (lf 1318945) (lf 1318945)) (lf 12685107373) (lf 1794139) (lf 2023635))) (node (node (node (lf 9887797121271134814212) (lf 3293453) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160329) (lf 15302393956) (lf 128105521160329) (lf 128105521160329)) (lf 56630151028807) (lf 53332622934048)) (node (node (lf 99516339658901) (lf 3342703) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 13758980293) (lf 136904835915945)) (node (node (lf 87421711769747) (lf 14228185172) (lf 87421711769747) (lf 87421711769747)) (lf 101717107875993) (lf 121510599237781) (lf 69826572574823)) (node (node (lf 2885984291) (lf 126454038577176) (lf 2885984291) (lf 2885984291)) (lf 11732412989545260630046) (lf 53332555817045) (lf 9372063017957162926262))) (node (node (node (lf 1433745) (lf 3326235) (lf 1433745) (lf 1433745)) (node (lf 128654538801323) (lf 117661971955796) (lf 128654538801323) (lf 128654538801323)) (lf 1035945575865442438) (lf 7248584740)) (node (node (lf 47832446984211) (lf 11275378728) (lf 47832446984211) (lf 47832446984211)) (lf 32989107363860) (lf 7449862223) (lf 9150666052579047833768)) (node (node (lf 4093878293) (lf 16644104312) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 135804653084887) (lf 132507192058063)) (node (node (lf 125906229469349) (lf 128654135607336) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833759) (lf 14832853197) (lf 1941725)))) (node (node (node (node (lf 1220741) (lf 2089153) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 109963377180726) (lf 100617059377319) (lf 100617059377319)) (lf 4765294659) (lf 69825364418591)) (node (node (lf 14295127719955) (lf 3277117) (lf 14295127719955) (lf 14295127719955)) (node (lf 8707709976289488486564) (lf 128657491050586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595131529) (lf 7382818854)) (node (node (lf 18143619768341) (lf 15435874309) (lf 18143619768341) (lf 18143619768341)) (lf 34088619008022) (lf 62128917192777) (lf 62129722712109)) (node (node (lf 6375858207) (lf 14362484822) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 123709622493385) (lf 62129789829168))) (node (node (node (lf 79791760605864921497911300) (lf 3260675) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 123157785346106) (lf 101716168335525) (lf 101716168335525)) (lf 117111747322053) (lf 9371954918371161194702)) (node (node (lf 29139004497941) (lf 3178833) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 131956831289446) (lf 16040452263) (lf 16040452263)) (lf 119860593524939) (lf 9076870068535266394278)) (node (node (lf 119309428007061) (lf 11275395112) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136297) (lf 14698602707) (lf 132507057823949)) (node (node (lf 10625473221738958618640) (lf 17046839422) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12953559221) (lf 122610379350171) (lf 1728691))) (node (node (node (lf 1286277) (lf 3244303) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 16644571256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687948871) (lf 15101321433)) (node (node (lf 6641530511650192507012) (lf 3195259) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855301943827497287824) (lf 14832771277) (lf 132506789388457)) (node (node (lf 120409073885339) (lf 14630838362) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184565) (lf 990910679573217428) (lf 69826572574767)) (node (node (lf 55528088969251) (lf 139648178307096) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405471) (lf 51133398294557) (lf 16712130745))) (node (node (node (lf 1695879) (lf 3277089) (lf 1695879) (lf 1695879)) (node (lf 3288703013) (lf 126458065109076) (lf 3288703013) (lf 3288703013)) (lf 43985364631620) (lf 128108474425541)) (node (node (lf 84023517546408279781031942) (lf 12214902838) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996995749) (lf 16040730831) (lf 495455339819909162)) (node (node (lf 10537361557) (lf 10201735192) (lf 10537361557) (lf 10537361557)) (lf 4228341803) (lf 122609976533143) (lf 131407411994799)) (node (node (lf 1026919682362613892) (lf 100067638165556) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 9371810785588751483038) (lf 14832803997) (lf 2089087))))) (node (node (node (node (node (lf 548899) (lf 69826371108926) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 117659824472116) (lf 56627600613411) (lf 56627600613411)) (lf 12953575609) (lf 69825498701915)) (node (node (lf 1187857) (lf 3162407) (lf 1187857) (lf 1187857)) (node (lf 7315365933) (lf 119861129461846) (lf 7315365933) (lf 7315365933)) (lf 43985364615176) (lf 130307766132901)) (node (node (lf 118208171548823) (lf 13422362629) (lf 118208171548823) (lf 118208171548823)) (lf 6936804533563976614036) (lf 16040714439) (lf 131407411962027)) (node (node (lf 12684861589) (lf 12214255633) (lf 12684861589) (lf 12684861589)) (lf 103916399648939) (lf 9076798002144061472918) (lf 9372026984762366017742))) (node (node (node (lf 188423) (lf 2040001) (lf 188423) (lf 188423)) (node (lf 1035923583082487942) (lf 125356540198966) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 55530236715075) (lf 123710025195679)) (node (node (lf 10403111059) (lf 3178821) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 126458870415456) (lf 4228243495) (lf 4228243495)) (lf 8560226109437932765320) (lf 128108608643239)) (node (node (lf 252215324504653832) (lf 16107217008) (lf 252215324504653832) (lf 252215324504653832)) (lf 105015642742935) (lf 132505178595529) (lf 13429734148749316948012)) (node (node (lf 14966595743) (lf 15301640209) (lf 14966595743) (lf 14966595743)) (lf 106115557187765) (lf 123709622395033) (lf 16175194345))) (node (node (node (lf 237585) (lf 3211529) (lf 237585) (lf 237585)) (node (lf 128105521160359) (lf 136351925076026) (lf 128105521160359) (lf 128105521160359)) (lf 1026932878649892996) (lf 9371950412022486253726)) (node (node (lf 83418980732527781374738436) (lf 3211615) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695672361) (lf 139653681234026) (lf 62125695672361) (lf 62125695672361)) (lf 5436448837) (lf 132506789404901)) (node (node (lf 7969822186296669536392) (lf 12482723847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279021593) (lf 6174711876) (lf 15906676909)) (node (node (lf 123705863938201) (lf 12886147096) (lf 123705863938201) (lf 123705863938201)) (lf 7084401006900703232156) (lf 122610245001371) (lf 16712130743))) (node (node (node (lf 1679533) (lf 3195157) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 123158724870216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486189767) (lf 15504023779)) (node (node (lf 30238247673875) (lf 1089543) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 8707854109071898132676) (lf 136905372803241)) (node (node (lf 837756402579759250) (lf 15435874311) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184553) (lf 52232641372183) (lf 69826438291503)) (node (node (lf 55528357437477) (lf 109962437656616) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117023) (lf 123709890978005) (lf 1040491)))) (node (node (node (node (lf 9798992004) (lf 17114718431) (lf 9798992004) (lf 9798992004)) (node (lf 30239724199971) (lf 126455917625396) (lf 30239724199971) (lf 30239724199971)) (lf 106115557105825) (lf 53332690001951)) (node (node (lf 663569) (lf 3162411) (lf 663569) (lf 663569)) (node (lf 15906218155) (lf 128657222615126) (lf 15906218155) (lf 15906218155)) (lf 128107132035271) (lf 1062977070778040484)) (node (node (lf 118209782145171) (lf 14362001413) (lf 118209782145171) (lf 118209782145171)) (lf 846776247694688404) (lf 53331750412365) (lf 1071986469458690218)) (node (node (lf 1302559) (lf 1572881) (lf 1302559) (lf 1302559)) (lf 105015911276699) (lf 136903762043093) (lf 9372026984762097385646))) (node (node (node (lf 1237127) (lf 16175079617) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 136351656640566) (lf 22542605918217) (lf 22542605918217)) (lf 46734412161093) (lf 122610245099727)) (node (node (lf 14161240211) (lf 3342661) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 139653010145376) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 135805324288167)) (node (node (lf 84122774184073) (lf 17046741118) (lf 84122774184073) (lf 84122774184073)) (lf 9076626847213796245654) (lf 8265082710607389065360) (lf 132507057873069)) (node (node (lf 12819095703) (lf 15704342545) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 9150562459341049888920) (lf 16175145169))) (node (node (node (lf 368669) (lf 3195149) (lf 368669) (lf 368669)) (node (lf 128104447385737) (lf 14362869846) (lf 128104447385737) (lf 128104447385737)) (lf 47833655337027) (lf 53332689952801)) (node (node (lf 99516339626131) (lf 3342701) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783081) (lf 7315497029) (lf 132506789404873)) (node (node (lf 32437539397651) (lf 13422362631) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297269) (lf 50583239688212) (lf 69826572574827)) (node (node (lf 8265006124671624773776) (lf 119856968712216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216705591) (lf 990912328639266970) (lf 16577781975))) (node (node (node (lf 647185) (lf 3227927) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 131954818023496) (lf 129205167038635) (lf 129205167038635)) (lf 1035941177416278150) (lf 1876069)) (node (node (lf 47832447000599) (lf 1187973) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 5302214727) (lf 9150666052579048063144)) (node (node (lf 2214830101) (lf 16107044871) (lf 2214830101) (lf 2214830101)) (lf 9150418326558640242840) (lf 51682885550102) (lf 132507192090831)) (node (node (lf 88255274378863047984037892) (lf 123156577386536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866543) (lf 121510733455565) (lf 876603)))) (node (node (node (node (lf 303109) (lf 2089209) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 139650057355316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12953526433) (lf 69825364451415)) (node (node (lf 1712273) (lf 3309873) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 123159932829786) (lf 12684992677) (lf 12684992677)) (lf 128107132035269) (lf 1892455)) (node (node (lf 7896026205551489900678) (lf 15033475168) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34638441930775) (lf 53331750395977) (lf 1941613)) (node (node (lf 6375612447) (lf 14227767313) (lf 6375612447) (lf 6375612447)) (lf 855787295844221082) (lf 136903762043081) (lf 62129856716849))) (node (node (node (lf 40134926082057) (lf 3195139) (lf 40134926082057) (lf 40134926082057)) (node (lf 252224121671548936) (lf 116560715481146) (lf 252224121671548936) (lf 252224121671548936)) (lf 97926090784102505085681668) (lf 140202699612319)) (node (node (lf 46730922074131) (lf 3342663) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (lf 129206509478091) (lf 127008828350631)) (node (node (lf 119309428007063) (lf 10200743943) (lf 119309428007063) (lf 119309428007063)) (lf 31339772813353) (lf 14430150867) (lf 15906726093)) (node (node (lf 53328528793629) (lf 16643981329) (lf 53328528793629) (lf 53328528793629)) (lf 12685107357) (lf 423388948615217178) (lf 2023603))) (node (node (node (lf 1286289) (lf 3326221) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 15436611686) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687899719) (lf 53332622835744)) (node (node (lf 117108525703317) (lf 3252619) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607913) (lf 14832738507) (lf 128108608430249)) (node (node (lf 120407194837147) (lf 14362001415) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297257) (lf 119311307415701) (lf 62129856897103)) (node (node (lf 23092294615075) (lf 128653061865496) (lf 23092294615075) (lf 23092294615075)) (lf 11732696719070832476190) (lf 53332555817037) (lf 2039929))) (node (node (node (lf 1695889) (lf 3178785) (lf 1695889) (lf 1695889)) (node (lf 128655344107691) (lf 119860995244116) (lf 128655344107691) (lf 128655344107691)) (lf 1646665) (lf 6778552356)) (node (node (lf 47832447049751) (lf 12080021509) (lf 47832447049751) (lf 47832447049751)) (lf 30789882642452) (lf 14027448523) (lf 9150666052578913616040)) (node (node (lf 6241361941) (lf 17046683655) (lf 6241361941) (lf 6241361941)) (lf 34638710399003) (lf 122610110881943) (lf 132507192058031)) (node (node (lf 125906229502117) (lf 131952670539816) (lf 125906229502117) (lf 125906229502117)) (lf 7084410014100092207262) (lf 14832853149) (lf 1941693)))) (node (node (node (node (lf 1351813) (lf 17114734817) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 116560447045686) (lf 127005338443943) (lf 127005338443943)) (lf 5033730115) (lf 105785658223678075989245982)) (node (node (lf 10134659219) (lf 3309885) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 131956025983066) (lf 1433647) (lf 1433647)) (lf 128107668971721) (lf 6912786470)) (node (node (lf 13745439023113) (lf 15436128358) (lf 13745439023113) (lf 13745439023113)) (lf 30790016876566) (lf 101553310987325458780586000) (lf 59930565189709)) (node (node (lf 3468267126628559306774) (lf 14630469649) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 1548349) (lf 123709622493337) (lf 508967238280806448))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 125356808634426) (lf 92919941079177) (lf 92919941079177)) (lf 125907840344261) (lf 8265145767599913156766)) (node (node (lf 46731190542357) (lf 3342673) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 136354877866086) (lf 16040583343) (lf 16040583343)) (lf 128656686547147) (lf 8781695141208057757862)) (node (node (lf 119309428007049) (lf 12080021511) (lf 119309428007049) (lf 119309428007049)) (lf 66524279136281) (lf 14430134419) (lf 132507057823917)) (node (node (lf 106113677910173) (lf 92369177608216) (lf 106113677910173) (lf 106113677910173)) (lf 12953559213) (lf 121510733439179) (lf 135255098540210))) (node (node (node (lf 1417349) (lf 3260687) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123400) (lf 17047224446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98530627489893313900199942) (lf 15101321425)) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8855301943827363070096) (lf 15906513101) (lf 136904835899593)) (node (node (lf 102815008776339) (lf 15033171975) (lf 102815008776339) (lf 102815008776339)) (lf 101716973658265) (lf 972894631594852500) (lf 69826438324327)) (node (node (lf 29140078338083) (lf 98967321215016) (lf 29140078338083) (lf 29140078338083)) (lf 140200686117051) (lf 53332555767885) (lf 16712016089))) (node (node (node (lf 1433759) (lf 3178789) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 128657088397396) (lf 4094042157) (lf 4094042157)) (lf 360328107062231048) (lf 128108474425509)) (node (node (lf 87421443301523) (lf 12482723845) (lf 87421443301523) (lf 87421443301523)) (lf 99517816152213) (lf 13893198023) (lf 131407546245323)) (node (node (lf 12684861595) (lf 11274616849) (lf 12684861595) (lf 12684861595)) (lf 279256166205571098) (lf 9076798002144061571270) (lf 140203773485263)) (node (node (lf 1026919682631049348) (lf 102266661453876) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 9371810785588483047582) (lf 8265136760400524181660) (lf 8523735135))))))
set_option maxRecDepth 524288 in
private def p2158521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e441f8c1f1066211c4568009007a10dc05b8126985314743cd484f845624c447580950122021c34e869b0f361e74100841d098e11e412b8335185220e441b884f1152002402a8437017230ae17a81790a9130a6150808711260b22613c0f70639304e60989b0984b02f417a4c2392fa3086060854a983f24c4475808701ce03ac5734c1d84021a7260dc1d918331c5c33a4c178fce26c260ac9b5182720646014c11903226d2607c719166530363068568981717542a34c098dae1aea603c84d00a9301640e89bc98071f9c4de4bf98c02181c5fc4c01812a024c19a833b17ff106c1ec898897fb097c110898897f703042a44bf98b922682581c83516052fde22b856897eb030417a4b8d8a7a2e3245cc8db11712fce26a844a97e314e42e54bef8152044a5f6c35117d7088412f4b7d87822df25f4c4e108892f9e270844a97cb199c3484be3868200dc0954be18a7a17442e48589014e17dc0b34b1f8bee2c7a5efc3bd06152f7623386ba970b16445c24bdb8c0619525ecc20106352f5e2c48bd58d6e1efa5e9c2010d792f362fa87fa973719ac35d4b798b361f92487c1b5029119e607288eb0022046c5bc8929121e03bc47d8679066a0d1447b890305c22ed44968b9b0fd61fa43f388ff122624841d9815d02ca0c2c5798bc701bd2dfe5b989188cf3243c07788fb01ca19e449687cd179a240a33cc017002a1fac3f487e711fe244c4908b7f0032005c1d98b87121617c43fd87170e6219e448c4bd180e20f545e7c85f11a2228a5e6c3e517062f2e5b488f69137237c44d4b9988ae1a6a5cbc6690f7d243e5bc892901ca243c5cb8335067e23ec48187d317222e625cbc0e5121e240c00c8017002a0bdc2a588f7121614dc5cb88e500221fac3f488ff12260b8c00780d3179305940584bc78be21fea431c2e3074e0c22421c0711086218a5e2c51d0cad2f0e3dd870e978305942e84bbf8a3a2ef63008656977705941ce4bb985720e525dbc611100d1d0e220868c8e831d043a14bb58f9a0f945c14bb38eaa1a6a5d8c4570d3d2ebe5c3890a975b1d5434e4b9187b22e425d5c2210d792ea617383ed072d2e9e23486ba974b0aec04247438e8601a25d1c7c516a12e8621e855a90e7236c4394b9f83660ffa5cec63901092e6e5cd83e507b224b43f588fe97372e545ccc8ff0fd62e5e40e892c972b0b9c1d6839697270ecc1cb4b9185ce0cb2182c3050d252e3e3e382e1069e0cb25c6c62f097617425c5c6210b952e263a38068970f006400a854a970b14dc2c24b8385c20d241964b818c6616225bfc2f711ed2df61df806896f714742434b79904e240a5bbc3610fc92dd61ac81f504b12dce00c80170ced2dc6318858896df115434d4b6d85d2003a5b5c8d711152da600b801505ed2d9e2348b5696cb11042564b6388ba15a427a869a96c311a43604b5f90ba2d7646b88b496b7185422e856896b3113434d4b578a6e16342c24b5585c21f1c1a7832e96a710cc33b4b518a6e163c2c1473f8d221a3c271873f00d12d3e348868f09c611125a3c507168d2d362a5867701662d2e0ec830e96931f0c3df4b47857e0212592c4d9051e01a24b0c96115521f9c5924b45841a1a725a1c7bd0712172a5a0cb150b952cfe1358398967b108c2a34b3b95ea0e5a59cc0f701ea2b9a588c0b30a912c360ec869292c325845924b0b8f960fc431d881492c32c44585827104de26944b089170fd22c3454b84bb09722c54007808500d2059417585f716692cde05982f6966b0e5c0d985ca9657003c58cc1650b952c4e1ee83969623258448b8b1116321ef458a8a970fd22abc5958b13072d2cce2198672966303bc18e4b2f8866151a596c20d06352cae48b8961163202bc0074b1992c2245c58c8ae9155e1fa457a8a96965320243df4b199632174454b8b278fd22c965748aae96332c2c1378b19152e1fa455788131622258448b8b2396360e5a58cc9a512c2245c2e78b190bee01a258ec7c90cd61efa57fc00903d62bfa58cc5f50b9e2c562a0800e9617269448b8b1516321ee43dd839b163a2c2c55787e9152e0edc1da85cf163f17d40344b0b963a2c5458c87bb07360e744d28961122e0fc45858b210e212c7658a8b190f760e6c1ce89a512c2245c5868aaf07e20fbc04284b7163d2c6658a8961122e2c744b089a516322abc5918b0b0e1e245c5904b2396322abc58a8961122e0fc458d839c96430edc5794b1f876e0ed40344b19962a26944b089170fd22a5c58c8b0d163b0e6c58dc2eb001d2c361db8b0c96331c4c57983b70bee0e6c3de85ce962f1c3c38a829b09b201a258acb1115f605941758a97072a1fa45578b1387be294a588c3ad14a52c3e0af800e961b269448b87e9152e0ed425c806896171e043bf808490b7216c584c055160f20e44274b058e9a1a72581c83300112c060048aff80aa20cc57ec8db109922f642c88db11792bee4b08917001d2be6226856895ef136425f4af582ca003a579c7390e6e01a2578c4bb0c6a1722577c2e3074e0e5a576c7bb0f6e2b6a575c4690afd2ba640e8a5295cf084c10a8ae5801201c441b88df10b52b8e42d807095c30d540a44adf8a7e003a56ec1090b092b6e11086c095b307d43484ad795a6286c56a833d03ea279256ac33506122b4e50d8ad186762802567c01d014205f40b3807300d1) (q (ReplayFast.packedGroup 6 0x18c42ff4b5f96be323e4da882b1321322e0fa8260990f025c04a87f50f612d7e02d80570cb617fc2dd8c670a7a26944de85d316be26243e98c8b190e305a645c9bd18ce196c4d2805b00ae17fc29e85d316be26243008c7f132a1f9c4d887d3137a322c33587bf05ce32363f5898c99171f4c4de8601012e024402d88ef135a1d5434e88070d36080422587eb079211344c684a505ce15dc1994c8996b21292643c07500b21cc433487130f7e0b9c1394b5f937a26643008b5e990b1c5c3394b5f98fe1fac4c687e71362159449880870a8e194c28a8c85135a1d54403869d0d360a9c1e9841d08be2d7c0384c85926a23bc3e7866b16361efa641c5970fc9320606082f698ff14743294c7d83d20bca63dc10906a6052263bc09301220cd41a28c7698f319ac3864c7792fa31d6084814898e705bc32a4c7184261a72637c05911de07e2636c93518d723bc0074c69829225f2633c07700e6196c3228c65903a2642631c1e90ced318640d85fe98bf01cc02b80af02d13176077856a98b703942b54c578e961a6a62ac54102cd313622684a6988b10cc2a54c43873e1fea620c19b0cad2ff604a8091066a0cfc5fe4c3d987a08bc33a4c03980626c261ec9b10e323052618c4bf0ba12dc63e58b70982719b43df4c11897e173a5dec75f0d352d3628e87a295fb0254048822104ad20ce3af869c88f71d2c34e422f936211ec4c08afd045d0d7660889bc845f11ec4c0883303d226140ec89b1045e25f406c8c54845f11ec4c081e9130a07644d88c5506ba11ec4c08c3d03d22614059822f01de310a426c4310ce508be19a8127045e26441a4831f131120d618f822f024d20ce23d898103d226140ec89b1177a20cc61d8308906726c423d898103ce07740f48985133230dc5de81d9126223ac043807700b6015c4778c3112fa304c2e98c41061e2d3406f842d013202940508009097e20cc41a884d00aa17742e789a0982730dc2a38549085a304a620c9b108f6260457ec1e915fa2612618c13d18610d7623d898103d226144d8899d06ba164462089990e2e19c42a385d315fa1fea1aec1d908f626040f481e703ba0d744ce8c3d188a26644c289b100ae23bc62680b30602037c04c8c5b18ae269262dcc37126223ac0438c5b085a00244198835109a01542f0854898b719cc2a3871718b3174c3fd4c578b2626545998c4f8e3220a44da4c4d86ba11ec4c081d903d230f44c2866f189a30ec02d8059061e0b843fd837110561d22626c47b130207a44c281d9189931164be899d1302261462783710b1626942c68995006e14dc4d883bd18ae155c2aa8c450f2e20ac4da4c458862109c6224c57936231565de830e98a7108c2b04c518e2e1fea627c98506922642626cc4918971fe41874c49926a23bc61c4c47841a1a7a622c335126223ac0438561016604ac62281bb1601311619a812701ce310e4c88349131131062cc8591132a2ccc4cc4c3f8166152a61ec47b130207a44c281d9187626c45de830898770ef44c84c3985ca003a61bc71f186b10d43394c3380ae23bc184831105ca037a618cafd061d304e49888eb010e02dc05f8b0086bb11ec4c081e9130a07644d88bbd06ba0c2457ec3b315f90d761ae8990977b0b8c57ec7ef131920e6077812888f7076404a8091107226b423d89b90daa1f8c130487f8b2e163c4ca8433133111ee23d89b1182a1e5e38c867288f720e44d681d9136202540488c13136a11ec4c4822104ae0d444c8447b8ce2108c4d6822b126223ac23d89a515fa1f3c43f8bbd066a30c44ca8b33084e14744cc87a30f3616443cb875312fa074c10c80e70012222441bc8df106d30c604b80910dae11a4253479784fa19c449888eb010e2ccc218851d13321e6c2c887510e9e1d4c4be89bd063603ac1e4807110b220d4426805503761e5a5dec0e50f9e19c40ec893111d602540488087126a23bc12b82610d621b5c56f8589132a1804218851d0cae194c3d1879b032605cc13e82a50ea2216a43fc47b134a19c44d681d9012a024443f8c2f04c21b5c4ca8b3313321644427897c90ff19c44d6822b03b224c447580950122021c10081d304b6095c36b8335132a2ccc218851d13321e8c3cd859104fa0a944be8219110e20d4426887f00aa07b405e81bb02492bf623d87d7135a076404a809115fa080412d82570dae2ef42d84afd933a1f5c0ec80950126024457e80e501de25f46188335067609840a089850dae03642d54c31933a076457e80ef12fa03943eb831b18622ef61b289908f2f1d2c3cb8bbd1029216e42d807098630f2404a8093012209840a086d7016616ac06c898505ea0e7c20d899095fb26744d2856b0c0218344de8afd185f0cd418f4afd8f920254048825704c21ab440a83c90645213e19f831e88f719c44d6822b109e1b5c4ca8b33086226642cf858b12fa267419f80ef063e03bc49888eb010e074c2b6847908f61e8c3cd8127025209f4152816f0432015457e8886909f108c0ec8097012a024412d82610402213c21989950b4e164c253897d133a1134616c0ef0ad9213e4cc83350b3e162c4be899d107f03bc18f48399362304c4da87190e9a08ac0ec893111d6025404880870ce61a7434d879b0f3a08040e9841d098e11e4275827d04ae213c19a898503da0d7c1a5887f110222144be8989106a) (ReplayFast.packedGroup 6 0x15ac329865509d6064c0b78461116a235c43d81bc926b32f403a805911de24d43e48819136a32a433587790fea1c342df8c5e99ab0c0c65e85f1133215945eb85eb134a26a4498808711d6174c66a85ad0236339c2a3842d0a921a6c5b1869f0ada15a41548b390136183c07cc07101f2217c468887099cf11344c88cbd0be22f5c18185650bd6174c4d28cd50b5616b434b8999012e024c048881d137a18342a3856b084603942538549016605041b2882b0ddd33564d48cd513313366072856c99ab1a5c2b28097012224d403b8547084610cc4ca8475094932d61f68332989705240a5809f02312f5e413899096db080434f4b59812e0244226845719692cee173833290ff183463f4303926a01cc5af8cbd133a0c0c4dc87c50a7a2cec3df887f0b1233542cd8b6d17dd2cee4ce8b5f060626e465e887f16b22d7c65e899d0a7a0c0c4dc87c510fe16243dd80e519aa165c4ca859b12fa17c44cc88ef126a003c334810f013e26a44c48b3b16a60764625898506720c725acc53d0f8a162403b805b16b231b243fc99d060626e466a8597132a32f42f589a50f8a24d403b844d19b211bc5eb8667136a26a428e887f08f9336618189b9197a26743e2853d16be23bc49a87bf19b2174458d8d0299b332f44ce853d060626e43e287bf19aa01d402c88ef126a01dc02d84bf1636263466c87f518bd33662cb893500ee11bc02d84bf0ef21fac4de4cd5860626e440b88ef126a26745af830313721f1465e853d0b06339c4de8b5f197a267418189b90a7a1f142c1807500e623bc49a882707fe335468487be99af1c2c2e84cb98b1a32e264bc3c9195d321e1cb8c8c860726741818c8e98bf1efc66c870e97af32f429e8b5f00ea0164477893500ee016c5eb87bf1636340c2e884bf0e561db4139870e97af1a943598c8696b3029c6184303997a17c464b8791197a24c40498091010e01d447580770ba626642f589a517ae262418187b30f6e1f3c2bd87cb135a1e3c4de87550fce26c45ac88070c26184434d869d0a8e152420e80b315ce026c05b831d12fa0cd40a04b59997a0f241e7898d13220eb43fa8cee86072f5c65e853d16be01d4039807700b62d6418189b10fce26f46368cb7179320741fb430396b2325c65e8bd719f61eec29e8b5f00ea01cc4778935001e0c0c20083ff02ca0eb42e8870b07350c0e49a80750cd608a44d688ef001e1eec4c487d7197a14f45af8095012201cc03b8c5f0b121134237869f0b321244106898104be096c40e836d06062f241fb4c5f91de24d400787bb197a2d7c03a8073014e20742e883f70e161fe41cd4b59992e32f467d87910a7a2d7c0398d09137a205462f874b19ae26a4654866b0e0a26b45ac8be09a131eec47789350fd61f9c4c689b1001e05942e88d078e160e72682c7550e9e26b433589b096771eec65e88ef126a0f2463289bd079e26344c883ad167533ee65e853d19f61efc5af8cbd0a7a16240548c6c99f732f42f589a5133214f45af88ef126a01dc02d844d19f611a422289950a3a1efc58d847d086626a461c8d030ba212fc398868d0d261b346374d0380e6015c67fc0ad02cd33ee5eb8cbd192e14f43df89ad089a1f5c49a807708de16642488989012a024434f869b040208343aa8981137a097c12d881d05f60db25ebccbd0a7a2d7c5eb8cfa99fb03042a74cfb8fa623bc49a8cfb135a113434d875519752f5e3e98cbd0a7a2d7c03b805b19fa2db45eb87bf0ba219ac25f4b6d91de24d45b64bd782121f4c29e8cff17ae0cbc680c353132133fe039805705ce0ba40b34cfd997a17ac64b87d716be23bc49a85b308d21f4c29e8cfb99ce162267cc66719ef0b843df4cf585ce1efa679c74b0f3530e6477893518721efa678c365083533be38685c3072d325e65e853d16be31944de8c970b02160c22687cf19dd325e477893519ce325a677cbb3135933a6588814a992f262463289bd11de24d4674833f192e25f2674c98901ca0c744c483c9079e26344c883ad19d201cc49a8ced82262fbc675c0a7072d33a60818c6c99cf043c0074cb98f9e32e2672c1e905ed338e04b8091126a01dc23a84aa99c30bb43df4c9b828625f263bcc9b18ee2622645c35919152d9604b809116c9337e22b8cdd8a3a11f266dc7d90f7d336658d827299af01d403b86690cce1e2a66ac0a9001d334e3018c7e99a31f2c2bf4ccf85ca1efa666c5370afd332e33381f50d9a1a42654cca913613326366868c998f0c7459c831a998b21740384cc381de330622b856c997f03940a04cbd93421fa465dcc6513792ff61a38bfd130132e629b8aea996f05946184cb5894a2652659c4230ce532c658d8394995308bc635c7190ce9317e62f89350ff21edc1cb87b310120e54654816518d532a603b807500b6016413a84bd0fea1c3262fc7f916be01d402c881519620e541cb8cb318be32a43df4cb382ca31b2658c93511de2c6a657c0e5063932b649a88ef162932ae3e5858299531c1c13a4ca783b219d2652c20d063d328e3c7870c99430b8c1cb4c9f879232761cf841a9937024c048833506760cfc4c2897d0b2203640a54b5f98ca2d7c03b80730be217e43214c998e9a1a6a64bc103001d32561e4831a992302cc6484c9381a60c3a5c2c10917093246211855e98cf07a433a4b5f80b6015c6338b5f0c56))) (q (ReplayFast.packedGroup 6 0x2ee46978cb114fa11a46a1858899632eb410a8cb0977329d45cd84770456265c4a9829f196229f4234821f0d821b0c3dd8bb8996334545d94b2b8fd229dc29e89551332243438c8a7f196209c41378d2f163e2caa5cdc74b0eaa1d3c53e8a7f08d22e6a68bc2a305420c6a591c253066a11ec50f836513962c8c077831d103a2a14401856a96471ba454086d714fa094c126847b143e0d64502840d082a0d9423b822b12aa265c4a9890d14ea20b453c8d17150a2eb45d98755042a11343f48a770a7a34546ae8d2f164616226afc2710729345633a86730f3a1e6c0f5841d0592145468a4d5d9332243438b87190ff629fc58f82710539353e1cf8d3781660bd2454c8df11512256050817d01c1094e69b841908f6287c12988951a9e35746a9c03f0281353e69b841112aa24346a74d49836a106a69bcd491a6e1edc4cc882d075a354a69bc253112a34dc53c881d150a18345428a79133224343f38a7f075a106c0da81c50caa2bcc62c44a181de12826a4c47b143e094c6a48d5d939633b60778cec9a9322546a4841108322554486803f0282353e58d8d4f001d353601f85a9029135261d68d4d08f6287c129841b036a209c5418d4904be20745428d2104022eb453e821f1aba272c077884e9abb25544cc81c1010a119c3f38a7f0cd61dec35d4d4d88f6287c12986e915021b5c53e89971216254c40e8a8517662eb422e845b167212826a4c035007e272c077833f0251350e675800e9a530a2c1ca4ced8942320a44ac89519072074542489581ca094c250c82d1a51094e23d8a1f12aa243453a825314fa11a436b87cf15be22543338d4b1a9a1b045028a830402087c19d895513320c7c07284a0973b1d2c3a78c82912b24344aa8a7504a629f42348adf0f9e266444a82cf173a12862c484a11a5e2a12641cb9b14fd128640784a0973b22542088a7504a629f43e786d708d211ec50f895501ca2e745418c8313960cfc675811303520e5c3dd86c104020c7a641c90d0b3200fc25584a909b6112a44aca7504a629f436b846912aa2664486881d150a225464187cf13320eb44168d530f761ef43608589043e34ba641c90d1332255453a825314fa225423d83ad19da106a5cec7cf0dae320a44ac7cf0dae11a42cc803f04be12ac10f8adf0b0a15fc08384fb0109094e53a8d4904a62664486889505860b5c16984111502207454287551a8512863e584a0912b1b8c6a58a0508f6287c6a68a83067622544aa8999121a0eb44168b9c9ab71f9c53f4bcf8eae1d640388bcf07ad2e7658d8d52912b166401f8147029202cc20c82f703b20982129c8951a9229d4129881d150a2e7469048bd8a4222f40384b9d933224343aa8bad04022e7416182d30822350e3ce87171ab92e7653d8999121a09640ec86750e3229fc1d6882d1aa6106c1718d3d03fe09bc1cc44a196162e7440a425394f6266448686e9150220745428755175a2ecc100844d04a6164c2508d43075a1c5c6ad82d31abb1fec58f8d2c9a5f25544cc8d2f0fd202143198a769ab7095c20d8d531a7a0b8c1cc8d59851607fa129c6e9150229ec4aa8999121a0eb44168b1b1aa60e5c16182cf04a61e743d087170e32143453f84a517e62b7c2c285810f6606b438685090109355e3da85809aa70e5c69e841a912b29ec6a48a750b3200fc0a48419112a1ba412f8261040207646a94d5585c60e526a9c69f089a12a42118676912b166401f8149083211ec50f899712162a0440e8a850eaa11dc1158d430e461c945d68bb304020854226825703b219dc211841d086e1294455850d11ae1e8444a82c89aa31bac3f24d4f81420e5a6a6c7c519052c8e675811303522c8a6a5c1f510c533b60d1841319d935261d68d2519d70bac6754d478eaa350e33a879d0d3a07646a14d458c6220526a1c2c31a83080412b4d2592aa349269fc53d0f7d34f60d0817b039934ee3aa8d209a7330741944d37807e07242d3814888f711ec690c82b150111ee23d87cd150a1f4453e875506a21f4c53a8d210c1a34d64168a789a6714342524d318f3a076416182569a5f18bc696c7e914ed34ae53b87e9150911ee23d8a7512aa0d445c8810f1a4b2434007447b9a4a2a141a882e70656088453e820117220394695847b102934ae300856a9a4b0b9c1a88b91065634941108a7d0eaa2a04072882f1a5329e4693c60d0ad534961a882e70656088453e82e7183a0caa691c43f0d19348634e856b040203941944b17855e0ad420d83ab162d347e03888591089347638b87a29a3702bc6094d19859201c442c88909a2f20745264d1588be344e44888b191b622c25a8c22106550fee03280630e910fe60d781b316a10cc61fd807f07f10ca619887b706512eae3e88baa9a23115c2b74d0f8bfa17ec0344d0d8c16195c685c4eb0ad1342620684050655340e0328067078d33ee1f1810506592d3e5a780210d212e960188ba499df0074010855e99cf14dc2c7855c99b325d40424cd5835e162262fc4bf0b99216646d8858926b00740108560916b26a466a8bd7197a17ac4d283030be226642b280970122174c2a388b5084610cc2d68995094a11342b4860d197522d64d68303197a17c44cc85eb134a025c04980910ba6151c2118433085a26542a480b3116a18344de8935094a050c2268cd8916b046c49880870ad2) (q (ReplayFast.packedGroup 6 0x223e46d888e910f236c44347f391ba1fca430c8d90fe5217e47187f290af23843f9407190c201c2429c85f00e1015642b805490a3214402a484190a60152004c841001120f641e8008907720ec0044bcf8eaa2f3a59cc02716712b9e0148ae69a3702b468d4cb78a8232da587c669161d34ee3a68b989a6b0da46a64adf8fa22b7a5a8c7d116a133ee1a98cfa97270b8c5c94cf98fa233e25b4c33b16d103ee01380fa837b022c0de40c7802a031a164c08d059107b600b81ec83df005c0f740fd804e03f210cc0290431085e0148216843700a410d445f8056117a231c02b08c5118601584608873006421c4437803210da28fc08f0a3d00ee009803a8073004c01c4521811e148201ec0130079031600a80c487f31f141fc4b15812a2c52697c3591a952fa60108be897cf00845f34bef805e2fba5b3c7cf16cd14ce04b853288eb00cc23a446d806611b2238c03308e111ce019847288df00cc237444980421122022c02d008914d604b85348a5f025c2974531812e14c206ec01d01b9037e00e80de81c3007407042d9812a0b6216ec09505b90b7e04a82de8397024c0e541d181260742020c02d0081010e0168042839b024c0e64b4780662d1a089c02f022504560178114822f00bc08b42258062089208cc02f02311116010844481c7007407142db812a0b6a0e7c093039d08a60188228844f00c4113444b8042112a223c021088d07fe00f81fe83f7007c0fd41fd803e07f20fcc01f03f134560498d3c912b007444a4cb189aa12fa5f9c02117e5312e37087e4962b0a2416d4adf85ce2d42091c82b0245255601f81488247048c69a424989761722091c12307be2a144aa899907b60f740428b1502460f7c4138405150209243da87b307b2287c542895513320f6c1ee808509d20f24115899712a629f43ea8adf0eaa159453d8d2f1a2a281465887e70e2e1fa46258a7f14ee09bc25d87129a2b25544cc812307b60f7404283df150a101c12487b510c607c4625c999121a1f9c3f48a7f14ee12ec58f862f0b91303623586c4962b25544cc890d0fce1fa453f8a770cd61dec25d870d0e2a2bcc1c88b150bee173a5cec4bb0e192b7e09183df150a25544cc83db07ba34ec0424249905634d454081231a2a0f7c542895513320f6c1ee80850792350c530851d15be30341248b9c981b1fa43cd87e714ee1c5c53f8bc3897619ac3bd870c8493048c4aa899907b60f7404283df150a34544138adf0816101c3a5874f049229fc33586c495bf11342358c0d14e9092609183df150a298432483d9143e25544cc83db07ba02141248adf14ea16ac3068c4b18ba272a56fc955121a2b7c3a78a7f0fd21ffc53b8c7f0c5e12ec5e14d4388ce1b5c5ce88070fce183453f8a750cd61dec5d34d3b933224343f387e914fe29dc334873109761c4c3fd826f163d34564158a7d02460f6450f83df150a25544cc83db07ba021427483c90456265c4a98a811a2a298469a8d2f8eaa14743d0879b175a201c14082151a43184c68c4d1594fa048c1ef8a8515021d541ec895513320f6c1ee8085079220b453c87e7100e345453f87e90c02183453b8a750a7a16642328b8d0b12029c0894d15900e1fa4300860d14ee29d4232853d0afd320e01f814a974f1f3c5d34b418e06173a595c7cf0f7d2c6e0f9868e962f0bac1cb4b0f8e661c3426a868c95eb06b41cb488b8e2e1e7242ec26f0729216642c807089430a3c13a447b8a1a195a091c1231a4110ee2428487083a10ea155c2ab05520c6a091c47b143e2c3c1b289cb1906048c2508a7484a7183462e41239906094c5308b0f06ca272c23d8a1f06b228142068415105a26644868a790a3a048c3f4879b14ee1c5c5958a7b0ff62c7c0f9829d04de356a091c51d066a265c4a9874b0eba1d543ad874f14fa29fc3e7866b15ea06e4038885d11ae222c09186bd0d760804226831f02421212091ca7d066a08ac4a982470d9a1b1453d844d090a0484091831f05ee078c10c4b0f905a2074542825314c22c3c53a8a790a3a18341d68b40961f20745428b1b04a629841d6882d14f2147468a8955133224343a587550e9e29f453f87cf0cd61aec57a86bd08d606d458b8b0e9637094c530881d150a0eb44168a790a3a2c6c68ac79b0f421c5c161841b036a316662c86589637094c530851d075a2c6c53a860d168331fc32b85d3036a106c1618c510f452c6e3aa8a7d0e9e29fc335874b04a6298428e8955133224343e78af5036a106c16782430d8a11ac587c08516362c3a57ac955121a195c32c86010c0e174c53b8af51681215602a88c910a92c3e587839699db03bc19c831e9647039418f4837906e0022456c8c91159094e23d8a1f04a60d944e58ced16452f0e2e985c89647094c2068a7516461edc3e58397150a1fa453b81651a492c8e591881d150a29d453d8955121a1fa453b853d1ab62c6c5cb4bb98a2a1e82591c25308f6287c1b289cb19da2c8c129847b143e0d64502840d08ee08ac53a87cf0f9629f45dc8d21150a29d44cb8953105a29e45958cb097732c8c3e58a850f9e34ec53e4b2384a611ec50f8365139633b45914b0785920154583889296472c8c6904b9b97860e52455c8d711552c8e53a8b2304a611ec50f8359140a103423b822b12aa265c4a9890d103a2a145cd882d14f21fa453b853d1656) (ReplayFast.packedGroup 6 0x39e66d48e510cad39de0a381490306073a73ac2e9127939ce3868e718fea1722575c59715d516863e185a09cdf14746f14e6d99ce391c5f84e6b89fe12fa729ce530b9139a6349894d0e25399e4a6868e9ccb1784731c0c30a91243e23b851d008a16ac48786569cc3150417487be970b1f4c5c24e5f8d8e199c39d868e9beb1c5c6fa4d9d8caa194c0c981bd0a36367272ec51d18fe05cc32b4e5b9056294a72cc5190e361e6a72bc34318fa37741cf8c509cab391c2e74e53835a173a728c1bd10a621f2727c65709921952726c4cd0ca5392e11186c49c9320ac54f4e4782fa028406e4dd1806e12146e884869c8b00ac0128dab129d390e4158a2c9c831b2c5d34e3f8e621fea715c53d0fa604242c185890b3213fc0228e2b08dd38f622684849c5704241a98141081638aa71dc1db05ed3096398869287470e8c6124e3984021a82715c7d11c5538de1a18de8924f20ac4934dc59b0e371271ac75d1b6138ce2d18e169c63261400688e09c5f370c34e4e2d823a1952715c109065a0ba45ca4e298cce1d0a713c5370abd389608487d30659388e0cc819502512da65b488fa9c43026c2b54e1f90f22b8c0de85110cad38763e98109065a0ca41748030802b21f40de4013802a004c33c81269c37110434a4dc98fa6372270cc109028d385e220855a9c2b06f468644f389e615a2709ca130eaa283a708ca110e9e284a707c85915c6375c2a48547086a10b460380b9106d120e21984829c1b079c214c85915c6375c2a480bf016e301c21488369c1719a43474e09840e00ec11b4e0785d22452702c7d30a7a38042c4862f1bcd380e2cc84690b0938062358de69bff0224046823a9bfb0a9415482349bf721645718c071bae10d42a74df990b233145718c071bae10a441d8df781761522214c4290a8d368618e82ab1b4203ea6e3c7d31b8d37d621186929be71d5452b4df192361cc439d89230e9e249a6f7cab50e9e2aca6f6ca590e9e296a6f5c79d0f360b146c34de98746030c17a4de7801a00c26f2c6690e6a1a4a6f1c037090d378633386c70d1d377e391851b0f3537760f4867a9bb7015446285e49bb314046584d998bb636626ebc5e10bbe2c226eac3430741145e2ef85169ba71c9c02a88ce9ba310742314add8fa62b726e7c51d0e9e1e6a6e6c9ab12ce216a6e5c1e9192111e623c8652992319dc64882f69b9314dc2c88dc78212160a6e2c1bd0cb1370e105820715c9370642c88a69b7f175c28bc5170ca536f6348868d053207e26ddc10906590e861d081e505e5086e11d823903a6086a6dcc8b1114d36de561851d14d936d662e8a2c9b67199c36487c30d7514be27c852e9b630b143d04daf8f760cb26d6c86910a136ae28e84849b53023c04586569343268400688d09b4f10e400488ae9b4b1fac6d1c7f1154536864378cc49b3f06f46cec84110f9366e2ef8d99886a151a6cbca090c06281a6cac9e5068628026c9cd93067a0d0c4fe4d9393be0cec4f04d918fd61fa451d4d8d9b1a363c54b86171511363e303860d150d36365578a950c062a8a6c5c26d0e21362627d85050955361e28d851510b5361606d83bb0615360e077856e9b0336044f083471385360619f833d137d35fe03b80730c8535f604185010e2a25441394d7b80f201f431f4d79806600bc2c241178362045a6bbc4fb0a6535d628284749ae706b40b34d718ce6236a6b7c07f0c85311e4fd8ac1188e28c26b6c63d0a12190c03f81b10f1e1aac2c24d6b8a121e3c6b4c07f0c89190600f801d061918f632080810c79359e03e80790c8935963d387a90e19358e0d881149ac310f42524d5d83f60c42022c091008935664e780ef144535362af81890ab52d7e172853b0f7d25b65af85ef12d9352e087832c9a8703640a2496985ca25a269ec6bd0d8a124437b4b9585da00bc0188328962b01940b34979803e00741884975806600c436249718e1e2534349496d8b7617cc4a8806892d3034c4b2c30d06160a5c0fd495d888e156a2d0c5a10da61f924acca1d05d2238a4a8c70d051e1c524a6c28b03f125160f38674801f249c00749419222251249ec905128124e647e893c926724ac49c4915925e24ca472c92311c9238e48488e291c323e447048df91e6237a46ec91f11b9236e48d88da91b323d446c48d79202235a468c91511a123be1ec8b94810b23bc04248c991da2322016c01b0059008e4738022914b00444524949803e3562474c2ad1629011600d80448083006c02040438036010a01dc089007500e60448038807b022401e403b804a00ea01cc025007100f6012803c810b23a4042400d801a0212007c971001d25164ac800e92832534007493d928a003a49cc975001d24ce4bc800e91cb25b400748e392a2003a470c941001d237e49c800e91bb25a400748db92ca003a46cc93d001d235e4a4800e91a3257400748c99266003a03dc07b001d01e603c800e806700cc00740318062003a016c02d001d008e011800e914b2394007407d80fa003a017c02f001d01564528054801322940044899914a2262425c8a5109521ae452886a90eb229443a4071919201c2429c8d110a521064688840907b234441e483b91ae20ea441c8d7110521be46b886e90d3235c434484991ae21223f9c8df0fe5230646f88c09103237c440486791be219a430c8db10c1)))) (q (q (ReplayFast.packedGroup 6 0x24d4486882d122e23b4473801110023dbe33a879b03d6078c28a8e0e9edb002c3008f47001e3d747aa892f0fce2394189893d1e1638fc48d87fb0e2e1ef449a890d0f6e1eec18d880704021fac3a587551666235c48f88e305c61af436b88e118ce23627b5c42d15c93da61c382729ecf018428085bb09793d76189800b1e623d744994f438f7a002c32a85d30bc23d0a7b2c21f059e0b0220bc41712093c566698910882f207400584171e2a24e27b1c00b105a24f27b0c9090a3a19627afc21d07c20ca27aec335067624f447c8f0b12f13d6e3de8021003a17e42b04f1f80161b2c3718f1f11b93d6640e893c882f105c7abc92f1eab20744824417920a105c41689169ea316542c14f4b9612066c57144178ffa0c4c7a3800b1e6224cc32488311e16105c19a833b12f223e220bcf310ffa3d1c32488310016003c3de8021003a3d2c6928cef0ac23ce42e98c7f11c6163420b8f349e97002c79883130ffa3d1c32488311e163d442a585490ba617544688f4b123638fc7a9c7e712453d4605d80b71e9f23e44798f4d86b625e27a5c66f1e8e018402f83130ffa3cc44188f0b0ba61fec3a4800b0f7a10cc2a288e3082e027418e814d07920f3c2e788d71e931c0c1cc4417803a006c00580e501ea039c4a088f30b32050c20b81469e8f20ac4824f4584e21c3a7a1c9351a493d0617b86710a9d3cfe0dd86589e6f006c00f8f369e7b11a448f4f3b836606b41cc4f398f7a008400e800b0ac217c42fc88d10c0e245a79bc2d704c13cd62b589109e6724044974f31904e2412797c05f0036007c796c25d04c20abc16d4f2b85ea0e7c64287fa9e5320744974e19803a006c70c4f2797f62382792c82712793c8e2f88f218fd2234278fc20d11b13c763f5892e9e3737dc0f581e31e33030c78bc435085a2c0278ac92f1e270b9c480c7eb12013c4628085ce9e1f007400d81c1020a0502786c1ab07ed3c2e00583bd075a0bb2784c1a7039d3ad62c58eb49e0f07ac33a47358e6a1ccc0344f0581b20c2a781c4f908e93c0622d845d15c93bfe1e183c500d13bf63058d829df70a3c1cd4ef9872e0a341ce4ef78342199277acca107360adc2504ef383ea1a3a778cecd0ce53bbe1f683949ddb258451e4eeb934a003457d4aff83c62bfa771c02b16123b8a774c35b10c53b9e3e586390f062052772c1a902253b8e2788ee1833a2b8a76fc31d054e0c7a76ec22106ae097276dc0b505e93b66371803f09513b5e0e4814a9dab0d0c63e4ed3803a00842b14ed18b0a3b3e282846e9d9b108c2ad4ecb811e0224243899284f7027c06e4269905629320eac1d504f609a2764c0c1024d3b1e24584469d8b14e42f3855c9d8713fc2364ec183d231aa75fc82d1d493af60f482369d77023c04687a097131d145c44eb99bfe07a44d34eb78cd21cc400f80210d253ad629b855c9d6707242ca8c7a9d6300ac013856c9d5f147c756c055117d39063338e409d570d0c52e4ea988160ca2753c2c70f45047608e85489d4b00ec74ec7eb142d3a462cc8dc69ccf081c34e4e379cce1c3a715c55b1c5313542234dc58d9638a201dc7eb121e00ea629c45708f9243e4138a5e8f3329cc5fb8ac080771fac4fd89bb12ee24b45578acd0686314c5428dd51c6e243c55c81e918fa0bdc1bd8a5f018202ec5a986750cee20ac267842d0a8a2b2c4288841109220ec43e803b03ae08ec10187991b8a37ae32981970cb1243e3f58e9d0fd6314c48786010cde2abc4fd8acd150a38dc6ea8343137a26ec4bb892d125e0dd44188acb1d22174c3fa87ef1b4a15245fd8547158e2c7c05989dd084619a46f281d9129a0bcc387871306f21d2c74f8855119a1ca46f5860f03362a5418e8e2b14613a7e28d84cf0f353a464fd8acb0c0219bc71b8dd5137a26ec4bb892d125e1fbc6d28ac70e6219a471f839f16fa130c25c88550e261c342e688cd04c61d2c0a6872906fe06746f5490f8fd63a744874e7f8db61112487caaf13f62b345428e7f1c6e37541a189bd125e0dd44188acb121e3a7c2e985d51d222a8c3fb83bf16fa1fbc56386691d4712e4750c7130e1a0ae41394e9f93ba26ec4968c7f1b3a19543298a73036a146c2cc884110fa06f40ca831d14620d4c0848b110289243e4188acb155e27ec5668a851cfe277471b8dd5068626f44dd892d125e2a542b580e51b3a174c3f78ac70e6219a471f839f16fa1034179890f03b229cc21f86929cff39fc1cf8bfb0ba63a42629c7eb18a63a764158a5e9d3734dc7454e99889e15a2748ce3f1caf1fbc5634c538fd62b344fd83431062395c62987eb13ba27ec7488da49d2f11047494e91868626f44978e910be214e41cf8b7d1d2b0bd422180b30ac13a462f889bd125e1fec3a2874700d2035c0e2818d02b6245272bc7eb13f62b341a18e5718a72ae40f482f70166369429c8c529caf1fac5578acd13f60d0c5658e571d220e7c3fc87f705e60bd40ec80b30d261ee42b04e918fd62b2c3f88e909d2714dc2c6855a9d232abc4fd8e5702362a8c29c85f10ac238fc3fd8e470e8a3a3e5f885cf0a0212fa737c6670de9395e21184411cde29ca629c5f118a6395a746c1d9166d3a2e29c85f10ab93a2629c85f11c2d3a1e05981469d0b13542e74e838a3a279a740c68f0d261b7c2224e7f86822fd273ec5370a72363273dc08f1b0d) (q (ReplayFast.packedGroup 6 0xd0c47a8f330016105c02e8b5111ba20ac0078f8f0212239c488860d1e513e3e02e841706520cb410087cd175a24ba7c6c3ad096136ae00583451b5624f20e4c33500ba105c00581c9123e24147598b5111b20d0c6d54eb3920a3ccc02e41c98392241247cc30d11f107263eb8543066a002c0e488df068a36aa0e4c05d00363acc76b85a703913e2e2d38ed69f131724284870c9f0f1dfc31a88149f0b0ac416d4f3387ca0f647994f8386a63e060848b909eff0fb440a4eb78576089a65fc9051e52002c3f38eb68b5f0cb45c883e51e650726484801d003624442d785ab08ae072465f856c9d6f3adc4724f7d87ca24ba612c66918493dee1d9830e9ef310d43398f7789a2151a7bac51d0f413d8605d809c9ebb3cf44684e278b22389a7adc27107393d5e2be84a49eab0ad43874f53857e0ffa7a8c27107de0e7230dc61b08a615a27a7c6d50fc9017602e89049e3f180c62e405d80ba209c49549238182339202ec05d1b5523f611286c480bb12c447e881d125e017400588d91e9e1f5c48d8f1f1056248a78fc91b0e623d4a491c021003e1a5434986690cce248c78f86f49e9f0dd40f4833b18ce0bdc179817511da004414383a5113e215439189269e9b0ad413a40eb87a603ac18e4f438862132423e4f1d86ca3b5a02ec8fd09622074497800b00ba237c00583751e3a34947908f3d8042007479cc5f11e6b14e42b04f1d867603045fa82f7050615ea358c6590256147401e457b818223b40088bfb0a9605e42668133874a0186420889c80bb0d9441688fd0676007400d8133028206d40e08419001620ac007891709620eb447e841700be017400d8061003e095c130820106360f241cb839502d20ad413a8085045212ec36b877b0d62242429a8bbf0a1504ce1b2882d122e12c41d688fd06761f5c20b805f00ba008400d800b003e039418e831f079208041cb839504ba095c0d482ad05ae04640b48275010a003c29e862f097617242e9857b036a04cc32c850d0a3a238c23284a48af7002c02e83ad082e0e5c0d481690a7a007400d814b0b3215ec5cb87bf0cd61bb2677c53719dd3b5e00e801b1dad12c640e8f3288070c34201830e883f107c2584f1588ba1a6a789c0f70ad536ae6d588f89e1716242c6846e9be30eb41ca4dab882e007400f8c41877a0c3a4bcc3a70729105e482881d082e24ba473c0e502123cd220bc00b082e3c4c49c4871903a3c7220bc00b127a20b420b45138ba6152220bc00b1eba3d5c18e87b71eaa24f407287bd0a2625042c4881d125e105c0c9844d12f20c6c7a3800f122e2edc785811b024221c43aa891f08d236ac48444179eaa002c7ae8f57063a03943db87bd0a2625042c18f47001e239c4798f510b32245c4848bb70a3a310420b4bb78eb62eda473c00b127a046c4168f5500163cc47ae8f57063a03943db87bd0a2625042c185891e8e003c48b88710eaa247c23489090b66147479c865690e3002c7988f5d1eae0c740728f550f7a1edc28989410b1211342c188071e721a6c79e85b2882f3d540058f5d1eae0c7407287b70f7a144c4a08583082e3d1c00788ed11ce23cc07d8da11ea2166443889171212214c28e8d170f41144e4bc800b127a3d747ab831d01ca0c6c7a3800f01ee03bc40e892f1be2144c785c8f3001624f447688e7003a006c0da8e51028208241b288f49be31d6c30d88068a27002c49e83131e163d747ab831d01de23cc7a6881d125e238407b89790f7a23b447380110a26174c49a87fb121a1c5c41689171a1a37c430686730cea201c2a281eb055637ea289c00b127a3d747ab831d01de23cc40e892f01ca3c5448685470a26238c7a189170c1a19527a1c01d003607242d381428a27002c7ae8f57063a03dc4bc831b082e3d1c00787bb11da239c0108011003e10bc219842512361a443498731124634ec48f86cd11b208241028b031076301c66282c70a261d443d04f1580163d1c00787bd19de3d6c2d18f4e92f325e40b8817902ea3d0c78a4f4f9ec2245a78ac549121925e6189800b127a3c2c7ae8f57063a039418d8f550f6e1ef478a8f43121a3d3c17a88f912f20d641ad88d911be083448f80ef128216240958469006e24227a7c0c3017e3d3a7a1c00b1e8e003c3de8021003a33bc2b08f5b0be2174c48b88d11e861964301851d128216344714f1580163d1c00787bd004200740b9816f0a92349467785611eb617c448b88d1037623cc2d185911e2a24227b9c5d3165d3dc626384c90a8d3dbe0b785489ea31edc3de8f509ecf16642c14f579ece3d5a7b6cdd71cc53c7e0058f1e9be31fec38b800b1e8e003c3dd8021003e246c6f886911c7e1e6c491851d11c63c7e78f86cb106623727b3c00b079e235c17188e1062624f478583d307a23d1c00787bd11da239c00887e91002200c3f388d111ca3d9c49a87fb1c7e2434416871712363dbc48b4f6780163d1c00788ed11ce174c2f585f1122e243432986550a922fec28a80c31ca13d560058f47001e1eec47688e70c023d5449787e711ca24f441689171eda174c3fa8f670ca631fc38687130a2a1d2c28482b9100e1fa43c7808507a20f4c46886970c6633142f8891116ba24342b48547083a11827b6c00b1eaa24bc7b683cf11ae0b8c47083d307a23d1c00787e711ca0c4c49e8f0b1c7e246c3fd87170f7a) (ReplayFast.packedGroup 6 0x12fc6368b891dc21edc3de80791af215740be85cf1af6206c3234eb58016238c77089350e76003c39888e50e2e1edc3de87bb006200cc79785610d0a1b0446e8d3b0e9a25043cd8eb51e67147457d4f2f80163b8449a87451de201f439884bf18da2e243de807902fa173c32e8f590c853bc60058ee1126a1d1403e8731097e23943de85c91e5d3ace005866f0f7a3b8449a8c6d1de23ccc5798737088e15842ad800b005e1edc3de80330b121f5c77080d702fa16c42e5881b1d653cce00587bd00fa23943f688d115ee1722778c66f0f7a1e4477089350e2e3bc447283fb1ae21fbc21188d70ab615841718f0f8b460372778c7bd1dc224d438b8ef1001631b449a8af302da246c4708737005e1edc3de80330b1225043c88ee10e2e00b403e8023119222942d1859d11be2bec29883451966158425380b302fa23cc2bd82f70b9607a40f588d111b2180c0e486d70ad203a446e845b1e022c0c3ac8ddf180d3b863fa893580161edc3de802f00663b840078f0f0ba617e457d8935128216245ab860118fe238a49ac00b1dc2003c78785f915f601f42fd85310be223442e9802f006600b43018c7f0caa238c0da85551e62237c62e893d12720b9c40e89349e63168c0a14f2180161edc3de8f209e5f1fb44684f2989aa12f2791c28d1ed13c3e3fd8f0f12793c862c78d789e1f002c1de8405081a0eb45ca4ee1905624f276bc17f02cd3ace79089149c331d2c3624935926a235a677c81d122a33bc48b4555831217fc2ac8555094937f61458272925f002c4974cef99de207448a83bd05c637f41854dab9b561fea6fec0b31b561fec2e987e911a217c42a48d249b57246c4884cef8016207448a83bd00f60d6c20387eb11ae0b8c67783950ff6246c2504cef80160b8c5c9807918da33bc0c08169072a2c7c145830e99df062479180de997f0cec1794bf589da3b82580c66b0fa21b1248dc00b0e2e1cc439c8c6d15e624f440e891a95ff19ac3e486c495bf0b8c46b8f59126b1fac48a492f8e961d544ba88dc92570c2c187836103f5246e48d8914924f0b8c200491b9236245a48fc7cf0d89246e1e282e312360d640fd830f02fa101c5c9491b91b6329c43149178fd6235a488c7e711c924363068652921310d42168afe920b17c429c88f98ff6353c2b0476d8cd61db435f48f596c6116c259842090e323b443888f511f124062b684f10ad521c633a894510e123e66e18ae3046a0a0458448f5841637f434e48f381da15ac0cb812491db079c438c1dd160120861a28bf48b5f0d441ec8ade8af7078c17b44b186a20ca223dc0ef0249105e335877d1e8902160d4811480bf115c00f405d88de1622010c47b0949007e3018568803703b430c856a8017002c482401182220cca005cf29197e246c005801100ba0d24470835111b2319c0f4835311be008400587eb0fd20bcc46882870af6006a008c05d120a00443e6892f12562414493800b00ba00443e888dd0fa624443e6892f120a3e3c072882d1a4e245a00ec4b1044d0046482881d125e24040058905103a24bc008805d082e017c1ec88ef075a0e5419582b504023d8c68a841b10560b640078221175a2372008c011120a20747c58917120a017420b892f1e5e0cb407281091c31006e79e8d248023241400e801b12123cc4008890d010a24447b189170b56007c479814701ca349c794408592120044486800b00ba105c759832d0212237c00fc417003a007c04288f889630af47aa4085997e246c2198c2080230044798890500ba02147998cef0b16245c00585371212017420b832d0aee12c44978f3d126a23442e9860718fe249a258c05d082e20841954085920a017420b808501ca16ba042c905096223b448b805d1e1e002c79889110022105c438892f07ca0cac0e4808511a123b62cf8ed6810b2424476805d0c0218d468880850446247a476c05d07ca208665f882090e3002c7698f5c8963002c482805d10e204540d488ef0961208640a88210d5a1bb2258c4b1120921c6482805d082e16ba320c3e302290046484890500ba105c00d800b003e004447a825d043a088479b820111ba003c5d6869f1b5624bc22b869d065a25043a58111010a18e440a40119e8e008465f891b120a002c007864111c207a47c687230e4a0042213c4270ced004600588e100220bdc0ba82f28023002c47088ed0022210444e82f310e20e927c6c00b197e246c3208c6711c13c7628684a69da7185c2b54e199a4e2442699c14116db039469341c98c0615aa010c905001607246928f3112660cd432088e1068a23cc1a188f50036007c7c688dd16da095c100869f0042168c2c8890908ae2442010c00b0392349479889331f1a237419a864111c20d0c47a801b003e0d144798b6d04ae080434f844d1e3a245c02e8021003a052c70c8ed3036a24442e984570cb234cc4714b6d803a006c16b841916da052a7c6c33500163cc4499864111c20d0c47a805d082e3ccc5a84b6d997e1a5c00d801f0b46164448486ed1222115c5b6825c9e3b167c78e4f7d8fd60f6446b4f2f925e0174495c3d91201072600581c91e4a24aa76ec4bb0ede1c32320c4170c8136ae00d801f04ba080402e800b001e3cbc5d68f7c91cf0bc42a543078daa3b720e4c9050392245c6d588f3066a017420b801d0016007c7c6830711c2))) (q (ReplayFast.packedGroup 6 0x301c21185191bc534065678d009937113c2a889ad12ba1b1c4da8af9132a326c2278d4101ca15444d6895d0d9a26046348b371262024c048807500e6015c47580770fce26c46808eb31c6238ec41d809901d20bd44be87e9073e050c4d080e11d9b17c471f4eb3935a26243e880e513222e0c1ec8c8c84070b1410182389a0335040728551135a113c4ae86cd13023404634c093012231a2680caf9132a15444d6844f12ba1b1c4da861b166e1b344c08d411262021c68080ed006e33143ae82c5100e0a9c11c4d0193120394049809112fa34040a44b378aa226b4227895d0d8e26d436689811a82039457c89951262024c048808711d603bc07b80f512fa05240a180b3166e3acc74c861b16b22b92759c44f0aa226b44ae8d4101ca024404980ef12fa050c05986c7136a2be44ca8c9b99c6174c43f854913312cde19e8b3696b30f443ae8806966f01d4039807713220d6c71d8e3092bb350457c8995135222d44ae80e501260244219854b193602cc4c2814312fa03bc4c482e10fd62d4c4c681d91ef5113e2a889ad089e19ac60b444f95f226542a889ad1a8203945ac8b37135222d4671844f12bb266403a807300ee016c3f489a10a722572264c38b0ff5113e07289310126024404388eb086615a42a3854b089a113c05981771c42050c4be80ef023e262424387d109921b041008221130223b411b4b37966e1cc460b4b3795f215444d68d4101ca2d6403a807300ee1a34347842303b23acc7188c9b13322cdc03a807300ee3a2c7d44c9b812602442a580b30182326a759c68d00b6111463680d31d1632f25acc09301222d62717c14b0292027c08c46c38f661b0a6a0c07500e601dc2b58ed31a4e338c4d085eb134921fe2e98cbd0bce21fc4d24b658fa21efa57ccb65116a338c2b5855116ca2be46a04c69866a0d1c6344af981ca26b436b8981116a338c4d4809701260244717897d02863acc2118af909493ace059807500e601dc2a5899901b2318c7184e2f935a22d467189a9012e024402d80ef13122be4252844b0fa21f9c4d8866b0dae26042118c6d0cee07a45af89849a832d9445a8ce3012e024457c84aa99c7025c04986010c1a19944d24b658aa226b404b80910d962d9425584ad133211342118097012615a4300860d134a19945fec5d30a8d2d6619a814917fa25f22a8c931012e024404388eb159e15445fb899519c626642b58569089a116c22e8b590956108c37186db0a9626044da8e210eaa201c0cc8e2e8aa322d42a84ce38d2e159467186db088226d45ac8bb2959f18344d2807300ea01dc30b89a10126180404b85eb0cc915467d089a50c1a26a47d089a50fae2b3c4be8fad1a82024c0488eb317ee15ac5ac899501ca15447984d419d9a19dc7d381d90d2e1ff42b28095012207a44c0856908ae265467186e9136a20c45d683651a812b3e4d487fd0aca01cc03b86451f5a3eac567842316b215a2567c11b00ea01cc03b86730e2e1fa44d0805900b61fec5f88acf0766391a7d6c05b0ad2112c5ac4fab8aba01d403980770a723ea63f489a09f4f26147d2c0d90ab93e8e23a84aa9f4320b44c84f9f8d3e115c4ca8bad0dd226d27cec3c115e535561d98d549f370cbc75b832c9f2f0c3418481871f2d3e66171830907630ebc1d880689f2f0a6c03448d5908623527cac2eb12713e4e3db8397073a062c14680689f1f14dc7c74f918a8218cc0b085ca9f1f163c2ad4f8d8a8224e27c5c4e5031601a27b4c2e31e093d8e0bd81689ebb1584345830e9eb3087c35e4f559312003449c4f4799722d9c0d881129e8b006400b867a9e2314e47888bf09e7b02ac6b14f3792fa003446f4f338a36177c4864f2f8f7a1ed4195832f035e0452781c4ad1e0612a2790c18701b93c6e5968a8c9dff12645f44ee1883a15a2759c07500e601dc29c85690c06268270ec5611c0b14ec636400b80163bfa5c4c00b17111cd600587349c03002c70e4de7801638026bdc00b1bcd35e60058e0480f7002c03d4d678016359a4b6c00b12d901e60058078805f002c0174b9580162e5203ec00b00f900c600580308067002c0194975801625d2687c00b1af133ce0058d0e96fb002c5be4b1f80162c7a592c00b16491cfe005873e80d3002c0344af380162bca590c00b164124d60ef8b088f57062c0c083988e833c6c2a446478016191c46d803319e61d0449a8717005a32cc25384df0f551d06005803100661edc3dd8cf30d822374471874112663c8441188171282003c48a87ad88ae2eca3a0c00b1dc21ef449a86471de215840188cf311b61c5c03d802d0cea07643a0806301b6238463388d904b609743d6841505b51d06005803100661edc3dd8cf30d8223746bd864711b6238c49a871718da1d04579800f11ca3acc3a6865d1e661e6a679cd7b0fbe33ca778c4e3088d33ce00589331af6191c46d89350e2e1edc3dd8031005e00cc3d4800f1d66197457d8ef112822d5c47186ed0a3a33cc3624ef1801635ec499864711b624d43d4800f1d6619742b28f591acd3ad6007879711c935ee49a87bd1dc2156c3238423190a236a3d5c00b0c8e236c49a807d0f56003c29888250cbe3acc4994647801601f449a87310e8a12fc6368b891dc21edc3de802f00663bc43238eb516ae11042ce85611af605f42e74647801601f449a87310e8a) (q (ReplayFast.packedGroup 6 0x1a5c3dc87b300ee03f4237857f1f4223cc34b861717ae01dc2d9805d18d903f607e844f1352185c4cc860111e6016c22587b90f66025c04a809108ee30f40ec88c70ce610b45678325183e07740e98c6d13021a7c22684a70b1223d40878257185e2622192c4f50e96185c4cc844f135210b430088f317ae1a5c02d844b116a1ee43d98097012a024c048808700ea01cc4758077095a129457c86650b0611344de89a511ea1a7c40a881d10321bbc12b832513120fdc6368d01013226843048ae6983f11dc56784f511e61594498808711d6164c4d28c6d013220dc41d88b308be1a7c1548c3b19892b3e4798565126223ac34d869d09e2117c0e988b3185a20da463cc3d0c2e266430088f30f721ecc498808711d60a14463869b0d3a113427881d30b1215fc2cc859312fa269461d8c6d021e262410a8428918f113c61e89a90ce2185c4cc8f7709ea30f422789a90ce2185c4cc860111e615943dc87b31262021c60f869f089a15fc2c98acf134a231c61d8ae30ece151c2ea861e987b11dc22789a90c2e266430088f30aca1ee43d986770cea10d42168c3d0d3e1a7422684f108be15fc56788b2987b113c45a89a90cea1c5c3fd8617133219dc216843508ee180447985650f761ee43d98931010e080460f869b089a13c422f857f16ba164c4d28c3b198a08546844c3b8c2632ea60fc44f116a0aa460f8c65137a2be430985931349307e27a844f116a24c40438ae3159e2be465d4acf8b32164c4be89a5191e185c4cc844f1352021c47587930e4a375c79f8b0881fb113c4d486171332180447985650d2e1ee43d98931010e01dc072819b0b061624226846f09221a6c34f85990b2613d4154897d134a33144378acf0cee10b460f80fd185b02646364acf8402185c4cc844f135224c404a8091010e23ac0ec81d304b638344c048f3889e26a430b89991262021c475899d16c623cc4ca8b53166610cc22b8bf7050a151c2a5869b0d3e15b47a1817705523d2a479c0770d2e11d42278617133a016c22588b50f72025c048807500e6129c25288f301ca15ac3008acf0ad6180c76989a5103626f247ac6970f6601d4100869d044e08a43a586e9064e26d440a8bad137923ce34b87bb0f6623cc19a88f5065e0cb41008eb70dd226d45d68cba91eb0cd45eb89b9089e22d4049809113120cfc19d897d132226140a0881d077a032c6d589bc91e7113c4ce88b511e630b438b87fb11ea30ec4c248f5889e22d438b87fb073e0bcc22789a90c2e2664498808711d608bc338828503c61be42a3854b09a2030406180bb12fa214460385a7107622e44d285d511e930b622789a90c2e266434b8931010e01d403988eb00ee19cc33a8c6d013230b46348c3d1c6131a634b8991089e2f5c04a8093077a106c41583590ddd30b622789a9045e31b404c81d917ae22d46348985185a1bbc39587fb080a2642616c095012201d4039825706960d6461683fe98d3185c4cc844f135224c404388eb187b1d04484854502f20bd2616c61717ae0d7c40d85ac91e71a5c3dd87b300ea08041138229048e3e7c19689bd07ca264230bcbd71372113c4d488b50f7201d403980770c2e108c479855d016631b406680d312fa38c41a28f2a920b0ccc123832c91e7113c30b8423135223cc117867691e7016c2278617088e16344ce859d134a126421189a9116a1ee404b809500ea01cc03b86730e2e31944de86450c1a25743f489b5134231a43d84617889e22d44d487b9012e024403b855b187a19ac4798617094e3a4c23a46178c2e241422788b50f7215844d4855b187a31b40668bd700ee027c2d88d4118ca35fa30bc8f300e601d403b89051342113c4d48bd70f7222d42ad8561187a19ac4d6805918da034c0ff80cd12fa027c3dd87b3012a02442ce858b132a267422b869f0ad230b410086171312096c199832f137a0f941b948f3889e26a445a87b90ab630f43358bd711e6167441486ec91e701cc03a8077120a268422788b50f7215844d4855b187a31b40698e31019a25f45eb89b9068a02cc33589ad0af6027c04c8931010e23ac4d28f0b1a82267447986030ad23c0479888191a0a1d9c4de4f31889e22d44da895d19753c2e482844f135222d43dc855b187a19ac5eb807300ee35fc31f88191d261bb2482c44f116a1ee42b089a90ab630f463680cd12fa2f5c4dc807700ea01cc0698e31068a02842e78701120932f62f88cbc889f113c65d4eb3967a2662684c9891a122642756c165073501763dc87b30b32040c02e4d418cd61ee43d98f0a9a0b1ee43d98931010e23ac34d869d089a16244ce845716b6116c4ca88f30dd2370c4c04d018f722c62671c7bb0f660d441964c9b819a16c2290c16f1d5a1482634c7050b912fe622b8817176626f259bc6430b05257668287e713621fac4ae898c95f31ee43d98097012601d403980770c02338c332899d134a160c3038acf9342172c0538c6c92bb31b43dd87b900ea01cc03b88070fd20f244d081651a0e173a2a8c7b917f114660b285ce889f19a460b421b916a1fea101caf9132a080c5678e988407113c6a080e50aa226b44ae86cd130231a459b86c7136a2be44ca893101260244043807500e623ac03b8c9b0166026c0a1897d01da00dc30d8d0116d63acc41d8e31040602f4060885904362664163887f0ac6) (ReplayFast.packedGroup 6 0x26d402e86930e2e2614591c9b11f42269428e879b0e9e32ea4c2c03b0e6226a2419c057133a26b44198cba924f1f3417383ed065520ce7d089a505f718345fb4057807626a402b89b50db21b7436389b913020bec19a8343068e0cf44c2897d13120bfe17087d302123e6a17dc057136a2f5c01d89a90d8e26b436e89810aca0c0c03a8c05130a089c6d58e051312083417d87cb137a20cc4d8803b1352017403a80590d3a1d2c3878273076638fa17dcb23007626a402e8bd70d26249c04980910f7e0bfc17d81409c0b0b843e98109069a0cba6d5c03b135201745eb8693124e07644be8037046e08344c487d300ba33da602c057136a2f5c01d89a90dba0bbc01d89a900ba01640fc869297af00ec39d89a880af015c17ecbd71371015e7d087d70f2236ac4188c051b561c5c2b28303007626a402e87cb0ff61a4c49381d9073e017403a807300b2015c03b87bf05fa38c41e38cbf15b626226d5cfa10f221594181803b135201d403b881d180638fc6c383bd075a1e3c4c686cd1d49300e40e8c02980b3e844d2851d0aca0c0c3cd874b1322361c4d8874f1809361e01d89a900ba01d402c87310e1e38fc6bfc3ad04e52fb601d89a9012a02443668bec9a83030419c82f49a130d7c1864d0583ea0d641844d0199ce027c5d14c9f8f921efa64ec3b30ff5321e2d1855c98f702cc1884c7781b20c3a5b8c53d16e130ce42c845d1df9300610b869e97ff10dc457889991320b22493c53f18d923ae10c888711ab224416448b583a619d2456c8d50ed51ac628e821b8e321e6a01dc991180a01dc03a8073043638c47d087fd0d6200ec4c6898113220eb46808c668d631fac4c6822b00ee01d4039821b1c6222b44be89910cde22d41d68927131220ac4da86b1016603044cc8d0111d52ec60f5827f05e523ae7028cb30ac11ac603b807500e6086c7188bd7137222b44be834501d63e844d28931010e23ac17b82f503d6340457e8bb10f3a1e8c1558d87198a05c40bc88490d612ec649880871a2e346257ec5150eb61e6a493c09501260d441ec841a915b264404a80930fd626341d688ad13020d944938bfe915b01dc03a8073043638c45eb89b90fd626344c883ad180222b44cc808711d607a463382f305ee19dc14380c315f3133c099492797ae26e403b807500e6086c718833b132202540498091186607640f4898104ae080418d831f0792039420d8d4f028122b603b807500e6086c7188bd7137219bc04a809100b222b42c885a3133a2654493833506760d0c4c4898103fe2bf412b89ad04022ec2493c8ad0b2226744938af913123e8403b807500e6086c71889910ffa19bc04a809318f631dc4c0803b03d2263417983d9193931ee02c81fe98ef02540488afd04c2095c4d682011f3d2be6493807700ea01cc10d8e3117ae26e44c880950126024461981d903d2260412b820106360c7c1e480e5083605041cf8af8986702540498091197e0bdc1cf80b30836325c0a049279f4226944568591133a18345eb89b90b46265474c8543023601dc03a8073043638c44c88931010e23ac1b28353130226240f48cbf05ee05d471080c710ca219c581820506360f441e98e1e915b01dc03a8073043638c45eb89b91322024c0488203133a0c0c29b8c7b18ee26244568365130207a417b80b30ab922b604a8093012205240a580e515f2327c18e421b932219bc45a83bd0ff622b44c883bd0436249c02b8c1b18660c3c06f80a1190d30ce1718c8c8437249c4568991077a086c38b8407194e30ca10dc991077a19bc10d492793220ef433788b50ffa0254049835b0836249c18481d919eb314433a492780ea01cc1708926915b26441de87fd012a024c03a8073115a0d6c7828f6908360b8420048ad92fa26441de8d01105626d468288ad189233d2456cfa1134a150c4568d09135922b63aa867517661a743ce879b1bbe1074150827d045a0b2428e8437115a225a684cfa1134a1f3c3e8899d04a62622682c991077a19cc680c66f116a314267ac05d00ea01cc03b87e90f7e14e44d04caf80ba01d403980770fd61fa44c689a1195b0b9c654c53d191f1f4c3df4c699f423a92627c725180d31361cf8c3d91161fea61dc72b0ff530be0ff8260985b14fc3df4c1f995e162260acdd7108d2c66114825695f302cc17a80d913092b6e3e98cf48a9b108c2a64acf8296052404f80e092bb089c19448f596aa0ffa479c35116a113ce27a84f2918f150458c461788461a322a8c0df061d113e27684f50f350d7638b8b32864b1b3456d42478d8a1aec12386f6845f32b425e405d80ba26b433589b1182a185c4cc844f135208bc4ca805d135a19ac60789b0845f08bc02e89ad00b6113c30b844b012e024425686a5094908be02d807700ba26b433584bf089e22d411789a5064a1544463835c845f01744d6866b089e26a4117867500ba26b433589b1089e313c4d44325864a25f4227805d135a19ac47989a9045e185c4cc87b90f6623d47018b53132923d65eb844f00ba26b446389b500b6185c2258097012226742d586cf189a15a2479cc6d01ca040c2b5899c918f01744d6866b089e32a44d4432580ba26b4335805b089e185c22589a917ae025c048811b0b5a16cc23484a70d9e32a44da405d93223014227805d116a257464740fd8372195202ec60111e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4e01d8f929f2f00ec7cb4f9980763e62005c03b00152e2601d8b888e6b00ec39a4de78076379a6bcc03b1af1003601d800c96fb00ec5be4b1f80762c7a592c03b16491cfe01d873e808300ec02040438076010a5a3c03b168d01a601d806895e700ec5794b2180762c827d8c1eb0cea0a1c1794faf8d9e1dd423386be9f5b00ec4d4800d00661afa63ac35518e93eae39587109f5300ec2f985ef00d13e9e14b81fe9b770d546dd4fa185320c3a66cc03b0c6a18dc66c4cf3807633ca7cfc03b03ea3bcc34884e31f2d0ec601d83b09eef0a6c14c83109abb03541ad8d5c9ed300ec36984a7094616a40204f5f80762bcc3874f4f8afe16242cc81129e9700ec1db83b5070a01a458f84b90b9926d601d87d1065e1b044da86bc9e87140c798c53d0ba22dc42e48f2b8302300a785c09f02253c061f783950572205257ac1b315e9144622a851109093bf615e82249ddf112c772c06703fd3b4e2ae85610b3a111a75bc2e916aa0d3c04f89649d6717bc2e74e518076003446b4e378e22387e15b82729c3b1f0c7a7414f89fe12f205ccb09106e02e40a7809c96c31b5c5b04e0d821e0cca701c7851029300e0d48c029b9b1f9c50b4dc3966628326c3c1b31b0d36ae3f48a169b3b1b2c35e4d878356172a6bfc15d073535f6232857e9af70cfc4fe4d4b8fce2842699c5150f3533763f789fe997b083410981ec997700fc2d64caf821a01e264bc7eb13fd323607789c086470f3c1914c6f81fe01e2636c099160531a614b839498cb059403d4c4989ae12fa61cc6030ca5308e51f81e913c5305e0d783f6980b17442e4818102cd300e053816697f329ac5fac43319b92fb601d800d005d2f7608180e10295134e27b84d30a612e9610e832a95ff073c0e88183007e051a4dec4a90956136c22549b98562097a4dac1af168d26c601f8260935b0af44d4c03b1af5269601d863b001a3d54018802f0665248e1a08922933b0ce459847898e423c1a27cc2e909f11b0e01d817d00d11afe36186be8f0f1e1c0418788933336a46ce48ed802e23b2484c017121126560158f00932300a46e1498d811639424c4c91d1b9926162848d7c9303023c5fa497d8f9e380a27cc7d31a950c0e3bc8afe85fb0d447af420385ce3bba04bc2b504e5025627f846e81271a047784091814e3b92042c66b11c901de25484f9095901d601d800d11b901ce01d800d127901765ee805880b7029c0424059807600344ba4057974a00ee17e899100ae265401d89a900b22604371805b1332025c101405b807626a402b899500b22604371899100ee01d4039805b1c620254048882b136a017419a833b103a097c4c489bd040208845d689ac80bb264401d89a900ae265402c89810dc601dc03a807300b638c402e80950122024c2e9830303b2098434883650846308a181c07700ea01cc02d8e31007626a4179839f1c7e300a049c03b1352015c4ca86e3105626d404a8091012626245f68351135a207412f89bd04022eb2049c03b1352015c4ca86e300ee01d4039805b1c62017404a809101260764130869106ca108c67e897c812701dc03a807300b638c402b8995012a024c18182f705e625f4059839f06ca354c64b841a92e3108c34a430380ee01d4039805b190238c2101c057132a00ec4d4805d0e8501661158991105626d402c898d103a016c6344059932220744de83ad00b2080c60b803b1352015c4ca805d130a38fc3468dc50ba63aca101c791137a0164115805b007626a402e807500ee1e3c3f389b1130a38da02cc07700ea016c115899100ae265401d89a91f421b6c3658c65137a1e3c752898d075a080c1818058840700ec4d48057132a016c02e87e7040626c424c898512e124c62208560812f2614601405b9322209c4c8805b103a025a2b8c34907ca0caa04bc03b1352015c4ca86cb0db61b8c4c0807500ee26f43c780970fce26c465e8d86812f26b44da89bd0eaa26e47d089a5012a024c04b899d0c1a080c40385ad07920d6c1de841a812f26b44da89bd0eaa2d14657898880b7015c4ca803b1352016c63289bd0ae2110404b8c6c8ae300ec4d4805d12621a3204bc9b9133a26447d089a50126024410185ad06b6032c699405b9322017462480970f7e1f2c4de85650606016a04bc097084630144cc8fa1134a01d403980770a7a2fe204bc057132a017404b80910ae130162b2830300ae265401d8e97135115e61e7831a8ae312b425385790ae230e25fccc0b13412f5e62182f296470e7c65f405780ae2642498c985182d021e3e585370f7d016e01d89a9077a016671f8c1680af20ac4da881d137a2c8c02b847700ba01d402c805b182e021c3a5870f088a32f46bf87fa810f3e844d2805708461474243881d137a2c8c49880870f422f5c306861b0ad6201c32b8e5d02420a8c0cc8e5097af26f418187fb075a3232591cfa1134a1c5c5eb8985136a373c4d8487f816a0bda02bc057007626a402e868d0e2e2f5c4c28b23136920ce3a6879a845f11b435d4057845e26e402b899d007626a436c89b50d922fe44d6422f9f42015c4ce8477007626a43eb88330d9a1b1c4da8c050d0e32ec4d8822f137a080c2d585b110fe31bc06c8e1c845f00ec4d4805d00ea016403b805b0f921de4387870d129a09cc171822f172d32ee3f38cba980b20cc01d89a90d8e) (q (ReplayFast.packedGroup 6 0x32c488bc51900f5445600685010a31444e33e8cad2216146403e91130d8e1f4488645198a821462889c94111c62fdc46e50d1a1364342888cac714e62b2c5608d3b1529324e1728c92a21f16242bf859b012144363c680589c23384450b510b89aa1112884ca410eaa2912883ca47220b1fac5664f1b9e3627aa87dcfd7061d434686890c8a1ef1fac51c48f1819e02c2009c01311e1434685a867d21ee14e440990fb0f9a434287bc81321ed440e51c8c5d138944065278a4b14ae34ec52d50ff810232c485950fd9d4a292287bd0f721f61504862807907ed43ee2e585c9035632c487cc08307ed43de85a86890cfa0fd43e690d10f7a1504018802d005e43d419785cd2162059c032817f02f61114740830f09321b8c0a18372a1a31efc2e585c9015a43d285ad0b521a241ac82550f580fa32c2868d0b5218614e482590b11d16126471490d0a1e70b8418650f1984627fa877ca310676285a876c62f0fa6003468750eb891611b2874ca3f0fd62ae2873c0a70229439651c8a411a7628d2870ca43147e1e5c52250bf86be0c2a85acbf3216642d485f906d10264394412882721c1439685a8bf3217e108c87290e7075a1fea873d06d102642cc418862321ba42f2872d0b517e641b440990bf216620ac41490e1a1c20ffa871c7e7213b29b484e8abaa1c32fcc224849921c214f42a08d66a1c3173c0b28d670fa6343a86fc00d001d43760068910a17f42d45f990c5217d436e5698a5ca1a70c7451850b5a1a642d486450d985c22f7a85acbf32166435c58a90b4a1af18d42e490d58a8201f258ac00d162a112a869cbf3218a43462e488132191433e0bf8c02a1934324866c7eb21971f9c52150c99cae2922858c0a12161431e053802ea18b150403d50c3836606ac5f850c18f7242fe3fd83850b9d42f655c8ac70f2e2b2a85dc7e7158542e65238a371042271285bc2bf056e1c3a85ac8130b9942ce0d981ab0b9942c60be8166a15f12642ae50ad8ce628fa855c53d0fa615fa854c1470292060c07050a78e9a2d12852c53d19a1428e5be87faa1433f5c84fc349061142765fb8a8ea13710143fd50998c6a173284bc1e913e942561ad8f04a1271f9c56250918fce2962847c677157142361b08308a0ef41dc545508b954e1834546508995962a443068aaaa10f115c54747998f322a52842c7e71575420e3f38ab2a1032a4c3068aaca0ff27dc55a8c67142541f6169829ca0f72b143f38acca0f31fec1d68830a0ef1834552507586120c3c1af80dea0e7356c54250719d8227a2837ca8b15221e5c547506d8b9a41ae1c287faa0d3284c50887971419419e1db8068925f24bc3aa874f010a2372832c33506760cbc7aa50638f9e1612830cae70635417e0b2807c9aff0ec46bf505d835e06a41ce505b85760ffa82cc1a9014e0462625c14b1896011282bc2eb073941567ff8633196d414e1e583cd15c541460fa835906213b3e3dc86670b0a3b3c2c1504f84161d8c34e504d8c5a18a47ff42d785ae1b4412f4f7b85c63dea825c5391e2232c42e74fdb9fb60c3a824c5f1159a0cec29c839f1a6e110c5be8a5e9a6f34dc2b0504789c23f5a822c779102940f681e87bea0871eec18650418cce1aec36286cd044940fe29f810d0b11332e2118ccaa07b0b94019503b9f7e16447d2503983e20c4281bc847007140d606c8e26a0671b1435f86670ded40c633386cd0d793f962348fe4a05f0aec112502d97e6129a812c63b204940ae65c8b670c7618e45f65029805e2dc2812c63913513ef63338fbca01b04041b949a5a01a18ec31c8813101e40944d287bb00b1409631d8639204a088c80487bb00661b12804c22320114096174800d04463832806d00d1ffa40941f983f51fe540967fe82e9102a1ae4706500da04a205480680330b121ef4813c031066540961f983f5102201f40178feca03b40741ce50238baa2fea810c109203f0d4c194501d856a0cca6bec58d1af9406e10e8332a033157c6a680dca02f207452b5015843a0ca2809c65d0cb6156a805cffd0c76402a808c3f502160cca807c3f5020a0ca2806c1111fc1402e7fe8639001940261998e0d005d00461fa8010a00f26b436043258cce0c92802c3511aad400e1ec8396a003043c0174fff801a24527fec10f0a7e16227fdc3e300ae0b841a483e117da0cba7fcc0b711d93fde3be877b17d9220e44188509feb0b841a58b509fe711ac00680329fe300344a04fef85c20d2c6ab4fed9f5a016435287b90b11379e1118de70b11211642c884500793fae12f825d05220b6a7f4c77f10293f9e170834b17493f9636b86be9fc719d438c8a909fc31e0c3c28bec9fbf01142d581468cc701140a381410cc616aa7eec147028205ec33181ce9fb70b9448a4fd986a62e426abc2210fa20cba2c3cd570b0d3f5e1dd83b900d13f562ea85489fa33f442e54fd38a722fc47e8c5c902ba12e40344fcf8a8223727e6c7c50b1e333242ec3b510b93f2e4e3833f14353f263f787ed14753cbe0188f2e9873175461c4fc78fa20fcc7014fc58d8a1af4365846c9f872e243fd4169873606ac0b44fc1865e0ffa7dfc5370a7625021d5c3ab075201a27dec6cb00b93eee3fd8fb9876e0ed40344fb7950e1fa454a4fb587b20caa6e6cdcd14213ece1c88e1e9f3b0334643403b80763e727c5c03b1f15) (ReplayFast.packedGroup 6 0x17242e7917f19fe300c30091ab0c6a18c487f8ea10f021ecc8bc881d039e050c8cdca1b149e31744e3516d849644cc8c98383178643448cf86f7215e1264245919b233a1912125d13322da092c8dec625219146de1b88964849744cc8b6919304961bb424c917308962fcc03285cf219246dc0b351bb984246e63f789d6a36f202c68d424ba326108c12590cd21792c563f38a2a849744cc8b69193070618d431887c91962173c8bf8b150ff63a2c40e817f093216c44078cff1d0a111c37b87bf043e019c681827706be0b041259042962b1f242258449162a019403386d7103a1e1467f82df04ee0b0435387bea36b1c3415c8712a30719ac3be870f04da460c2ae51b386760d144e151b18fd628fa3e0c7c10c4a44742e485cb0932125c5f98665034242ba8d7c7eb148946b63f58a40a3572f9c2258bf300ca019c2e78e5318063a843d985851ad619148d4c711010609ca6c5c7811b15469e19d82f4a34b1e04136870ea347461c74251a185d201e28cfc6d7178619ac8688e29088e44743868eb300ca1df40d68e84a33b4674822c7c9208946763358bc30c6e203c18187c90e1e0ad402c519b8cd62f0c3e7915f16ce18cc5f68ff70e1e1b141368096a1a319ac2258bf321a145a68b490e7843a0cac199835521cd46663c2821f0d89465e0f883088807100c82591710ab946562818cb0a3272064415919194be463e3f58a32a31b002c8c5cea5146546262c2809f1a1d461e0b08078a30b2d147aa500d86660cac806802ea30701a413980d100f546068009166a2ff17248b885cea2fb172c85780a100f145ee858830ea2f32fcc87f87110b9e0ad46018332a2ef28d451c8bf714813cf63de87b506660cac1a68f3ca2eb00bc1965173a0963a2c8b8c1ad216145be22d8568a2db17242018bf2a2d71fac5235169801a00bc4d48332a2cf1f4c2c2511d9c52111c27085c89d0b00340b347c18bce2f9a201c5c9215e0204658439187221d543a78aba87232af43af8ac287070e44201838309c2459c88e8e850cfa1a2436486e11d0214e47d487c11e952f065e0807ca23b0e0c270839122ce100c742867d0d121b8474085391f521f0429c8cdb05d64472676c2e70f8e1efa3e0c3ef07be1f0416e8ced0f7d459e36c86e5088d459615b82b10539458e2f58830a2c3151c53d8a810f2e29fa8afc7cf0afd4576513833b1419456e1738b64a2b309bc3894391870617c41c851578dba1ba42235153951e1834554506d87fe06cc836514f8f9e1efc8a6c2eb1a1d44c655d89f5165a28aa889c0910b0d43063dd9130a14b18c48524eff85c643021c8c3831dfe100c5f38be90cfa1a2424586cb0dc61b6c8a683909e9742dc137870f0e2612ec3c7439197ce108c1c885410ba6452a1c8d113216e45547a5914f09761c4c1c885d0a29f42dc3c7870f071a2e5c3ea8587035e2fb27a5c3d905ba3d2a889c5d30a8e41ca876c3d910613d2e58f8f4b04de0a72676c38d07020a72201c38309c23a1433e8689222642dc8a78eff21da1b2437086df1d02011429c85e70ab2454c1988401035e06941fc840302863a9450c89e313fe290451c89c5041a33b28a9c5390f8e1efc70382e9122d43b68a791131d0a19f485b838321da14e42df8be90e1a1b2c36d90d50f1d43b61c18eff229e444c742867d216e455c2f39153036625b4200850921da19128abc383229e174c2118547227d45562dd870d0a121e3a77fc5531dfd454e8a791131d0a19f485b83830be2454a201d1470f6e100a8a9c6890cfa13842e9842317d23bfc24586cb0dc61b6c8a98401035e161c8a187d5228d454e2e99143214220c28a8c30906220b9406f514f870617c48a648fd8cfa1f245e186cd0ef243ac47e514d8706174c40e8423226d452e2a38d24a2930cf459651478f7e0b9403c4cf78f9a33da8a2cbfb13b944e63db82e51a1d062e0c4818b061d43ce1a590f2a227444c742838317d21b2c37186db227243228a1cea52283151c51b50a185c2428289fca37227b1fac54251398ba644e42118547227729fc5408a7d13d2429c50f51398ba6108c1f291378a8e293289ac34d21e544ce2f88be6a26302c403c512f89c2111a896cfd7061544ae11086c4a24f300c2e84e859d0a444e2f88382a1870ba403e506d810206ac65885d09d0b2f9c1c1d06d21863a1433e8e3f076a0edc1c1806909aa1c4a860c3b1061d3a1686190c10a721fec1da83b7070a3a1403450c1a18641b45f990c10e260e0c3fd50c3a0da444c33e90b72256430c2219127216e2fc4124816702fe1fea895d06d222619f485b912b0366448c21f9127a146449a895d06d222619f485b9123087e44a412490a3127909262a08249001944a60d580790a82172a891d10b21a21112889d06d2226430c89187fb215e1014893c81307f944960328446a15f14e42e485cb1c5242c48575123a0da444c8618539216e42d471487b30f7612e403d84990aba42c45f888130a72157404f80d301660aec3fd90a3073e0cc41979121866a447e88c87eb05ea27fa88cc2f5142d444e5f990b3216a43fc86a85c90a12112c0338e36a1ff2fcc58a85cf08961ee4868c0671d4142d615f8d8b1c6d41b685a90ff21a244643fd8385076a0edc1d6904b00d2135421f906d0c02204c88983fea23b244448a511b918e43d42e451198106))) (q (ReplayFast.packedGroup 6 0xe0c21187fb075a34944708031005e40342a5836b0182198c46f51e78a72479c29e910b0a821ee48f591a99052206c72988e323523f3a867d0cf001d47ae12587fb075a14e4694854123ce111403280e1084600b469288e1005e01e42a580c1039e050c46f51e78496479621f8fba9a53092c1c182e323ce479427085591f520ec46948efea3d30b8c1d39094a3cf092c1c1842323ca174c27083b1194205948a551e5993a092a8d4c00f1282433e69d88e48aa30b8c1d38ee90aa1394e03e8c8d8e1a46d43c7424b8846092c867912322661fec4128827191a340c22386eb14023a9451f8c6313c53236125912322661f7c3fd800b09aa478c891913304961fec1e2800b09aa32341e187e1219e11243758e5322fe2592729c7b91d4243226b4c0831ad1346e2e485cf1ca635ac6b986452352346a8f1c53922fe15728f0c75516894776111832aa31b45e47cd5123849619f489185390be2336c3ef855d2287028c323512384961b7c33e90cf224643228a0c53922fe412c658913d810242c2651d1b51f12328a867c81704951c26170834f12c90b762dd8815232a1e0438482dd053933fe187830906c6037a646c7bd0b9e394c67f424b84961a2464685f117d21b8c36d913d0bd617c42e98423228617ac2f884e10ba6108c41890cf228144f66468423103a17c42e99136a1f71fbc53f50cfa19e02cc2a7913ca19f43ec172914aa09304145f64e0793c629045a28a18991b323486490cf04961b1c64687fb23ba19f4703883121460efc26a8ea09c0f1fec41691230886002c8c78539142e41245188e0716c9433e1258c8d0ff6477433e918d0dba448c22185390ff62df44188f8908de433c52f91df8fd628d45208a450f5a28e28c6c7fb23ba19f437a882b1052359426a918ca3bb10fc5be9190a3b71fac51e51d993522fb419451d795962b1c56089fb214e28c2813c541204d47563f58a42970314f45c051cd836247328e9d081159947460d48588a39f1fac51b51cd835217328e1c0d70ab93e2625d8f88a38309b4166c2cd053946f60178031096146ee51e860d147137ce6f98a5aa3471fac7ff519d85c20d2c18450eb8c961e82867c6210b1614f42e590cf0b0d3c8e31391b89a131c3c03d878e991b092c33e881d0ff6206440d8c8d1e4646f4875918302fe33fc3df87cb1016172426a800b0f92108c6849087a10e439652287ef1585421e8e190870fde4392843cabb14da36dc843847c9a13126424e84411a11460e2e585cf0c6a32c2684c39f140205fc8589059039e3422875c7cd0f7e0ba487a8ed70b9d3c8e646824b0ff60e7c40d8819103a1a2433e838308462bc48d186010c62202c40790eb0f7e1c34387919d09aa23a41468f23001601a404b829f00f605b40c3818501320ba405491bb088a1bd42a191bf0236460c55e8a6f17ee2a428c1d0db2306293c76591c11d6215ac2b482f501ee031c432885908ba114c53551bb8932127422091baa3473234578824b0ff619f42e585c902fe135403491a52345472e2288ae6a383280c5058cdf141d46fe021836d04ad46ee5008d098286293452e8821138d323612588190ff62074344867d0706108c3da87bd0a7214f42a08ef7237e3b5c8e08601101e25d48dd84450dea340c6468d08a3272fdc5494d09a2fa152c8c980b31a1243fc3f791c6a3932a3462e89d4a38f2a3c62e89d6a377108c24c849d0dc610fc00591c7023228041b590a921fe46ec52651c791ca409c072856b238b1fbc51c50278f7a1ed481351c3947a1fbc55451c1902a46542e651bf8f6a20741c18f87218a01ca140c7a105021e6a467cebb0f82151c2ef864b00aa1e6c4678728a37b18dc0408cb11dee17228dcd1870b95467e006815b234a01a28c9ca1d145a28a45158d3b1441460e50e8a251442147450e8c53145145f653e8a7517ee2982890c06302b601ec139511f9b52268a868d0b913fd3bde2a080789107220c0f647c18a9605dc2a3424b8496150403c824b0a72112c0338bf30f723a84125853917e644cc2a0844b00ca059c2e691bd0f8132361a591748f834324125853917e644cc2a0844b00ca059c2e686010892127424c87fb0a7a1ef43da87b923260e0c211881d101e073c68189750f82037c18091751c5d1f06377906f0ad603940a1890521fe286c62e91b8849744cc8c9824b0102394c65884b91c521fec5be8499092e1f0441886271dee172a3e0d1330496394c5f98e2909323a2c31b917c849744cc8c98383049632343e090d10ff642bc416839f0cba188c76280b322fe061c25c8e2900d2002c24e8293052e0a348c186ef22423d7c8bc87b30f762414883893d1f3a3f2c88f5121935a448412b5183a26643443fd824b191a42bc32e8ec522fe12e40058623073e467c8c1800d1c6224cc46c8ed511b543461258c8d0f8244cc8c98383089611245f990d100ca019c24c849d0b92173c8bf86ef19fe300c30086230c423a843d991690cc2050c87f87eb23572a548b6ca31220731744ee50ffa2062862646c24b2266464c1c1916d0dda1bbc24c849d091643fc3fd843d1d1642bc1cf90a3001602cc858818710620f1c78886311016203c149828d1ebe1eec8bc8905191a285486d82f4991b24f47ce800d058208047e58a1b05ea0c7c6468a06a2f3027c01750ffa266112c5f9806500ce) (q (ReplayFast.packedGroup 6 0x184c467869b0d3a026420e8ae692231eec1cb816512213f067c685eb0dc6244446386010c4246627c6c3810cfe1eec9128fc120f22c7c1da88311f1a33bc89188629f1b0e447c683c907b2364c8984f8d8f76480c7c64fc1905a42421c0d225022a1a4c1c08abf24361b8c0f98a71163e41e449988c70c0218848c94381822a1a4c90c81d9244a0e4490d81f30482093458f90790ff620b41cf922907920e141c08fc10c02201a7e0c8c72252172c03d802f0f6a3f02914cd0905d6150446387bf0c0218843ea832901ca15ac913c7e7151d342603e807900f623848ec8d08a44b20ac90f8a5ea4471524542522181661524839521f905642427a6c39d1e9a403290ecead1229454e1f48ffea1c7438c3f39152a43704543499219129a07e414b89111d5b0bac7565219993a485e0fb8b1ea2631f9c8985215857a1e3a909cfa90ac13e363dd87b3005e237401888d906663e32908c5391f521584787855aa41f00344994f9585ce3e52634cc6903f1407e1ec901ea41b179c2ad520b87d20032904c55b0ac203642d852018fa63ff4900520382ca0e5a900c7b323ff00bc2c451fd99420e6c15b8274a24705942038ef8822b04542f884e1089604542f8824b09c21b2c2224e7f94e62abc7ba8aca8cfb420c55c424b822a1384900824b0895122e3e285888497092c891438394861f9c52442dd93d62a345a28a208497480c73f86890cfa04541c18b1f103a0ed48fe86e3049621748ac87b705b9092e1c18115163e452c12591ff0b86122a8a5c7bd0b823be2245d20323fa39fc900824b070617440b2848b0f6e205403e849780f61e2a245c4970916045433e824b09c2174c594850b2295481e53c851d14c147f690091fca40b0ec41718cfea40739fc33e92010496045427085d307062c7c222848b092e0e1c3c392032297108c65b914aa407142c2df85c323fd39fe900811509c239fa238c78708e2142c7ff80751fe20e445cc88e28cc33bfc171828b0cc148062f88114870f456413785c309763be41c38398a3ff174477c82eb21e947f65f48114a3f70eac1cc51f985d601ea694c9e914fe29ec7608a04967f0a34160491f85720ad448f45b9876a2cfa125c1150b7a16e427085d30706108c1258f93226617c469482eb229547de284878ca3eb0b8c3df5101a20229628bdced722f5392e3e88e4a9b9f1c646e751e7940a07a44f45199a13a1f9c3cc51578dee3ad63e491988cc30ec41ca42cd875209ac1664389867a279208ac115049619841c4911a9a5319f43df46619d6a0e263fd8389022a092c1db83b500d2205c3ec87df104a135428c8d0f1acd0e263308389022a092c1c191e71a521fec8fa8d070a32173c03d807d07161c44407878e9a53092c33081150ff634a48ab84d50b9e0e2c3d387109a531fec1c1824b0cc2479c8fb81151a520e7c8fa87b30f76341c28c893311c200c401788d911b60ccc0f48d09997e24e2683c7bb0b8e341a1c3c2eb070e34228fbc6611c7e19f43308115049647d68fa84d51f7147d62e791f387161c4a8f8c43f1f7147b631b82eb02ca3d4488a51e79d6a19827c6cb451271198608a824b2236376428c88e51f1a092c08a86611032446c6ec851923d9198608a824b2236376428c88e50cc220647c646618496045488d8dd90a3223943308f8c9d0300bc018833506760ca449c4661822a092c88d8389230618c40b2815d1282003c46e88e51a76238c21f8e8087130e24330866b022a092c694838323e223f48f386d70892191c3df51f18cd61edc35487fb10ba1c341db84d500d1479e21188fd23d53ad608a824b18c63f4247ec2eb0f7d198608a83890496105c335915b11fa1b2c36680450d8e2f0c6948e3f20f20eb41da836b1fa2180432e86610c42189c88a8f551fe238bc62e88de91fb0e0c3e487791a8a23f21c4c24b1a520e2475a86cf0da238a428c91e6a3df2b145598a1113ea28ac0f48cbea3cf108c8f54eb58712092c75a904b02ca47b28e6c5050a121b1275ac3890496108c5f985191d693e363f389148713092c1c4904b08860574740c06918c70ed43fd43898d961b34022824b022a19f48ad86c71a52111488580650a32173c2e480e10c020e2433187bf0f9e41e432e882d0cc20dac0a588df1282317449c46638f6e46a21c4cc9f07121fea08acd29084614e42a08663022a112437591ea9897318c4fa46a19d82278208ac5390cc6479c2a0853d0f7a1ed43dc83830dc21b7c88581150e1a00c4471802f1f9e250446c874b0666115c7c6820d0d4104563dc86630a721a2474080650a7a479c36f910b0dc21b642a087bd0f6a34a41c18423104e205c3ef87e1104a04545368abb151e2aa46db8c52822b03840228115239a42a48f74115839e312c08a91ef865a1f9c661cac114e62a545188cc313b9479e36486d30891198e2a085391a52108c331844923ce1ba48f5c8e111b6318c46c51e784961fec8f385390cc62fcc2a087b923de1c343898e53101e47aa8f7c6630a8247b62118eb59d6a236a8f3c5390cc611242a087bd0f6a092c69483830dae1fec1cf83ad11b224cc470803111b640340f48cbf1f1946a603d807d00f24432331c6630a72479c24c910b0a7a16ac29e85410f7246a28f3c66323cd47ae1c585cc8cc714e469485410d96111403280e10d9a14f43de87b50496) (ReplayFast.packedGroup 6 0x2cbc51b522b8702081c915925d105241da92ec601246714f491991b0a457180491592578e56045429c85f117e217243fd8f3509721b0c8c383b5216148ae374872b022a495c91586f90dd21e445b9882924b249443ff8eed173229d42198b531666366c92dc7c124a94966531860d14cd491658f872b248a490292bc6010e5614f492b85f117e217242ad8f350972164491f8e46a4af180429e86f90f222dcc92087eb09a328d451b898b08662d4c5978b330f82134492ac2851ba5494e047808b0cb149063958fd1076a0b5413792411d5a34927c0c7d31f01494604780891336115c242524f85ce0f64926c3ab2469492e1d781f105c60c22924c07d097d31ee0ec8c7aa48f00e42434d7f85c635fc03452458f7216fc8ac5241853a3ab40ec8b5311c53f4e0f8829c840f20ac1038a5c9e2b2c7c379c26f0de524460b18ef9122124ce319827100191e9e3b28f148e5b0f6c1ee920e8de73ab449942699f523f4a103c3810de6487c10382690be220ac39581150ff648fc79a8829030e01a41da918a8e4f1f4c7c1452b85c60ec491a42698e5a12e4295843d0bde139a103d21f0df20e043798791040e26ac48e89f3156229f43958115248220a455387eb1b3629043d38a0f03d20d0c63382f3050e1c9a103c2070702487c37984770f221cac08a924104d224644d38a7b10522a943f58a3f0a4230ee7dc8c3a8a43174c2a38653098e491c290426984d220ac4f25243801a2362134c8290e5604549208477248a09a23d3c72b001648fc1718b1f0f4e09bc9218faaa48b3bb439586f90f222dcc6cd911f248a174c2908653248f1d94275869aa48b1e4491f882b16e636545008fb103d21c9c63345218ba62c7c2a486550ca609e429052438b860e6a920c72b097214ac2fa84e6a0cf48d442e9066a47f002c3fd5235872e0e540ae9238840f0e0490f86f30c0248d44148207211614f48d68ffb9fa209bc1da8ead11b9081e3008829040e27bc30689eb0a7a3fec8bac7eb13c53fee7e8826f076a3ab446c420784d2081c72dc82b131d081e1059237105211dc10381e70cee10b472d860d0c22184c6628b5d08be48fa103c82908ee081c776c7eb1dd9383e1a482e10fa611947fd84f922e9081e105923716e6183430886131c1e081c662420b84161d9c34e523f8ffe1a6a91ec4d10ce548ee417898ea47309bc0345237805600a434f5235870220ac52a52339fa209bc1da8ead11b53f4658f8fd0a46312e4273420796ba081a906c5390b3a4832125c423190a092a917c28b03f5383e3098e0e840f001c103845f0d3d1c9e1a18727119a2154916c0c305ed48ae414908a839705ec0e552139e6a168c7234ea3915e10da684c9f1168a289a3cccffb06590e063cc90031a1220b475186690e620e043498b8b21fa07cc58f8ea123bf12e485151d78e2e1e6a751d0c90f3234244158acb15822b1c3a6882d155e0e0438b8b8902ba23bc8eb86e30f3614745394d098f32297a654c0d31e692e2e751922e8f332e2c8b5900324561cc4334869303b21e645c58ca90dc607d40f9824f049a3a8458f84b91c7e428c034839f1062061c0c28d091e6a1fac46b90d102020502684c4b900d205fc1cf8b1f066234242a085cb0c42477a654d00324561cc433486930f322e2c909882d24622534916870f0e2612e425d90a30f1e174c58f85f104f246bc89f807b1d4a0ba447f89ff147a32a451c854917f6183469380c3133148c61de922f83ee2c7c71f522d905a1cc4334894d0e1e1d2c7528e06a4271cc4909829703f23a8e14b87310cd23a8c005522b97164322914c1f7244b2c7c3fd521b95862aa46db879aa427458c3fd5193866a464c6c043838fd60e0a901c2e31de92e2e1c08b890bee05743cc87310e2e480c371908507221f9c5618a6d0f3614744b08b99151e14f45c5520387022e240ae87990e62480c4779090a4070e443f391cb93ea28ac8cccb4515751e66801873b07021e648cc86690d2607dc58f8ea11c7e12e400551998e760e0486447998e760e0480190c90e7619a43cc86928b0314f431085930b013e5e080802e8d0f1a1c3998f96a327035418851538b1212442c14b0d8e2e2c32898ca0306762872891ca050676287a876c53901b6484a869c15b0b95264605a8990a0ab0d0c1a389c0a0071a141254fc187562f5a7c6cfd10b9a1ef4381839a9e9b0ea4147839497af0b9c80149119f522fc2467d115118d0e0608a83810cd21a4c90c8799070e2c7c71f83b700d212e428c8e52870f19a414b8f4b070e38fa3ccc6690dba1e9c33fc94d0e1d0e069128381119e1eec33f891512221b8c5eb9079118e1804310879897af29cc0b28099158e2b04565874d159a24b44dd85d30bea2c7c2f583b51df22abc88883c922ca41544188c7f09d234bc4778a3121de434c582869b0336472a488c8cf070224540b287bb0f6648944889079193a1fec463882d076a188c31391d722a63d32488c5eb106223bc8eb48cf87022b3491281150d26076490c8a17119e1b8c0f99111163e32b43fd8b231461233e1c08acd022a1a4c90c922513f625348eb82e7119e41e458f829721da0e52467d219142e0d0c0ec85eb17ad0e068498381244a0e443378f8d1f8241e458f85f104f20ed4418812312220f241ec87e7100e26bc4908abb15862aa44728a2b0c22)))) (q (q (ReplayFast.packedGroup 6 0x2cc0be854b12ce26ac3f58675148224247e080f514511d9e91890a2804320b45538365007e1d9c8458a8d049615ac0728569029211340da80209a4324742e985f1163e29f413c92788ecf20b41b2803f0a7a1d9c45ec73715e617dc0e2814b0292035c0be8b8d11791d9e29e8365007e1d9c3fd8c89875a2df41e084b90b9e45fc60181468ecf0d942e985f114fa23740818b11028d14861c082070dde071c1b286ed007e14843b387171a8d1d9e3b385210eaa0e0410386ef0dda071c4168365007e32245b98ebb175a2ecc1008d310e322aa4547860d1a4e1e9c22d880701ca2ce41e484b114553226416803f0b323d5c64487fb075a4322644c7550456174c2fa8b1f04f23aec91b8bad1912143429887a10ca613a41508d209eaf1f9c55447678a420e0410386ef0dda071c4168365007e0e0c3b3849f0b4612642cc8bad040234c438b8f5716fa17d49184f57975a08045b98f570ff534c63aa8d310ce93d5e1b2811b0ba62c7c13c82d304ae252493d8f5724ff048c8e74f57a4f23d5a93dc9411d5a43da93cc60d1a4e152432a816f13313d5e57d8ead23b51d9e1c082070dda071c4168767075a2df41df83c1007617d425c811509ce123c2918c8d0f661ee468d85cf180616123b3c5210702081c37786ed007e1d9c38b9276917b14c42e785cb17e63d5a3b3c7fb0a420e0410386ef0dda071c4168365007e0e0c2fa8b1f0e720b4c5d68c890402134c298825709fa252438845218702081c37786ed038e0e0c85d83650a420eb45be803b0bea12e408a84e7093e148c64687b922fe104c6414521924a26cc41685210ece16648448a910ad61a6c22d845d0fd60394522869d04022ce480f8a2c8ecf14844168aab06ca00fc3b3873715e607140a5814902fa0394125869b1a4e113454884a5171a14c23b3c1150ff617d458f82d30d3a1a6c100844d04ae12944a484d30a6213f43884521905a2aac509896f124a26cc23b87650ece22f42d185991502422454885211b36349c3fd871715e619d4339816d03d6242458480f315c522f63b38765105a2aac5098365007e22f43fd8af3038a05240728d27152231d44009257145922f64b789b308ee174c2f88a81117a03946938a910206003a45ec147029202cc0da854f0caa196421a86131179071e10381c7106142ae2d1855a838f071c8428381040e1bb42d390ab0dde071c85d803f24f21c6464487eb0a523ee452150ab840e20c40e390ab210a1c5c10381c724f242ea855c5eb0ff5197e29c8c86838f081c418865f038e42ac38b8b2124f542ae1c082070dda071c855811524c63ee48c7465f838e42ac1c082070dda092c32f8830a4fb12e47dc465f8fee498c7dc91ae838f081c41890ab07060e0410386ed0dde071c93987fb0e2e197c93dd1ad24f30e0410386ed0b4e1bbc01f92778eaa1e6c2868c888cbf018c2d3803f02ba3e3432f8a5719131d541258c88838f284c93987fb0e2e19d433981eb235e071c0b68925136619242da815d031a02cc06b8a81086a49742a4527395e61fea938d08b100d499e39c88e905963d7c38985030f1d3cbe29e8f2ea15717ac85552659062499c93243838702081c37686ef07060ef41ac927124e6454460dc7fb1836218c8645273877a0d6401f92730ff6306c184927585ca33ba939c3bd0bea2c7c0f882d3222a428411482b50fea0a72938c383077a0e0410386ef06b21bb4653926fa2a21fec38b867503b249ae1de8311077a1fec57980cf19dd35fe0ae8b411afd45461ac83bd0be22c7c2fb8ef583e24542653c359077a00fc65387fb217e2bcc17080d5038a06340a58d530b324162653c3bd0bea2c7c3fa81f105a644548e090a104510e0e10388310702081c3768383049648321c1c5eb0702081c3778ca707060ecc86443838ff61c5c1fd867503b20e0c171907502ca3bd2653c381040e1bb42f5926500ca48fc38b8ca700ca48fc935926d85ca246a935c065247e0f141879269819e246a932c5eb15e6045493287faa4cf169c1af80d5038e320a932c5eb00161fdc931c529246142fe85f87faa4c30b8c1d98c9d217f42fc06a8af2a157081c41845818b0242ac0484b4b8972002c91f87170e7219d43618b4aa4bf254413450478b3244e481a8fa5208e425292ec0550bc723142f14f2f8a823cba92dc94904ad495e19d831ca4ab060c0c2830aa48b1fac4e242079056081a7d2c5a31f4949061a289dca4571ea43fd4207840e297a90ec26f2439487e15b839698ab172462a85cca2fb09ac1ca511586b207c412b4ffb8cda23f2103c207243d30ee29c855a89a31f9c5364207a456081c1c08ffb09a246c439587af187612e428c88da8f5f2c7c2dd85bd2465134637492410e560454268882b0ff63cd43d78187246201a41da918e89a31be43748791222a1fac47f84d0a22b4904414911f248a45f431991150972146469251159a4a44541388fb91d5949164148eed16e61be43c88d9b248a20ac5255245965e2ccc5a985e124a9490639585d3163e17c42dd85bd24ba48ce1da826f22b21eec1cd4ffba456081c37483811ff62ac45348bf724662a2a7fdd241235a3f3c7fd52418dd2495c92286f90f2220a45b9911f0fd63bb49208a35146e10cc5998b530a2e496a920c6e924ae4904463853d12822fdc47152458ba6491492ec7eb146a) (q (ReplayFast.packedGroup 6 0xb240e9889111262c0c4408dd71bee07b2125c0210bc62abc1c08ab91582081c5658977125a26ec37684770dde08ac2da86f90546285c1bd871715e605b42fb8435150a14e43b3867503d612741258e930ac2391c5f88f110c8a063c73d879b0f461d5c68c476781ae197a21ac67503c607ac3398429086a10b458480551112224c459885f093a0b243ce87a30eae39ec0a88f6101e603c422f8c00893b1d6434e82a10f390dee05e85e3040e04541bd85390be2158483c849c86f700841518a17159a2a141bd89dd01820d143b38a1713ba2a14425c5d317f50dee15180bd0bc60e040108acd040e1bb4377837b06ca00fc08a90a30ff601949188413093e2b3a3b3cc4322311cb617b83838ce2152a1bdcacb158217d458f8b7d04f248745248aaf150a285c2e98df702362ae44bb892d13760dec87785470a9210b405980c307062a545b186f31b3610a45848c070c1e19945818ae30423084434e46f3933215aa332c7590f2637ac5714383870624521bdca17150a37dc55c8977125a26ec6f484290e463d0460380b306f619c42a3437b942e0d945428ab912ee24b484782f3085a0dec58181d70402084c518891502023aa46a942a3817a00841c08ab9040e1bbc1de8359054649ba310c0bb1211178e41680bd94be00861c08021017a420a2c0c27f04fa32fa05ec0210702081c05e8ab1156a1d5441885810bc62bcc39c87370c42201c3f583c9147e419c0ae87bd168247ea310c60120ee14f47e891b08bc70e041038021017a20c42c087eb20f228fa2c0c5f5163e2df446d814b23610a8e1c082070dda1bbc6539264817b20b452a4021817a008484941cb895e173a010c0bd040e00844ed82a303962bcc39c85f7106200ec8b5815d1f1a2f5c3008a2f0b02317454945818a7a2e342e7872d1e911276851848f897245fa214c675121219ca1c1c53d0fa60ba408791530b7a02c2151c0bd105a297205ec0bd210a0e0c05e8a0f004227541038abd07021bb424786210e2e2bcc0b6849d154e2bf42148a7d0bc61e7412585811d260a8c93845e3817a081c24783810dda0e0c0108621141e275455e849d0e2e2a9c57e842914fa2bcc0b6875d0b03283c5538afd123a259c33a824b0ce607ac7498f352116391c5f88f110c8a063c73d8e4d131110a6553873915e60d1455e891d12ce26ac060857b0fd62904590815d1f1a20c43008bd714522d64075882119020a0c214449d95e605b4507891d12ce26ac38b85b50c92127453e859d1d8a034446e449d8cea19cc0f585e2817b0e0410386ef0dda11dc1c18021091e1c5c115849d0722352c85d85810a8602f228fc55d0de630ea05ec7670a3e1f9c02889d70ce62ecc1a281bb017a10740958437007a212c4574581872208ac3b3851f0b0217846ad451f8cca013c028879d0f362ecc5d682a109d6147c44c88be8de7391c825449d8702081c37786ed08ee0e0c247871704562bcc0b6849d0de61d9e3aa866516e619d43398ebb0f3a1e6c74f923717662eb40f181eb0542145402a8855083a22bc45b888d086e117c3b382168de71bcc10383810dda1bbc11583830042123c38b8af302da1274310824b0ce6237c29c8f351d26391c0c38bf11e22173c32287031e7646ba46fc71713b219d40f5834512de24944d98af302da2a048d7843512120dd442a8edb113e0e92379c20707021bb4377822b0706123c38b8af302da127423b86490de619963aa8b730cea19cc75d879b176607ac26386648de719242da89b3124a25bc12586750ce648340f58a810bc710d448480550bc637da24eca131c26260c47b849d141619d43ce8ddf175a09f445a8882893b23dc4c184770c921bcc502859d241a127493b46f38cea19cc3ce879b176610d413e866589d63aba310c5d30be22c7c39c8580891f00841c18381040e1bb408a81cb0c42123c83c90c8891f48346a587fb073e123c4108d5a8c43072c01083830ba617c42c0cd4b091e2fec6ad448f8fce275a0e5c1150702081c37686f30396123c03280670972498c9188523191a1ecc3dc90791a35123e1c082070dda0e0c01081150de6428c24792631061123e418920d0ff60e7c7dc8c970fd642e20e5c6f3022a00841c082070dda14f40e590a3097248c465185cf091e127c3d98585230202420e5c381040e1bb43798021106214f431085931e46172c0e58665091e1602379c02107060e0410386ef0ba617c42fa8b1f22c62df493f86f30fd627fc5fd89c4917b134c29884fd0e191bce091814b1e4e237a290c9ff068a27120a5c26f1d590086010814b2125071e15a8228829700841038383142a26dc4b983810dda071c4168aad0a422a4c37987170e6e2bcc0b6814b0b462a0c3f58a4702ba3f0451786730ecf19d448480f51a4d052e0e380210a421bcc57981c50bee1ce401d871715260e0410386ef0dda20b48408365007e052c0a4817d0fd615a45238673089a3e3421184a509f606c432246f3840e20b43f58a4720f20eb478a45218702081c37786ed038e20b41b2803f0a7a166445e8381040e1bb42cc853d00421bbc0e38365007e148464481c700421fec290c5f5163e2df4379916a80430e0410386ef0dda071c1c18521141e42144168aa7157a0d9408d8021093e168c24c859914fa422c546856b1a4203943b387170e6e2bcc0b681c51aa6) (ReplayFast.packedGroup 6 0x28d2373c2fb040e209437346f19d4a2902373c82723151b9610383c50dce46321e2c207078a1b948c643c5840e208c37842fb840e0bec87986eb078a315487c50f3a1e643e217dc2fb21f329043f58ac098ab490441290e918aa3c9e54a8a73150a2abc77ac45717e931563aa87eb171f28e45cc8a34878b081c1b086eb0f8a443c87685f50bee2c7c2cd800b1de90bee86490f3242643a41038f27104a0d8437583c50fd628e451a82fb14790f161708a9514e62a1422b856d21f2039400583c5171e12e462a5265a46248fa931c75514962e645275213840e1f1c89b4c55a16631527bbc2991eee484c184525f951e349c554524190464632879c2071046209c8c690f3247b48f452489e323c2286291ec7eb14bd484e05180dea41b0ba446b510f8f8a14f42e585c9012a443a8c6d1af1595461e15d8228a2ef252413688e9163145961c8874d158d333e334869303ee3a8425d9165218a333c03d51658f1e2f5a8b1c02f16a9454e3e2912ca26f1bac896c7df21d925968bc8964a24f10cc5395119801a236a879c7c721e543e618481d916a543b629e90ed0b0543ce1a782e1231a1c22876c57f012a3caa85cc33714293cae2e48f2b0ba142be0f9829ca14b207452e50938a9218860618620840f008440e820714b9421658f87f503ee1a4a182cf3507022e2418287faa1032e243fd8693052e0f1a83aca2b151e2cc44eb4fdd903a44027e0c1f521e53ece2f88766892f150486a84969f1b1fbc4724f7f87863c8a7abc7ef1465081e1038021103a3d267428a329e87151417a4e858fde296268cc3fb0ff52c8604090f88e831f342dfc3f31029081e59082070dde1cc433490030d262e2c4a687130e8216fc71f829703f12ca671f85cb052e05fc03447419642081c3778021103a19a43988b9d20061a4c5c5894d0e1e1e04039874b1652468452b89e5168a286a103c021040e400c39886691c9a20743498b1f03ea38fc1e3817f1a32172a103c0211036008440e8021040e1dfc3c087410a8201e40394d198a8224f2653c81106651d0601082070e82172c2e488090e0a1bfc3df87fb015a01e476b4b4ba42630ea3a0c021040e1d0440480210efe1e040399147120b1c1465347418be2174c1038b4b1466241486d8740920b008440488110bee241473a8b28920b1eec382912712092d2e103802110121e043bf8b211d0a1bb212aca1f13fa2fec4e14207804220740108d1916421bb410387b90f6a150440a894504aa246c21ad23f09721c3212ac4770456095486d89450f722d2c38b843515e52d2e85b8b4a9a8b133491e4255928a1ee41f98b4b0e2e2bcc0b6854108ee08ac37c87fd0b6a238452d8a5514ae252c4c7890304a910d60b686f90ffa16d45e58a5b14aa295c4a5898f149a294c21a8a0096971fec387828d04e525163dc8b1f0b7e254212aca4d086a294a103c0211a322c84376822b169625146a282070b96172425c923f15e6056c48d420780422c7c2fa85f70fea1fe40f881151e860204298847500f20b941878309019609541034f4383e23d0c40a87b30f6e46946a3800d20e93d0e8b283f69a8b1f2c8a98d45182e00bc17280a71a7e172c2e88701163e1fe40f89164928b008468c8b210dda11dc51990db1e8625143d98e73097612e47a485cb230e28045e586f90ffa16d45268a5b1bd2294c52a8a571296263c03984350e2e352a7a4d0db0ba61d065008bcb14aa295c4a5898f14361d045264945a1b62f2c5198815128a0fdc7a48d86928b0f245e5829f14aa295c4a5898f143629345298a01149e3ec418e8de91b3625127a4c5d314aa295c4a5898f143629345008741949e44dc5b187409e871f2c8a98d4501ca3cee1e48f15863a286a5a5c0211a322c8437687cd102a0fcc1fa8f1505c23c9c2e585c904922d2c46d4f27963e1fe4791c1f123393c563e6881507ea0fcc78a8af100e53c563e6881507ea0fcc2e98073097601f42e880a7014229345008bfb138e00fc1aa8fdc9d8b01f45f64d198a7217c468c85ca973b1dfc5ce4eaf8a0e3d0a754c5d109ae172a742d153195e2fb2726c1f31bc9381e23290a49bd7381c5208a450e9a290a5ebc66917ad352e8cf807a9a8f12ec4a84d31834a06bc0a440b981721c9433a827d0f3934860608f40998f0d648964741885a1d0419d82f306f2331a68dc78b102934668c38c8899af0b4c20d4ca7a30e1742644d0af0ecd310e3e58d7c9863135c2e84c1b97e23cd40d590b08ecf1d9c5f84c018cd242dc5ebc70f1bfa1a4a590c81900412bde25d925e959f1f2c6a2494596c603dc42d47218e422512530cb390d3d26663e68f7e91bf1fbc8bb48bf94fa29d45cc8a6091333a146184767a1623cd22f1c7b902ca335c756438180c643b21bdc7b706150a8e0068d248497040c01742078b5a129205ec8131f661742010c20700422b2c1c08ab915821bbc11586ed0bc62abc1258ac705462a1429c85f1017a0dec3b38797084615847238f1115ee173a3b3c5390b46156c21190bc86f7008405e8a170702081c377822b1582178c557824b05462a142f88539159a1bb408a87fb187615841cf85a30166490488c40bd80420e0410386ef04562b042f18aaf017a092c1518a850be22ae41de835918350a8e5658ac70e9a2ae438c8977125a26ec635849d217a1e74582842d04fa))) (q (ReplayFast.packedGroup 6 0x45622d4d1c70fce45b2105c8270415137e33487330972328c86a8c8c88e307d4846420b9046205c6bf8e530cda1f5c882820b076635fc17184710a82059475687bf23ba0a2c3ee830888e31f5c882820b076635fc72982e308e2137c2d4816302ba33fc9178d5500f60ffa2e2c391100d16a617191dd0736019c031922f2409137e171834f0f8e25947cd44718fae44141d982e306c2423418581f1163e4a748ee8c9d09b2037c26f84711ace1722238c7d7220a058c86285c50b5211c26bfc823102e1f5c882820b1e961ee447ac2e3076635fc0a5885d006201ec03c802f11e935fe58f8c9d0e6e35fa7a5ce530fae441410582e322c60ecc7a58f7b06120d8c3ee80df0f7e2e4c2a090c500f20ffa7a5c2e322c644a40fd82991e962172894c3b305c60d840f8830b163e498464e80df0e6e35fc5c990c522520ffa8b1c7c71cc200c48b1473d8e7a348a94ec3b100d205748ee51558a322452836d0a7137d394e3eb910520da082a651c6690e6612e48da8ca322aa17440b28e52a4330b8c1d88f99061607dc06a8068a0db0b8c1d9881712824a7494f87f50bea17dc58f921919fe3e642a081651d5a1f845c9826b20da1a5294fc3b325174a2c64e529d92820ecc171834f06124864945cb8902ba480a4a0c6690e6248641c3c693022a1a3a105c817070e2a5410587d7220a208c91386690e6225043fc9281963e09bc8ac8f4b24c7170c1cc49419c7e25047dc4387870e295a912cee108c132d64d48bed1eaa3e5465a438784161f5c1c39104817b351c25d871521aa02f21c3ca531046205c52f87e70c1a29641c386df97ee292a1c3c7310cd2205c36f8e0b0d1a10fc1c38fb92449454e77c82749e5f116c34d420b940229545268823102e295c5278a5f14a6240c4a5898f14b637cc3068f2f13ca3ccc4038c670e4a3994306856908ba2c248a9820b15c5454e0cc8d269e5f293c52b882314b6294c40b8a5f1be6183493187d7220a1f9c4038a590792454c4e38c5d14361f1c173835710ba419c797832d163e12e494551fd8bc21b9e0dd86548b531bac01f83690b5247f43734941897214644a047f38fe62b8a8a9c6eb2502454a94dc0bf0a914a663368e609ea301ec17581651ea14a5e1f783f122314a561f783f100e54a4e31082f2a4831ed42e7518b903a4902801c7311716462c8018692a5232c7c2e5528f84c2097415782289b1707c4130825d059608a22ddc5bb163e1fd46c5528d9ebe4322945c05b0b9d4a261aa9014a50f2ae43988ac6a50b056c0c652838e62382c6fe870ea50316a401f86eb1b1219140d881a71a6949fe3a686b0a4f7003447152799bee10a293bc4df0a6148ce16981f31361480621f8068a3fb2f9c2565105a392291c920881d22093db66cd919f1eda2c228cfc7251e0d100e29c8402934b1f3c4d2517382c2467a832cbed20c90c1684283048cc70bac3314fed8be245ca6aec7cf1fd90eee1dd8d5ca3db1ce491951658f224592808c2e9202138361748e0ca0c30c7407b80f520c1100e201855a9aff35fc034519f973a467a832c9a920c91b9617486e4969717c45a546638f76198a8eec2e323f9439e03f90e6a2e745cc61d4de78fa6379a7f6cbed1fd935760318d5ca327464c6c9466180ce19828a0c559228144a60d99128a1831ee48604f318c623cc26bcc2231af144e63de9138a08f14dc823511585a644528b2c69722c944868f688c6a1b31f448ee504d8f72480281dc15d2241402e3e5900aa0231f348084f9d8a763e72767c7b31d9d35f629b8d7c9b3b199c6ce40118f9600427fec565207536ee3e98dba9d6714e47594e038f92380a706c7d31c192d863e78b609c770d0c71d4c3b8be230ea7b1c34921b118ae3e98ffc864b1f4419244c58c56413220fc4c5083d06860d08f629f170a6c7c552719612301c5718211160526c61b289b0a2df301c6fc8b030c1e45ba937ce9f0871382e3988e0aa483472452e42118eb2084291ec49d1bf512ce3ab8ae2884310842b4860b09651d8e3b19213842a1a72624c6690e621a34624868ea39345dc8c6c827231d462e334873117161a3a8bbc817121d454e1b485a90fca1ecc3da91530e621a34347843f03e62c7c594515386d216a43f287c70f6600fc41386e70bea2c7c3fa88bd22ee12b45f98712a26f2ac45538abd15761ac4535512d806200bc19746e78b521f943da85c909a61b9a78ec44d1e3936d654889d9211236d2887d1c9145143a679387fb02fe0f1a793c4d90e9133f65298a590d62292a5bcc7c516f1248e55a8a1313b2248c4fb43c5878a2ae263ecab318fa27d2667c4d90d1931268858b8fa36a37f438947d996422052378c5cb18921742373cbf3094613fc23a40df814205f406f42fb912a0502103c20705f614e42f887df0aba2fc42ad817d022a2bcc8a042fb840e205c17d46d9941a1c6450842fb840e209410382fb0dbe454c36c46e5821e3e6a36cc6d90dc21b7c372918d0de243f43aa8ea5171d1b9636c90030fb243243988cce85f7081c41282070dca1f1489b82fa878b285c4fd892313b90bee37382fb040e0f14378882724791b9e1038825040e1b9c37587c7225a1b92629ca1714e62a144ee88bf886633f2372d0e9040e1b9c37586e521f23c9c3aa88bf221e3154219851d18a643da887ca6721e72e645444c558fd6) (q (ReplayFast.packedGroup 6 0x33f2193c3ff0739038e10588fd0cce19ac3dd87b9071a1f0c41283270d6614140198fad0c8a05942be857320b602c43f2839f0602061c19a80e306d231f452f4327841623f433587bb0f720e341c780830a1201f40b288cf073a174c19383fe871f41cc02b838f0d7d41ce8398fad0d7e01ec15a8bbaa0e747dc15cc2b92409359e03f807905d60e7265bc5691441317e28285090d7523f610587c311fa0e3462f853d104a359a62fc20b0f8623f465b807918bd3d4e8998a7e9bdf15a45484c5f84161f0c3df88fd071a317c41286450fbe259262fc7c318bd0e768a9839c996f0e3410587c30106473428285090d761b5486a8ced04490e36412838c97cf2a5450b8a31133a2772491d14515091cbe137872f0e1d2456537874f14d922fe6f78ab8871b208c1c6448b82ca2f9c463438d922a0e343dc820b00fa05942e884ff0a06199c46385d30cd61eec041808109161f0c41383ff064e1b5436986a70fc23adc080c32f0202248c45f9072864f1afc1939221016130c638c89f697cf30c465b46bd935a015c5a386bc922b082c5f386d3071a199c335891511c617d465b4be784160e34333866b122a17d45f38531196e00b401984a711c50e36245838d04150e3e15f878c871b1f0c47e91e5071a1ef4862802f006201e441383ff0fc20cba1c6c7c311fa1efc676838f0b9617dc8d4838d104e3d7c03c8f5291fb150447e448b9046122a8f2c7c3229700c401986c0a2672aa4561927f15652456463820b0f7219ac333926111c61b548f9448b84162454899853d0f8617d47dc914b08d6122c6759128a29717d429e87c3229619ac65b9128a2971f0c39986631a7d44ce29e88c70f8644a248ac91522661eec03e8165118e3be458f5133a266082c39987c323c944ce8f8891498bf00cc62f50078d821aec15e878c9ed31f0c36a821f0d81317e8038974922b317c1058915229619ac93085f5226614c465b88e300663da2930c20b0cd61ee446385c92236238c01984d31ed1245662f820b0daa24548a587b90cd647cc2fa91330a6232dc019802d094d47ce46385c9223600cc01684d3094d452e10587c323e62c7c8a587bf0cc61cce2fa8fb9163e17dc579826f0e6547ce10587c3118e2d0c8d4510d962a28c25a1cb430f7a419c39b84b90ff647cc2e64b438f7e3f445a187390ff5245662f820b221a19ac4718cb70bea231a471c085122a003c57d88db1b9e238a886c20b0daa1f0c8868b1f22961efc1759260a4ff2fd4536510d918e44324d6c6c1135a1aea886c6d50f86498262fc20b0f86199c62f853d0f7e43d6175912898bf082c36486670f86317c88690f4a3e3231c03e510d8106199c66791f12219498e28184ff0d7547c658f914b22b60892886c8c7006143d635e85070d81333e33384df21aa231c2e585c902ba12ec87a918498bf082c36486670f86333c8868c5f128247c262fc6c90cce1f0c62f91e5963e452c33187be98bf317c0ae8b8923ca1a328f8c7311c1647c43fc894d24c61c4a886c66709be47c462f816302ba44345c490c522361a328f8c7311c7e47c43464ccf84161b243e18ccf04161b2433385f5163e11148b14ccf8cce49fa62fc5cd18be1354667527f918e498623680310d81487e2818bc0a42b0a3c7564d7f8f8e35fa902c07b17770bac5dd51ff8f6a3e4c2e551c9918e01ea39ac66904de1cd43894c7d8fce31f45085185a2c61a3426c80688417209410551638d220a64346420b902e082a5c6c53d172e3e1c1c78b8c8417209c105514d924225ac4d7885a923324644b189a710b544a601991fea11b0ce46404d518f8a165c6a842d185a2087412f420b9046082a82dd21f07353e5612585828dcb1b9489644498a7a15fc2c180950891136e25584a909b614c25bcc36916f1299e5528aab14ce303c5544f4b93523faa6bfc3571aa10f161e28a848417082c8e44d299a522a025d2c2e707d22e9245fd0830fce284453688bf13ad33fe3e28d0e943b28ac5138a29144a28b493f8a1c99fb296c67e8a548db31b645094ca3944e28ac38c8a2c98a72b0455c8aaf159629cc93f8ac6926707cc34a420b841623768488a5e8b3711146de44df8bee2c7c5c48b1a889302442e8420b841614f447a820b0a7a137c53e8a81150a1d542cd844913d223745a28adb143d248e6298ab889bf137c1058ca31246237629e87bb11ba05947298b8d073624cc2f148dd8f761f140078d0f0062236448a88dd00fa00bc03d8079125e1f8c19791849247166c3e2853d0f7e248c1e282eb1f2a236446e892f1689166e3e2859b0a7a343c08181651ca6160c5c689331d59328e1058ca30893082c67f84df0f8a14f46bf87bb0892165c68781651ca63ab42f1839704e218cc1ff4e538ff23ee425c85188893082c26f8d7f0f8a14f402184491ca61f8c6878165171a14cc2378f4b0b0a15fc75681b104e22fb2729c7bb19fe14f47298165171a14cc7a58ead0bc60e5c4a488e90c66416c12b4f4b8ff23ee43fb92309ca71f14687803100f61f7c7f54d7f99fe1f1429e87bf12ca1f7c3f1859700864a3c4a481ff00c61ce48ac92671ebe12ec90a825e99ff1f141738357225a13e40b2810f07d62e3402b832e99470da42cd87c50a7a1f943758d0f020605942c28b8d08dd259629e914c89bf137c33487311f724a043fd4733a4c6) (ReplayFast.packedGroup 6 0x2e4a467c74d160a1e7413e8cbc8fb318d404987a9097e445a3d4c539087a13645a585ce8c5707dc6f2438b81de0cfc76f8c3284d314e42e58e471e6904f628e82811eea1a746ef869b0542301c22a8858812709a4049838b040e04f429c85f1237218aa134c38b027a09a43b3c5f10e72318a315c5390be23ecc88e84431652382a312ce5d1cf10e2e40e838a899332d43e68f548717024c30086311496295c5fb8a4e870b202c40788130be218dc29c8f51119e191c3df90671a0e1cdc38884c90b9d04f640d85f10279055e0fb8970827b206431580930a72055c2e480950b9604f43e58589014e06a4762413d903a205c049813d0c4a108c843413d82ae18ac29c85cb0b92024c463815d02c6191c1c5813d101a0e143df87fb171219b209ec3951f7212d409e438b87162c943fd462b810614e40ab85c91962172c79c80a100f5055e40c81568c4b14e479a855b0b62033449e44f78c6a0574608413d80ea04f47f8429b9dae34646b941578c62024c7ee413da19e49ea049c093027a0a6c31881570be2411433587c90a722bc42e58c1b03561a1435e4157827a024c318829b0a72055a14dc7790cd618c40808af71616357209ec093053604f427b87c90c6217c433385390f7e17242e59195015a1d9c01991d089ef1f2433385390f7e18c487a413d8536024c09e85f1159e1f2433385390f7e18c42e58625035602b403e8d5c827b17c409e438f8c621f2423587d90c5644b214dc5f10f92024c31885390b960a6c2e48e290ece06a47c8803317010a6e049829b0c621f2429c838f0f06122c894438f8c6204045858fad0be247c214dc5f1012618c43e485390b92172c714813d05361aac8e88c88853718c41c7413d8a7218c43e488c72251024e09e85f101260a6c27b90450ef219ac3e4853915e2306c23686850d7513de0498539163a1de433587c912da49844ba868501463cd209ec093053614e409e8157a23a41142f88c1a827b024c3bc866b0f9218d427b813d11c61de4335846d06060ad43d4870e827b18d431b80930cd61de427b881708da1f248ab89ac8127206c4888667027a024c14d87c9102e14e42f8881d0b92055c9318cb09223206c2f8829b0126205c29c85c91c52482429c85c91c52172c40c881d1f6643a40408067097d23866ca82f491333a0c83f413d8be204f434287c90a72199c3df80930536172c05686a380f21d9a342c6850229055e29c85cb24121d9c0ab90808c4b14e42e4808300fe32c43b3413d903217c440d813c871f1f2460d8814827b205c29c80930b9238a490485cb05361f2461d8f39103a306c2d880a1027a05f4874881500ce1a8c44c8ce0812720640499261071d100e3c29182871f024c20186370c6a0e3a201c8170c4a0a6c7f685b100f620740668f390846296c52a879714b1024e2f888170c4a1f2431a8637053614e42018cd9001a203c27b87bb0126482479a88e122fe419469b84bf073e13643fd44038c4a0a6c40b89110cce024c201807b19363cd2488c7c90a721efc32380a3015a2d2214dc7c9053619ac3bc8f5109ee2bdc82283f100b113de3e486350c6e016214dc8190be213dc14d85390b92172c46387c90c8e327c3519249102a136483544f78f9214e427b86670f7e17be175864689ef0a6c27b8ef1022913de14d88170dee08ac31287c90c6e18d4300853909ee336465a9119001a3bac93d800f11ca2324452851d18d631fc38c85d3241238c46a287a31cba0cec0f58d17160d13de40b86250a7217c403d81651692326c2ad43c594b6294c5a68a4a85371f2429c829b228a447414d87c90c6a18dc6ec846d135a199c2f7851907890a6e3e4920b020224447a58773102a0fc47d691f11f5a14e47d4807d02ca174427b84ff0d7e089416a87b1053648527a5c7c923b2206c7a5491182021f24189899907da0b9c3c189111969476629c91458cce47643df4f4ba416040440b85390be230ec2e58f39118e482440e85b102c604f409d807d223238c47a588e5228a003a678c1c119e149863e4866711c5488610f9030a41730ec40b86250b6217c431a86370a72158406683c4a40b2aa48f9cc7f14d947965348c7f15493cae79584bf0de2019460148e38c6a18dc47151d985d6452a2f7c5ef088d460e2369153843e1afa8a2cec111b144ce1718eff075e0a2c1cd47d98f061f62896d24918093a0e90d879b140229547608e8313dd403e1108fea9f8f0b8489648999f8e1e0c356900f113141ce23a84da9eb3016c1994d638c6a18dc40991d9043a0ca419582e91ac53ade006802c93732c841fb8057137137b613682cb05812316066855e90d721ac4624dbd86c2492a049c093022931f67908398969314e48c18f3495d70b945a448fd8efa3d62471c46d13591f7e3e18aea8f1b00cc018807b22961afc335878c8d67087c6de43c580f60e3e4078fac871b205c071410187de380a071c20b071a23f433580e302c606cc6b340e39046209c10588fd0cce0e3407186d30d4e2094471838f020218bc9058e0c8203082c47e866701c61b4c41288e3071e0e346b488cf11fa1eec105866b0da6199c47185d30daa1a9c75b87c30fc204021c7c20b01c61b4c47e8667104a238c0b2866b0f760e341938d6920b60ecc10586d311fa199c47186a50daa19ac3dc87c30fbe161408183c51bda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88c1b58277052738bc8cd4277839e061468c41d58c6a1f248628785018e075434286cd0cce42043df806500c609dc16f82c104460bb40568c1083ab18d48628785018e1bdc0ea821f00f61fec68184bf0b9e056c1e382cb167d075637b821f0f0a1c5c0ea82c1051e09da0eac2c30789031e40780c683a31bf420f8672818f0fbc3188177018e44020bbcb1f0b7a16e2063c0c707de18d4318807b177611b415a86be818f202c1f78d7700b618c431a86010b6a43140e881151f76019c26184e70b8e11b403d905705d623a415a905b073e1efc8808667206607fc0638a71158a2b2455b8c0f1505031e17580c70666039452c8a5b149a15ac5318c0f1515031e04c91bf15a6046c1bf81d5016602c407280c70a8a15ac83740c782ee031c43585e483ab075414982f51b86280a1c2ca6714f10dfe5698249016602c4072856b14ea298c5978a8a85270bd436c42498a92075617a8a0483a30fbc3fb807b02ca2c5a0bfc07f01061f24822866b0d79059e1aa803f05a1016e40c805a8127260c75c897e80b7206c1498093070a10f402d81d102ce14e42f891b902fd074602d8093070a10f4149863702ce05fe06980930be2207491f800b1f3a07449428af280b7016c0b38093070a10f422084230526205c29c85f10b9620748dc91211f3a322405680a102b6092458e8e8b15e61e0424d917302fe1ecc2df405b852618d40b38637001a1e041c28093102e17c440e8f9d076e016c52e84410be2108c5698c1b0e2e1fec08a839f02fe280424d8e9a80b7205c40e8a5d02ce1a8c31a8637001a0fcc17487cd102e18c414983850f020edc04984410be23e7440e8f51053e180421186f908ee14e41bf8d9506e64034196820101ca016c2e787010ff60e7c52b92370d3a28cc52a867703aa28040f483a3137d07566ca8013223e19cc33b8a0103d226fc0ea89f686ff024c1c284410526059c31a8637001a1e041db86310be23e7435183f305d21f34189881d1ea20a7c3008099087a108c37c84770a72150c11587d922d2358c10e80e50b9e0cd46f6870100d21fec0b6839f14ae28cc52a92370026447c3398677050a28040f1837f0d3a085c4448b09106e1c8c7978a9086ff0a1400982f50932296c0eac2850e461d5c6038851111e216442481d5007a04a4711819106fd12664ec80c70e4636b20bfc36d14ba2b4c60d87170ff60e7c7d3928f02fe28021dbc0930a721f243358b1d01463a2c24484990d75059e03c816682ff0bcc52a81e913c9059e29c83b70be220742e58385012610f422084230526059c0bf87fb0e2e306e3398a5482cf01a43b38166870b17c41c246a38f9a3982295c081097630121c2c385052614e457885c90b9612e460d8381195230cc351829302c614ac1ef8072986701fc7a8816698370e145a480928fb30fcc80d4705a36635ec4e043858c6e18d431882930126205c29c85f118763ce42d1838522fe12e43ec870507022bcc91f4705903a1c143349081030e38fa382cd7509a62074300896d23361f3440e91430f7e1c1438087fb030e3c841e38813001a08746f647d9a2862c7216ecd1508350a4e0498c1b0fb20b7414985f1195201e47d947d98fb2024c60dc2dd103a11042118e8521c109660f9825896971b2c33391628fb317c4049853905261f624aac36512a92d2629c87d9a15609a216ec2dd052614e42f8911a89ef0fbc8be42dd85260b74277c5390be232742e48ca909b2492216ec5f10a720a4c2e5815d118e024c88d87d8852713bc2f8829309ee0b7257bc667193d13de049844119520ede31b8635103a01ec03942dd8a720a4c04984411e6a385c2d18e470b9e18d416e84bf0e8a13da16ec2931026024c2208f350a72385c2d18e470c6e18d416e800d0c8e0e7216ec81d14b629640498293102611041db82ad056a18c429c8f351c2e168c7238637101e202c359881d0166180440b8c1b05d6027c82d8333073e2b4c1b68af716922d2c16e82f518ba27f257bc4411e6a02cc29c8e170b462bda60dc5390526024c70b85a308823cd472385cf095e18dc407880b0d66204c1db8263103a3c843fd87170dfa2d2e3a68a569693275483689c295ef2b4c371825904be076401a8a1b05ee281c4e080ef024d0ede5dd83b68d671b2c3338d9d0d663ef24b8c1b91cf50a4e14984ef902e4292149c80f0525107e277841e876f14e42ad8f350b46391c63e42938be218dc31a83b7052600347c68e508527024c149807b05ca32a4069843d2096056c034883fa47e002c7d0429b899a131c3294293876e024c29c829b1f3a25c4211843d2282412c2ae80ad02b6126424d80690c62016c40b881d05261f341f9832d21ce0dca149cfcb06da41a48378a550ce61c5c65187fb073e0a4c14b828d10263b541608261040220fc4df49718c6a14e479a917f097e136427bc81d1a061fea14dc3b70c6e13dc14d904a89ef18d404984f7076e14e479a84bf22fd25b63778041094d13de032843d0fb10ede31b86350c6218040498539076e00347f891190992003c47287191ae213dc7d28c5d1e6d13de21186370c6a003404985390fb2019427b47d98a72156c7878f34876f1f641f78093103a32743fd880b073e3ee41da83b7087a484479c82eb1f3a2eec0599179056a0ccc7e582f51401244636b82588fb30fbc3ec88e398ca) (q (ReplayFast.packedGroup 6 0x1e74116827d05922c1c4498e65110207b20e8ceb1170e26ac55d8ab1141e12640e844e780fe020c3c086690e622c3c8d28d4b218a4a4209fc03f137104ee02d8815091a1edc2698bf3097211d40058435094616b409d813f061510862168420883f0b8c1d9841e8937183c4218ae3115e49bc2a3864b0502375a15cc3ef018e0ae41f78f510106126a24cc9ab15762ac461b8498893720543da848b00f5126655d8aa71562283c307860b0f12399442d448d902a1ecc3da8e72886b134c816441fa39213dc58f437d967215aa0bfc565053e020c06387fd0d2e1f2470181010f0a206440e82bb056e0dfc1be8a5514a6263c4a589031466296c6cd841f089a11b42b4860f0c1601c457188d30fde1dac52c866b02fe1c3c7af86d70e2e05b44f2879d058e2c2220fc3031d090f162a083c488071c9433a43c58cd61c3c1d0cf5f0fea434a1bfc81d078d0df63338fc483c331fc2a38ee1053615242b5856918ba388432a80f708ba05bc4c681e10422369a0f0c0f508ba116c07b8ae71b3607843ac869c818f031c31b863505db207403941df804e03e2063c817103a031a0edc56908b62d8c2b581e105d9031e40c80c71ea218c402d83a1220a18d430083c703be1ecc3dd866908ea01ec04c911f06fa0fcc5298a4f1466295c52a85690ad62fdc22e845b01ca292c19687d9066a279437781db083e28020edcd9b1206252c73281db10e10df63008631223e0a7c5298a4f1296240c52d8a1b14ae29542b4856b08ba0f120efc3c7018e3d4431883a1220a0a7c300911f06fa0c4c1f98403086a294c527894b1206295c50085690ad61174072848d06fe076c57180f9132a2fec64081df1bad076e2b580e51cca15a422e8bf71206252c14f819301da393c4e3928913ca3754584916f108e076c704448d866a40546ca44798e62382c3428692886b031c7a88a3286fb18040638f510c62441488f87810df20a7c3fe85b508f212340158a53149e240c52d8a1b14ae15ac62e80f501ee117422d899516720df480185bb14aa10d46cd8af302da07821becae31436240c5698a0120c239941be898d03ae393c49a448d8c0218c42b48a4e88f3251c5208a39143215a42b5845d01ee1fca20fc34d0b5a01044de44038b761f343c084351cc2246a1d0c81914ba0f1c52d8631149e031c2dd866b0f921e047a8829f0c022e1c2b585691d6211341818e4b1d6a431415a8f5f0e1e1c540b680630e621fdc2e381fb0f7e25d48c980a305ca294c0c681b50cae28cc50d89e5140203dc1d08e7a878f016c52643c59b3607842f08c730a91031e40e80c6876f0d64167821f1221031e40c8817018d0dfe04c807a85db317407b80f515c6219c45480c50a960a6c21c42678ad603d407b8c5d1d6215a45718cc510ce2d7406284611dc2152a0f0c45b01ee03d493889950e4a078433a40c794b2031c1338f5685971fbc51e426787de238a063c0c714b509267b88652818f18c412480c7238a2a3a063c249018e016c1338601170e15a488f8a590c0215ac0728277160a117422d87ef04022ce450c87cd07e6483419942778fde2902133d0fb146d092652c8631149e031c3008249223e0fbc5c385690ad607560728a57160a117422d82011672075450d424980b6180488f83ef0c62242c53a8a7d0e9a2c1464c845d1e5e08042b580e51672287c0eac7cd1675074663581e30e323d1461b87890f2e0dd475885690ad618844b08e651212301c079888f117237ec133875103a1031e0ea87850f92031c31886370c6a180412486cb1b3a199c111821f135a0dac862807b0d661efc2468489014602a40a3919a84934394300878504923374508424994b2092436b821f0d7e11342b491c48493295463587ef1845075612481d514b90926862807b05d62bda0eaca5b0c0218c488f8785018e09240ea827714b10a4e36b915284ef016c300863104ee17841f78785052601ec04c8bbb056a1afc22682cb0ad241ba165c56905950a4e02d86010c6209dc86286d7052641bc2b5854b01ca02cc8f5816505d602c2149c6d700b6180431882770a8a47e403d816520b60e7c4708a0083ab2a240ea86d7043e15a422686be84ef11dc485895314ea29fc5028a7b0f2e351463581e31dc210dc03d8c6d114d092602d86010c62447c1f7878522c2092403d809917760ad435f844d04ee0a4c32a82ed0ad22a3a176c5490ad205bc165c957140e2a2c4848c6a8527257c5548aa51416424c63542778ad229d2124c0c70f920fbc02d916123f2180488f90c50dae365469481d50caa0a6c03d8c9f04920594353900d20b60e7c8f7424980b64314318860100f602640b2905b073e092413b816f127e28344ef8c6b085a23b213bc24905e602cc05880e50ad6255c3108a8a83ab2aa45528a0b1d8227ba063c6310c02031c0ea88df2139075602d86310c0207542e982770c6a18c402d8b1f0bee17d478482930cce100c2cd429380b618c431b86670e8e1e142d586010d0a1b343498045129a0a4440982c104460dac1494277a2c20e1488f86531b6e09dc1bf82ed05950dfe53784791bdd0bb638c91e485970b7c63f82cb14050b7e5378b3315690b2e8f28e45212619d213bd2071501075613b881303a909de3c286350c621f2413b8667045d09de3188635080618dc3c2805b0c0201142d5846d0d7e) (ReplayFast.packedGroup 6 0x409c1998eb7001e3bd4602843512b10e26022813b017202f40a1874b05463bac34e820120222bea151c0c70276016403a8209834a1ee448241a58d4601e20a1c0c70276016410387cd1032016c40a856707ea11d4006807502860824775800d05463adc46d84351dea49ea0a1cc050f721c544a88e1e80b31f3482287790cd60fd402c40b9808a031c05e805b0276050c3bc82070172207433487311c1631243468423087e01cc52685470ba63bdc59440b9903a011440c81430ef202f41bf82b10e96286c5c38a53027e28cc4c78a5b14ae295413b8c711e5e1a7410a8b391b3602e45714143817a011409d80c7092e0dfc0a1820708ea0694104c6692505069640e8a1b00b601140638819017a081c40e813b07ee3c3426483c914a6296c52b8a551dea292c8a4842113c9050e05e8045027619ac0a1873125061a145eb4143808a0dfc0638497103a04ec05e83f71e1a132425c81a5182e0f2450d866b0f92063c40e8a5314aa082418d814317a508265698fcb0712002c8a387bd128a42fa0a1c98f1206252c18d831d1662080407a89c70d8a11342368491092a15a436b81430c162794059820504123dac2a544c9a16625142e84497808a031c40e80bd00b604ec82288150f661ed43db8073031e01e48dc809902c2174c2fb87f91ebe37f456a8baf149a15242a380b301620c3c07280ff0ada240412a8a53083a0c7c9298ae714ad02f6022813b018e125c2cd80bd1fe20fc4264459b8efe166a264c5bb1f0e20547f8814b00f21c1c5dd44978b760c4c1f682e71f0e217483384c9163e12e40b185cc82971ccc5a140bd808a16e43bf874b018e04ec05e83750df21ff42da82b102960fc42df80748297031c09d80bd06ea1be43fe85b50296125c2dfceeb1eaa003413b813f11921a7410a87f2829701d47e780791fa2394c0a545bb8f6a1edc7e8880d10b916e606385b9008a04ec40e80730b3712ec86a90d71fa21fd41378710892f01e44638e530bc61cca05ec7c9208a1de433583f1017a01621b5ca210676281a16fca2d0676284a0f6c851180e20ec1b580f51dbd011640e82b7008a3d220abc5d3163e1fd40ab8546808b01140f6813b0f22031c4cc878b0a06125c5e042cb851609d20f6c1ed056f206452d41ed83da296213bc45d05bd07b6022805b03da471452682b1059609dc15b849b8e9a3aec5b18f2f160a34ec5c3813f042a2ce4571856b1102126c38c8c6b1eda233a0f6ca4f008a016c0f6866f175e166c52641ed808a016c5268961170e295c50d8a550e9a2c1410a81ec8b370ac44b08a57131e286c69d874d1e5e2c145b182151672166a2dcc16307e220543da8ea923fd011640e80448acf0fd486f44e79cf61e82022c0451e91124e3a98db088cf088481843a18e3a0b1c3ce436b90b22c0c07a890085bf182c2b442b78fde2862158c02b004e15b44ab41d1940641a42198a0c808b031c09d8045062626641f682e70f0613240b1839c808b031c3e4813b00b60ac41e483f103a2199c40880591f7a0adc16f804514b90b7e86a91f4808b0dac02285ab149e286c500899d24ae271c0728fdf1c5e42a406481ce857310bc2a342b78d9a333a0e8c2b107e204ec15b881914b6297452a82df10320ac41f881d105724a5452c83b305c631ac0ec8f7b06120dc4065807c85bf031c40c82b107e2074415c805b0276293452a8ad301260f2416f8a5915a631ac3cb807d0a82231c17581650ba6152405980b101ca0c744a1909313f90b7e1f8800d1c62490c76088e485731f2409d80c700b61b5c7d6805d08ce1ee42108bc083a30ac41f8881902760ae43a58783001a074215cc2b9103233f215dc0b31ef50ae640c805b0f92293415d82b90f7215044ba42bb95861bec16f42b980b604ec06388190562293415c85cb0ba6458415d8a5486db10bc42d42bb8866292a15cc16500fa0fc494b927b181e239215bc78300e50ac63e480c7102a1e0c09d807302c6359a0f0ca7f240e086c53d41d19dd649ec88c88e50d62003a09dc817103a297406380830572074440e87810e82078409d8acf07920aec15882b70f9614f403d83a1083e42d425c84930f9614f4063820714ae286c8a489e509ce2b4c18e80e516e20db42c144e7801648fc7e98b1e89271f2c02d846f21da16cc0818b7086db1664249825f04b60db40f88b1f247d04ee09d8499903a293a210cbf309a610d465d84a2883f1c0473843a18f02205415b83a1216d078606381d10f02380c15b83c500f5076e5258bf514a907565018bf51419074640e8a59057220747ab417f8e7e07cc034413f8c1e3c4a09dc0c702fe0744103813b103a139c7a4413b903204ec40e8a5a827715940bf837f03a2441406388191d622e1c103829f00fe020c2da81d50df21e0440e874114ae28cc529898f14aa286c77a8d9b16c6292c20f82ef02760f248a489e503b6183c42188bb03c20c7419a813f1f950786307856701ea1a7c2108ae683b73ac45c381db0bc2078220fca1b131e2e1c5008ad31eda2b8c8298c2683ab16e45c3829f15d2126480b41d1818e05fc40c837f053e16d47a883ef083e207452b8a53131e252c4818a5b14b207443a68d3b0cde2d8c64c8f2f03aa166e24d856a83a307444b0859b0b73207452c459b970e12663a68b0503da207452a41ed9d7631ac38c8c3703a6))) (q (ReplayFast.packedGroup 6 0x1b5c1dbcc6713e90a4e14f8aa9135e24845368db7240a10cc28b85e118a219ec3d18ddd04fa2c1a097c0450d2e122c31786330a7a18045638ab9155e2a147ff8c6b03b242f461b8423085a07842348293142e0ef41db89fb025e1fec58f82cd219104be55c8ac718d607645428aaf137625dc1fd9277025e27748fe88ed01321544864412f88d216644be835b094a04bc1884293986e0a7c38c89bb125a1e2476089fb0dae0b3c14989b10e9627743ce91fd160d122e300911f091643343f383ad14fe2aa45158ab3151e497c5ac8c5d01ee471c2468a1106b60b8c57a8bdf0c8a02cc274854b0a9210cc2f08266891b3ccc4908e65091a1c94584914d10f23852246cafd1e0e4532245c97714622b1c55c8aaf150a2a5485e8c6b0ad645b40ec80f50916285c77490c88917399448444218842112656180450fce2b2a210c421162a18041048421085218bc319848b085217c402290cd0fce2d6483c8aa9156604d438b8afd07b617c402290790e2e26bc4b583ad0aca150c34b85b50892275c0758ae3198a01c44608b5d112e12345b38ceb1e8d12365548a6d1b6e481432b87a31ba206ec16480530bc911262c88448885310a458a448b867e0cec86687e713ae47a450844298be2011486687e720f22aa45598a8f0e2e2bf409f87e7085211266598c3a88532d648e38aa912d6046c2d184d11b6e1892210c601008a2b1c55c8aaf078e107e319862f1ffe0a7c1fbc719008a26ec4bb892d0be21e5c33a84231d2630ec53985910a3a10c44ee865704361e8c0dd81b90ea209f442d43c7808a28c43cb842318763ce41e390ef067e03644ee43c7952a2abc51883c7142e036488143c78f2e3b8414d87191462150c3c48ec1078e086c3ce851d1a2e2ffa1e3c29b146226ec49682ab078e29cc2d1916c878f147472e8b070f450e3e022907a871318bc3e78469200d0dfe01a84868547011410390cd008a1fbc524420994b21f9c0228a5e840f433456341e1950a449c55c41dba1762b2a0e8c1f70d1d06963c0874080b341141f9805882771b347794137938a35044ff4135801a2392098c44f1a161e6a063c6672079011640d8044817b0cec7d88e651b3609dc09f885a808b205c02290a480b7199c36386ba808b02f4022853d018e016c09881351d5e04dc25d86691ce504de0638045017a04c409a80810f9604ec09b8be1201612d49244137818e011405e8131026a207409b844d14ae296464c82b6826f02043e5853d08d60e3c25a8be0826b14f490f89988263016c40e80bd008a1f2c0638135171a04c209aceaf16422b3a098c81d017a01143e580c7010214f409d813716e215fc07281310b323f2c0488bef1e760e72098c045018e02f402d813716e204ec09881a5026904de29e84ff178104c63e5846b0f06410202dc0bd008a031c40c805b026212ec2cd881d1e62113423281da826302f402287cb018e020429e813b040e04c409b81d109fe402c03e41d1a532301209bc131040e01143368cac826302f402280c7010204ec0988eaf17922b3a098c207017a020402287cb0a7a031c098813508ca3fec7a741358f96016c2d98448826302f402281310b32381a098c0c7017a01143e58819040e016c29e8a1d03c204d41e4820916e215fc07281370262495c0e883b305c60c2a104c05b018e20641c2853d089a13fc7a9841f0b9232642e98208826b02f402287cb018e206410386ed103a14f409d8acf0e96140c28391370d3a17245b8857f168a080458f8135026e04c43308feb113227d461889f083c329fc53e8a810e9a0782103c0bd008a04ec2358207201640a2103c045017a11ac5b880e5103a3b9c1e482071f963c52103c46b16e20696081807c817b031c09d80450a7a1f2c10383f707ea0a8c05e8d87163e0f1c1f381a5035e2dc423783890ba606ac2da87fd0aca063c40c844d04f20dfc8a38b1121810dfe7e5801314b6295c1bf8a530eae1d649298a33246e210c465861f0ca639ec6f48a00878f01143e580c70a7a04ec10383f707ce0f1a20fcabd17f22ac21fbc0c7008a14f43e5813b040e0fdc81f802f17010fde1518045159e1d2c40e844d06fd0e260838f6686ff1a6c52b42a3818e04ec02280bd034a206429e87cb040e016c822877907ce06bc6c38b710bea1fd42268469088a30040edc1db149908265378b2f1569076e52981db14b5058618989a4817b04ec02280c70f9602f429e82071e561bc45b881610065081e0069128834b1f2c29e8fd104de0ed47569128817b0114063853d09161f2c8944045817a01148824143a526151a05cc7592425011602280b9028619a43988b9c8287011405e80b9103a016c0a18a4d149e0ac4063813b034a20742748b8714a6263c15b8a5714aa28046cd919f1eda399410387b90a562bc404c85d30a8e2fec379842d0c1e49c2103c4bb0efe13a46a38b9d163e1c5c84c849d0852053457180f31ec106963bf881d0976123459090c3010206943dc841f15e2174438887f9216237f418741a589761dfc0408d470e2a1a8c58f8dfd22f642620a1c04501721dfc06380bd097612343358d471c3e1c5205cc499008a04ec05c8143103a19a40d280728287011405e80b90286204402280c7103204ec05c805906fe02f40a1820705460e2423a82090f9a0c4c09d80c700b62fb400689a92232) (q (ReplayFast.packedGroup 6 0x7fc3338031092301a45c48d2281ff018c0f98eef094e1adc35c928c806300c41b280c901fd123622c8365091749d45ef4459819633ba224c63f008a1912214d27709ba1fea210c1c519050fde022802087af087c167825e878f1754182c6030609015e041807f059e097c02b841a81ff03fc0e08d52871f0d1443f43898cce1b2c34643058a8e007c32984231e390b06171830b1f32036c14c806883a7074c150827d11d50a4e3d287fa84cf0864444888d106e01c430584590ad1098e3db87bb225508263bf877908dd081e2ab817d1c8e2bcc93241cb8be217e451d8607147905de3338b2a825f04bc22441578e2e428a097c045221a03ac2f885390b920824416812f02ae2aa455981cb0c1a2a3c0bb8e930846135464290a282ef20b429c85f10b922fc47148c3b1e721644050826901220ef43fd871724360e443e7817683972acc2f88209105a011486690790e2e072c210882d0851072e2f885390b9208244168e29187610a42c884ef04d1055e3f3812f81d617c4104882d008a25dc4dd8ac715722abc38c8c6b217a108c61d8f39016604bc227815708ee3a4c2d18a9513ba183c19f80ef08f6049c327821b0f461d4c119884482af01145638719089e17c45f88f39014230ec6358aaf0a7229cc28e821b0f4645943a9827d1582055c3e78591012205de019858882af2abc4dd8977152a48243078a1710b2319c46a412f808a2ae485e8423158e17c4104882d025e29cc74983c6825f0114563882d155e26ec49685430b6a04bc3a983f7078d04e61b28d5281d70e3c2248209105a04e40758209008a4434300820702ee0ef40ab90cd0fce34bc53689f5067a098c1c8919882af05dc1de8601040e01144bb8ac7155e2a1453981cb02ae00845608b450d3a126c4fd8201152a2dd4319862f059e3ffa0abc045150a0ef430086670d960e246b48a9523ee15a40ab916d089a1fec1ad86bb171203541bd41cb808a29cc56389bb05de1d2c8b287510ea62b043658e41152a055c13387fb02da2e220bbc1cb0c02081c02290cd0fce2d6488f83ad14fe24844b58aa9142229b419d82630722171455d83c907a60a4c7328a8f0c6618bc09a817720f21c5c3cd879d0b0239ea131c601008a199c36583891ad22a3c8fb8569089a1aec35f87b704022bd418d86450792417c1cb41cb8c02081c0228977158e2abc54290ef142e29cc182848b0f0e2b045a2869d0ec6126c4fd8201152a14f4319862f1ffe0b3c0e586530caa14545fd83d6839701142e990c907b641e416087171712098c0ae81cb0df9122e0228ac70c02199c36583891ad22a548fb8569089a1aec35f87b704020c6c1e487ef14920eb457a839720be19121c4c0450711107e09f8a9487af076c4c6837d818605c417a430594e62b1c4dd89770e9645943a8875315821b2c7208a95027e15a4429844d11461afc100831b0fde0f5a103c04508ee081c1de8305219a1f9c90285d325150c161de8477223e2b1c5578a8518fe147428b85d30bc2195c3fd871717121e6c3d191650ea21d4c560837d13ba0c1406a833d20a227ea1bec2c312ee24b408d81b90086216460382c713f61b34645430592ee076c4c6420788ee0c1486687e716b229fc4b58aa9142236dc90285170676195c2e985e103b6081c83c875b0e2e26348a687a304fe2082182c477223e24b44bb8ac7155e2a148778a1718fe147428b85d30bc2195c1828e7f0f360a0468b8717160e41e411590fc860b076c1558751131a21644108c810506301a0edc19503260c7209cc0eb03b604e2097c51d18fe1e6c32b8173025d081e28e879b219a1c5c83c41db808a17c429c90cd20f22e243a2815d1d1d04e60758601008a2abc09c804515822b1c5188763008a28c45638ac122ca2d144dd892d03b6081c539858d1d11081e63f851d1eea396432b828102e62c1a0edc0451462444454a8e890b4616a209cc045041203ac33381db02721f3c69f8663219104e60228ac70c0204e454a41db8be214e402283bd060a1fec6ec904b17121a2c7ed815d22fd04e60228aaf146225dc8778a17027229cc28e8e5d0cae04fc2b48c5d08a626343a98d171cfd04e633386cb08821a447468f38825f1c6c38e8dda81d70e3c1048045025e03ac0ed80450cfa0df402280210c02107c1c887e714fe24844b589af155228ac1038abb075a2d1414989f5151e18cc31780b90d3a171409a820107920f4c167848b14220d641718b930836097c5ef81391a29122e6ef919f1cca2c1c273441f808a2b044bb8a31158e2abc6298a8522ca2d1438c84770d36126c635821b0a2a127485e879d085a09f41648d1308bd0df602281db06fa420c1be83910be201143c386010fce24844d78a2b15762d144fa8293151e18cc3178135059e107c1de87fb0e2e486c210c67308463a4a20fc5f1008a1a7410090c907b641e41608717051e486c3d4874886fb18040228ac114622b1c55c8aaf083e45944dd892d152a0a4e34d845d08b60df434e412f905a0822075c209008a10840ed812f210604bc0228697091618bc31980eb0fce081c09a83db11c503ae09780450d2e122c31786330c021f9c53f8a2b040e04d450883ad07b605dc14987fb1552284419d829f135e25ac490871724ee2bf407589d719661232075cc81018203ac0f591fd1bf5123623485990946) (ReplayFast.packedGroup 6 0x52c0ae86a287cf1cdc5e6425b84b634921aec81d0fce3ffa16bc81d1ffe09d47aa8801001a2cc47f8882b0c6e003a011ce3104ea3d54006802d17da26a479b802306ca0e7c17982f503b202cc12b840f028109d640e8fff001a3df48de4023801a191c79b83651c6215d4468882d0cc620747ff802d1352008c41587eb11ae0e541cb903b0d222c7c13a80691c7e2bcc1f383f70dae04542999230804700344168eeb0cc6483c40e8fff0792008c30981db100e1f9c32a874b026a174c4158e3f001e236c1ae892e80470c4c40e8401079200342ba88d1105a3bac7ff87e7026a008c40386010c1a3fc429e91291fa21ecc3e7841510561e3a011c81d1ffe20b43f381350cc6483c18d8f3706ca00342ba88d100662324016802313521d2c3ff82ab05ae01c435988d30ad21a6403a87690d7e24bc366835d11b50b5e40e8fff001a00b44d487650eb601d416b90de8d670aac18d831d04563684662800301362dac17b821903b21a5c010825c8d230b4c14582568c8f3cdc1b2800d0aea234440e8fff0f76191c5ca869102ba4374351c73324e5191e331800d005a26a43238d250812096c12b83f70dae1b340ec927b16a6236a348cf3706ca00342ba88d10cc646f45ca814b87321ef43dd882b029603ac3998b410ff5052e3db87bd0f76052c3784575903a15d2342c52d0dd212aa33ec6d10ed9096e006802d1352097c12d833506b20d940ec8e3119023cda336c045060626843f681348cc7209c039463f8a52358231ac5f90ab915d63f48ffe895316742fc8e1686bb1f5c3fe87b3001a1fac3f488d711a2105431f87cf00420d7220ac06304de3d7a1aec00d0fae19bc3da80331d6e2c7c7e8857500e6105431a882b0952349483c835d24f518fe3da800d08921fa47e888d08c6f24bc3aa87cf00e918d6224853d008a00340198bed1876418c01084159ffe190c00688db084619cc33b87e70fd61c5c09a88d703b23adc4d4800d0f5e327471881e911b2096c12e841500e5164e2c984690b0d18c64a488e904ad15f63e7857d036226b22f7c71d1d4d171e77e86c08b73088436687cf0cce38348a545a98f6e1ecc1ac8f9e8b371edc3da80db1eb9062e270830f031615642ff45818166036491145519f7e1572198caa31d16450461d432786b2492a16dc99f008a26ea122c60d0c0608be51880451445053e7d78bec8227498c117410f9ab22a1a086c2e502aa23c2081d12f0abd03762c785370f8a205c41281030fca2de45bb8357021a091408780dd0bf617c43fc81130f7619ac223855f22f246245d1846b0c862bd486441138b1e14dc3e287bf088e157c051901881bb043c0818b79102e163c3e287e506ae2094086824500862ddc41388230a6e3e3c6738e290b72044c0a7846b088e019403380dd1a02028c321807f05b62f5412d414f8a6e16142bf81b10b01044e7728446821f040c2c787c5021a14dc08986670886043c673832703e6053c03443278cce14dc3478b89029f0344687410f99e61fd458d410d8b1e1f1408187e506ae2de44138817021e044c2208551021a339c2cd8f0a821b024429b8cf30ff21fd40f9868f1c16343c3dd810d2192416c193411382063e3c67987f51265043e2c787c502062ddc5bc8827102e14dc0878f8f0abe30ec80c85fb19e6391c05191890f7e053c33691ed2321043e0818b790f8a163c5bb87e506ae044c08787c516ae119440b8ba3104a0cc432181ad07f210f441391910aaf3ee42f783968663043c21e8827102e163c29b87c51d1616e43198e471bb20cc48c8452b948a2ecc520433192ca3ee491a905b07fd044e2c787c502061f941ab8b7716f2044c74585f11cda06c4785411382062de43e2858f16ee1f941ab81130bfa45e46734113821e10f408987c51afa0244413881700d2155c680810d0152003429587f920b60cc22abc58f0a6e33fa295c817104e02a477c8d9114bd044e40b8825104e163c29b81b11e16044c321855d01061fe41ff8ceb2321043e2c785570b521542081c6e1021e163c29b87c5020633cc67380cd1a1d040e2c785370f8a14ac2c281030b8d14ae033858f0a6e1f14763852b1a1d18963f387e91539178e6c885ba8b8f14dc68745bb9b462922087c6d50fc21bac41288171046163c29b87c5021e3e3c2ab8c3b19e61fe43fa8dbd232e1eec2dd8ba30b0a35b404a870d219116ee0878f8f19e61b542c786eb0aae1f843fc91970f7607c48ce8537008636f46a68827102e208c5f7807f0452095c93390c8821f1b5437586e10aa216a42dd87c50dd61f8436a8551021e3f1a2dfd19700d116ee29b858f0dc21bac36a85510b52159c087912501b916e674585f11ca915462c785370f8a15422d4c58f0a6e16042cdc081036211bc7e645819e16159e2ae85fb088d155e29b87c50abe406404f85519da22e8a122cf4716ce32e404f810d1d16190c6c48509048a3f92295c5a50a76231228bc723189d13be62e8a3088ab076417c445188a2115457244e78bb21b9a264c6750f3a22d413e822d110512fe3fd83bd106112d63f48aca894710cc605449ba4c612fa24cc1b1089103e642188b70ad615a407c800508c1125e9199200892b152c54243e784be097416981fe81ff199c5d5832507c62d1a018c03f06ca0f5c246840904be26c44d48d3107ba0f9c2d18dfd01fe)))) (q (q (ReplayFast.packedGroup 6 0x152c06083450af619c41c782f902f23c5a03ac08100e91bde171839a8de31c3c28187128dd71dec606453f8a7e01e236cce47072d1b0e1f48f5a8d7b020404183fc8d73175455146b795da355a264d19f0e4a1322359c2eb185912d625a8a9e87ff0e6c1ca81ab07fd1abe3f38ac08d4b0e344138a51104e205c351c7e914bd0fbe1f883ef001918ee31d800c81a3034403c46998ab6157421e8e4707560e5a33ec8c700f1073692a81cc8a7714ec03c466d834606322bed0630afa457a320c6670d9616a662f89ac88b31fc451b43c587ba0e52172c77b05331df4006411787ba003204fc48d013d032e0658078821b11645ef409f904e138c1ac882d022e1b5c2d9809f0f9e01e4172853f17be1efc3529188813f04347f78ff51ec6027c320410d903a045c366882d06b21c5c0868d8d0d320764431867c821b043408b87f51056209c1de84e306b20a64188830901be1ef42e5926b01d50a663668299078a15062a08078878b1fd42d485c91e4e1c0c37f83c5123516a6075866b06f701f43df410d903a045c36b80430d9a1fd4416882b077a138c1ac87170f6a1edc357837b0612445406f81d90219045e3fa882d105620741de84e306b21c5c33687b50f6e1f443e7837b0b520c2406f81d90532043634c85cf0b9613647938d690a02045c034800d021a246a34ccd8d0cea2a2c4e98c5d144d1a462c4858308d216ca342c1b319a919b61de83590cda1a14936830a8d0b19b49348af28cfb36448d5466d8cfa20ac40e83bd09c60d64342866d0cce3e7a342c3fb1eee1d2233ec4e30e6e207441583bd06b219b45ef80df24064322336c7bb05ca46a2331c74f1591138e03e85bf09c6139403c80d30a761582323c30b00f7034c03cc07900f516fe1ac8d851fae16fa03ec2e515bd01ee03e807b001918de2b185610a6e16c22dcc7770eea00322bcc28905b115d671b88148a330d3471244ef8b4e00fc34244719f523e92207c7eb0fe2100652f804514a10fe641b83f5883a152a0d3c03f1b8e042463a81a715fd06be3e784670b7208841928b47035e468419743e785ce463a1b1c02700520d7618f8942869f1b8c3a1416987ea0032071c4e30ab501d604183fe806701d401940a78866272203ac1690d2e038c7928823102e209c412807505c60ecc23883e70082029c1a7905b19420d7471f87310cd20fe45cb8ced19b61f6c1b143f988e2089c05280ab06162d543f087e306c70ffc346808120e62fa21a7c0e307ce029c4128075102e05a434b83b305c611c40208f25104e056405080af17120c2c64e834f0fc21f8c3ee85ff09ba13842568b972122330a053c07507660b8c238804107ce038c79288250f8a14fc3df8b9706ba056405380a117120c2c7bd8c9d0fc21f8c34185ff09ba12b4767435d85c60ecc1cd91dd00c610020b4c0e31e4a205c171835d0f8a14fc3df83630cce05a21b1c35d0f8a0b8c792853f0f7e038c412807507660d8c1fc80b301be033c1cd840123ba2bcc3358c9d0a2629f2200c067051e17fc64e43f981c6209417183b31256019c03185ff107d0d8e1b18f250a7e1f140718817104e209417183b301a6324c2c780dd07f21c2491783ff0736020c0538b3686bb038c40b8fb700660d741f3cf2505c60ecc29d80d319260c2c0fb87e319e615721aec3b305c601d441288171e4a038c6c6803307ce1004184830b03ee037c05291dd172e1f1c1ae440187660b8c03a8825102e3c940718d8d00660f9c1a7835c87cf2774560866715d60294185834f09dd038e7928817104e038c29c8133118e146465488f51bb10d8e79282e307662e4c050866112550d761ae87e9152d0d761ae87e914450d7612987e9139d0bb640387e90eaa2a7a16bc29903f509d63128aa302eb1fb4563416995821fa454d41358ab6157427186c2826717c4071407585c60ecc1b1830b01963c92039c2e3076601d2019c827102e297c039803280eb05a46aa40738766209c40b8a5f00e60b8c03a83610616034c49e4075904e205c52f807300ea1f8c4b4893c80eb17c464e8827102e297c74580db15e64242039c38d00671fa4528402d9456303c513400f94d21c64536400d9352003c7ff800d006609d43368074801f003448b800d00e633bc718800f248600b446d81e90cc6483c1a188c9114a0dd404240e185ee0bcc0ba82870265021617986750cee0bdc0ba828715f100b63f38135001a09d403a8085001e01cc6778e310ffa00b45f6882d1d4a235c1d68e3f0ba61fa446887330be217dc203840b1a4a03840a08bfb1e6d09d603982ed1ffe003c9218663241e00346778e31068609d47aa8b4510022cb213ac00d05da3ffc3f488d105ae09d446b83ad07ce493a16bc2ed21ba3ffa13ac2ed2345096e19e820d0af1052e5c18ea480471cc43348e6880431b3433386c0801f01cc0068cef0cc6483c0068e31001e0cec13a8938801f20747ff800d0fd6235c1d6800d105a3bac40e8fff0aea09d47aa80230fd6235c468803313520b5c1ae8135004219f4335800f04a63fc2007c00d001e09d47aa882d1dd620747ff822b119222944d4853d0f9e2d84894878d24f618043668bc50a3a2d6446d81bb05021e846ef8b068043198c40e8fff04ea3d54006802102962cc44038ff10c0214f47e882d30ece096a0a5c2750cc60f241f390670f76) (q (ReplayFast.packedGroup 6 0xc1e1ca83eb07d20032076c0ed01d22b92159c30717d60acc807432b85d22d42080c08300fe112408043078f860c1c42d822106ae2fac3dd832b05223e1245cca9f0e9e2a72453d16515812296452905b0b96173c280800c914b058c59a48a38dae2faa44cc35b1a85224e2508398911f01f4185427d8f361e8c13e82a5160d1006301860d0801186630a86191989223622b8a4a878733cc1e18cf303ee01ec3ef459b85c6166c67981f70d0701ec187459b85c614ec64e8b890e8a036c2cd8eff0d061efa440c6031c5a0722287c6050bae143c329487f8f9e25f42cc81070c82457a435c66b229d12ce3ac84b290cf273c0608a7690b71b545d548539f2e051a154c69f05521a6a422c34d1e0918ee19f812a8c5b18e431d46298c5218b4006483f8c6618bc006480f86aa202a406c53f0496418a405c10910030ba46ab47f387c20f8c006479985c21e623f7c7b31b5d06460c881528fcb26d419547e18d9a0fda369c9ff0a42291c8d38a188cbf165456e45978a92151c6fb8f1885d71b4c29e82ea8a43209c51943819b222922151c2a30b2d081e0618c2a822b1fac3f040618fd601843f08a3c80c336442f885390fd623fc4c587fd21921f5c324865f022a3ce461d80b322fe12e4269820717e2180425f87170e622bcc4008a3f02da0e0433a89ff0a420bd40f583a50536018225fc5f10fc904562f890c90fae108c40084bf0ff604543f989ff0a420e7c41882f316fa10440ec843d0886010c13090f08cbf19246c885f10a7229143fe90c90fae1fbc2b0865f0aba108c51a85910a3a28e43068bc5090e15ac0da803501ca05043f988018e2e1cc485647f38ff6103441847ef8be214e406b917f15e612e43f2d0a310611f864168a3289eb13d43f047e38a3a30a43d1844f0fc30a9442c47df80fa0c3a3eecb091dbe2b8a07ec61301f903fe36680ff11e5069e1aa8599034d1f6e3f58a18805f00bc0aa80b08f1716546e346a78d4e1e2a3e2d23724e1132602984c8840f17c410347af808a45523d4c04524391e960af8d668b4b14e42d244718a7211c23cbc53718851b0e17386c28a330b8428c41598ef231e203cc15900f105560aa807882bf057c03c40c9819201e2066c0cd00f102b605680788147028c03c40a5814a01e2050c0a100f1026604c80788bb714fc8fa42b98bb60ae23c7c5db098e151a3c6c4410a7635323c5c53b0f7d1e26041807f089206923c3c03f15c11e165518a9f15362a5c532875518511e0e3f58a3a8eef14fc3df47758f7e0ba617480788ee32d7c03c40ab815601e208fc11f063d017647e805c89f313e403c415b82b601e20b2c7eb21fd034e0b2807880bb00343bd805c80e7062467985f101a60a2c03943d187a20aac403476f8ad2151c32a86531dc206f4275887711621182323c7b30f763e6a322c0d51ec505e606c8f6282e305c40bc86548be729bc55e86490aca017c54f804521122fda2d2c0d70be6157219bc3371b9500260048ea28b1f0cb40a481471a62035c0e7457d8f76191a122ca25048a288228fc5a506d23872175c57d174d04ce5318a8b15122a3c6e78a908233199c26f40338ede0114864838d0066169417540338ede01148648133104e00cc412838d0a72208c2ad8e8b0846412c0ae816502c6391c0e7851f0b1e03741b48e1d121e1f9c5618a8f15761eb45368d351afe04622c7cdcd0b1e312c559458f8fce2b2c3cb8ab88a3f110c5c48fba85d71dbc02290c9071a14e409980330a3e1dbc02290c9071a2094099858f00f214e4022816505d6231c7888d690c8a361c1ce476f902e09d21b6c2c506da378a38ec75d0501029e5fd8547014e274a35ccc97142d1ace5268bfb138d18963bf878100190f9650983e514190a5635c8a8481530a5405480dd22ee082c6c8429581ba02a410586e116f2209414a8669102e34ac06e820b00661acc40b87ed0c4a2a8a359caa913ae2a748118a10852b1f1414a40a98f8a199c05482958d6601e2054c6670f8a209c3708b79104a0374411871d0d8236cc7b4853f0afa010c62482950ede162403c903f01523f8469f8a530ee2297a38ec46901ba199c03c871d102e1f1435990c88ee31fac51d8a37138a408c4ff476fa04a47da3b6c40f146511b6335846d1c9504de0d88f0b0abd02c605880788217286409b8a36805f042c01745979f92290c3f88a9c8afb165c36984690fbe14242be473d85c60ecc7bd839b014205f403943e59406303c50242d98f9e0b84702810919f635e20d0c6db0e7902be6ca882b05b2277c1a289bf1b2a364c19a83e5015e011475289e311de059474040af87ca02bc08487d31c4a13e47ec8b94815f27bc4f583e5103a3a944f183ad13da180c4fb88ef051206d40d08655178a02bc05085d30baa279c64389e885b320b46ca428985ce106c16c828907290b6617382d9055a0e521f2c3e507b245d44fd476b8fa2089a053c0a7139511e63358b6483171cc43348c2508f2062a2e3c5c70d751da632a89710ca51d9e5038d970c1a011450b42958cce0d840fa813b04c20a540fa8f2c8ecb14fc56d418b83161fea3a0c04518c1033e067807883a31d1c0e8473f81be0c2a1a0c3410252049c0dc89908e3b1b243528c488e131c0482d46838d061582383cb970e030bac03c46fd8ede1dc400646fb8a7e05da2bdc0c10e4a) (ReplayFast.packedGroup 6 0x1fec83c83c116fa300c21e8e93152a072455185390972173a073c0e50be22a8c0e49001152902fe4188acb00121c6401e8a17158e1c5c5668aaf21de02fc55181c9152a3efc2c68c9103b207a44fd80e719e61fe4169829d04de16ea073c7fb1a9e154205fc5f10a722f1c25f839f087a34da028c0e5142e2b2c38c87230e4a26ec4968977150a01442da80bf0cee07a40f185470af617846eb89dd10aa22242a582f110ae3e5c518831f24ae3b7c10c9053079a2c1c2598bb8817f2b2c3928a8501ca285c39189bb125a25dc338842d017e039c2a2857b0bc2375c4ee88b302122a542b5860b0ada192c3078dfb08c21d6434e82a10f4103c67328f1681cf3e5c49140bf942e26ec4968a3121de32fc92b837901c1014654280e5142e26ec4968aa3052a408c0e4854713ba2a54338810921de3694042403d95960024392871710620ef43fd85d3007a014407380f1016602fc0798bdf05c616ea079c35b080e024457785ba817f0ef43fd85d301ce28c454283bd0ff617d405980e5017e19dc0ec8fda817f02cc4dd892d12ee01f41858cc7066a0d6c4fd809913ba02fc78b8205063d03c638b83bd0ff6174c91140e781ce2a12028ca850e2e0ef43fd85d300a2039e5888f6280a32a1438b83bd0ff6174c3918725159a2abc49689771462014432a80e723fa0cfc3b4811d1dbd039e54289bb125a277424689fb067a076c7b78d9e80a31c5c1de87fb0ba601444ee835b0b02223a028c60114621c5c1de87fb0ba61c8c3928acd155e046c19f8051154615048a889fb01ce107c0cd819d02a20c841068ac081cf046c3008a31150a1c8c3928acd155e26ec496897701ce2a540a88ac1188e02e427888431196187a073c33f0a92182c07780bf0fb9014608d8601150a2abc4dd892d0b6a18143048d8d0a8e152421680bf016e1f14560853f02a100f6004871710620ef43fd8acd155e2f1c2fd803d0a6e163482389dd00a2180465c9139158216fc4fd834701ce161c2c1844d0fa6311a073c0e5194a28c43e98e0f0afd014682389dd0e2e0ef45e38aa315961c6456387fb0ba61c94566866f125a25dc32984e70a1a1da402880e501ce28c419f8ede81cf411c29b85fb05c23d8c23c85bf0ab2383c4b640518b1a14dc5b38ac1055202e42269167146100f655185fb0ba62abc54a8d8d003e072432a8653089a03940da850d007a45b41708f630b7e01042aa403d8b462262004cacd159619bc4188aaf0cea19cc0ec842301ce05b4079850d0a3a14545398009007a285c1de80f113ba06ec32a819f00a236342f8812e80a31634028419f90620ef407889dd25362a120a8c7cf0d21014689c830906b2010425284ad08d21bba01ec1d9159a26ec4bb81e9212627ec1778a7302da108c55789bb12ee2a140a885b500a214dc2c68e930abe33cc2fd80b305a6067c4ee827b0376139c1a28b670c1204ac560803d093a347a0cfc8db007e11342aa40518b6a014455789bb12ee2a546c6801f1dc219544688437036e12746e04151954617c461d8b490b46180437389dc80132b2c28e8a7302da014421181d9159a19bc49689770ba6192c2ec85e115462a140978e93142e2a540f18ee101320022079c16d009e2b345658673084619d40ec866f137625dc3d1879b054a03cc2e981730bb2178432b8aa3150a180461d812f142e09a40f4859105922a54448860f09e904be1de88d524e604ba079c79b0f460a94027867503b226ec4bb86590ca606ec0db844f13ba01c444b82c918ce285c1de80f186b6160418840e795962b3433a81d90ce620c455789bb125a25dc07880530986133421584c71bbe0a6c32c87a3089e065c152898d198a01c444b82c918ce07741a3822d142e20ec8508a3101ce0c7a078cacd159619cc211867503b220c455789bb125a25dc31d81e903c607ac4fd827d180e2144584850d0a3a1454458884914e600f44558a85085a188448485490baa192c32880f3152a117c0788ac10dae11a4253803f13ba0d1409540f1910e127464c869f10b2218410b815120a603c40cf40f38ad215ac079923d08c122ae28e8a73125a26ec42888ab0846150c21b841d11b202cc46b89dd11b6168c1698c3b19e62a8c2ad801f1f7d236e1b2803f1362095c36b82010d3e2b0246bc34511ad236679c8aa3003e2a547df858d0abd235e28e8a73125a25dc093812b01ca06e43278e7b1dc2127454a8b67158118ee33a81d91062285c1de863b00f63f6a46ac2e1213d18ee50b8831077a2b2c566867503b218ec0f389fb06b220d603e83088c7719cc542842d1666285c33a89bb125a214442483bd150a23540ec8aaf137624b42a48fdb106a27ec13e803d091a467432889dd0c7628c241ac3bd150a23542a485d30ff6076433789bb12ee08ac476883513ba3ba41dd8af3054520d614a85d303b2046c1a380df11ae2a5429e85cf09b2428451880e71069235e074856b0c9a049246ac1d9137625dc059831106b20d6c4fd8ff913b9234e1ed91b50972493200ac841032e0052468c4611b7210da10dc5150ea2086a467c541030e02c2464c7d121b2412419648c7819a157a462c297030e01a2460c54101a6173c93e88a4917719a47058731171e1a34794843f010637f41ab485b8e021efa3e1c7af22b23ea2281c42318490a36146871086af1c3c38985030979))) (q (ReplayFast.packedGroup 6 0x1ac04987e7229908e63f4899e843308644c18379136e0d0c024806f009601b4023806b01264534115808d0112023c1c683ab13663ae433386cb132608e410084851d96113421186930e2e1e7c3a5874f053e40ca1c6c38d13660eae1a1804900de012c036804700d6397c48c81e91bfd0e361a18eb90cce0c321c3c82513450e0e4db8379812600ca132c033136d08661bc826501660224045812b12f60864184835b131d0de619a821906110c96095897a864337840ec8dfe861b02340478dff03b23474347429f8f9226ea107c7eb1315024e107866b0126269c705873103b21a34211898f104e26dc14f8983068637fa14fc3bd1c7e174c1e18547132d088e705822303a21cc43468b8f117613548858cf3247d088e4a08b8a8127088c4c7866f0cd608ac4168093066a0d1c19e834312f6261c4c1864505c21f447b183bd15e649cc3df80d90612150491785ff09ae1c4a049c98f105a268c72d89b30cde08ac046808f0f46024c38b82190ff6174c929427d88663b2a107c20f0447088c4db420f841e0d1c19e8343131e25ec4c3898304d3032c7b14223904e263a107c20f0456024c6ff81d9044601f4132c219061d088e0598dff0112083c11580930092012c035806d00de011c48c808b025625ec06c8997070602340478b3313261b3c3d189b284330ef44c7420f8d921b1c36589b71326083c3e88987067a088a107c20f0d8e26cc36489b70cd60234044821913060d0c11c82011c323aea10cc6cb13261b1c11186c9136e0d1c10c897a844726cc335808d0112023c6ff848703b2108c68e86928433083c36489b7066a0cf44c7898705c21a1c67d82190d5a088c065800d061a0c2c0fb83a71fae09cc25b8710843319ac3628ff7065d083e3658993089a02240478484840b1fa44ad41d780fa16fa0dbc35910c503ae07580d3036e1ebc7598fa907561ea20dbc0d30f761c2c25c83ab073503ae38088d30f8612e425d83ab01d600320cfd0c70b1104be022895a823310e46dc846081e337dc078854681e7108c463405181a60e6a00ac0450cce005402885eb10621b1c58f80f322c50146022890e802b199c00a80f32109005641585f1008a285c00a89dd0232199c2e98b1f01e60efc413916300a21f843d490fc8233174c2f3804517f62a1200ac045142e28c408c89fb0236199c09785d3125a25dc2da82db10562b2c2f58aaf21fa17c458f85f701e62e241df8a8504f20e241c387a914e607645638c7f0a3a0bdc24986590186076c4c680150ea239620a1c701073504663668118825f01140978143031343bc09c4143825e067c0c48045142e050c0eb8205036e0c942838a5f04421fcc2588f9704f5075e02287b30f8e075c5664205825e011450b814308ce06de022812f142e050c10285f5036d081637083f6836f067c0c48045025e285c0a1806903e603cc5c48694833f01140cf8731036e067c022812f142e43bc1a289dd03ae1ee43dd8f970162056c5c441d7808a04bc50b81430fae1f8426f419f808a04bc50b8143033e0e1c0f98b1e833f0114334819f036f00cc566419f8cce1eec3d98045025e285c19a87d714be43bc1a283f713ba3e5c196832f033e03cc34a419f808a04bc50b8143066a08fc20581408287243c4fd8343159904be19a812f242e410c1888f8b070d04be022812f0273243c566412f808a04bc0fa89fb068e032c4ee412f83120cd409783090f762e241c3412f8fae01147c583870cce0fdc34a84e11fae297a08ec00b061e02cc2a740f3808a17c454285d3167903ae0b18b1281d30e3432483130ba620c401e83ad157238fc0759079171205742a085ca81cf1454302865280a320c49118a850182285c1de866701d6151c21190850ff62e242a085cb02ba432201ec8310ba600f41de87fb0e2e002201ecacd15962a1450b805101ce26ec4968977001200f42bd89dc81cf2a1433781e10a95014650b8a85155e2b2c4dd892d018215144ee80090cee1c940f48dd7108e00e401e8b7b14e500f601e800910622b34565847700a2039a01eca8500121c5c337883101d20ef401e8f630ff6078405985d30a9d03a65428009159a2b2c4dd892d12ee285c07489dd0af60d1469040e9942e2a1456580090e4a19bc55789bb125a046c0748a7303c214745a9848703d200e460a854681d320c41a9811b142e2a1456580090e322b1c39187250e2e2abc23b805101d22a5409780f3155e2a5473289bb125a1bcc00a811c825f24b4565872513761c8c5428e6500aa145c1a9811b0e322b1c38b89770fe60ca4100812f0a8e1bcc2cb86710c06183c30581d710b2099442f412f86a61fcc3f785d3052a0ba446491df191904765578a951a1a39944dd892d1bee151c32a842d1b1a183c5e187c5158103ce2e982950a823e2484d87ee81d30d4c2cc8f8121fa0bf43c381c10a7e003456e85051b8d039e5428a170e4626ec49690ef01ce166407980e103d203a44fd40f3942e3a94074c365007e3a1c39640e7942e28c4877811b150a1c6456387230e4a1c5c55789bb125a25dc54a841f1cca145c42a872d1b3e227c0598d0d10b20a7c05c8ac101ce0a542ea8bc310ae003475281c10271039e2a381430b2e19c41d2820f04ca075a05fc4e701d21f12028ca73007a2b2c0048719158e1c5c5668831155e039402880bf01ce) (q (ReplayFast.packedGroup 6 0xac0148dc51c8900a6012894b0e6225ac40e87e712ed009e416894a804b252c012882d12bd00964a5802b015225cc012802712760d1c1a1833d126e24fc0bc8942804f02a44b9923712ce009c49b8029127e0cec4a1880f025500a6015894b077a138c40e8bc7040a25da013c94b015225cc91b8967067e0d144a1893f077a022a012c963004e24fc1b18029004a03cc75e893a81e7252c91b8967105625bc094894f041604aa013c025004e06bc49b80f30166049a079c94b0052009c07941af929600ac014802701b203ce7b1835c8057252c01581af12c500ae4a980a912e6083c49b80f3127648dc4b38029004e0ac4015894f0416213c4a1420b88d21b5c1a890010d6d06be079893b246e259c10582b106a206ba107c94b12a648dc4b380f312760ac4097894f0056258c1b281af041500ae012802b0905082e4a1836301e624ec1058977015225cc014802706460cec4a38d2f127d03ce158820b12ee02a44b9923712ce03cc19e83470686250c49b893f12960b6410240f392a608644a180f3127e083c49b894b246e259c3e78f83128e082c3f5897681e7082c4bb80f30432250c0128029046e07641058977004e087c28c89370576049a10fd23712ce1f3c1f483eb001a11ac800853f0b1218bc10242198052009c18f420f804a009c764420b903a252a097c4690b322032054c82512be02a4095c957004e00ac2b781c90c1a04bc4bb40a9904625bc91b89670152256c019866b05d62094722895e825311dc72240f38fd6251a06ece1b03e633ca054c8170fd225da049c6bd07fa0afc236408f8a82056c058408b85c20d2c7f79179061501be1f8806d82be0e5a035c7671415012e03f8081060e0ffa024c245196d011e03380968043011c4cd8021136e20944d184c7223d011e0238021136e024c4bf804906c20da44c1897b01ba082c4cf830d070d012601089b7012625fc06e84371346011c01089b7012625fc4cb820b133e01244c984a30152269a024c021136e024c6a8897e808f00844db882301e620944138049008e265a024c9a30642024c4bf8021136e1b5428f80dd0b4225ec4cd804304a60acc4c34047804226dc07988251346022c04780471336131c32b4047812625fc01089b700de01b4035804b008e01240548d5104fa2462079c09312fe00844db8367131d00864c784c31d761d2c07989ab0252263c4dd8021100a20b488f4021893a0a7c4c38bd9004104a6010809312fe087c100829f130e12743e48c950042205440d9025095a268a079c02104022eb4190408d88d221fa044c58d0f19008610c838d13360b6c4d1802112f61654406844d011a3efc10789930112023c0798480811b08641078993011a024c4bf8089011e0eaa010c219041e264c046849d012625fc044808b011e04a401089968253083c4c9838d13360b6c4d1808d093a0224045808f1f7e162c0958129016603942c28583089a11fc211865b0ac5008625989a7004204ac22680c108fe332c4c143ab932e12cc4d38e3d00410866035806d009201bc023804b131208644d982db2476268a10cc2db134608641d5438d841e264c037806d00d6012c02380490aca0e349288988871b083c4c98089011e12141c687b9011a024c4bf844d0d8a1b043a586d11d7626ca1c6c20f05b6268c037806d00d6012c0238049085624641c68ecb09be108c4bd859f118d10ae1078993011a02240478485012625fc2268457004226aa16dc42b05b50c961e185610886002c3ef42db841e264c044808f1c7a083c6d48601011e022c32c85d313360234765842305b6265c2ea899f0a7a067c2e542db93361274044808b199a3efc2c883250ac1083e046809312fe0b6c4d58437134610ac4cd8b611fca11a43dc866b0e963aec4d985b90ee61a144dd87a5041d12b6215899a85b7263c415881d136608644dd423983ea20d2046c08d047212b416d4239841e023611c898f07be26ec1ed83dd001a0a7c3eb84f50faa1fa44cf84c3011a023c3d187e70e2e2f0c4d744f5931e1ecc037806d00d6012c02380490f9e262410c89b30fce26bc37e872f105e1ed488f87e90c023f444cf4239931e1edc1d68397103a26ec069823889cf01e403444df853e261c24e8089011620e214fc29f131d10ae2638da8853f0a7c21584c2899b14143f944c78c06183416d44c3905626ca259c089011e10cc243449d893a263a256c7f11315127621b89a3012625fc045808f105626cc40e89bb0856261c19d8983077a3aec3aa89ab013e3162227c1f5070510ae2158eba886f20b44c7442b8e96024c4bf8089011e1d3c3aa89af135608843e8866b0d8a2eac22686d7090a264a07fc2e901fd0eae40d89ba871b265c13ec27d132509961738fb48127396c190806b00da012403780470096024c1328988864b02cc192438385c20ef484f43798f9a0b842b84321937620744c7430da046265a132c9b304331d5475d41fd81822f8a049c98f0126260c1158827136e08644d9826503fa0eaa132c21913661cec10c89b304ca0c8210cc0931306099410c87bb011a023c75c830d1bfe1b2c0ec87a31bea3b2a14fc81d1375024e10c809305c60a8a132c21907060d0c19e898305c2261a10cc09304ca08640ec8dff053e26ec1a1833d068e260c4c3898f12f63e5c5da429f809201bc025806d008e) (ReplayFast.packedGroup 6 0x17ec63f80e70cb209e4137860903760d5c37a89fb0d6a378c55c8009086204f411c836686af09e45668ac1159624b431d81d903e60e3c55c8009084e1c8c1d540eb904e2074416882b07ee1ad40048717178e03ac1df8411081a30bc87e427b903a20b4413882b02f20d5c13d8aaf14e62b0454a8cdf00be108c5518f390a7217c406b8af301d6123c25f4357952217cc555427b905605e413d8a03141e384c5cc8a0684f720ac0bc811b104e0d5c13d856714d21fa435a83f714c9159e413882b0ace2adc3f486b507ee2a822b3c75510562e6403087e915160eb47668a8684f720b44138aa7157e29ac8458ab118fe174c13d4357905a0d5c48e8aa714d6422c546851d18fe2f140b9861b0ace1d7416d81930ad5159e2b582811bbe1a121abc82d0eaa0d5c92c8a63120e15ac3f58b63175a3cbc403821907030a9c0cc848086af1d5441690f30eaa2074413882d10561eb454987e9150e17c4614871720f2018213dc82710561ad471f86f5073e0f04202840d16fa110c61281d9048214ec2b080b3019a09ec194870505f1072e40e85e282f314dc40e882d0b2216041c085670d9233cc2fd85f106ae05e487e91af0ba63a9451a8a3d039631fa1abc26f06ad0e0629b85910b0220744168827070241e41d68cf304de1c04066824b072a102c203814487031644363881d0b4a0e02364c5370b02207441688270ff6157483c839f080a103405981791c023a9436941798a6e05e4136c0cd0ab905e629b85670b4a17f467985fb019a0d9429b817902d6092c1ab80b104da1edc00689850b05159e33480cd0ace231a363c6c706ca00fc066824b028d1b1e40e8ebe8d7b035c21045a58be216948f1927309722df235bc3bd013e1fea35ac81d105a209c33487311c161a342218b7d097e0d5c71f828b19e51a461a18ce488430d94210468784ba0a4412f468583261272332c75b0565165e33385968cc72534634465b8a7e1622328c701072d192e17189788c8f020c03f8448842f0ac45b582168c8b2df471f463b96fa41f231cc9cf0c062742310cb5d0561187e02a88ae8c330ba4372460588823c0a146c28d1c6d179e14a88cd0e5116ee38c8a548af30a841c340dd8dc615e2044c6e31d2e02245c480dc8b730b5c18745a18c721e5a2cbcf970c8d1656170884486bf0d7c81c458b87da3d645d4458580f615722c0c7f523862bca2bdc7fb053a33ca2bcc7f501b905a61f981688ae31a4c73786948ab319a45c786928aab1104334834f0045151606b818c8a3f06c45f74519887a3a4a28bccf70f9a1fbc40a833306961ad411344c980661322233c7d108cd13d629d8930873b0b9c00683eb0739138e5628a11067628aa26fc71f01c113263318ac4898f058c1cb8ef90972233c0344297a3660bca028c28b05d20a5c02844c3955a2a4c8e98603008a2a82259cd9313f242e451744ad8a722292078c90f0fd200964138a508043009401080f0817f008405f449d8042367a246c02500421862076c025004203b2245c021004a165a241c02500421f8a1b6c021004a0db2240c02500422f4223fc02109910fe601283f888e30094010857a868300841a0446d8042145a228c025004249e221bc0250ed110ae012802108a1021601080848803008401288ac87ff008453040f9804a008407c43fd804a008478b4267804a008413340e1804203821c5c021004a0e2a09ec021004a04f21f8c021110507b6012802103d902f6012802101790eee010906083bf00840ef43b980423db21d5c0210f890e360128da6870f008458343698042374a1b3c025004219921b1c02124b90d86012802111d90d76012802112110d1e010802510e10cfe0128980864700844ca432180423b8a186c0211bad0bae01280211bf10b6e012898c85b3009473d42bf804a20f215dc025106d0ace012802115c50ac6012802119890a7e010802510b101c6012802100e10a660108840852b008442a40558042015213ec02110a108e60108b08843f00940108bce8433008459c420f94a61004527420b8ba631fa004c0091571081631e8205123e0892102c7150a02190c03f822480bb1b5c335805c837f1f3c3758298835f0d6411c41798382041c0a241298b323e52014c35b025200a42cc80cb04960512094c0cb00fa0d6c209830a81d3207413a4029903a00a2045c2ad0af100a6094802908e20ee4015403d82de1dba014c029105a04a401e848d02360ef4415808b01aa174c58f827901d21fac77688ff147228dc30685490caa05bc3798a4481d30b8c137805081ab0ef49398e3f0775022e094882d077a00a401e835b01d229fc3f58a4305c63ba45ef81d9016603542a4808b0ba633d455940e9825220b401487e7007b1f5c1ad8aaf105600f415182e301d216045ef403d90560ef41ad803d0b02122a01ec5d3007a38fc55c4129905a02a409441558fce2a72094c35b077a178c1718bdf0166035409481550257174c0954155a4e609d2095c5491a5904a655782950b0104363f88a4881530d6c06c848a805701f484a4029877a0d6c0148a2301522f7c84a80b3143e3f5401540a980520b8c0548a1881e7207451840a98fe2288a014c045146200a417187da81172e24914402b905a2892014c35b0219009e0df80d102aa0632012c94b004a20ac4b74025804e257c91b8967004a))))) (q (q (q (ReplayFast.packedGroup 6 0x2120afc2d9093a195a0aac81d1546060451187eb1476057c0aa41818b4a03a454d803d103a2a8c1098ea514761f9c0c08a9c8117106c415808a842703a454d81cb8b5e36420d4c81d04ea207455181a90f0506fe3e7866b04421bac3f982e911e506a60748a9b0b4a2a5c6c7860102be288c0c0c2e70a7e11e20afc3ad01d22a6c0128aa1007a282419d812502be11ac0a6415f8a7e0cec3e7866b0b12039418f82010d8a06fc0d48650829b1c041cb839502be09c44d041258f9e19ac1e4811717b21baa074c025154200f450485a5152e244c0e583ad098a29dc10c856501d20f241ef83d9022e2a8c51184e906761f9c92b831b153a084c10a81250c260ac4732886f05d63ec454c8e3f0ba637dc5fd80fa824b0f2441582ec81d308642d28a97098a29dc0e583ad0d2e00f4504891301d21ecc3db87d30f9620ac1cb839514462a8c54f814d0eaa31c40c087e7100e2d6454e83d310ba1a6c34e8b45039a0c644f68f610856299409284e90a2a475c64641258b4a2a5c48982b307722a6403c812483032a8c3aa85a5152e31c41cb89130c26184413a885d0d3a2d1410a89ed056639941dc82eb15320a0471f851d03022994092c6e3092103a607484c514ee169454b8025154220ac54f821903960dd401e8a0912262074551853f0eaa0494176869d1cca0a9c3838a99233e377c14a889f074a20844e78f8314460f4c5a28cbf070e0fd2092caa3153e04943838a98824b18043aa8a770b4a2a5c0128aa112260b245d98a65089a15fc2c4859901ca273c4338345024a19343278f410f35086641585a5153e086440e8aa31b1a0bb210cc379150e169454b819d03960dd410f8f2f04ee244c693869d054e086424044c5839620ac54f881d15461d541ba85a512261a7434d844d098a2a1c6c6845b0f4e15ac10c838105d91316074853b0d2e03ac0e5881d154620ac01e8a0902f2163426282ed07921c0442e8cf30d3113160128aa10c02200c66685870fa6039492b8a22859310cc28e8b530ce607a40f58547090e11c41869036817b02e405e426585020b220cfc3a705c60c3c185835903f504ae385850109fe067c37b403d8be62a744158a9f103a2a8c01e812b04ca080429f82a5098904ae01e8349103a2a8c4158a9f0b4a2a1c6c6810f15361f442b580e51722178a087c75505da15ac1e480e51a7100f640e8aa30be62a744158a9f144604ac34b810f0d6e174c2eb87eb147601cc01e45d7903a17cc54e812b0cd61f3c2ed85e2821f17cc54e812b0cd6207455185d701aa187c2d28a97150e043c69345d78be62a7440e85d30c7201cc2eb46398be62a744158a9f103a288c095866b0d2e2a8c01e861f8f9e1ddc1718782807b29dc2d28a97150e36342a4813f18ba31fc01e86548257288c40e8aa310562a7c54d875502562d144f6412b903a2a8c0958a991a5e3642095c61f01660d642f98a9d103a2a8c6c8807310c6076433a87170256327230fc359103a2a8c1de830b05c636422f9c7e706f3207455142658fa60d2413283790baf364455145bf8cd61dc22d2c82d14a1164e71f8154833b06640ce44eb8a7e1e2a273c53b08f10ffe74c84570d3615bc3ab83fe89970d345c980df1ef513165d68a9a839b09c4137815f001a12dc273411787b6045a0d1c34905c21fcc20d81cd034601fc3cc876b0651123607a832288c31f2c2ed43f587ea1e8434d84eb05650fe6863833287eb1e843ce8285099608e215fc2bf10f904c62798130833b06742b540158a961f0406240078a1e11dc542800707ea005436586670f9e3904234853d0d820af441f85890122172a1faca3113ba2a540778a170182243c56687050d2e2f9c76f916d120215b40ce82b116ba0fd42304007942e143c54289dd0182243c5668a310e0a24b434b84771546131454a80ef22da006c76f89010ada12341598b5d08c2001400383f8898b1b2c2878a850cce1f3c72084690d82080415e831f01ca2fec2ea8aaf098a164a2c2c365019205022b3c4690cb5143e36586670a7611045a58743171233cc0688560897f14e47df85690ada03bc31c44b58a76156c2ae843d01a201a2256c53b0b09123e2f8870111810e3e1408238854b0b8423c4001800a00041c7405380a6143c6ef87230a36175c3d18653054a18241648071112d069e29f81a6884f284406089d68387070c082814887cb0f94508440d83d2423213ec84904f905160da8144871f187c21c43678a7e2c7213dc66b22b504f6335885a81fb0ad411240eb904e20b407580fd0fea1cc45798737027a075c06a413d81b6111c31b40fd81d601cc1de881d178e178a039c3bd103a20b4413882b05c6103407e907919e609bc42e873d080e01cc5ef40fd85c61cc457987371b0a036c2df84071ef648bc6aa40eb81d620b4776882b104e20b440e827b01d60e3c1d6840d084e174c67984b504de1fd43f48a651536273c48983670a3a1d5407e87a1027a0b0c54c857b0d6a07cc37a4427905620b4075838f075a103440e882720f21c5c3f48784881b17c4939815d0e0212b21c7c0eb104e20ac030916a86cf0eb483c8bc70ba62a5c53289cf0a3a3cfa1abc3bf0822103461740eb84f6010c40e882d104e20ac50b89dd01d62a8c0e583570e2e1cc40044357904e20745608a7310562b2c4168aaf0a3a24b483c85d319e6) (q (ReplayFast.packedGroup 6 0x6540878697138e1a2c5c282ff064a1ab401282e7008a07fa0b3c51d037a21e443d88490072144424382db05361d641c7410f94a6293c1078d11173239745e287590eae064c16d408f8d2e28041a289c71b2a1a2c19a81a7007e293c107808f07ee1ba4371802514b629540878a5f233e15ac3e680e502ce168c174858e82cf294c4818a4d064a05c2047cd950d1628041a289c7034e1b040478201140236543458345138e069c527803f14a60cd40b380811cee168c526817b098e297c0228025064a0c120bdc167140236543458527068a271c0d38a4f007e0cd40408e770b462934107840f0ad228cc22682e7094e108c2a3854b0ba60c940598025028215040e7817b030a22920b3c08f1b2a1a2c10e89a9040228041a289c7034e083c34b833502ce0b442638a5f0f9a39d419644c78d2e37cc34e42d18d160f240b483eb03ff138c52f4167898e2802047ca011b2a1a2c1a289c7066a0b440b3808f098e0032047c3350d1636545008345138e1b14168803f0d0e069c1078a4f0102149c73b85a303fe29342b4844d094e108c21f85470a960ba403483250166023c01241ff94020d144e383351b2a00fc12e868703fd1b160d386c181ca083c2b58a4e85a300fc343825f034e083c5278feb1f0a316c944414f85d21b5c6ab86c105a2053a0d9c1b30a0a26a217fcd950d160874084853f0fa61624812883f05fe297a2e8c5d10049131e40c868b068a271c082807f066a297c3f480250fd628cc3f383eb14b21fbc173872b1dba00341f58163098e0cb439992408d83088417488a30d0e3e145a846bb8a7e1e2c314821d05d21ab63e9810906aa0cba352c7e70bad1a663dd87d32011138e3f59109100d00f6335803c806700cc271468b8066436a259c0330965130e01984c28ae300cc2b84637806618da342c033236d05460198150801300cc004465b806625b21fbc03307ed194601992088c9b00cc86846438066441a320c03320f118f60198eaa8c7300cc69e45ab806616aa1b8c03306e10dce01983728c3f00cc4fc460580662ab22f9c0331251178e0198a5c8bb700cc41845ad806616b22ebc03315890dbe019836e8b6700cc51745b180662b222d2c03314e1166e01985b08b2700cc5494521806616ca28fc033150514560198a148a2700cc4ed44e580661f52262c0330de912d60198abe891f00cc376448180662ada237c0330ddd0f86335846e82970bf41f0814a820714ec03d8103095911ae2ae85610b1a3bc2126c62d1026357a120c241049a249a191c69d0d3631c410a832280db1c0403641cd8e1e073438643af9fe64102135c3af04d61bda1fac5a30c090f7e1d9859a83a708b40e9400f801e29ba1eec04500490f4e8af851f20c500ce3eb8033102e04e2019c03323190ec602287f100490de63f68a5881e3293c78f89c6806703c40194325949a1754529431981fa40bc1cc40f181e21a92071c4e501c503c640b848f01e10b061d882c0861b09c411342ff8fd20092176c521148d0a7603d81f8848f0ed41378246850b33cc25a40cd819a154213ac1d91849091e16a829c848739946cd8b3308662d4c5978285184207a41868369108e147492342198ff60e7c74a8fb8804b009452842138a3a20ca102c34d05fd07e62b0832508861a2c91f41cb8b1a15420d4c7571a6506063e882e708f21e948008de70665055628987fa829b0b8c3e6834d07da2ea4863832c81d31194006405b8ff62e6c1378cf2807b1f3c35d40258b4a055440e8025010635ba012c155103a2a8c012803d0fd628ec1d6870115e900f60748a9b02aa0604543881d15461f3c0d485a5152e190c235850900b6190454f8a650f0631fc1d685d30b2500967248a9901d22a6c0aa8181150e207455187cf007a28242d2802513da1e0c7608a9d0cd60534321846b0a1247343b28204829b00f45048a99004a27b47608a9d103a2a8c3c183ad01020f740a640258f2203a454d815503022a1c40e8aa303520094550803d1412072c3a588b9037e288c19d87eb14760eb409281f901d22a6c33587910f9e169454b80250c863fcc02e85a9239a299412382431a922f120e5c0e9153605540c08a87103a2a8c3e787e7153a072c0c08a8701d22a6c40e802515422a8c01e8a090fce2a740df8a230676178c1d6812503f302040a641cb8cd6169454b864300ba14242808a650e1a1c5c614418182aa16942b2881d0c7905c673286f282ab03a454d8025154200f4504881d154605c40aa8343039627b20aac03d141203a454d81710fa20554543881d154606a448987e7153a19ac6c88375075a0f6417385af11de0e5442e89ed03f207340c0870d0ad6039419986ad1c162a64105c1e9010906060748a9b02e22074551803d141236442d789ed0fce2a7438b873118ce2a620b8ca23105600f4504802515420cec0d4881d15460f440aa8a870b4a2a5c09f87eb14760eb44898a9f0fce2a740c0820b153205c42e987fb24e61c5c0b68f0705b2195c3cd875b18ba0b6a0b8c33b07a204fc48686550a2a0a7c0b882d908da3c1a0b8c17102de0bd2105c1a901d22a6c2d28a970a1e38fc1058a64830306a40128aa1007a2824074833b103a2a8c3f38a9d07a2055454385a5152e04fc3f58a3b075a244c53b8f3318ba39940af8181153238fc2e98c7f0edd060619d87eb03d6) (ReplayFast.packedGroup 6 0x1fec1cf86e308821a540ec853b053a02cc17c80931b990fd6371850f007e0fd2292c8a71595145e069853c89771fa41fb4497892e12ec03444b1844212c2277c3390a2513ae25a834f168a187a0d9c2e9200206cc316858889d30c2c18781f506e1115e1ee87ed0bad0fce3f683dc87bf07142c243938726034c7c9439387261eec069839687271efc347869307261b8c88585d0873b0ff41738adb01a6416c1ce8301209a17442328094871f1fac176436d8cce1b3458d432f8a720cba184c3df07660c2c184835f81be0bfa0bbc3fd02ed0d3667c838e865f144403442ff8dee416c165426b876635545c980df06160c3c1a5922e81970ff464e85390a2201a406982ff04d6032c8bc81510603141423f800c8553178494d428d835a05aa11fc17b22e2009210bcdd9196244f429e42058d4a04e20efc5a31741060656d81810d3211fc069839c83870d3417085490ad602cc0729135065e050411f8226835720740884019816e006203fc7cd07e63f9c03f808305c20f743c0853f20020e3c19982b51aaa1c4425e806509ae05ac3fd8301016105a63f68ab28223296c2dd8a58802318b43e682e107ba004429b807b200202c428b8589035605a41f6881109fe05ac031857480231f3417081c30c4a20440088111065a0d2c11341c3903618b429f87cd102a05a44cc90010b1232ac23284ff0a420a342ba820501960d7a02cc37907b9011e33587790e1e05643e682e107ba1efc1b381c302d2016425e80471e79070e33587790e1e05643e685011fd212dc70f923f0ee2018c3a0405b8b42065c2c683ef1f720a1439c805a834b1d845b7419b8d1a1a4c371894c81272074500408f80da1892028c5490ba648fa001ca01008a1a2c6ca8345138e0694022868b1b2a014452b8a01068a271c049808f0c7a2b442b2819b14961ba401f85a70a5a3e8c40f8a5f0ad213a430e89c7011e000c2b6419b808a1a2c6ca805114ae28041a289c70126023c31e8ad1103e297c5fb8cc10c36066c001c69f0552085c00181de811f113404784ef111a293a049ca01068a271c0288a570d1601140e18a4b0126113422b808f149d024e5008345138e365434580450126069635d8a4e81272804022868b068a014452b81c314960db452d809317ee18040d287ad14bd0db652d89c709d6293c5cc87550a49070e028804503860db2275c62909d50db61b685259036297a1b6ca571766296a0e1c04514020d144e385a706da0cc41b6844114aa108c5008345138e365401f8045089a070c02286730e2e17e420787fb1f7228ca1b6c68b008a28041a289c70b4e0cd46ca803f00a2295c2268a4d081e28cc40d8a5f1be61a74100836d0846152c059885286db169c01f84a51db214a429286311f72091a027c2c706d90136027804c85130f6414443e78f9a0f9a0fcc53b03f10cae910832a83ff1f3c0ff456f80c61cd22a0c5b50bfd13062da84c0897b16d425e416b8b6a05aa012c5cf004914f62e5802481a7034c012415b82b6009229cc5f7004914be2e180248a4f16f4012415d82ba00920b1c1630049147e2e080248a3317c401245118bea0092282c6330049138e3138024898f188c01244bb8bda009225cc5eb0049125e2f48024891b12ec012447f8c5e0092239c4b90049119e2a0802487fb14f401243f78a720092026c04d08fd0fc63c8921a814f150c053428986a60a22018c6d7006103de07b848c87cf0b9c2c543c58fa21a9a063c7cf018d05fe36e817e83f30f0c0fc438f8fa618621c6c0670c7500be174802e86d7107446843318a76231a025c3c5009503b633c80ec8657119c82043078dc6125a00cc01907f90c161ee8330802f005c1f842ff80ce44ca16ac01907190b462d186bc844719a4111424785ce0c1a0ffc66b0dd5073e37192328387167431f41b38f9a1f620d3cb690be5065e2fd85188277199c09d418586d6164a0a7d1310b49043e8ae8480820b448c28f40af815e187a049c05114ae326452c408f8a7e197a028ca01068a271c0228d950d160cd4028808f1495014601f85a703860142047c3350d1636545008345138e023c0828800811f1a2c6ca80451402206c46e8335068a271c40584771036023c51982e71f2e355a047c37501260caa028c221007e053a022cd950d160cd45008345138e011452b82211016083c0288a5f124e1db2028c80b149e08843f38a5900a203940828ff70ade1134580405187ce355a022c68b008a01445278e7514020d144e38d950d160bfc3564051821e023c36f40459402023c34b8345138e36543458335008a141423987d30eda0b9c5d28dbb03661ab2022c0451b2a1a2c40c8a5f0eda1f9c52c872b0fd2009433e8b1f00a2091a087c08f0d2e1804500820f0d160d144e381090fa6365429f8589012a11340228a531032297c5de860714b2009439583f70b922c7c2fa82d50a5e315c3d840459402294c0478a4b0d2e0d144e38d9504561a2c52d851d021e1f4c084853f008a18046e48589149a113404a84850072212443d81850cb2065c73281bc830b174c192817b8b920092022c68b14020d144e3808f1496296c087810914a6147434b8d95066a2f1463f81b50ba601142268095090a00d463a81410b2215cc44a832502e3173401240459402023c5258a5314b62f146ca822b068a240c63f817302ce))) (q (ReplayFast.packedGroup 6 0x53a07cc0490676024c50b81ad0d16281c4168a0b00d6349c07c8317100d0bc601d82cf80921c142778514858b20b4302403b8d16207434582c503121f9c3f587e90bae0bb4579803b038a032629c80c8858b012419d80931b9a012419d868b15e600ec0e282c5059e14e406489fe859f024c74e42c5812636aa064c15d0192063215ec6cd007e0f5c0068c6f07bd065608380f38b32255202ac7b502f501260248e430d15012602a8049029e1e440b88a25031e06243f380330e6203cc63f87eb0ba6190450c40f380aa1a2c4fe85b3068a01240a780f302e228943c8818f03121f9c01987e90a3a19bc38288fb0966180412283fd02f2041412585d30a72144432c819500d205bc2a68e4c849738fc0bd847316f906563098bb70fce147432c81bd05b621dc3ae84830502179c267854682cf057429e40f38d1620b402a8049029e16cc4fe834511f612cc115868b144a14740798c7f178a05cc0ca81bd02ce207443d8a290312212436686670fce00e401984870e62185a079c80301e508be24b8467091a131c0bd40558d1620b402a41a9879208ba02ac5b30092053c0d682df13fa28940c7818900aa043c38288fb0d161f9c01981a9048a05e4121810483531f9c3f488fb18fe2f143f585d3036a090c50c8a1f035249ca117c51d100631fc5e281b502e6065420d82c30f461e8439287230eba057a0d4c15d0a890616239817a825b28643f887eb045d01de1e084908093012402ac18f03121a2c3f583ad143101262d981a905be1c140b8818f031212cc01f8185025e1664514875500aa0124211869b089a04b425240498352063c2d98705030a04bc16f868b009207040e28a2903121d5403b810f04960af450f424b8b661c140c2812f145206a416f868b009207040e2818f03121d5403b810f13fa239c33b412d885214c202ac1a9031e16cc38284b3030a04bc0b88a2505be1a2c02481c1038a28a40c4875500ee043c2cc8565007e119412584a509a613ec2c3812d1c4e04143f4805507fa174c0bd424b8352063c2d98705030a04bc16f868b009207040e28a2903121d5403b810f0846092c15ec179194619ca125c68b0b661c1402481c5031e06240c2812f145206a416f81c10eaa01dc225846501061c142cc84b3007e148c6b084a517e613843f483fd060205ea03bc7050b3212cc01f868b066a1b8c1838ed900ee113400682cf1c72097a0c2c5b30e0a05c4122868b009207140da8a25031e06243f38655006603b62e99272809316cc0d482df02e2063c0c4804914521d540768185048a15ac3f58bad0f4e0e0440340ed8b661c14259868b0b32092c4aa40498b661c140b8812f01da113402440ed8b661c14259812f0dae06a40b8803f066a03b42d18e2f0102136a076c18f0b661c140b884b3025e06a45128189030a1b5c01f8335020a03b469384a701ca108c61f8d528463123438641b18fce00ca0d6c82b0d1506a634587911c85063e40e868a82e320b434540558e0a06142cc84b3007e11dc47d89fd066a467c0c781710cb213b428d854901860bc422880550cee1e4c45b842d08be1a6a0b8c705066a05c20c7c65502e306d467440f98e0a12cc324804502360b7c0828137029e00fc2b4844d0fce00cc076875509e61d7407c818f0fd604fc5148a190dae017425387b50846151c1d685d30baa49cc71f8bf3028b057401240f98ad215ac07c82b1067603d44348b5d244a005209bcf330c1a147472e8bc5175e186c2b58193093a1c7416d40ed820a12cc3828649008a0cd428684d3026e02040e085310a66137401f8145036206b40a080a501d9051638285650462039482c81c902e104de32484d30a1a041416f8705066a159409b81a909f60af42d5814f0a6a137461c83dd02e2062444a860d028a2f1215ec1a909f6143432484d3026e12cc382803f0463041419a8c3907ba0624306890d0cae174c0da82fb02e106a6082850d0c92134c09b84b30e0a011419a85650a6214cc006844900ce137401f82cf035230bc24f8147112a30e40b841a98c920114259800d059e1c14299803f0a62137493b84d3066a1b8c12f82bd056a1c443fd83ad054504de2b2864901ca04dc19d82450ad504de2b280e50ece15aa076cc39004900ae37c822b0a8611dc3f38ab9142e176c55790bd0e3231ac1de821b0846076401588d513ba360451880ed05360dac25f8d83152a16345b38137197103b655786011cfa32e454a860301de14642b080b308f6049c32782330f450376177850f01a2081417c80dd0e2e20b400980ed0e2e1f9c87e8aaf13f62b2c5608a9513ba149432083a119321c6c797851908ba072400d80bf8c0602fa076cac723aa1fa428c864081bb0344102850f105a03745638ac3151e2aec4eb8aa913ea0e443068f2f0352399c3ce856b058a03b206ec6af05f208c406e42f985de0d0c05742318ebe149206ec0130fce2abc4fd8acb152a27740d48e670d3a3cbc3ce904f01da08c41a040d185f202241fa80dd09ea1b8c22080d115b2391c29d84a906721c142968044867302241fa80dd09ea1b8c22080d115b2391c28a85130672178c2d9852d91de0a8a068c0dd09ea14ec254808907ea1ecc3dd829d01a245e45c487fb05f214b428a85130672178c2d9840519c514b619a8705008a14a6202832c85f3037427a80d11712) (q (ReplayFast.packedGroup 6 0x1f41834213878617e4081c59b0205058e03283c30bf6084c167806507860d0440c821301b233cc2fd85f90a6a146459382a31dfe19840ec83ef1022204c0b1850b089a007c5478fe31515084e03283c30682206403d821303570b840d5830f03b219d452a421380f60ce403241119496296452d81110426295a1a0c0650a320cee3f4817486730a8c1e185fb067233ca183c307061d0ce61718eff060f07c434242fb8c06181c54a4065862a38fc032881b05f6019440d8ffd060e14ec3284307862a38fc183431d85c20c5e187830b06960b5a032c3151c7e1fec39585db24e6036c032853b1da50c5602c88dc860f3bc43fd407f85c20d9c008c07f00210bee3fd92731de2036c31b42f18a6e11aa176c59d09590b7e239823e859f111c81a411382b21de408942c58fe20bb2160c0910cda2fba14ec5a109ee0fbc316902b1a350a6e1e1853b05390a6637e8faa851f108c33b8a5483631d5c5b7419587ee065472380250a7a1354809419587ee15742b0865d09aa05ea0c7c82d105600543fe87170c820a8a0c4c21506da110c67990a2830f115434941818e9201a4679855d030e1fea033c06700ca49cc579866b075a04120becdc91c0213345c2417396fa17ec0ef87bd0f6a0d4c294403b832a00ec1d6806080771fa40ca85190ffa150c3fd871702fa201c3f381b100c200ec23b80f90b8a2b0c34b850f176e0fec45f8173022e11fc14c417381f214643fd83f7024205cc3808df082e70a3c03481df087a065c2b086471c8e0b2c4318349066a0622090c025164a0e6207cc5190ff60fdc939873702ba051428081170aad00ee0be806103621fa428c87fb032a0fdc2a1803b01f249cc39b815d0aad03e63f388070e2e1fa42e28915158624846db8697176e2f1463f87a3036a05cc161841b066a03e451582e703020e5432384a081f31d740ed831d063603e416d812103a622a42438675053610ea0bec7e90a321fec1fb86010c1a05ec29e82c102fa489c0c782c51711063e28c83f70a7a05ec0ca83fb1c522c942ad85610b22063c7238d5500c105f628c83f724e638fc0be8e290ac10b0628c87fb07ee14f40bd82c124e60b160ae80608583136473587e7151e1634863858683631fa428c83f702f61fec26c87170a7a1ff42a188070fce01840ae8b8924e601a445f8391158609e434b8bb7036211dc65c8299951e19cc2b4829b06d506c65618921122a2f1463f81731a8a179414c88c280770f243f48195031e14641fb87fd0c02201c3f380610c820eb41ec811723d21c5c01d847f0a0205145c49273117e245456189211b6e28ac54783ff0cea1e8c0e9831a832b1ff42ed418f8ffa0184071c51907ee190408b83db080e063c2cd855d01c60b04723853d0a0200920c7c51907ee0c0428b41898fce41d20b1c4d70981043e33386cb08d2171a01ec4730e2500ce1d380c9082e045c006816319410016345882b000900c60e08194800b0bc4345803d16fa1fec345881d03121fa434584b3007a14e403482d30ffa063c5be82cf05e200cc416803f000a0cd40d880310c86043c158c27d0de206b213ec7bb04cb034c1cd4031807e1b5c1eb866b019222f4006803119e1063e345803d16fa12cc16782f10066073c40e8069031201243fd403d800a00f434582f1103a20b43208642821f071c92d40f38b3200fc5ee80f2807b1a2c40e803d031100ce002868b00660b12082c4731d4100ce0c78189000a16c408285a505e212cc3f4810f0a721444034826500661324358836d0901099634580050fd214e4288806905e219ac064838f035b09bc8ac81170a5e47ea087c005031e062417886490c820e3a082c18f031200142d285b105e21a2c41686050fd60bb413281050c82001417884b30d16174c3f385d718fe181c29c851100d206b4597810e84cb1a2c07581b0846317842ef83a505322272117c5df1d3e153a10ac6671991075613887810e1d06b616983a904de42ba0b8d1b5001a119c271817a829f12342b7822e81f31d7433240c98cd61dec118403980721c32024c7e90a7100f63f48510807311cc0344005800a012419d8093142e0bc434587eb13fe0eb43fd80158fd21462002c049067606b416f81050126285c17882cf000a05c450580150e963844709866b0e1a03e4097803d2216113434681d4802b00e4024833b0d16024c50b81ad0fd627fc1d6810502e2001417882cf01f21fa40a780c90d16012419d84b30126285c3f589ff075a0bc419a8215002a01a20a7c09300e10056087868b00920cec2598093142e1fac4ff83ad05e20b3c19a82d3002a053c7b987fa842b1fec288806905a6335c1b6918704b100e6024833b035a05c40498a170fd627fc002803901f101c6288864080731a2c19a84b3059e0bc4024833b141610640da809305be00540a7851d0cb2174c3204015807e04bc12f8c1d141d00160d6810501f2159416f80490676024c50b868b0fd627fc1d6882d141600e47098049067600e450784b30126285c167811b04560bec5db88070c261a7434d8215056201c44348b5d112e099422f8005083a0052132c51d04ca3dd201cc4b300920cec47b82cf023608ac36686d7021e053c2198d9b1666147424387c10e4a09f401c42fb80920cec47b84b30126285c167811b0d160cd418a869d141e1b3436b810f0352) (ReplayFast.packedGroup 6 0x40482d8af5098e00320b5c07d0df505a6155840082c343dc30e8f1280732bcc01c414f8fd219a4398814f097205840b884731f71058625c87fa822705747e1410189720162047c67516a6003a043c1e12179016e06f920280b3119c28b404b851a0f74047805b0096016422b87310cd211040cd870f0c4a20241a7850f0f02089c408874b010e16cc0b582c4810f143c2754059811e05a402d828d00b2462c33487310202021c25a85a50b26130c5fb41018cd207543e4877902262c2c0b083ae811f016c025808f0202110428781810e6219a41a7819b13ca1c3c3a588090c4a1e044088227034a286c0b5876c834b143c5a28a568203012c02d8169008a023c1ee8a53149606cc52b805f1f7e069452c81010ed906967ab81b314ae012c047809302d201145298a4b034a0f7402f8a4f1f7e240c02d881914b614743a68b05193220cc7ba8e590502113438b82a10432174c63f86590c02182466882b30b2208e40dd89c68367012c047809302d2011402d81810ef204441d88a328363074c119831b090a0f343108462830329641f9808e822719a43bc870f02b21f240898ec30d9a0c0c07e82e9078905ae173905d0665044633484150a7633cc07b40878e02021a080c669012603dc679841510121c1a07bc6690e621fec1cf8fb908861584059818681eb33cc2fd826f035615ba066c2150cfd023e52f918f14be1fa4047805b02d61cec0258169008a14641fb8218811f023c02586b8811f012c50b87e902d2012c1fb82851b99016e3b6853b051a03d406681970b423ee41f780f7011e016a07bc1971f7216343e5881903021c0414e40cd94aa0a3440c804b02d203dc5bf80f501260f745258a5314b6295c088851d0362467c06681bd138e040450d80b9027a08e4159860903722f1209ec5d91e7d03362c88565019a17ec223833082030fb456d82e70f9640043f7833306e608740d9862d0412266207bc28d07ba04f41bc40f58bc6293c52a828d0202012c0b48045179609ec049829315d20f740e480e50ad2016407a82e70f9a0fb41998789065a089c115835514ae2d6c8cf845b138e006c02980be81eb01641468101009605a40228bcb04f60f741498569012603d457481c906ea072c0428a1b03c602e407b41cb8ad211340e480e5221e168c2c081cb1b9632442e98cf30ff209444f9405980b20a32080c28d07ba1fb40b482930ad2113407a810114b109ee15b828c84a307645ed865304de00fc0da850d0af6052412884aa820304043e4827b0ef219ac1818c09044903d614683dd02d203d42d286050b26017c25a87ed027a175a07ac169051a20641ba804b01260f7402287ed164e2f2c1498a55149e292c52d8a59010a07245fb8e99178a39740f18a5704f603d209ec7c902790a4e0b4820e837b1c8c42640f58326293c48180751436046c07a82bf03790a3652f828d231d0a3e3f591ba851b14ec52f87e902d22374142c5190bb61cac3fd82171f7108fe714823e848f1f3c09e423d832a14f40bd85911c8e38a431b421788e6034c01242138b36391c058855a83f3057405885610ab6035c2cd416b82d2176a031c55b087a018c723816a82d3206c0b441cb83be16047dd41698bf205a42cf853b04d906561fb8e2b02f505a641481690bc505ae7dc870103023bec3fd416994be1fa40b4406380c60ed41424063a4e6018c1424169839605ac2ce85f900960fdc31a8e47004a14f424684e3001a06540b48708839705ac2ce804b067617e41fb855b0c6a391c058416b905205ac2f141ab8de212f20b5c6a3009617e446e816b035638fa0b5c04b02d606ae0b4819482d723742fc927302d606560308a5e82d70fdc0a2815d1c52404c29e41698bf206547dc412b8fe228ca081c2db093a0aac14040f18bf60fdc03282df0ab903663f48a73152a114c30a856880eb286c0788a528097012c1d9876c80cb0fdc03a855c8097012c03280d90b4601f40fc830f03b214ec147855e80cb0194025812b0bf233cc2fd853b07861fd40b482e11e4611e40208103103201fc2378683051606ac0b5865b0aa612aa0b5c47509fe05aa0d5c53109a605ae3bf87108207040c0954169868204aa0b1c2e300de189420a412b80ca49cc06d87fb0e2e38fc29d8561084601f418781d90cf62952032c04b00ca0f7414d812b01b2168c03e8c7703b214ec2af84230cee05a2095c0650536206403d81ab00f6019414d881900960ce429d87fb0ac210f4183874880cb012c03280d90b4601f463b829b03b2058c28c853b0256157a0b1c065009601f463b81d901b20a6c2d18fa50ac60fdc095c4230fd2423a032c06502071a8c28c406580f6012c032856503950196025807b00ca0a6c3fd829324560c7429d855d0ac2122403e830f06160dc411e86bf09ca304a032c0650bb502c60128dd90a7901d61fb823f042e156a032c5f905d9012e03283c3009620642fc85fb00ea0b3c28c85d31496296c5278cd314a501d6025816300ca33cc39c83c30bf20d0c03f81028097019467981630bf614642fc85db0162165402587e90219012e171885d04de012c03a84bd053102c60b180650bf2176c679853b0bfa146403d821306860b843e9830f0ee20a2c80080b102560a340b5858901020f82095c7d305c2012c123812b05310d0e032834180f60f0c19cccf3060f)))) (q (q (ReplayFast.packedGroup 6 0x3ee247918704bd03e600183570ff5033e3f480a5019b0a3c0b2409587fa15fc2c18095018b02442e840af801600543f480a5029e476c3f58a3f148a27fc51b82c9146902ae1fe817b0a7a025488940a38e720ff400180ad01460614012818d06021c0c37f840b1ec90296052809b88ce026a052c003075a14e42888af300d209bc158409b80060eb43fd9273028a12343818701022e37c203fc3fd10d501d630391da80c7000c0cb81d6802b0184001801506b20b8c03d8bde802b0054005804b0fd2146403189610fce00ec5158803238d018e29b858d0aca018c2a8404b80060eb43f4851907ee03e40b39272802b018400a804b00ea01fc00587e900060eb429b80f9047901fe03f806081270fdc2ad823f0ab901fe005859b0fd2000c1d6851901f2065203ac003009601cc030404b809612ec00580150b360a8c3208ef10ab5012e02590cd002a000c1d6800b0c821f9c554803b07920bc438086d88097012c00590cd00060c9c67986410d6e1c5c1c887e707e1012e0018359077a002c5168aab00760f241e78a45036e192c5c982cb055a0b72022d055015d007600e8a7a805f000c1de8d04803b29fc502812320e1002e41680038bc600bc40c800b005e00741ee804b042e192452683250a8e108c0018a1b0fda29643988669184a1a3403a812a8007012c005802f0126000c10b864907ba293419285470846296c07386b31bee011452b801d0fda29643988c2503b20bcc037807f0255011e15d804680ff0f743f68a590cd207541ba8e652046240c03f8a4f008e1f2c29f862d113604a41d28a4b050e09fc5a6407f803e116c1dd821f064501d617383ed0482198a022c04b005e0f740a181a1064a151c211804506f101be30481db0ca9011e43682b301f63b7a022c01d0cce002c01787310ef20334612401d8bc6002c0a18045005e024c1ee804b03422e1c08a8a53064a29546cd8df70a8e11441ae840f01c100462ea80e70a8e180c00f8cd31dc2081c08c400b8bc600bc008881b00de1f34170807510321cc43348b9700fe1e24023809b003a029411184c501561a2421f800b031502ae17087cd172e19a431582730156329c38740a5876605341f3409b814a3f02023c07f05c21de4023815913320ecc2808af5089101d6008806f05460b8401787cd00960ecc1f6814d04062ea418484cb05960ad41fc406f805e00441ee83150cd201bc230812a80df00bc1ee81a100220c54398807510362064337806f04462c9c2ea8fd50a8e108c2ac8c25095e07d42628a4f08ee007c0e48c390c062f6c20e819301361e3c2db816f08721fc40a98875115d01be01783dd0342004418a873100ea206c33482ef06ea0ecc1718c9d03aa058c0378ad70316174c312800d03ea152438681cd096e026405984af172601a427483c902da046c062886510e62c9c0678655032216da067c6031e36091203ac6690f921de40ac813b0e1e03f41818d9d02d63b0a008c07505c200bc18a81b903f6152405980cf06ce00443fb8316819f085c0fd802f07ba06e418a8075028605fc3e68789019e1fc42a48a390c062f6c44081b5038627120dcc143005e0f740dc81fa819f00bc0bf82e1054a011c3fb8af30156033c7f785b883f7012c01783dd00ea05fc22c40758eda295418a802f07660b8c037862502860f740d08209165e294c50d8a4b1faa02cc185833500ea1f2c1268f01102a00341e484650a7e307a03ac1a10286294c017831510320f7452d8fd5016608240738f7b165e292c50d8075041e293c0fd811b0caa04fc52b816f01720b6a10bc14315d200ba0fdc3b3005e0b8c03787c90cd601740b181fa84130684017814307ba06e62ea8b268343012c526417f85c200bc02583b307da05341354143903600ba080c3c7152900be52f87e911ba06e4080804b0412050c10e8217005e3a94110402f85d2086410e86690e561b746248e0b08ce06845c781f302fe123429c815b0ff60614462802f0891088646e8143043a28ca10cc3fd0fa62e5a0a1c1432321085e334872b04461b6c6b28473221648fc3158218841323741048139042e08741c74217841204e41c7814391ba085c46e81b90e56034c7dc8467028608845cf827104fa42da110cfb9073209bc10c87fa8287034c7dc818504de050a104c8dd0412464410ec0d3043a085e2888467042d087636182e71f720e5c1cd846707d609bc0068069091a14e40a24185830a14f410cc53900d1082652f876d009604041048045029e237437c81b90f220dd45268a5314aa28047d880851ef239940f18369004219cc1188f42841323740dc918f0e56034c1d98c9d0dee14e42889238840f177c12441d38e0205da02cc7d305ce400406981d300b20c041f4901c83a71fe41ce41cb865e1fea00cc5d30a7214442a3854900d209e400c41078602041c2c441bd8c1a489a0dcc1010bb5061628881848367467c5d686110c261fac0428e6503c605c401082a121d5069e398870f0e1a25348858c24829f069c47b41019052040208ac5dd1cc5040652f811514be23740a78100834b02cc24a410194be040408a41818cd61f4436b822105d21f92080c1010bc505c6159829f047211b461a410186ea2374324804b1206293452d8a550fd204040018a01233e02141038f7903c60d8c245410187660b8c25c927302ba) (q (ReplayFast.packedGroup 6 0xc019838303b23d8c05982e1077a01ac917807f0cea1c5c3f487fb0a3214440288a3680ff000c1ec8df080d7000c1c181d9077a3c8c3f486750e2e072a030c00307b201cc00b403380c2420c3f580610066373417c806a80670184001800f00fe0a8c0308033001e002c00187270fce2aec92f8bad01ca080480f407f8b5e432a030c061236201b400740618fd60182018c109011e00c417e80e880c30184005800f00660084036800306a623fc4ff807f05f243c4042407f946e23fc189807f0a562904226875505922eb451a83b91142023c8dd8a39100e067415383d4811f166429f8adc80ff28dc08d880f030228e409b8a3480c3003c030806d8fd201ea019c00f001601b40198aa513a6283453d80c11faa1fac51f807b8006034c4774033801600cc03d80451d4a01aa03dc00b0066003c001807b07221fa4151800306a20eb41ec88ef1a2a057420d8cd700d20b0c2888c3c80f716bc1514033801601b47768b7f00661fac32689c513fe28dc5fd919f046101b603690830fd20054030406d80da018203cc0030a6e01e42c687f308ca460203cc00306a213e203ac66b0fa21dd2036c00f0016000c4778d15007601d4036804480eb002c007800311de00ec68a806d06ea01aa036c00307b20eb41a885af19ae106c1c88cf30586222c320403b85ce000c47783d9075a2174679807924e5003e01d91af001e00ec8d840198152000a007c003001e00641ad8029077a00ec03087eb146e28d45a98c7b188900860058eec803300ec151803b025a002c01d800516e6008475280188043002c01d8005001e046c5b98eed00da1be400183650fd627fc51b8243010a3de47328a3503c607ac01f80210ba608c47a186730e2e1fec07c83c108261b5c07980af02c20f440af406d80c200ee01d8033217500ee01990830066003c001803b00da00a477491e903b231ac5368b5314fd01b61ba800500d72dcc3f38dcd212e021201dc033001e000c01d80291dd247a40ec808f024500ee019800f000a002c1ba8eed00062dcc3f4803b0246373404281e303d600842e982311e8619cc38b86408077000c1b283ad0236002c28c83f700761fec3f383c903520fec0908a6d0b4604d43808f4c809b01d44ef401395e6000c3358641019214440d68068801f004c1518013235e004c096800f0016004c02680cd0fd6278c3f4809f23c243e2026cd811d4a28fc47f801993fe308c042401380262c5400c8013001e002c02687e71552275c00e87e900b6094c547405b85c6000c1d680cb00b60b5c620404d801e002c00c82e300063bb401d83c90c9648bc03d8c40803b0e448e5401980260dd40078d810032249455a8ac313ee284c83f81e909bd006600780130032289c51586a113f9006600780130006006400e90831b9a1f9c4fa840d13ad0066007801300060eb46e690830fd214643fd87e70e2e0eda009c04b00261fa401c4013801e012c03f800f009601b4009800b001e012c00c860d009a01ac83b8a7513d610344e64013801e012c3f48039002601fe55a8a2d13ee2a04509840d13b100e600183ad05c6026c29c851100d209bc42e86f7080e1cfa009c04b001e3604009837500da00e4026807f0122274a03fcc5d13d6281c2068a8a80db289c50f89fd138627840608690809b002c007804b00320dbc3f48d8100260dd401c804d00fe01b4048c9c1041626fa03fcab10eaa3422036c06d081a01d67098b45141d01b64ef8fb100bb35041188bfa809b000c1d68d81001619ac092807f0f9e013431c806d05c9013611282af05ba0c6201cc01314f628148f3808480332a945128a7913a2282c20689ee802f000c1718aef10ba037c0cf40158a32026a007c00f014e4332007c0a7235e029c00580cd0016003c0538017002a01d4048803923b6184430991cf0fd62dfc51f8a19138a29043aa80b90d3a01341548170802f029c8d7800b014e0334053800b002a476c007809100060ef43f491cf05de08ac3f58207147e28644e291fd007243e43aa8c710d3a006402687fb002e306201cc03900ba1df418040a7800602441ac8015006600b2048c0a7219a029c00a800b00060dd40918eed01fa183485d92270016005400280a706ea000c0918eed01fa180400787e9029e1f9c6e687ff01222acc0d98aba81230ff400286d708d2054407280910ba210d401a87e713ae109c09340fda17603ee0a780050fce28ac4eb8a1107a2208464091fd050608c421b40af947e29144ff8a410eaa06ca02ec7cf0ace32bc02e40a7806600540058005029e476c3f58a3f13fe28dc4e2810b010a2fec141823080671fa4052400f802a000c019800f06b24334016c003077a0b8c431835f17bd003e01982a30006002c00a87e900660f940a783850a42048c01680fb014e0f9405580af0c02003a016c3851b6a1344099802d0c1a317409b40fb80160f9407d80a78ba6029a07dc3fd07ca053c1c280af001e180429e809102a1003e00790bb0fce31fc559847113ad02be3f38ab3166629b2019c00b006602bc066403980060d641de866b0d6e14e403e9197007102be3f48033000602bc1ac83bd002a010c04f848f01f614e42888d8b00d103ee3fd87170fd628fc51b8b331469027e1fe866b0f9e0dea019c003015e0d6400a804305c62f7c06f8aef081203ec04f87e90065) (ReplayFast.packedGroup 6 0x2c01a8ea500da00143f48013001e19045c487e7038a05744908a1113ea29fc0c680b305ea0bdc0f282310a91015e03682a3006a0084035806d00ae174c05380130236184c30887e7000a28444fa8a7f1b6e38d432c837d05b5029e3f391f280af000c1d6800500d6002c0a7803500423a9403687e90026003c320871717121f9c0b681c502ba28444fa8a7f14da36dc90d818d1c6a1e8c3ad80b3058e0bd471d823105d6184c63f403580da43343f480130006003c01a81cf065e00fc371836500da001400583ad0c822e240e2815d00ae063405987e714220bdc0ec82610812224a01ac06d006a433204ac6670d9a119c29e817b2216056c8c24035800a01ac0a780210006004c1b2806d0fd2003c09180950ba60cbc3fa836d03e60b4c1c681c704ae00d43f38a111bee0e445158a6d1b6e2aec63f87a1090a31c43098d1708550256001806b02460eb41ba80050016053c010822b00da1fa4009800f0c821c5c5c487e702da07140ae8a1114da36dc0c68c290f4602cc17a875d04fe0e1c118842f0a9d01b63f4800f011246bc00787e901121cc4002806b0026002c0368ea5227e476c4f189ff1432024404d8e3f0ba6025459e83888137000c1cf8b7d05e610fc13a4091811219a408d81a7146a312409b84c514721df435586a905ca0ff408340898e62000c04d832f0a220222036c66900060d9404881cf0dc601b204bc32f1c7d024605280030e6219a462486cd18aa476c28e8077007238fc19781f305a6470458c4077806a093c281848680d7004c00787e907ee146471987e9001e01140058013219a018628c83f70c8209b45c4859103f1011628c800300d238fc5be844308e6008a009c04500c2004a022c013001e002c001806b008a113c7b183830692037c0fb87e908ce0cbc67c834d004a14f428084990c8e1fcc4ae4045802601143f4807b21990116005806b0026003c39886690fd201ec02180451d4a44fc4ff8a3d138a030403b8091109638fa048c003073e2df421f818680ef278c4ff80c111fe19a437c866f034e28d43a581fd0a3a30a411781bb0502179a021c07b0cd2000c1a880430dc6382c0f9806d865e01da021c7310cd2010c026c0391c7e00f61978511088a393201cc00316fa0efc208803d08e6025c5c78256805f14641fb853d1c8e1584220809105d2166c3408c8e805b000c612844105d2139c0754013802642ec0168013001628b44ec8db51502003c0258a13005e27dc3f4803900f2291412d8abc809703046a0908d073e01b2016c0132176012c8d74013801e002c0358013009a1fa41518003077a00b41718407072e037c0ae866117120cbc320407987fa05dc3e780c700f101360018013077a002c0078e3f0fd2012619781f700fa062a009c00b00d601247528013004202a40de8021001601ac0248ea5002602a430087e9001e0ff40538deb011e174c89d80ab009a27f2055c25517f6275c83689d481531f9c07d8a7e814f1fa4009800f02ee1c041514079821e14841e94013809201ac0058ea50006003c39887e91b0201e419785110112278c50c8013012b47848d640898cd206b4246856e80f338fc04d839f0215004e7528013021644fc4ff89c5073e3204060806d9c7e07642e9854d1849004e04d8539002501ae007829b001e000c036806b00f203746e6407980d601b4005859b0fd20fdc28c82130ab901ae036800f001601e41c887e90a323a5c035407980da003c3f481d3219901b6007800b00061cc4334806d00f203ac220819b0e1e35ac3f483f70a32092a03cc00f00061ad400586cb0b361fa400a851901e21912036c00f0cd21cc4001806d01d63a5c22081970aaa14640cd81aa80db003c00187e90a3238fc0338b7c8093003c024802f80fa00ba024c00b009201e40448eed037a01b2044c0790016012400780d1219a438c00780d10016000c0c4853b0e8e2e2467987e903f101e60058049019d01de03b8e3e80d319a43988003069e06240754049801e002c024802100d201e43f4806d0c02022404a8c9681130ff4047808903e60cba04ac049004201e40368601000a1fa41fe800f012a07640f9832f011e356c6409244812b002c024802100f201b430080690fd2003c04482a28123000c0bd87fb09aa2df2044c3fd00060eb404486e3011e1fd4197851105a60b341c682290726101c12c408f80060eb4089853c8113148405580950fea14443d984450d2501b6036800280f301240348391001e002c044806b8fce000c0c7921a80d30084024800300d201ac303806da19a1fac07d812280d701a4002800f0d9a01240bb806b03e60cbc0368701192d01b6005800f00d607640bb83fd0f9e199c17982f7073e02cc3fd8b890e8a0b040a885050b524334735814480d70ff4333868f17ca1d1c5c4832f0162057486640698f9e003c36680490a6e45148664049801e0124034806b03b207cc002800f05e60e7c71f87e9065d01ae007806b0cd21cc40058c251c161b8c290910b191a1c3428485070fd2161c1fe80c480d7000c04480ea80931cc4366821506da382c0ec804900d31fac3f480a513fd012614b839f1c7e1384024806880673a94105400f8066003c030c7eb00da2912028c003037e01e40754033806601448414033806601ac028800f00c246c2035c00f04d2000a028c7eb001e))) (q (ReplayFast.packedGroup 6 0x14641fb80e30ff615845c48e470306022c1cc40158016003c5578a1713ba004c518800d0cde2b2c496822b002a2a146a080c1211a0764141801d15821494638822f03de22147328294803b277450b8a8501821b345f2842309290056115801b0016003c5578a1713ba004c563800514620034565892d0a320344539851d002a2b04292876310663dd41408e590e2e0e1c32083a31491005600680d107ee1464007800b000606245c480150b3607e4182401b801e004c0ba40158f9e003400780d114e6002c5578acb00061c5c3a38b8919e630a41e0874b065648840138ff280270034007800b00061cc4334801521fa022432085d300262a142a38423184a008c4a684d70de2150408b87aa8027003c565800b000a285c00a89fb001a43f4044801302361be45188aaf000605e408880210e96143c5a28ac0802b004c08d800d0cd21cc40078a17146200140058aaf000601a41b28a85002a006c0e7809b012d006e39880890016003c0348669155e2b2c5398c490a3a01dc0264015959624b408a8fd50baa151c05d80e700de108c10a868d15821b8c539851d084a334c32c804704220b6a009c00d0cd21cc4002800f1462285c0058aaf13ba012c542804500d23c7c87e8fbf01ea03da006c00f00162b2c55c8013001e2ae40058a17125a00344fd8ea505f2082a006c00f15962ae40058aaf002a2a14001800d00360d4c08d8a17125a007400f8a73007e00c40c08a951582002438b80330ba601ec00183530ff6101401c8f9719c500ce13b919f1b3639946fb85470de610b430783aa803f1be44968242803b046c49684a3022a17545398031152a0bec8cf86f2802b003c5658ab90016004c00d800d001e002c00180150a320fdc03d90fd00ea019c0754015801e002c001801b02f22a540068aaf003e072422680e5002a43f41738fd900fe407c3e8830c802b002c0078aaf0006005407582d10b4605cc93987870ba606d45ed401b8016003c50b89dd00362a141a28acb157224b4035401b8016003c5658ab90026003c50b89dd068a002c557800d15722b2c001803b21fa014400d851907ee007400487170ff623e421e8b7c803b14642cd80928037285c4ee8345125a000c115805100a62a5400d801f03921134072801515823ec45b1845b017d0056802826309620f8c172400d801e2b2c55c800b001a004e5638719001100360078ab9142e002c002892d001a00cc4fd400d8016003c55c801d00262a14036811b0df22b2c50b8a31000a2abc496800306ca02945248de9048629cc01f8015152a107c05e8d9b15821b5c1eb8071010a1c5c392846d01921274396800d1a1a02cc0e0829f1aa6039476f4085826205a43ce407184560b0c68b8c2f04f20e1a00ac03f149237a41b28acb15722abc49683fd0b3204bc56080091f6202e439182390e5a02cc6418147002a06d407285d324ae195419f8658802b00fc1b2811b028e10840728c0324ae14f41e6860102bd004e036800f1596285c0058005155e000c0bc801507ee146487e822b06ca004c033c2d103be2df493940138a3228c4496800314e603ac28e806716fa1fec939871702da071406b818d00264164218837f028101b6005800f142e01b44fd800503d23a94496808480db003c50b800b000a2abc496806d150a04547ea85d50176151c1ae87f1010901b6001836502361be4007800b146200145578acb02f22a5417d81c901ca008416885a3007e05240da841301da1952010ca95027e0bec4968a7301b2147402f8e5d178a36fc0b48281093900760078ab9142e002c51889dd003a00844fd90fd081a005454240218016003c4ee8acb1572285c002892d00422a14035c009018211c47a04021801e285c5658ab9001600144ee801d014a29241d1822b155e28c44968519004201ac54a8be701de0f341e5831f00da01c45608009071611b2038c0030d2e019c1338b7d18a222d2036c0b51db60ddc04e406b8006065c0ab8008804314641fb80a5000603ac049866b00ce166c5be87cf0ff649cc05187be803b003c4ee8ab9142e002c0028a31155e3c7c8118a95150a14dc00e89fb21fa00842c68336804314dc001824701d50076007800b155e2b2c55c892d0456014c004810d0e2e000c1ba83ad01c21fec0ec8cf304de0e32009c51d18521e8c1558bb1070d003e009801d001e008202bc00306b648643a280708043000c1ad83bd219a0b8c77482ff01422f7a007c013000600741ad83bd001e38fc14d85d30fd20224197862b03ee108c18880b30a9e473a00ec00f0fd2007485d8089235d0076010801d0fd2004c007800b0006015c03d806d1d4a01ac3f3809123aa46b4398808c80d7180403591ba81231d541a9880707921a74100902106522db451c408d86a603243f982e9119101b6007801d0fd2015c03d80130006073c1978035054501ae1fe8e9080af008400e806b0fd2004c007800b00ae3a9403d8a3701220a8a02bc06b001600743f4800f007a0a8c00183ad07b223bc173815d00fe2e24320832f0a22149c28f81f3072500f601e803580061cc404486691c7e2df41df8104803b01b485d806d219a015c010806b006a01b43f48013001e029c2e9832f04f21f9c002814f1456284453f80a90c1a2a3c1fe808d003902a6329865507a2076c1be82d8814f000c1d6802100d6) (q (ReplayFast.packedGroup 6 0x2941c7400180062074001800b001e2b2c5578005077a001c3378009150a00344fd80111ec60e0c1a480b303ee3f54233832f069a38fc3fd8cf9152a1254563852517122b0464c841d1a760e841178e6702da000416a40118016003c565800d13f6001c0018005077a28c400880131582429c56380491c7d004e008800f0012002c00380050026015c151800306b60ef471f832f0c5607dc21181a50621004e00386670022003c00689fb14620cf4004800b15962a140028aaf125a27740208079152a107c2d68c5d01de0aa4300860b0ada11340098a730d96074426d84ab065e020404184d309fa01547de40138a3a00dc6f1804f08461e8c586823a8023003c00689fb14620cf4004800b15962a14003866f000a2abc00185d51faa151c2118011158208348538ac7250e19a4612868d03b2131411b8029023e2772008caaf150a27ec7ea85d501ce28c419e866f125a1a5c0088a950a7e1f3c0878a730a3a0ae463f86590c0218240b780130236040a009ca7313ba148401b8e3d0afd00360038003000a0ef40d74009800e0a6c0024007800600141de800b001e2b2c55c80071ec602cc0068a8500121c5c0aa400d80060e0c0ec83491ec60ef42ca80db18d62b1c2be8af324e633cc7bf828b05221bc40d14007801e2b2c55c8003000a0ef40058a31000e27ec19e800d150a004c00a8ac10012083438b8b450ff61e542e98511046a01f40ec867102390056009800b001e00345428ab91462001c4fd833d159600145578003002a00a44ee8017158e42f46358c370e4210b400c805b0545006655c81dd150a24b454a841f055207b200bc00f0006001400a802913ba004c005800d150a2ae4518800713f60cf45658aaf125a027c54a8c5d01de2cc46cd82a90ada3b7c19081e708050056005800f001a2a1400389fb15960014557800303c229cc043851d1bc627745fe80d48027002c007800d150a2ae4518800713f60cf45658005155e24b400184a30baa3f546cc8a730a8e039c014842d13ba0aa405b836118d6004c560800901720d1c3928609086d004e5638a3113ba3c7c54a810d0006005c08b83db044a07fa006c00f0016000c00283bd0026003c518800713f62b2c0028003001a2b048538ac700e60432006c00f000a003400c89dc801b1a5c0078a31000e27ec005800505de2abc5658f1f152a1f3c006802b0b7e2b1a006c00f1462002c5578ab9000e27ec19e8f1f152a1f3c34b8acb000a29cc28e8037027a12146f1841d0862003452485bf158e1c64635821b092606c43d1400d800601cc563809906c231aa003c00f000600141de800b000e00340018359077a0cbc0f8883480271464006c7fb0e2e0022003c00500060d64007800b155e001c5428fd501662f7c171810c800f003c5188ab9000a002c5578acb000600344ee800700121c645638f1f01d6018c54a400d80320012003ca3113ba3c7c54a87cf00060ef41ac857d0ee10016007800b000a001c87e807b000e0014007800b21fa0b9c03f894d142e000c1d6800d155e004c54285d52046151c4ee842306a6165c1448693038a2e22009c007000a003c00590fd05ce01fc4a6800d005a05d2003c005001a003c50b800b000603fc0038013002a01ec524801b039e0cbc01a8e568037003c005800d000a001c00180ff002601ec02182a2802b2a14560822b155e2b2c4968a73007a147456385250f422c14150801e8027000c1a880450a32004c888805902fa01943e98a49005e15dc0a58300800f003c001800b155e285c0068005000e29cc3718013150a17545fd89dd007e00c4080401380d20342003c00f0006002c5578a17001a001407f8ac100be2a5400389dd0e4e0432003cacb0a3a2b04115892d204604f45428069158e149458282810f4239642bc4005801a003c50b800b155e2b2c4968003146200140098ac7000e006c00a89fb1d4a43f41d690a71582199c00e8a8500421b2c01180b3004a1a3c380894d04c9009600183ad17121fd40e2815d0319008e17b82f503b20794118854d17c90086005800f001a004c003801b002a43f45658ac713f628c40028a17214e2b0400e8a8500060eb408d8aaf125a29cc28e84930bde00843fd85d318fe19640ed8023084610bc2b8849d03b248b2011c47d0a9e13c406182da804314742f7849300060eb438b8b890fea30a43d1816d038a05743a8818d01660bdc71d822d05d60c6c0cc831e803b143c03040158036001c0078013158e28c40068a1700162abc565892d000608ac1b28015150a007456085250ec62c14100801f14e6073c371803f065e097412f81d90586313465f401f8a3a3dd472c82811cca0e1a00ec003000e0d9400d8013001a199c366801d039e12441978467057a0a8c0a28501011d007600686cd0cce003c50b800b002a2a1400d800700262b1c5188aaf159629cc00e8a95083e399400f836d0d1e0cbc0ec8b230ff5007e08d87170e8e30a4098832f0ea6025416d8bbe803b1b34233866702ee1f3c5a780ad03b207cc65f832f073e1fec01287450935005600180070036004c006800f001614640688061060a1644888818917120f040e2815b0a89001e0078013158e28c40068a1700162abc565892d13ba006c00a89fb1d4a43f41b790a71582001c539851d1bc617bc211801d00ba2a1200ec003075a) (ReplayFast.packedGroup 0 0x620ac0008003000a207410240058002000c40e81390fd2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2158521 : (runProg 6 (evenMask 217) (s2158521,get4 s2158521 0) p2158521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h52 h58 h59 h61 h81 h97 h122 h126 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2158521 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u61 Z3226 61),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z898,(R Z4050 u32 32),Z898,Z898⟩,Z1586,Z2382⟩,⟨⟨(R u71 Z312 71),Z3489,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1073 6),Z4119,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1822 u52 52) u164 164),Z2573⟩,⟨⟨Z503,Z3912,Z503,Z503⟩,Z1307,(R u71 Z1999 71),Z2732⟩,⟨⟨(R u70 Z668 70),Z3982,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1455,Z2218,Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3299 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z933,Z4067,Z933,Z933⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2409⟩,⟨⟨(R u65 Z399 65),Z3608,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4137,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1845,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z532,Z3929,Z532,Z532⟩,(R (R Z1347 u59 59) u155 155),Z2034,Z2760⟩,⟨⟨(R u71 Z714 71),Z3998,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,Z2263,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z188,Z3327,Z188,Z188⟩,⟨Z981,Z4084,Z981,Z981⟩,Z1733,Z2431⟩,⟨⟨Z437,Z3743,Z437,Z437⟩,⟨Z1158,Z4157,Z1158,Z1158⟩,(R (R Z1903 u69 69) u97 97),Z2644⟩,⟨⟨Z574,Z3948,Z574,Z574⟩,Z1389,(R u121 Z2109 121),(R u126 Z2793 126)⟩,⟨⟨Z771,Z4016,Z771,Z771⟩,(R u126 Z1523 126),Z2309,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3388,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1003,Z4102,Z1003,Z1003⟩,Z1769,(R u128 Z2471 128)⟩,⟨⟨Z472,Z3871,Z472,Z472⟩,(R u121 Z1246 121),(R u70 Z1949 70),Z2688⟩,⟨⟨Z619,Z3964,Z619,Z619⟩,Z1416,(R Z2168 u122 122),Z2818⟩,⟨⟨Z852,Z4033,Z852,Z852⟩,Z1565,Z2342,(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3242 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z4054,Z903,Z903⟩,(R u128 Z1622 128),Z2386⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3500,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1086 70),Z4124,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1827,Z2583⟩,⟨⟨Z510,Z3916,Z510,Z510⟩,(R Z1317 u122 122),(R u71 Z2004 71),Z2742⟩,⟨⟨(R u70 Z677 70),Z3986,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1460,Z2222,Z2854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 (R u126 Z3304 126) 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z950 u81 81),Z4071,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1698,Z2413⟩,⟨⟨(R u65 Z408 65),Z3633,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1129 7),Z4142,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1849,Z2625⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3933,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1369,Z2048,(R Z2778 u62 62)⟩,⟨⟨(R u71 Z723 71),Z4002,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1509,Z2269,(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3353,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z987,Z4089,Z987,Z987⟩,(R Z1743 u97 97),Z2435⟩,⟨⟨Z448,Z3756,Z448,Z448⟩,⟨(R Z1184 u32 32),Z4162,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1920 6),Z2675⟩,⟨⟨Z578,Z3952,Z578,Z578⟩,Z1402,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2802⟩,⟨⟨Z784,Z4020,Z784,Z784⟩,Z1534,(R Z2323 u125 125),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3415,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z4106,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1780,(R u121 Z2519 121)⟩,⟨⟨Z478,Z3898,Z478,Z478⟩,(R u121 Z1258 121),Z1958,Z2692⟩,⟨⟨(R Z628 u69 69),Z3968,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1421,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z2829⟩,⟨⟨Z860,Z4037,Z860,Z860⟩,Z1571,Z2357,(R u61 (R u57 Z3117 57) 61)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u128 Z3246 128),Z35,Z35⟩,⟨Z911,Z4058,Z911,Z911⟩,(R u128 Z1628 128),Z2390⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3545,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),Z4128,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1833,(R Z2591 u122 122)⟩,⟨⟨Z519,Z3920,Z519,Z519⟩,(R Z1321 u122 122),Z2016,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z688 7),(R Z3990 u32 32),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1468,Z2253,Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 Z3315 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z957,Z4076,Z957,Z957⟩,Z1705,Z2420⟩,⟨⟨Z417,Z3642,Z417,Z417⟩,⟨(R u71 Z1144 71),Z4147,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1874 u5 5),Z2630⟩,⟨⟨Z557,Z3940,Z557,Z557⟩,Z1373,Z2061,(R u126 Z2784 126)⟩,⟨⟨(R u71 Z730 71),Z4006,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,Z2274,Z2908⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3375,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z995,(R Z4093 u32 32),Z995,Z995⟩,Z1749,Z2450⟩,⟨⟨Z454,Z3823,Z454,Z454⟩,Z1196,(R u6 Z1925 6),Z2680⟩,⟨⟨Z592,Z3956,Z592,Z592⟩,Z1406,Z2152,Z2809⟩,⟨⟨Z790,Z4024,Z790,Z790⟩,Z1552,(R Z2328 u125 125),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3427,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z4110,Z1045,Z1045⟩,(R Z1796 u97 97),Z2560⟩,⟨⟨Z486,Z3903,Z486,Z486⟩,Z1283,(R u7 Z1976 7),Z2696⟩,⟨⟨(R u6 Z647 6),Z3972,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1426,Z2198,Z2836⟩,⟨⟨Z882,Z4041,Z882,Z882⟩,Z1576,(R u126 Z2361 126),(R u61 (R u57 Z3124 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 (R u126 Z3292 126) 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,Z4063,Z921,Z921⟩,(R u128 Z1633 128),Z2395⟩,⟨⟨Z368,Z3551,Z368,Z368⟩,⟨(R u70 Z1102 70),Z4133,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1839,Z2613⟩,⟨⟨Z526,Z3925,Z526,Z526⟩,Z1339,Z2023,Z2754⟩,⟨⟨(R u7 Z703 7),Z3994,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),Z2258,Z2875⟩⟩,⟨⟨⟨Z162,Z3320,Z162,Z162⟩,⟨(R (R Z976 u52 52) u148 148),Z4080,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1716,Z2425⟩,⟨⟨Z428,Z3661,Z428,Z428⟩,⟨(R u71 Z1152 71),Z4152,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1886,Z2639⟩,⟨⟨Z564,Z3944,Z564,Z564⟩,Z1378,(R u121 Z2096 121),(R u126 Z2788 126)⟩,⟨⟨Z746,Z4010,Z746,Z746⟩,Z1518,Z2303,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3382,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,(R Z4097 u32 32),Z999,Z999⟩,Z1757,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z463,Z3865,Z463,Z463⟩,Z1212,(R u70 Z1941 70),Z2684⟩,⟨⟨Z612,Z3960,Z612,Z612⟩,Z1412,Z2161,Z2813⟩,⟨⟨Z845,Z4028,Z845,Z845⟩,Z1561,Z2333,(R u128 Z3083 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3470,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4115,Z1057,Z1057⟩,Z1800,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z495,Z3908,Z495,Z495⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1991 71),Z2700⟩,⟨⟨(R u6 Z653 6),Z3978,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u61 Z1432 61),Z2204,Z2843⟩,⟨⟨(R Z892 u81 81),Z4045,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1582,(R u126 Z2367 126),(R u128 (R u126 Z3200 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u61 Z3227 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,Z4051,Z899,Z899⟩,Z1614,Z2383⟩,⟨⟨(R u71 Z313 71),Z3491,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z4120,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2577⟩,⟨⟨Z504,(R Z3913 u32 32),Z504,Z504⟩,Z1309,(R u71 Z2000 71),Z2736⟩,⟨⟨(R u70 Z670 70),Z3983,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,Z2219,Z2849⟩⟩,⟨⟨⟨Z88,(R u128 (R u126 Z3301 126) 128),Z88,Z88⟩,⟨Z942,Z4068,Z942,Z942⟩,Z1693,Z2410⟩,⟨⟨(R u65 Z402 65),Z3610,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1118 7),Z4139,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1846,Z2621⟩,⟨⟨Z538,Z3930,Z538,Z538⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),Z2038,Z2765⟩,⟨⟨(R u71 Z717 71),Z3999,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,Z2264,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z189,Z3328,Z189,Z189⟩,⟨Z984,Z4085,Z984,Z984⟩,Z1736,Z2432⟩,⟨⟨Z440,Z3746,Z440,Z440⟩,⟨Z1163,Z4158,Z1163,Z1163⟩,Z1905,Z2645⟩,⟨⟨Z575,Z3949,Z575,Z575⟩,Z1390,Z2117,(R u126 Z2794 126)⟩,⟨⟨Z772,Z4017,Z772,Z772⟩,(R u126 Z1525 126),Z2311,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3390,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z4103,Z1004,Z1004⟩,Z1772,(R u128 Z2480 128)⟩,⟨⟨Z473,Z3872,Z473,Z473⟩,(R u121 Z1249 121),(R u70 Z1950 70),Z2689⟩,⟨⟨Z622,Z3965,Z622,Z622⟩,Z1417,(R Z2169 u122 122),Z2819⟩,⟨⟨Z854,Z4034,Z854,Z854⟩,Z1566,(R Z2353 u62 62),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3243 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z4055,Z905,Z905⟩,(R u128 Z1623 128),Z2387⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3501,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),Z4125,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,Z2586⟩,⟨⟨Z512,Z3917,Z512,Z512⟩,(R Z1318 u122 122),Z2005,Z2745⟩,⟨⟨(R u70 Z679 70),Z3987,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,Z2250,Z2855⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 (R u126 Z3305 126) 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z4072,Z951,Z951⟩,Z1699,Z2414⟩,⟨⟨(R u65 Z409 65),Z3635,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1130 7),Z4143,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1850,Z2626⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3934,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1370,Z2049,(R u126 Z2781 126)⟩,⟨⟨(R u71 Z726 71),Z4003,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1510,Z2270,(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3359,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z990,(R Z4090 u32 32),Z990,Z990⟩,(R Z1744 u97 97),Z2437⟩,⟨⟨Z450,Z3757,Z450,Z450⟩,⟨Z1190,Z4164,Z1190,Z1190⟩,(R u6 Z1921 6),Z2676⟩,⟨⟨Z579,(R Z3953 u32 32),Z579,Z579⟩,Z1403,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2806⟩,⟨⟨Z786,Z4021,Z786,Z786⟩,Z1545,(R Z2325 u125 125),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3420,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z4107,Z1032,Z1032⟩,Z1789,(R u121 Z2525 121)⟩,⟨⟨Z480,Z3900,Z480,Z480⟩,(R u121 Z1261 121),(R u7 Z1965 7),Z2693⟩,⟨⟨(R Z630 u69 69),Z3969,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1423,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z2832⟩,⟨⟨Z863,Z4038,Z863,Z863⟩,Z1572,(R u126 Z2358 126),(R u61 (R u57 Z3118 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 Z3247 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,Z4059,Z913,Z913⟩,(R u128 Z1629 128),Z2392⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3546,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1097 70),Z4129,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1834,(R Z2592 u122 122)⟩,⟨⟨Z521,Z3921,Z521,Z521⟩,Z1322,Z2017,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3991,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1471,Z2254,Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3317,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z963,(R Z4077 u32 32),Z963,Z963⟩,Z1707,Z2421⟩,⟨⟨Z421,Z3644,Z421,Z421⟩,⟨(R u71 Z1146 71),Z4148,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1876 u5 5),Z2632⟩,⟨⟨Z560,Z3941,Z560,Z560⟩,Z1374,Z2062,Z2785⟩,⟨⟨(R u71 Z732 71),Z4007,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u126 Z1514 126),Z2275,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3376,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z996,(R Z4094 u32 32),Z996,Z996⟩,Z1751,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z457,Z3824,Z457,Z457⟩,Z1200,(R u70 Z1935 70),Z2681⟩,⟨⟨(R Z601 u5 5),Z3957,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1407,Z2154,Z2810⟩,⟨⟨(R u1 Z795 1),Z4025,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1553,Z2329,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3441,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4112,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1797,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z487,Z3904,Z487,Z487⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u7 Z1977 7),Z2697⟩,⟨⟨(R u6 Z648 6),Z3973,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1427,Z2201,Z2837⟩,⟨⟨Z884,Z4042,Z884,Z884⟩,Z1578,Z2362,(R (R u61 Z3129 61) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 (R u126 Z3293 126) 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z924,(R Z4064 u32 32),Z924,Z924⟩,Z1634,Z2399⟩,⟨⟨(R u1 Z370 1),Z3599,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1103 70),Z4134,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1840,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z527,Z3926,Z527,Z527⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),Z2025,Z2756⟩,⟨⟨(R u7 Z704 7),Z3995,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),Z2259,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z163,Z3321,Z163,Z163⟩,⟨(R (R Z977 u52 52) u148 148),Z4081,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1718,Z2427⟩,⟨⟨Z431,Z3670,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4153,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1892,Z2641⟩,⟨⟨Z568,Z3945,Z568,Z568⟩,Z1379,(R u121 Z2100 121),(R u126 Z2790 126)⟩,⟨⟨Z752,Z4013,Z752,Z752⟩,Z1519,Z2304,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3384,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,(R Z4098 u32 32),Z1000,Z1000⟩,Z1760,(R u128 Z2464 128)⟩,⟨⟨Z466,Z3866,Z466,Z466⟩,Z1213,(R u70 Z1944 70),Z2685⟩,⟨⟨Z613,Z3961,Z613,Z613⟩,Z1413,(R Z2164 u122 122),Z2814⟩,⟨⟨Z847,Z4029,Z847,Z847⟩,Z1562,Z2334,(R u128 Z3084 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3471,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1063 6),Z4116,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1803,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z496,Z3909,Z496,Z496⟩,Z1297,(R u71 Z1993 71),(R u61 Z2702 61)⟩,⟨⟨(R u70 Z661 70),Z3979,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u61 Z1437 61),Z2206,Z2844⟩,⟨⟨(R Z894 u81 81),Z4047,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1583,(R u126 Z2372 126),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3231,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z900,Z4052,Z900,Z900⟩,(R u128 Z1617 128),Z2384⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3495,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z4122,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2579⟩,⟨⟨Z506,(R Z3914 u32 32),Z506,Z506⟩,Z1312,(R u71 Z2002 71),Z2738⟩,⟨⟨(R u70 Z673 70),Z3984,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,Z2220,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 (R u126 Z3302 126) 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z945 u81 81),Z4069,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1695,Z2411⟩,⟨⟨(R u65 Z403 65),Z3613,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1120 7),Z4140,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1847,Z2623⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3931,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1354,Z2042,Z2766⟩,⟨⟨(R u71 Z720 71),Z4000,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1505 u32 32) u62 62),Z2265,(R u128 Z2887 128)⟩⟩,⟨⟨⟨Z190,Z3351,Z190,Z190⟩,⟨Z985,Z4086,Z985,Z985⟩,(R Z1741 u97 97),Z2433⟩,⟨⟨Z442,Z3749,Z442,Z442⟩,⟨Z1170,Z4159,Z1170,Z1170⟩,(R u6 Z1912 6),Z2646⟩,⟨⟨Z576,Z3950,Z576,Z576⟩,Z1391,Z2135,(R u126 Z2796 126)⟩,⟨⟨Z777,Z4018,Z777,Z777⟩,(R u126 Z1526 126),Z2315,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3412,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1015,Z4104,Z1015,Z1015⟩,Z1777,Z2483⟩,⟨⟨Z474,Z3896,Z474,Z474⟩,(R u121 Z1252 121),(R u70 Z1951 70),Z2690⟩,⟨⟨Z625,Z3966,Z625,Z625⟩,Z1418,Z2170,Z2823⟩,⟨⟨Z856,(R Z4035 u32 32),Z856,Z856⟩,Z1567,(R Z2354 u62 62),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3244 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z4056,Z907,Z907⟩,(R u128 Z1626 128),Z2388⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3505,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1091 70),Z4126,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1829,(R Z2588 u122 122)⟩,⟨⟨Z513,Z3918,Z513,Z513⟩,(R Z1319 u122 122),Z2011,(R Z2747 u125 125)⟩,⟨⟨Z682,Z3988,Z682,Z682⟩,Z1465,Z2251,Z2856⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 (R u126 Z3306 126) 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z4073,Z952,Z952⟩,Z1701,Z2415⟩,⟨⟨(R u65 Z411 65),Z3639,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1139 71),Z4144,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1851,Z2627⟩,⟨⟨Z554,Z3937,Z554,Z554⟩,Z1371,Z2054,Z2782⟩,⟨⟨(R u71 Z727 71),Z4004,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u126 Z1511 126),Z2272,(R u128 Z2900 128)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3372,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z992,(R Z4091 u32 32),Z992,Z992⟩,Z1746,Z2439⟩,⟨⟨Z451,Z3816,Z451,Z451⟩,⟨Z1191,Z4166,Z1191,Z1191⟩,(R u6 Z1923 6),Z2677⟩,⟨⟨Z580,(R Z3954 u32 32),Z580,Z580⟩,Z1404,(R (R (R Z2142 u41 41) u58 58) u170 170),Z2807⟩,⟨⟨Z787,Z4022,Z787,Z787⟩,Z1546,(R Z2326 u125 125),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3424,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1034,Z4108,Z1034,Z1034⟩,(R Z1794 u97 97),(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z481,Z3901,Z481,Z481⟩,(R Z1263 u81 81),(R u7 Z1967 7),Z2694⟩,⟨⟨Z633,Z3970,Z633,Z633⟩,Z1424,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z2833⟩,⟨⟨Z866,Z4039,Z866,Z866⟩,Z1573,Z2359,(R u61 (R u57 Z3122 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3263 u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,Z4060,Z916,Z916⟩,(R u128 Z1631 128),Z2393⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3547,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1099 70),Z4131,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1835,(R Z2593 u122 122)⟩,⟨⟨Z522,Z3922,Z522,Z522⟩,Z1327,Z2019,(R Z2752 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3992,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1476 u125 125),Z2256,Z2863⟩⟩,⟨⟨⟨Z141,Z3318,Z141,Z141⟩,⟨(R (R Z973 u52 52) u148 148),Z4078,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1710,Z2422⟩,⟨⟨Z424,Z3645,Z424,Z424⟩,⟨(R u71 Z1148 71),Z4149,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1880,Z2633⟩,⟨⟨Z562,Z3942,Z562,Z562⟩,Z1375,Z2063,Z2786⟩,⟨⟨Z739,Z4008,Z739,Z739⟩,(R u126 Z1516 126),Z2276,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3378,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z997,(R Z4095 u32 32),Z997,Z997⟩,Z1752,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,Z1202,(R u70 Z1938 70),Z2682⟩,⟨⟨Z607,Z3958,Z607,Z607⟩,Z1409,Z2156,Z2811⟩,⟨⟨(R u1 Z798 1),Z4026,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1555 u32 32),Z2330,Z3050⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3449,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4113,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R Z1798 u97 97),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z490,Z3906,Z490,Z490⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u7 Z1978 7),Z2698⟩,⟨⟨(R u6 Z650 6),Z3974,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,Z2202,Z2838⟩,⟨⟨Z886,Z4043,Z886,Z886⟩,Z1579,(R u126 Z2363 126),(R u128 (R u126 Z3198 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 (R u126 Z3294 126) 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z4065,Z929,Z929⟩,(R u1 Z1644 1),Z2401⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3602,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨Z1105,Z4135,Z1105,Z1105⟩,Z1841,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z528,Z3927,Z528,Z528⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),Z2028,Z2757⟩,⟨⟨(R u7 Z706 7),Z3996,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),Z2260,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z164,Z3323,Z164,Z164⟩,⟨Z979,Z4082,Z979,Z979⟩,Z1730,Z2429⟩,⟨⟨Z433,Z3689,Z433,Z433⟩,⟨(R u71 Z1155 71),Z4154,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1900 u69 69) u97 97),Z2642⟩,⟨⟨Z569,Z3946,Z569,Z569⟩,Z1384,(R u121 Z2102 121),Z2791⟩,⟨⟨(R Z760 u32 32),Z4014,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u126 Z1520 126),Z2306,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3385,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,(R Z4099 u32 32),Z1001,Z1001⟩,Z1763,(R u128 Z2467 128)⟩,⟨⟨Z468,Z3867,Z468,Z468⟩,Z1214,(R u70 Z1946 70),Z2686⟩,⟨⟨Z616,Z3962,Z616,Z616⟩,Z1414,(R Z2166 u122 122),Z2815⟩,⟨⟨Z849,Z4031,Z849,Z849⟩,Z1563,Z2336,(R u128 Z3085 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3472,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1069 6),Z4117,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2570⟩,⟨⟨Z500,Z3910,Z500,Z500⟩,Z1300,(R u71 Z1994 71),(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R u70 Z664 70),Z3980,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u61 Z1443 61),Z2214,Z2845⟩,⟨⟨(R Z895 u81 81),Z4048,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1584,(R u126 Z2374 126),Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,Z4053,Z902,Z902⟩,(R u128 Z1620 128),Z2385⟩,⟨⟨Z315,Z3498,Z315,Z315⟩,⟨(R u6 Z1077 6),Z4123,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2580⟩,⟨⟨Z507,Z3915,Z507,Z507⟩,Z1316,(R u71 Z2003 71),Z2739⟩,⟨⟨(R u70 Z676 70),Z3985,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1459,Z2221,Z2853⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 (R u126 Z3303 126) 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z947 u81 81),Z4070,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1696,Z2412⟩,⟨⟨(R u65 Z405 65),Z3632,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),Z4141,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1848,Z2624⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3932,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1365,Z2043,(R Z2777 u62 62)⟩,⟨⟨(R u71 Z721 71),Z4001,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1508,Z2267,(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3352,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z986,Z4087,Z986,Z986⟩,(R Z1742 u97 97),Z2434⟩,⟨⟨Z443,Z3752,Z443,Z443⟩,⟨Z1176,Z4161,Z1176,Z1176⟩,(R u6 Z1918 6),Z2674⟩,⟨⟨Z577,Z3951,Z577,Z577⟩,Z1395,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u126 Z2797 126)⟩,⟨⟨Z778,(R Z4019 u32 32),Z778,Z778⟩,Z1528,Z2317,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3413,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z4105,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1778,(R u121 Z2516 121)⟩,⟨⟨Z477,Z3897,Z477,Z477⟩,(R u121 Z1255 121),Z1952,Z2691⟩,⟨⟨(R Z627 u69 69),Z3967,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1419,Z2188,Z2824⟩,⟨⟨Z858,Z4036,Z858,Z858⟩,Z1570,Z2356,(R u61 (R u57 Z3116 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u128 Z3245 128),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z909,Z4057,Z909,Z909⟩,Z1627,Z2389⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3517,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1093 70),Z4127,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1831,(R Z2589 u122 122)⟩,⟨⟨Z516,Z3919,Z516,Z516⟩,(R Z1320 u122 122),Z2013,(R Z2748 u125 125)⟩,⟨⟨Z686,(R Z3989 u32 32),Z686,Z686⟩,Z1466,Z2252,Z2857⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z3310 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z954,Z4074,Z954,Z954⟩,Z1704,Z2419⟩,⟨⟨(R u65 Z412 65),Z3641,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1142 71),Z4146,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,Z2629⟩,⟨⟨Z555,Z3938,Z555,Z555⟩,Z1372,Z2059,Z2783⟩,⟨⟨(R u71 Z729 71),Z4005,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,Z2273,(R u128 Z2902 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3373,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z993,(R Z4092 u32 32),Z993,Z993⟩,Z1748,Z2444⟩,⟨⟨Z453,Z3817,Z453,Z453⟩,Z1194,(R u6 Z1924 6),Z2679⟩,⟨⟨Z586,Z3955,Z586,Z586⟩,Z1405,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2808⟩,⟨⟨Z789,Z4023,Z789,Z789⟩,Z1547,(R Z2327 u125 125),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3425,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1039,Z4109,Z1039,Z1039⟩,(R Z1795 u97 97),Z2541⟩,⟨⟨Z484,Z3902,Z484,Z484⟩,Z1269,(R u7 Z1971 7),Z2695⟩,⟨⟨(R u6 Z644 6),Z3971,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1425,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2835⟩,⟨⟨Z868,Z4040,Z868,Z868⟩,Z1575,Z2360,(R u61 (R u57 Z3123 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 (R u126 Z3291 126) 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z4062,Z919,Z919⟩,(R u128 Z1632 128),Z2394⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3550,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z4132,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1837,Z2594⟩,⟨⟨Z525,Z3924,Z525,Z525⟩,Z1328,Z2022,Z2753⟩,⟨⟨(R u7 Z695 7),Z3993,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1477 u125 125),Z2257,Z2869⟩⟩,⟨⟨⟨Z161,Z3319,Z161,Z161⟩,⟨(R (R Z975 u52 52) u148 148),Z4079,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1715,Z2424⟩,⟨⟨Z425,Z3651,Z425,Z425⟩,⟨(R u71 Z1150 71),Z4150,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1881,Z2636⟩,⟨⟨Z563,Z3943,Z563,Z563⟩,Z1377,(R u121 Z2093 121),(R u126 Z2787 126)⟩,⟨⟨Z743,Z4009,Z743,Z743⟩,(R u126 Z1517 126),(R (R Z2298 u41 41) u173 173),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3380,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,(R Z4096 u32 32),Z998,Z998⟩,Z1754,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z460,Z3854,Z460,Z460⟩,Z1207,(R u70 Z1940 70),Z2683⟩,⟨⟨Z610,Z3959,Z610,Z610⟩,Z1410,Z2158,Z2812⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4027,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,(R Z1558 u32 32),Z2331,Z3052⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3469,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1055 u69 69) u81 81),Z4114,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,Z1799,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z493,Z3907,Z493,Z493⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u71 Z1988 71),Z2699⟩,⟨⟨(R u6 Z651 6),Z3977,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1431,Z2203,Z2839⟩,⟨⟨Z889,Z4044,Z889,Z889⟩,Z1581,(R u126 Z2365 126),(R u128 (R u126 Z3199 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z3298 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z4066,Z931,Z931⟩,(R u1 Z1647 1),Z2408⟩,⟨⟨(R u65 Z396 65),Z3603,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4136,Z1110,Z1110⟩,Z1842,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z529,Z3928,Z529,Z529⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2033,Z2759⟩,⟨⟨(R Z709 u143 143),Z3997,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1481,Z2262,(R (R Z2882 u52 52) u184 184)⟩⟩,⟨⟨⟨Z187,Z3326,Z187,Z187⟩,⟨Z980,Z4083,Z980,Z980⟩,Z1731,Z2430⟩,⟨⟨Z434,Z3696,Z434,Z434⟩,⟨(R u71 Z1156 71),Z4155,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1901 u69 69) u97 97),Z2643⟩,⟨⟨Z573,Z3947,Z573,Z573⟩,Z1385,(R u121 Z2106 121),Z2792⟩,⟨⟨Z768,Z4015,Z768,Z768⟩,(R u126 Z1522 126),Z2307,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3386,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1002,(R Z4101 u32 32),Z1002,Z1002⟩,Z1768,(R u128 Z2469 128)⟩,⟨⟨Z469,Z3868,Z469,Z469⟩,Z1215,(R u70 Z1947 70),Z2687⟩,⟨⟨Z618,Z3963,Z618,Z618⟩,Z1415,(R Z2167 u122 122),Z2817⟩,⟨⟨Z850,Z4032,Z850,Z850⟩,Z1564,Z2340,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3488,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),Z4118,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1821 u44 44) u164 164),Z2571⟩,⟨⟨Z501,Z3911,Z501,Z501⟩,Z1303,(R u71 Z1997 71),Z2729⟩,⟨⟨(R u70 Z667 70),Z3981,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1449 u25 25) u157 157),Z2217,Z2846⟩,⟨⟨(R Z896 u81 81),Z4049,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1585,Z2377,(R u61 Z3225 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2158521 ok2158521)
