import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3473789) (lf 548899) (lf 548899)) (lf 106114751783081) (lf 62128917192777) (lf 139654017433774)) (node (node (lf 88520954929301) (lf 119859250413626) (lf 88520954929301) (lf 88520954929301)) (lf 94905178124558541550600218) (lf 136904298930377) (lf 140754602934462)) (node (lf 14966595743) (lf 864796144299262110) (lf 9298167940976408625308) (lf 3424537)) (node (lf 128105521225897) (lf 44535120453641) (lf 9445746397715736690848) (lf 3342667))) (node (node (node (lf 1679533) (lf 116558433779736) (lf 1679533) (lf 1679533)) (lf 33538930286613) (lf 6107603027) (lf 679987)) (node (node (lf 50031738724379) (lf 117661166649416) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860061) (lf 104576584825608357357895706) (lf 141304224686305)) (node (lf 53330676293657) (lf 106115691389105) (lf 69825364418639) (lf 3227941)) (node (lf 3288703019) (lf 8560262142083443753096) (lf 7584161833) (lf 3440987))) (node (node (node (lf 46732801155093) (lf 123156577386536) (lf 46732801155093) (lf 46732801155093)) (lf 35737953542185) (lf 120960776315028) (lf 1153058409375531192)) (node (node (lf 6241361947) (lf 131955757547606) (lf 6241361947) (lf 6241361947)) (lf 139100906021037) (lf 51133398294557) (lf 3260675)) (node (lf 3422871587) (lf 9445602263833815416992) (lf 140202699612367) (lf 3424565)) (node (lf 3288719403) (lf 630853) (lf 132506789159081) (lf 3506535))) (node (node (node (lf 47830836387863) (lf 139650057355316) (lf 47830836387863) (lf 47830836387863)) (lf 136901614280857) (lf 123709622509781) (lf 17181941948)) (node (node (lf 14832345237) (lf 138555109113976) (lf 14832345237) (lf 14832345237)) (lf 35738356244527) (lf 139103053766869) (lf 3260685)) (node (lf 1324083581899038754) (lf 1630279) (lf 123710025212121) (lf 3547567)) (node (lf 16040452267) (lf 7449862223) (lf 8523751535) (lf 3506547)))) (node (node (node (node (lf 145140366901257) (lf 3383707) (lf 145140366901257) (lf 145140366901257)) (lf 132503030833321) (lf 132505178595529) (lf 13577312605488242360368)) (node (node (lf 101715631349909) (lf 138550948364346) (lf 101715631349909) (lf 101715631349909)) (lf 104466222637210) (lf 9150593986187843240136) (lf 141304359002353)) (node (lf 12819095703) (lf 35738356260921) (lf 69825498701915) (lf 3195163)) (node (lf 8560118009301034123400) (lf 12101532526851584983048) (lf 1613989) (lf 3375445))) (node (node (node (lf 148439304618014) (lf 131951596797976) (lf 148439304618014) (lf 148439304618014)) (lf 11363464594523139899412) (lf 6107586627) (lf 206716307046456)) (node (node (lf 12550643867) (lf 136352864600136) (lf 12550643867) (lf 12550643867)) (lf 68723839311917) (lf 122060556427466) (lf 141303956250817)) (node (lf 106113677910169) (lf 141300197744817) (lf 123710025195735) (lf 3408169)) (node (lf 401453) (lf 6107521091) (lf 66528037642313) (lf 3342687))) (node (node (node (lf 1243039680132513813) (lf 139649252048936) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 66524279119913) (lf 1761367) (lf 8389615675)) (node (node (lf 4093878293) (lf 123159932829786) (lf 4093878293) (lf 4093878293)) (lf 139101174472885) (lf 68725987057749) (lf 3416479)) (node (lf 29140078338083) (lf 5570617411) (lf 8265145767599913156766) (lf 3359035)) (node (lf 3154468903) (lf 14832738507) (lf 909355) (lf 3285391))) (node (node (node (lf 118208171548823) (lf 1736788) (lf 118208171548823) (lf 118208171548823)) (lf 136901614182553) (lf 123709622509769) (lf 140754468700348)) (node (lf 2214846487) (lf 69823350956063) (lf 123709890928845) (lf 3211535)) (node (lf 26940786663433) (lf 47834058006599) (lf 141302345490649) (lf 3162439)) (node (lf 1450033) (lf 16040730831) (lf 69826572574799) (lf 3408249)))) (node (node (node (node (lf 13423018121) (lf 3506559) (lf 13423018121) (lf 13423018121)) (lf 1080961229026328744) (lf 132506252353741) (lf 1153054011731804368)) (node (node (lf 119309428007061) (lf 117660629778496) (lf 119309428007061) (lf 119309428007061)) (lf 1548349) (lf 9150593986187843141784) (lf 141304358969569)) (node (lf 1318945) (lf 35738221944865) (lf 53332690001951) (lf 3178785)) (node (lf 3959791659) (lf 128107668906183) (lf 196819964198982) (lf 3539285))) (node (node (node (lf 13825851550) (lf 98967321215016) (lf 13825851550) (lf 13825851550)) (lf 101716973625493) (lf 1531274456545771540) (lf 141303956185305)) (node (node (lf 14698143899) (lf 119860995244116) (lf 14698143899) (lf 14698143899)) (lf 95509714816837451367415836) (lf 122060489179290) (lf 9482770506746634698944)) (node (lf 123708011454617) (lf 141300197728433) (lf 123710025162959) (lf 3309867)) (node (lf 11879686315) (lf 1679437) (lf 16712081641) (lf 3473761))) (node (node (node (lf 12147990677) (lf 109963242962996) (lf 12147990677) (lf 12147990677)) (lf 66524816023577) (lf 1540278906820018198) (lf 1007707)) (node (node (lf 10805813403) (lf 139652607492186) (lf 10805813403) (lf 10805813403)) (lf 139100905971869) (lf 68725718556749) (lf 3547567)) (node (lf 11611218085) (lf 46734412161093) (lf 53332690051153) (lf 3277117)) (node (lf 7449468967) (lf 1695823) (lf 925741) (lf 3457393))) (node (node (node (lf 18143619768341) (lf 1966192) (lf 18143619768341) (lf 18143619768341)) (lf 1116998273120665752) (lf 119311441666201) (lf 1720444884832075870)) (node (lf 4228112411) (lf 11732696719070832476190) (lf 139103322218653) (lf 3326223)) (node (lf 89464347826477860678582308) (lf 5839118407) (lf 141302345474265) (lf 3375433)) (node (lf 62126769446957) (lf 14966972615) (lf 909359) (lf 3506553)))) (node (node (node (node (lf 630829) (lf 1245208) (lf 630829) (lf 630829)) (lf 3959840803) (lf 1080987069898670284) (lf 9445818464106941382832)) (node (node (lf 7969822186296669536392) (lf 136352327729216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064504365) (lf 51133398278171) (lf 141304358772929)) (node (lf 53330676293663) (lf 11806208975238779502624) (lf 69825364451415) (lf 3293473)) (node (lf 102816082665643) (lf 7969930299079227113608) (lf 196819963920422) (lf 3473751))) (node (node (node (lf 10335994004) (lf 109962437656616) (lf 10335994004) (lf 10335994004)) (lf 101167217803412) (lf 121510599237781) (lf 140754200363224)) (node (node (lf 1286173) (lf 138552693194836) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 68725987057755) (lf 3187075)) (node (lf 1008911880453079192) (lf 9445602264933595545776) (lf 140202833862815) (lf 3195187)) (node (lf 12685025453) (lf 5436448837) (lf 16712016041) (lf 3359079))) (node (node (node (lf 117110136316053) (lf 123157382692916) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703129) (lf 122060287959190) (lf 8389369917)) (node (node (lf 10805813397) (lf 139653010145376) (lf 10805813397) (lf 10805813397)) (lf 9298023808194401632412) (lf 123709890977997) (lf 3326217)) (node (lf 1368103) (lf 13758963909) (lf 1585320401457348688) (lf 3375425)) (node (lf 12819243183) (lf 6375989323) (lf 8389533741) (lf 3359091))) (node (node (node (lf 18143619751945) (lf 105565599039546) (lf 18143619751945) (lf 18143619751945)) (lf 34638576115755) (lf 123709622493337) (lf 141304358756543)) (node (lf 6375858207) (lf 140200686117039) (lf 8265136760400524181660) (lf 3277077)) (node (lf 101716705222821) (lf 14362984647) (lf 141302345441441) (lf 3490121)) (node (lf 11216124835161333678124) (lf 53331750412361) (lf 8523735087) (lf 3375485))))) (node (node (node (node (node (lf 17314627618) (lf 3506557) (lf 17314627618) (lf 17314627618)) (lf 132503030849705) (lf 12396644407632502292552) (lf 1974385)) (node (node (lf 101715631349911) (lf 123157785346106) (lf 101715631349911) (lf 101715631349911)) (lf 94905178115550791936065562) (lf 123709622395033) (lf 1153061708313116862)) (node (lf 10671579287) (lf 1144019871287591070) (lf 1826911) (lf 3490073)) (node (lf 8560118009301034123428) (lf 57729796874309) (lf 9445746396616225063072) (lf 3178833))) (node (node (node (lf 13691617436) (lf 117657945423896) (lf 13691617436) (lf 13691617436)) (lf 11363464596172608782372) (lf 5704933443) (lf 203417839091762)) (node (node (lf 50031738740763) (lf 119860189937736) (lf 50031738740763) (lf 50031738740763)) (lf 35738221977645) (lf 104576584816600607743361050) (lf 141304224686273)) (node (lf 10625612834976808796184) (lf 106115691389089) (lf 69825364418591) (lf 3309861)) (node (lf 3020251173) (lf 1663051) (lf 8121032777) (lf 3277149))) (node (node (node (lf 46732801187861) (lf 131952670539816) (lf 46732801187861) (lf 46732801187861)) (lf 35737953542169) (lf 118761551593620) (lf 8523849851)) (node (node (lf 2214830101) (lf 136353804124246) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 68725718605901) (lf 3293443)) (node (lf 10699336765825203077155) (lf 4765294659) (lf 140202699612319) (lf 3506485)) (node (lf 3288719399) (lf 761933) (lf 136904835670185) (lf 3391851))) (node (node (node (lf 152834129723415) (lf 1523770) (lf 152834129723415) (lf 152834129723415)) (lf 106115288604825) (lf 119311441764553) (lf 140754468700348)) (node (node (lf 14832607389) (lf 139654620758136) (lf 14832607389) (lf 14832607389)) (lf 35738356244511) (lf 121510733455517) (lf 3293453)) (node (lf 1425575) (lf 43435608825923) (lf 123710025212113) (lf 3178821)) (node (lf 12819226791) (lf 14027448523) (lf 8523751535) (lf 3539315)))) (node (node (node (node (lf 145140367032329) (lf 3408255) (lf 145140367032329) (lf 145140367032329)) (lf 132504104607917) (lf 132506252353743) (lf 141303419363561)) (node (node (lf 119307817394325) (lf 139650460008506) (lf 119307817394325) (lf 119307817394325)) (lf 855787295844155546) (lf 8265118743802991411352) (lf 141304359002337)) (node (lf 14966579351) (lf 35738356260897) (lf 53332690034719) (lf 3244315)) (node (lf 8560118009301034107016) (lf 12101532530700077023240) (lf 15637979301) (lf 3391829))) (node (node (node (lf 1433759) (lf 136349643374616) (lf 1433759) (lf 1433759)) (lf 11363464596172608667668) (lf 1744981) (lf 25233924152)) (node (node (lf 14698127515) (lf 138551887888456) (lf 14698127515) (lf 14698127515)) (lf 68723839311901) (lf 122060556427418) (lf 141303956119745)) (node (lf 123708011454623) (lf 141300197744801) (lf 123710025195727) (lf 3424553)) (node (lf 4094009381) (lf 12175256455500821782594) (lf 66528037642281) (lf 3375457))) (node (node (node (lf 10537345173) (lf 1474612) (lf 10537345173) (lf 10537345173)) (lf 66524279119897) (lf 52232641470535) (lf 1040507)) (node (node (lf 6241361941) (lf 131956025983066) (lf 6241361941) (lf 6241361941)) (lf 139101174472877) (lf 53332555767837) (lf 3449251)) (node (lf 29140078370853) (lf 1613893) (lf 9371954918371161129118) (lf 3391803)) (node (lf 4228243499) (lf 14027432133) (lf 1630370142699995178) (lf 3375473))) (node (node (node (lf 14429708439) (lf 1753174) (lf 14429708439) (lf 14429708439)) (lf 864792845361676440) (lf 136904298930391) (lf 2089087)) (node (lf 4228128799) (lf 69823216705583) (lf 139103322218709) (lf 3244303)) (node (lf 57727649128487) (lf 5302198343) (lf 123710025179297) (lf 3211591)) (node (lf 35737416622121) (lf 13893198023) (lf 69826572574767) (lf 3424633)))) (node (node (node (node (lf 13423149193) (lf 3539327) (lf 13423149193) (lf 13423149193)) (lf 1080969475564880044) (lf 132506252353737) (lf 1153054011731804336)) (node (node (lf 6789122479188201341064) (lf 119859653066816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738222026805) (lf 9150593986187708924056) (lf 141304358969537)) (node (lf 35736342749213) (lf 35737953509409) (lf 69825498701903) (lf 3211553)) (node (lf 3959808043) (lf 119311039013061) (lf 196819964198950) (lf 3359063))) (node (node (node (lf 1237141) (lf 1376296) (lf 1237141) (lf 1237141)) (lf 103915996881045) (lf 1531270608053633044) (lf 141303956185273)) (node (node (lf 120409073901723) (lf 123159530176596) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187765) (lf 1810525) (lf 9482770504547611443392)) (node (lf 864779649745649816) (lf 106115288670369) (lf 140202833862871) (lf 3178801)) (node (lf 11611234469) (lf 5436448843) (lf 16175145161) (lf 3490145))) (node (node (node (lf 14295670933) (lf 116560312827956) (lf 14295670933) (lf 14295670933)) (lf 66524279021593) (lf 1540282755446259734) (lf 1007675)) (node (node (lf 10537361557) (lf 131956428636256) (lf 10537361557) (lf 10537361557)) (lf 7084401006900703232156) (lf 68725718556701) (lf 3383707)) (node (lf 12148088997) (lf 1459208065542299714) (lf 53332690051105) (lf 3277119)) (node (lf 7449600047) (lf 5436465223) (lf 1024077) (lf 3482023))) (node (node (node (lf 31337759301653) (lf 2031736) (lf 31337759301653) (lf 31337759301653)) (lf 1531963) (lf 136903762043033) (lf 1720444884832075838)) (node (lf 6375596059) (lf 106115691405487) (lf 139103053717709) (lf 3178773)) (node (lf 89464347826474012186542088) (lf 12027664488512367419458) (lf 123709890961569) (lf 3408201)) (node (lf 62126769446953) (lf 16040714439) (lf 8523735119) (lf 3539321)))) (node (node (node (node (lf 147339658756124) (lf 102264782405656) (lf 147339658756124) (lf 147339658756124)) (lf 1378133375302656034) (lf 1080987069898670280) (lf 1153054011328954544)) (node (node (lf 7969822190145161576584) (lf 138551351017536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064504349) (lf 52232909905947) (lf 141304224751857)) (node (lf 35736342732825) (lf 11806208975238511067168) (lf 52232909938719) (lf 3457315)) (node (lf 11678351531) (lf 8560226109437932765320) (lf 1908841) (lf 3490135))) (node (node (node (lf 1220629) (lf 116559507521576) (lf 1220629) (lf 1220629)) (lf 103366241058964) (lf 119311307415701) (lf 140754200363192)) (node (node (lf 2214830107) (lf 139652204838996) (lf 2214830107) (lf 2214830107)) (lf 103916399665325) (lf 53332555816989) (lf 3195139)) (node (lf 2617548835) (lf 9445602264933595545760) (lf 122610245099727) (lf 3309875)) (node (lf 12684992677) (lf 6241787981) (lf 15638012073) (lf 3408231))) (node (node (node (lf 117110136348821) (lf 131953475846196) (lf 117110136348821) (lf 117110136348821)) (lf 136902151184565) (lf 118761685827734) (lf 1711436586065559612)) (node (node (lf 12684894365) (lf 136355548954736) (lf 12684894365) (lf 12684894365)) (lf 9298010295745849426076) (lf 139103322218715) (lf 3178765)) (node (lf 2751782947) (lf 14295834821) (lf 1585320401457348640) (lf 3408193)) (node (lf 16040468655) (lf 7449731147) (lf 1639378441600598060) (lf 3391859))) (node (node (node (lf 10330428900450345598996) (lf 109963645616186) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 34638576050203) (lf 136903762026697) (lf 140203773386943)) (node (lf 10805829787) (lf 140200686117023) (lf 9298167940976811344028) (lf 3293461)) (node (lf 97318121808009) (lf 1646665) (lf 9445746397716005191888) (lf 3162443)) (node (lf 11216124835161333661736) (lf 62128917192783) (lf 140203907735759) (lf 3391869))))) (node (node (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607919) (lf 12396716465226540220488) (lf 7584210993)) (node (node (lf 119307817394327) (lf 131953878499386) (lf 119307817394327) (lf 119307817394327)) (lf 94905178124557991190806554) (lf 136904298930329) (lf 140203706269886)) (node (lf 12819095707) (lf 1144019321196232862) (lf 53332690034775) (lf 3522841)) (node (lf 8560081976655523119240) (lf 12101532530700077023300) (lf 1908933) (lf 3211601))) (node (node (node (lf 647199) (lf 119856968712216) (lf 647199) (lf 647199)) (lf 11363464596172608782356) (lf 6107619411) (lf 2039929)) (node (node (lf 1270046982769180699) (lf 123158724870216) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 35738221977629) (lf 104576584825607806998102042) (lf 141304224555201)) (node (lf 10625756950164884652056) (lf 141300197744825) (lf 105784551419033653416149022) (lf 3227943)) (node (lf 368683) (lf 6107537483) (lf 8121032745) (lf 3342685))) (node (node (node (lf 1243022086335823893) (lf 136350717116456) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 66524816023605) (lf 120960574849172) (lf 1024123)) (node (node (lf 4093911069) (lf 138552827412566) (lf 4093911069) (lf 4093911069)) (lf 106115557138605) (lf 68725718605853) (lf 3326211)) (node (lf 1351717) (lf 5033730115) (lf 140202699579599) (lf 3522869)) (node (lf 4228259887) (lf 14027432139) (lf 1117024664621220008) (lf 3457387))) (node (node (node (lf 10671562903) (lf 1572928) (lf 10671562903) (lf 10671562903)) (lf 136902151184553) (lf 136903762043093) (lf 140754468700348)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 69823350956091) (lf 139103053766861) (lf 3326221)) (node (lf 1384489) (lf 47833655337027) (lf 141302345490653) (lf 3195205)) (node (lf 16040452263) (lf 14027448519) (lf 7584211023) (lf 3252619)))) (node (node (node (node (lf 110512261243017) (lf 3441023) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607913) (lf 123709085556937) (lf 132507191877809)) (node (node (lf 101715094446217) (lf 109964048269376) (lf 101715094446217) (lf 101715094446217)) (lf 103366643761306) (lf 9150593986187843240088) (lf 141304359002305)) (node (lf 14966841503) (lf 35738356228129) (lf 53332690001999) (lf 3277083)) (node (lf 1400875) (lf 12101532530700077006856) (lf 15570862244) (lf 3424597))) (node (node (node (lf 1695903) (lf 138548666662936) (lf 1695903) (lf 1695903)) (lf 103916265447589) (lf 51132995624981) (lf 206716307046456)) (node (node (lf 120409073885339) (lf 139651399532616) (lf 120409073885339) (lf 120409073885339)) (lf 68723570810909) (lf 999920078253801626) (lf 141303419248833)) (node (lf 106113677893785) (lf 106115557171377) (lf 140202833862875) (lf 3457321)) (node (lf 368677) (lf 120410416455883) (lf 62129453998121) (lf 3408225))) (node (node (node (lf 12147957909) (lf 102266661453876) (lf 12147957909) (lf 12147957909)) (lf 35737953443865) (lf 1540282755446358086) (lf 8523833435)) (node (node (lf 6241624093) (lf 136354072559706) (lf 6241624093) (lf 6241624093)) (lf 139101174472861) (lf 68725987057741) (lf 3482023)) (node (lf 1315075283132653602) (lf 46734143692867) (lf 9371954918370892693662) (lf 3440955)) (node (lf 7449468971) (lf 14832771277) (lf 1024113) (lf 3408241))) (node (node (node (lf 117658348617879) (lf 1785946) (lf 117658348617879) (lf 117658348617879)) (lf 1116998273120764072) (lf 123709622509721) (lf 69827243532351)) (node (lf 6375612447) (lf 69823216705567) (lf 123709890928797) (lf 3260687)) (node (lf 57727649128485) (lf 5839069255) (lf 123710025113761) (lf 3227975)) (node (lf 62126769446959) (lf 14966972619) (lf 1040495) (lf 3449251)))) (node (node (node (node (lf 368669) (lf 92369177608216) (lf 368669) (lf 368669)) (lf 3959857203) (lf 1008921229322191048) (lf 1085498367650955440)) (node (node (lf 7969714099905612644488) (lf 123158187999296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738222026781) (lf 1794139) (lf 141304358904033)) (node (lf 35736342749209) (lf 11806208975238779568176) (lf 69825498701855) (lf 3244321)) (node (lf 3959775267) (lf 128107668906121) (lf 196819561267238) (lf 3408215))) (node (node (node (lf 1269909) (lf 102265856147496) (lf 1269909) (lf 1269909)) (lf 103366442524836) (lf 1531274456545656852) (lf 141303956054201)) (node (node (lf 14698373275) (lf 131955623329876) (lf 14698373275) (lf 14698373275)) (lf 106115557187757) (lf 53332555817045) (lf 9482761497348356702400)) (node (lf 1008894837821505688) (lf 141300197695665) (lf 123710025162911) (lf 3211569)) (node (lf 12684992683) (lf 5167996997) (lf 16175145129) (lf 3514795))) (node (node (node (lf 99516339658901) (lf 117659824472116) (lf 99516339658901) (lf 99516339658901)) (lf 11511308769138242289688) (lf 122610110881943) (lf 8255135803)) (node (node (lf 12684861595) (lf 136354475212896) (lf 12684861595) (lf 12684861595)) (lf 9298023808194401697964) (lf 105180088500219139439820828) (lf 3178761)) (node (lf 12148121765) (lf 1459212463857246274) (lf 53332689952801) (lf 3309887)) (node (lf 11879702699) (lf 6376005711) (lf 1024045) (lf 3506545))) (node (node (node (lf 31338296188951) (lf 2064508) (lf 31338296188951) (lf 31338296188951)) (lf 34638710399003) (lf 123709622493385) (lf 1720444884831944766)) (node (lf 4228112407) (lf 106115691405471) (lf 139103053717661) (lf 3195157)) (node (lf 89464347826477860678582280) (lf 118211393167559) (lf 123709890896033) (lf 3424585)) (node (lf 11215908654132681343016) (lf 16040845519) (lf 8523735087) (lf 3187075)))) (node (node (node (node (lf 1417373) (lf 105563317338136) (lf 1417373) (lf 1417373)) (lf 1482805) (lf 1080987069898653896) (lf 1007699)) (node (node (lf 7969822190145161560200) (lf 139650862661696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570860085) (lf 104576584825608357357961290) (lf 141304224751841)) (node (lf 53328528777241) (lf 11806208974138999439392) (lf 69825364451407) (lf 3178789)) (node (lf 12483674283) (lf 8560262138234951729288) (lf 8121098345) (lf 3359067))) (node (node (node (lf 29139004497941) (lf 117659019165736) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163456660) (lf 121510330671253) (lf 140754200232120)) (node (node (lf 1946378261) (lf 119861129461846) (lf 1946378261) (lf 1946378261)) (lf 103916399665309) (lf 51133398294605) (lf 3219847)) (node (lf 2885984291) (lf 9445602264933595480224) (lf 140202699612375) (lf 3375413)) (node (lf 846773498580123812) (lf 663629) (lf 136905372803273) (lf 3424615))) (node (node (node (lf 954862087519273109) (lf 136351522422836) (lf 954862087519273109) (lf 954862087519273109)) (lf 101716973658265) (lf 999917878962077846) (lf 141304224522429)) (node (node (lf 14832378013) (lf 138554572243056) (lf 14832378013) (lf 14832378013)) (lf 9298023808193998979228) (lf 123709890977949) (lf 3195149)) (node (lf 3154452519) (lf 14295867589) (lf 1585320401457250336) (lf 3440961)) (node (lf 11745452199) (lf 6375989319) (lf 1957999) (lf 3424627))) (node (node (node (lf 10330428900450345598984) (lf 116560715481146) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 94905178124558541550665770) (lf 119311307448473) (lf 140754603065566)) (node (lf 10805829783) (lf 140200551866543) (lf 9298167940976811278492) (lf 3277079)) (node (lf 101716168319113) (lf 44535120453701) (lf 9445746397716005191840) (lf 3195211)) (node (lf 106114751783085) (lf 53331750395977) (lf 140203907735727) (lf 3416479))))) (node (node (node (node (node (lf 145138219417609) (lf 3359103) (lf 145138219417609) (lf 145138219417609)) (lf 106114751766697) (lf 12396716473473078771788) (lf 62129454063665)) (node (node (lf 119309428007063) (lf 136351925076026) (lf 119309428007063) (lf 119309428007063)) (lf 104466222637226) (lf 136903761928345) (lf 141304359002361)) (node (lf 14966579355) (lf 1581121) (lf 53332690034767) (lf 3162395)) (node (lf 8560118005452542083208) (lf 12101424440460528091144) (lf 1908901) (lf 3342673))) (node (node (node (lf 647215) (lf 123155503644696) (lf 647215) (lf 647215)) (lf 11363446580124630417428) (lf 5839151171) (lf 25233924200)) (node (node (lf 1270064574955225115) (lf 131954818023496) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 68723839311925) (lf 122610379350171) (lf 141303956250849)) (node (lf 10625756967207516225564) (lf 106115691323553) (lf 105785658223678075989245982) (lf 3309863)) (node (lf 3288703013) (lf 6107553867) (lf 7047028777) (lf 3318163))) (node (node (node (lf 1243039678521868309) (lf 138549740404776) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 31339638497305) (lf 990910679573102740) (lf 8389615707)) (node (node (lf 6241394717) (lf 139652339056726) (lf 6241394717) (lf 6241394717)) (lf 106115557138589) (lf 53332555767885) (lf 3350935)) (node (lf 29139809902627) (lf 5033746499) (lf 140202699579551) (lf 3277113)) (node (lf 7449485359) (lf 13758980293) (lf 909387) (lf 3309933))) (node (node (node (lf 14429659287) (lf 1638472) (lf 14429659287) (lf 14429659287)) (lf 136902151184537) (lf 119311441764505) (lf 16980345020)) (node (lf 2214846491) (lf 69823350956079) (lf 139103053766813) (lf 3162383)) (node (lf 26940786663461) (lf 4899528771) (lf 123710025179345) (lf 3342661)) (node (lf 16040583343) (lf 14966989007) (lf 7584210991) (lf 3375481)))) (node (node (node (node (lf 11275534473) (lf 3473791) (lf 11275534473) (lf 11275534473)) (lf 864788446912544936) (lf 132505178579145) (lf 141303419314353)) (node (node (lf 119307280490633) (lf 116561118134336) (lf 119307280490633) (lf 119307280490633)) (lf 104466155389082) (lf 9150562459341049888920) (lf 141304358969585)) (node (lf 8191210140627843104918) (lf 35738222010401) (lf 69825498701911) (lf 3490077)) (node (lf 32438613270563) (lf 110514274869385) (lf 7449665575) (lf 3490133))) (node (node (node (lf 1695919) (lf 139648178307096) (lf 1695919) (lf 1695919)) (lf 103916265447573) (lf 1531274456545771588) (lf 206716307046456)) (node (node (lf 12550660251) (lf 117661971955796) (lf 12550660251) (lf 12550660251)) (lf 95507501207548606221221916) (lf 120960977551514) (lf 9482770506747171569856)) (node (lf 123708011454621) (lf 141300197728441) (lf 123710025195679) (lf 3162411)) (node (lf 499757) (lf 13826097355) (lf 66527500509225) (lf 3440993))) (node (node (node (lf 14295441557) (lf 105565196386356) (lf 14295441557) (lf 14295441557)) (lf 66524816023593) (lf 1540282755446358038) (lf 8523833403)) (node (node (lf 85837127663781805736280084) (lf 138553095848026) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905971885) (lf 68725987057693) (lf 3514795)) (node (lf 1315079681447600162) (lf 46734412128323) (lf 1843297) (lf 3522875)) (node (lf 4228243495) (lf 14832738501) (lf 925773) (lf 3441009))) (node (node (node (lf 1253401) (lf 1835104) (lf 1253401) (lf 1253401)) (lf 1116994424494424216) (lf 136903762043081) (lf 69826438225983)) (node (lf 2080595991) (lf 11732417495893935505438) (lf 139103322218701) (lf 3293455)) (node (lf 89462576903014139050622984) (lf 5839052867) (lf 123709890961617) (lf 3342663)) (node (lf 35737416605737) (lf 16040714443) (lf 909391) (lf 3473785)))) (node (node (node (node (lf 630813) (lf 98966247473176) (lf 630813) (lf 630813)) (lf 3557187619) (lf 1080978823360118984) (lf 1153054011731607728)) (node (node (lf 7969822190145161576596) (lf 131954281152576) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723839311931) (lf 52233044189211) (lf 141304358904001)) (node (lf 53328528793625) (lf 11806208975238779568160) (lf 52232909938767) (lf 3277089)) (node (lf 10994520702001000833058) (lf 8560262142083443769540) (lf 1612349146718060582) (lf 3424599))) (node (node (node (lf 1269911) (lf 105564391079976) (lf 1269911) (lf 1269911)) (lf 103366442524820) (lf 121510599237829) (lf 136904835801273)) (node (node (lf 981886983952629915) (lf 136353669906516) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557187741) (lf 53332555817037) (lf 3162371)) (node (lf 1008911880453079196) (lf 7121298999747529801888) (lf 140202833862863) (lf 3309873)) (node (lf 11879686309) (lf 630859) (lf 16712016073) (lf 3539297))) (node (node (node (lf 117108525703317) (lf 119858847760436) (lf 117108525703317) (lf 117108525703317)) (lf 106115288703145) (lf 122060287959238) (lf 2072701)) (node (node (lf 14832345243) (lf 138553498501216) (lf 14832345243) (lf 14832345243)) (lf 9298023808194401697948) (lf 123709890978005) (lf 3227913)) (node (lf 98967590600869) (lf 117111747322053) (lf 53332555735073) (lf 3350935)) (node (lf 11879702695) (lf 7449747535) (lf 8389533773) (lf 3539313))) (node (node (node (lf 31337759301641) (lf 2080894) (lf 31337759301641) (lf 31337759301641)) (lf 33539064487963) (lf 136904298930389) (lf 1720444884026638398)) (node (lf 6375596055) (lf 140200686117051) (lf 9298167940976811344076) (lf 3227925)) (node (lf 89464347826477860678565896) (lf 13826064583) (lf 123709622460577) (lf 3457353)) (node (lf 11216124826914795126824) (lf 1712209) (lf 8523735119) (lf 3219847)))) (node (node (node (node (lf 1679517) (lf 109961363914776) (lf 1679517) (lf 1679517)) (lf 33538661834773) (lf 5839167571) (lf 1007667)) (node (node (lf 1269787) (lf 116561655005256) (lf 1269787) (lf 1269787)) (lf 68723570860077) (lf 104576584825608357357961242) (lf 141304224751809)) (node (lf 53330676293661) (lf 141300197744829) (lf 69825364451359) (lf 3195173)) (node (lf 1417261) (lf 8560262142083443769480) (lf 7584161865) (lf 3391835))) (node (node (node (lf 46731190542357) (lf 119858042454056) (lf 46731190542357) (lf 46731190542357)) (lf 1515577) (lf 120960776315076) (lf 136904768684216)) (node (node (lf 4093878299) (lf 123159664394326) (lf 4093878299) (lf 4093878299)) (lf 139100906021045) (lf 68725718605909) (lf 3227907)) (node (lf 2886000675) (lf 9445602264933327044768) (lf 122610245099679) (lf 3391797)) (node (lf 1433647) (lf 6241755205) (lf 136905372803241) (lf 3457383))) (node (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (lf 136901614280873) (lf 122060220711062) (lf 17181941980)) (node (node (lf 12684861589) (lf 139654083887216) (lf 12684861589) (lf 12684861589)) (lf 1564735) (lf 121510733455565) (lf 3244301)) (node (lf 3154436131) (lf 116561924391109) (lf 1585320401323032608) (lf 3522881)) (node (lf 12819226795) (lf 7449731143) (lf 925807) (lf 3473779))) (node (node (node (lf 10330428900450345582600) (lf 117660227125306) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 94905178124558541550665754) (lf 136903762026649) (lf 140754603065534)) (node (lf 12819112095) (lf 140200551866527) (lf 9298154428528259072156) (lf 3408153)) (node (lf 128105521160357) (lf 57729259987013) (lf 9445746397716005126304) (lf 3244363)) (node (lf 132503030849709) (lf 62128917192781) (lf 131957436039342) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19243964ad9943a1eaa56bc5dd0c2d2b56514865a95a728a43384ad18bc61674567ca350ce12b1e2ad865b0e7f1fec3d646cb8bbe1642364c7ad0f5e1b24365873f0eea089c1c6803b158d2b36029823a95970c2c2ad4ac984da01641384ac78696110a562c47314592a963258aa4958716a455e87eb0c4d2b06237863e957f01041134abd8802156255dc80d0f7b1fb43de4ab99022260c2174989931210c255bc2510c55021e0488087007128e63ca87fd0fb51e2e51c878a93cf0944090862b0ab61fae4f387ea956b07cc0ba4ab38242156a558c25315592abe50e87e6955b16bc31646cf8d9e1e6a555c4b30afd2aa620f842e954f14142ac4aa58bc219c2551c36107352a862ee867c953f0a443334a9d84be18ea54dc41f086123f631188fd0c592a661d784b0952f0b944cf4a958066117a549c6890cc12a46344865e8ebf204c18b86d18da21d7a547c5ed0b212a3628786709517166c3134a898bda164a543c4270d6d2a1635086689507108c4844a818d0e197a53fc4e10cbd29f62ee861494f7046c01e807a8d771fdc35d490f921e00a253cc5cb076e0eaa3dcc7b90da71b4c3f3862694ef00f411249bd808226f253ac245042a0a4c11146db8db6006a539c5030afd26c61538245136129c64d4862a94df107c536c041086129ae125862a94d30db42264a658c4e010453287f094cf200c532c9830861298e153865a94c30104112477b87520e9448442d78fea1dea16ac2d7003a0b5252fc6a3135f19844d782cc930b104430d42cd859a261252eca5d09de197a52ec65f0cc213c44c24a5b8cfa1a0417d893094b30f3c1af4a5794ae210c2cf883894af169c2d088a694ab197c33082cb1225294e123800500fd29462588a4f806e117a489c4e7122529361f783e30c31292e2fd84090c3129262418580948f0b2411b47298e521cfa522c46708b5290e298857a9483083419c4a3f848a18aa51ec61b1477076c3084a398d921eb42ad4a378fd2189a51ac80d1287275c31347778fa61dda403c8070b52250a519c5050ab528c6275835b088d28be4bc87e88d9f18a436787f0945b098431e4a2b84c218ea514c96b0ff126362f1898c944f0a4433047298ffa1ca2512c2a712c1288e28789f1144325242264a1f8fda1e5a50ec8090f25286e4f38558943300a417787538dda1f243a94a17859e198250ac59d14270db42c84a11816a00e2507c4e10ccd27861ea89e0941b0acc11a46f18f521b1e01486c70de1282e14e827e941310042ae4a078f7220243b84a05884a141424f4a03816a12c2500c78b0ffa1eb24ffc621086527f63a0827f0d961d324fdc5f70ce127e615f866693ef02d4147472b8fda1caa4fac2c9046923fe47f874093e723fc3c649f18a1e19d24f7c67113db25ac3d549eb93be1bfa4c8c67f13221a024f4c1e30061279e36587ae922f245c40349e593be1d6a4f1c5130aba27861eb867093bf1ff439f49dd8b4618b24edc4130b82186a381c7b50e0525be47d85e312dd27662de86388b3317b42cc49d78d961faa4eac7330e0f1fd438349d38fd61fb43ae49d18b8625da4e7c10d0605273633a83e10ce5272e01480a70dd21c263fb8708939311341ef8670938f17a433849c5841a0cfa4e1c2bf05112706350865e937f0d7401149bd883e10ca396c2970cb51b36366872c937713ac4dcc68b0cbd26de311873d10121f624dac2b90cc126ce132863a936326ac31549af89e6197a4d6c62d1357196c4d4c7e90ff71ff43fd49a78d5618e24d2c4650c7d266e235899a9347096c31d49a185ee24124cfc5090ce92676230899b8a6611624ccc2bf0cc1265e34f8660932b135c25547458da21d124c9c46b128126462a3898f8bfa00c24c4c9890f15263636988070ce5262e39f89898d92261e3f4862a930b0b2c01149838d9e1e3a4c0c69f0c7925fe113897d8f1e25ee3da874292f31ff43c5497784be18fa4bac35b0b1925ce12b897182a6060a4b7c67312db1f9c4b5c809100d25a631789678b22259649d87e692c714f422f49618972196a4afc36b0b2125763bb87d30fdd256e3398959900e1b4c4abc7e70c551c963f2872492ab09f43a4c6d30e91254e346865e92a316cc1ad83a08ef31b3c3bc494f88f618e24a6c4eb0cbd252e1b8844d07c216424a4c7970fda20324a3c25b0d5218ea3b6c7e50ed92516212851706e211324a1c6d30fce18b2492c9250e7d25063538638927f1a341648660927b085414e8222927720243dc443b86ba10ec49cc23b126f0b1c49ac2c5004524ce232845892630fcc497c1e7006124b6347867c85170664145492b85fe24a617e8030924f17ec344867c924b1ff43f44923904e010442c47bf8fa61efa490c2ff0a8e1a1248fc0e30511247605a84aa9237150c2a0803092331b243c58430922f1b4c3c449158da61e4c226491389ca008a488c2c30582008a487c6e9121b006c35ec6bd0db9242e0f280308d73177c2c946b78d721adc00149098006006c35b87f50db5241e37387f50f05241615982889207000c01486bb0fee1ba2480c6e9005123fe36587fe91fb1f6440487e691f7167431448f980b2110a47bc89711eb167431348f38b3a216a474c8e911cd23c6122886491d323a40a988ef90ca23b6127883291d7167445a48e9847e08d4473c865048a212a069c0d30045) (ReplayFast.packedGroup 6 0x305e232863d047e2c8c334c03b0cd208925fcc6750ce20b945fc4915922a1f9a60acbdf0c4d27be2f189ef1579304e02084b50861300e2f18c02982327c45d38c0f8da2204a5ffc87717fe212a606c1f304820c52605c2670c812ffe5e0886b17b22ffc4364c09901a202c40987410e961b44603c22504fe2e9c18b80bb01ce301605380470dee1c2a601c7db1803202c3384bff884a08545fec7db17f7202c5b04bf98bc626bc44b4bf78ba21b6a5fac90117e717444864bf1884a21b25f7cbe910e52fb61f2841497d70bb4175890e97d309243154669852219a25f3c23f04492f9623f8bda97c7107c5f0c62b17bf1f6c3f4400386a6000c3b34bdd842a1f6a5edc2670c792f66327865511a12f5e3ed880a97ab048c5e9c6c50e2d2f4642b850510a92f3e25a8a9a8f43209c3d08824979b1c4409147a1884212d42ac855b13c21b8438b81230176030c24f84310f1a1e824f1c55b13c6131c4874bcb9796093c1228830979720dc124884e979320344eb862b178f20cc124884a978b193c32688809787193c3fe4bc197822f0c4648519117d2f0e284850f11792f0646c88c70a0a2342598c54516612efe1f383f1073d2ef646a88db10562eee2ad8559023a045c5dcc3ff07f6243a163c05b058e08da5dbc83304a620625d4c8d909722342036c10b00d920261f883788ffb218c3fbcb450ce91fd655288708fdb20bc46c8849115a1f96200800507151f8e015854c8fc31924321888a8fbf20cc12688188fbb110c070843e8fb3191c32488808fa7016404b47c9844a212a3dac5ab0c511e9e23d879f8b6e18fa3cec121049a0c723cdc6a514b91d5e0ea8ba880371d5c00d40038eae000a36cc7570db100a63d380288d871e9c36147198f4e1c6237dc7a70df51b863e486e08d8b1f2436246c18f921b0235fc7e50d7d1c863f287208def1f9437b46d78fca1b5a10dc7f704351df63fb877c8e3f1fdc38f46f58fee1bd2397c7f50e5d1c3e3f6870e8ec31ff43cf474b8ffa1d2a377c8090ddd1d3e404879c8e771d843a747058ec21c12067c7b5019d1ce63da879a82871f4c0a146238fc6188a38dc7e10c451c3e3ee86228ddf1f6431146ed8fbe188a10dc73904351b9639d821a82871c6c0a140cf8e1e033a014c6ef00511b86376802880371b9400d46df8dbe006a362c6e10035000e36280028d871b0c00146c18d82000a35fc6bf00052ed631588d497671a8c52a4a7b848629ea50ac5df14292db61348b6c936716e44d94b6984d22da25d8c6430ce52b062db8ac0975f1a7c4da4b5f84ae2d7a5d6c3c7075d2eae2dc863e975306c41094ba78242090c18b4ba581c614045d1c02105b92e86006809a973f15fc2bd8131091d1f6e3fe87da973b0fd41f386189737184c1f4861a9733177430947c58fa61f125cbc5cd11692e564eb862a9727003404e4b9182a2062a5c7c959161d1d063f687408f871ff43e146e98c862e142f986dd80521ba43fb86dd0baa174c00d4b8d820e0a225c5c425115d2e26208857e8dcf1b9c0144b878a661a021aac38b071a0d0c1aa4b85899e2e0e156865a9703145433a4b7f807a0ab41124b7d81960892371c01b0f4e1b8a5bdc42508992de625c88b096ef15dc30d4b7583d2062a5b9c101067d2dc62e688b88ea71d4c01446bb8d76000a35ec1f500361af439a4b6f8f0a1d963fb876496db170c243864096d700340494b69801a121c04d4b678bba1a125b2c3590b192d8e207861a96c317b43384907920e00a2567c509159d2d7e0a98a0c96bb14f43424b5b8b7218ea5acc20d0c252d5e2e18ac096ab170c31f4b53881218525a8c42511612d3e35684130c312d362078614969700a437386d4969300a437387328ed31fd43b44b478ce62d161728864968704240868932955f168c1b68627155e114a584c7ff0f5e133c584865a9683148c33a4b3f83c2066a27ac4f509e6008a278c4ef09e2008a0bfc50913cd05f60bf817d07412cd6286855d07a61132590c01f00420b4a51cc5bf1539264659a868f132228e40ec85fd0d1e19f42998b3516662c8430b47db8fb6188a1bec37d0ab128e659a8a3900612cf631d8b3b84be212a51cc68f0a8e042459a8b3314712ce658d8b378bfa0bf433f4b358a8a249a599c46f13b12cc62a38030965f16c42c64b2d8d020bec0184b2b86022ca60ec8612964f076430b4b25842a218a591c46508812c8620a8b1f879a197a58ec2f900612c6e018892b0a8e1a0258cc10908bd28e61bb845e8dcf1fd437347938c4628e422646fd8d0a19f417b86b480c700a403186ed0f921bf2369c6d30f252c5e10a8222962b01c454d4b138d0e19f2588c68f0c712c3e3218a8c8f1b1fb43c647018fda1c02586c6930c792c2e31084308eeb1fb43ba4b09818a156a54cc03715312c1e3258672960b00dc1444b0388022c06090855e959f19345674aff86da2bf622685910f7e1e6257dc96d0ce12be6578867495ef2aec3384af58e5a26a43144af3852226aa578c96d0c511f463e987d095df189c576ca2f085d25ee1b68abd15b211323c7c78f12f60892575c2e50ce52ba62f1836d15cf288433846eb8dd600a2572c36d08a1259e4b3862695c726a43134ae18b66186a56fc9ed0ab52b76090855b0fd618ba3d9c7b50f65286e05a8a988f2f100450d879695b7192414e865a8e5b)) (q (ReplayFast.packedGroup 6 0x25ac33a85130a2a19cc3f489df17fe1d2c0a3821518d2108c3ed4c698d821afc38686eb014e07341424c638c561fa44ef8bff0fce25ac4bc86710ce6145428982eb186f1b9c37589010db631241a786be834707ac24a81a318d2318c28a851318ee22645a3866f0c561fa44ef8bff0e9608543308291186d0d3e211834f085d31de24a81eb0346318c28a851305ca31a43398c7718f71d143f98c798c5621ca63bc21505ca0a4c24a8bff10e618ac3f4874b186d318e24a8c69042a19d417682eb05ca226431587e90fe2277c3d98bff0fda278c63a8c63024531d638887130dce3124639c9e10ab1318e0208227028e318a634c80d13ae31a4315889898d320343a08bff042a204c368880b0e960b941498c5b04fe09f458b813d18d1068e10a8495108a20dc1728293034618ac33986750fd2145428989df0e962ffc61bc27f189a09f20f5c83303d6090452a886483d707ac61b883298e325ac3fe4c3794aa30dc3fb85dd04e6198432f84e705a606e46398c7118d531ce33081b9052219bc28785030bba31d44ef875b174e0c540f98c7118e531d633081b90522177410a8225008231c42f08c739052317c4604c718b62184a631c6610cbe0a442598c6298d7178c44b4c63808208943a189830f6629b421a855b0ab230fc08e83b90db530de52a8c3705da31c261bc49510161d2c4068c6b10c907ae0f58c3718c531be2db863883d707ac631ca55168d07ae4198c6f0a26145452a880d028e08540f582eb18c61baa0f5c80d0e822ffc405874b042a1254330829104fe029c384886510261b4418a81eb120131be4198671101a1d043f68c6f05da19c452a8c7190261b4462d886498df31bc52a8b4498df12544198671101a202c3a58c6b0e822ffc10a86610522089413f8041014e1c343838711024620443d986c5098e156a636c46f074131ae3a08bff042a0b941498b1704fe051c634c0a718cf1c2c631cc630d7d31962d8863a98c7108c3874c6180822e9c4f2822498bf11cc62bc06708b1068e40986d110161d2c406874105260b9424a8b1718b6068c62b4c5d883e113a62dc29318b3046418b41a3853208540d1827d14aa0b9441b4c57901a1d045ff880b0e960854172829304fe09f458b813d014e1c2c62ac7210299314e20f870e97ff085414d8bed808608925ecc14317b2193c5ff88e497b3050c5f68bd910e9314611280bd04fd313e1db85ca989700141c64c278fd21fcc4ef874b0da2309a5eccbff14fe22dc41d824917b21454289862b0cbe1fa43f9891313be1d2c3688c27111e0b2c3304c27842a0b941498c2697db050c5f68874980f204c368880b0e9620343a0821505ca0a4c6034bed97da2ffe53f88ba97db085424a8a7f10762f6428185150a26143c457865f09ca244c5ff8a55111e0b941498c4b17da19cc3ae875b0e821d2c112827f04fa02f4626c1cd1395312e1498215101a202c40987410e961b44613c22504fe0c545d38317017607ac604c0470dee1baa5ffc23f048e18f4239882097db198414882cd0372223c1728315174e19cc0f988210bba22d42398b330c2e2fb422b4bd9842a125452a888f05ca0a4c1208c090ce9228e1f68bac8287212c0a1886e8e771cec40946c98bc6234a0a1c877042a050c5ff8bd910661b241248c270a121454289862b0fd21fbc3f387f113be1f0c366896b0f662a0c48086eb0dce1c4439988a30fb5312626584c71219311e12487ed842a1fb2451c6d71162092410a84230d7e051c53a8227162e010c020842d0532048c486855f07ee0ff41d983ff1146002446581f90b6605bc308813f0bba172a613cc27106531164b58b60987712dc48646c997b230ec0b486c89887178c5a34a8385d617d433947a1828e052c54146c990da21cc5ec867505ca0bac176821510d2108462086c908e61e8438787ae988312d42108215048e010453687890f221d3c3a2849f04ea08924bfc247008225fc5364c3b987621b261fc4230d6d2f6e2398bda8d931b2431e4c3d84ce206261dc80d042a21a461cc4210e1d30de4068741144e2c5a61ac42110d12be6172824f15f130ce232863898630014090807c82cf12cc2ac414390de059c0a181698a1221b20a1c16702d22f64471884911a2218412485070a16169431587e902861fba617c4290fb530b6091855e82871efc10a87db085230ac2c985f10dd61afc0ca8147028530ae0ae815b1205059e0b3887698530a4c1124c2784921694611c5ed15f72bec314416782d221d44258bd916c2203440987410f7a275c3688c23108a26bc44c82e50526059c120831502da2c5a612c4b71841308e313862b0b4a16745e58a5f1085059e14982e5108a090418a8b1702ce2a22610c3fd0ab1307e53a816d062930764228c0d11b5306e0f983148cd319a422047ed8532052c111416997fe05a443a477983e61e720b4c4650c7216dc2d8859b0c7a05a4281845706c2306446c884911be22b420085df0b221f0449d87790f961fb4304826703e6227260cc86d182f14244374bf989ea197a0b4c16910951b2640c826710c905a610a84650c7a08fc31c85b70b62166c5fc88d91092237c45684010cbe12cc2ac87af0f621ef43e885df0b2618240b381690d912fe610a84650c7216c45ec8bf9101a20443a087b3182e12cc43785b70b621564433840110e1) (ReplayFast.packedGroup 6 0x21b42848c3907ae223a61cc21518712de62648b78876720cc1d9886e892f232413987e111aa32ac14e821515b618ac3f487e70e9625ac13f84970ce92fee46a8bfb0e8a1fcc64f4bfb91aa2fec655c7ff13ae327e2d2862897f70a7410a87ed11920bac1768adb0786131448689010a3a2fec6178caa8767114c13981430fc20ecc6658c51193e10ac660867510161fec01243b387661d144028adb097221b21d9c2e505d60bb410a829d162e1fb4112814710da12e42848adb0ff2200c3a7896b0f660ecc56d88030f661fe44b58bcd98e6156c37380c317990ece661850918e61564480890d0d760ecc214849c972b2334538898b172a32c264fc215053a332466588b109922b6c3fc874912d609f43398675139a073428a8c9e999712e42848adb145219d2664c34f10d1331e25c89ea81df03bc05349eb94e22b6a229c87708a621ba3a6c7410e991ca610a8adb07861ca466280c701962dfc4f5807e998b135436287a28e53052c3f681a90e5205da653ca71053a085456d8c09019632264c5822498130f0c26a87a50baa006a229cc8902863024229883298ef08543f487e713be1d2c4b58b1704fa19cc0d68c7688a7085414e82730fc221a4653823f0492091c65f8675101a202c3a08a1f0e9609fc13e87fb092a085414e82730fc22b6c5c284cd034a21cc31e8453197132fe2878873197218f2653cc5112a900960128c51842a0a746284955892a25543fc896b198219d24aac495004b085414e8adb099a255465f8675101a202c40887010e821d2c3d9822504fe24343628ca70f0a1be401280ef01ce011c2e6855d00fa001420244538db61b1436f87070df2011c053822901de051c229844f06921afa628cb850ffe1fe43a0874918a1330e5c288ff16fd33062898515042a0a7465f87f90e9225ac13f827d189a19ca65fc5130a2a085414e8adb099a255448689010bea19cc406880b0e821d2c653827e92ab08544aa4cbd916e092465dc62b042a0a743f487e70ff6277c3a5896b15b62e1413f8675099a14546534c09981220ca657c8030f66156a610c4cd1841321e17582ed053a18ac3f487e70ff61d2c4b58adb170a133463d8cae9813322413981430fc230246438869048e2d145f28818990f050c13987e11912321c6044c93829608a263cc3f90ab930261b18c79181208543a08b7f0fda324c3fc896b070e2d8265ac5f30dcd0e1e17582ed0a260e1a649c29d042a1d041128b7f00762b6c2668cab09661c3c2138869164621aa604c741053a08541128cb510061ecc60484cf0186156c2878c929973119423f8822981332d440187b30ff225ac3a087ed05ca0bac1768c09196f144c63989e1099a2f542ae4c09853a1d0410a8c09044932d614e8741042a08943f68adb170a13343628cb38df2011a63dc2eb05da085428986e112021c3448681a5014e0a0a63cc7ff15b613342598b85101a1d3463c867105d60bb43744c7985d60bb410a829d0a06144c480890d034a31fc141436386c61ffc4eb8c78870f24042e9890c86c72b6c5c284b3099a31ec3a0877513ae08543f686c50df20a74112803b121a0bac176862b116e2404222834b06b622a41fc8047000a32ac1b1838698f731ec658c80d15b613345c282eb05da1fb448689010a2632be3748670993b0b9417582ed193932b61ad843e99572c5c3f68ca9828e242264ec62b0fd2277c3f6890d1202144c64e4ca78fda1b1438680a6993b20343d78713193a2402652c98b188d32764f081230ab9322643b814304e61f846448c9d10dd328e10a8ca18e1e1ffa64fc215053a1b84373870d193e2b6c26884d30db625563f681a512aa1cf264fc2150ffe1fe43a08749193209fa64ec4c915b61fe44b586750a261454339829d042a1d2413e81cd04fe1ffc3a0878d092a1b84480870d014e010c1148431027a318a64dc043045132665ff80a6992308a4218814718c5322613981430fc23224648886e992f1efc37649c98a42272264ac3df089928862908a2113f532464198b45069e091c2648adb10321fe410a8c91083e1bba649c819168a32465ed886a991320cc64488d50492323e3158c8d8492085414e8c8b8fd21f9c3fd89df15b6089421686ee99130d3c643c24910e50f5e2ad86710ab204441eb833b067e1b9c0dc871105b602e4091434f89922b6c40187b30ff225ac3ff87410f1a0bac176829d162e2ffc3f68147069e31ce2898c72869f1b9c1a789008287050c4254c8597721562641c03f00fd059e32f83f702cd32063738901189232046318988990300fc1a7c6db069e1aea63ac50f18b9050e437814310e931be6248a6d18c7108c35d4bd998d229d20d1c62b0fd2277c3f68bff0fe21ecc3f3896b0c9e051c6348c6305da0bac337828482872f640a18653034621da630c29318c1278e2438c6e908b107c46341eb8f1e2a6a0d1c1eb0346278c4228a551795278e0d181eb0492090452a8898834729540d1428598ea048c4f1416f842a18ac3f489df044e01043f68bff0fe21ecc3f3896b0fde1b343a586730cea14542898c81186e1b9c48086d50e221ccc36d87091892048c053855f050a0ff41ff813f001207e40b74c81838e07340e8816f050a05c405385af0e161b5c0044c7f813e12aa63ec1c703a205c263bc1cd121d30de31587e912f230da634c62b0fce))) (q (q (ReplayFast.packedGroup 6 0x255643a8955028605bc34f84950856193c4f58b470e231c444324b4789c219d44f88503197212ac01a844093d7050c0b7869f10ca138424a842b0c9e1c440d18675013e140c255495582de050c43a869f16890a6610a82991925125e23d8cac86c7193c5a3434f964600d4255416f90e605bc327834f1082092424b8363116632345da44978c9e2fec24b43638856092424a8ca6869f2f1c4ac816f069e0d8c663883e86c7193c24a8c870cea273428a862b0c9e314414e87e90ff62b6c2668c76869f05bc1b1864f12aa0d3c6658cbc86c713244f5434f8c9e0d3c1b1495582de193c60f850912aa2e5465d49558856193c1b18c510856193c1b18954983f10ac32783630ce92f262658043153505be0b78bc910e52f4e2ad855901d2048c1ff8bd2980f0b945ecc293174d2df61498c1e8e23193c1208c0682df21bc439887502de20ca1efc12307771b8438b429b8aba0eec2ad42858b5e00141ef416f8c9e05bc33a814305362df412485ab0c521fa43f889df0f66311c142429b82860a6c1248a6b0fd2277c53b87f10f66329432786710cea17a417582ed177227845de8558850b193c33885e90cea0b9417582ed05090a6e3278b7d0ce90a1614286e112fe1c5c4fe416f82de21ca0d1c21505262e9c13f874b0eb505be43a829b049618ac3f489df0fde1f443a5850f0a12140c0b7864f042a050c0d1883f107a13845ec84ab08c6027c41c87110a26145417582e50cde00a441b87370d46210c20085a90c1206a40fa41a38536092c31587e90a261454284816f0856193c0a181a30ce630ec61388930d46178c4654c3b8e96140c327821509c212ac04f871083473294125862b0fd2277c3f787770a12050c436824b14ee08545ec84e105ca143c2898c3b1122278448683b1034530ee17585130a2a118c5be85ab13c22ee448683c11896219a616c8650d4621c25ecc4e1088200ec54f8224853705bc43a829b0a1221b4419824917d21fa44ef897f0e96329428184b30956027c289864f042a2f643884b7d90e21a8c5a2497f842a2df214dc509028621b443a850309c212ac254809f106609245f487e913be1fc43d9874b194a144c28a842b0c9e0854613829b0e232a7c13f429b8a26145417586e10e2e219410a86a310e232fc14d8225007611141e381a3859a199a0b7c16f10dd063e10a827f04fa03cc626416f8c9e050c0c7816f0cea0b940d18847106e1a8c55288428347193c33a82e505d60bb433881a3048e1c4445c88b71162223c53586a3194a1fa43f888b513be1ecc2f48a7713c224345dc84b70ab11c463278675188230b446641a38c9e19d41728671034622e445b88b1111e092435188b50b5617a431489e10fd21fc44ef87b3188e0a1425d8c3a850b193c33a82eb05da19c42f486e10e2e0b9410a89fd179a0a6c11241a38c9e19d4172828518d105be28485150a2620fc46788b1119a25fc6528be9199205bc3f882eb05ca27843d986e11126312438b86a30246232c5dc855e831f050c0c787111066193c33a82e505d60bb433881a3048e31bc45c88b7111e29ac65286a30fd222d44ef85e914ee2ef44804c6f8c9e19d41728c2d18d3238444c86a3154a236a616c64f0cea0bac17689fb1901068e327867505ca0bac1768671042a068c45c88b7111e092435188b50b5617a431486e10fd21fc438b89df0f66311c4fe8b7d85362df24fec123177215720d1c4cb10e6193c33a82e505d60bb465281a28e2320cc28985150c9e1c4412389fd117222dc6528be90fd2309c4ef888f14ee1a8c45a896f17b327845dec3c3121927f612385130a2a140c25984950c9e08544bf88e10956027c5de8673199e226435188db0bd62404624829913fa1fb25dec4c70996091c289864f13c2312414c87ed0e7a1d2463d471190d212544398513194a31244f0816e831f12540a1871110e620cc434818f05091c46419871110d21254439897f8a26145464082eb18d11c46434849510e63324388816f84922fa43f489df0c9e2f640b7471184922fa43f887b313ae144c28a864f05d60b945a288750d461b9c64e88710e220ffc616418f8c9e19d417282eb05da091c0c788b9116e223c5358ca50d461fa43f888b513be1ecc53b8c84831f091c327867505ca0bac1768671042a334447088990d46236c2f489e10e122ef414c814b0fda25fc39e8c630e92063c1418015014d2ef6123804100de2ef43d7878d0e8231bc669c147044d33463278a6b19021fc43d98c7294ef085414d8a76999f08546304c698082091c327821514d61fa44ef8c69044d333638087ae99030104123821514d632943f4897913be089c0a38c8082b305643f787bf0b2d0a16327867505ca0bac1768ca51992068e5f487f10f660a120b7c2490c9e068c0b74cc9849218ac4928bfe994b09246524cbf977230b2658c29f034a09f24f0c2ed05d624021efc9e107be0e2a655c2e50765327e129862a8287050c42544538cea0bac176865b0ab231cc14f83bd121d0f5e053828087670a5c0908316828721dc419845302860ecc1eb886e98731fec56d43d784e61f84665886c876721bc1d982470482092411f845304e6050c3f08c39197e21b425c8adb10061ecc3fc896b05d60bb416f865704e60f5c5a24c3985d60bb416f82730fc2195c5bc8adb0ffe1fe4401896b0f66) (ReplayFast.packedGroup 6 0x1ab420985b3073e186c308820507e618024a6c6690532253443a8b450d4e2972665c4f10cbd326e28e8670929b19a414c894d10e6326c6658874999f10442c14ccb842a0924172864f138213bc26d82cd112610842d288fc99930e944874cc78842127a4a6c8690cd20a6443a86a11299330e2088022996f082c30b49518826254264dcc9b10e9329e3508cb883f307e40b84c9b8d421982573c04114d62496492822486d317a41b48ae6988716a43134a61818233124f2ccc50a3a2faa4c6c7e90ff62b6c32783c313be09244bf8beb0a3a3234604466997f619a23dac4c3098a2faa077c70701dd1d6621282490b5e18a43f38a1d14d119a633488328de3090c53046698f6a193c14c8cb7194e19a446e898d113519a610a869d10e219a4242847708d632e43788891115e208c14982410eb227941c346698cd221c23acc2e5193519a634e8cb90eb219a439e896b0c9e310a3acc23f0c7919a6661864f042a19a43ac842110ca0b9464d870f0eb91d663278759111d19a610a869d0cd1330e32788930eb30b943ac46f18c9e14644c688928a4b1bc42924cb7998621c44328241196d19a6275866899871ed414c8ca790ea32763558a5c8f6b1ed441944038f06100a60ec5350a6200c23dac7b5194e30743278c9c8eb31d6464d4cc18082294a65fca5510d932f632782eb192717ac3394b7d8fce2be64b587f4946313ac22047b58532329c60e87b511ba226c64982e513a6326a3dacc1d146230743da88db196e22623dacc1d15f21ed43f3896b15492be660e864f112e0b9457c8675101a204c3a08b7c99770b2c2784cb989b6197a0b9c17702e6070c0fc4ca790ea1e6c14c4ca380361e1a64ecca71972328c44c82e51939328e3da87f30da22d146514cb9983a193c10a88db112e229c17282930b5e18a43f487e713be1d2c4b58a75044a09fc13e89cd0ce6051c07980bd039a1b8448086bb0e1a30bc0534ca7983a193c1398ca7196e22643da8c710fcd32de32782e51936303c33a4ca78c9e236c44b88a70b5e2be260ec24904822262518ca31168a193c2f08c1c9947326c4324c1d8ce6203440989d70da21ed460e4c9d8eb2307264dc293183528c632782150a9e236c44b824905ca0a4c5188c9b0c521fa43f387f313be1d2c4b586d1044a09fc13e89cd0ce60c5c06180f3039a05ba64dc8db112e0b9464d4a3191b6092444b8293042a327431487e913be08941c3803b116a11d45184c9d91b6326e5f488db04921fa43f989df16fb1b445be4c9988ea135c6564c1d91320a4c60e4b7d91b62df444b4c9391c2237412487b49923133c150865a990f1ebc5848c210db52c5650f878d162a31720bac1c703a205d2642c17502e6069c0fc4c81849a048418d4c7b82b6164a63bc03508890a6614c884a98df32bc56d4c6988f63132633c6d70dbd31060908046980b10842174bcd813e0a0a1b2c365189527f608f80cb0ab523fe1ad8463087d0eee27084408533009443b416f877604920b4c74104490096012886e8287121c3cf4025906605a414e816f0c9e08540a180250532332c43484c915b61fe43a4896b04fe19d44e6867301e608543fc874904fa073413f87ff0e821b84480870d1946318c053814719350a6614c8b44870f091c53042998d520a641c38c2710d221c410a829d15b61ffc3a0878d0a26278464885d915b60bb4021851305d61b8438b88030f660b9465f471191fe08921c3c64f042a091c66183870c9e08541238cc30a2613342648c4111690a6638889fd10061ecc32787f912d61ffc3a082e505d60bb46028299179a309e2648868980b27f440187b30c9e1fe44b58671042a0a743ff8741184e301463380430452051c6348c7313c131a6631870e98cf193c17282eb05da32dc628c3df0ab5309e26784cd09922fac2f488b493fb0b9417582ed0c9e2b6c5c284cd099222d42ec8beb0d8a17a438b867110221ecc4fe4711853a085412387110ffe1fe43a0896b044a0104602caa511691c4656d84c9172d00960b4829d0c9e08542158c270e22142428a8b4518ce31a462880250ffe1fe43a08749044a301413f4c6984822192633c64f042a091c661850919811c46215864f168a332c3888674989b0d6c2214c4b884e1132623c6a917f50e1e56d87ff0e821fb41c34c418bb22faa61dcadb0e7e1562613c16f02861aa40b48bfb8b9a21c23fbc243199d05a6419816f028605a43fb8874976b11cc31f4955883e11323fbc64f0d3e1a6c3fb8955176a26361728293048207cc18a8759931a1d625dac64f042a223c449842117ae2a5e2848aa492ab193c10a88b511962a5c2108bd68fef12543fb880d1016204c3a586d112aa307c43249558e82193c10a88b5112e0b94149824118b62c5c13f814718ce32623fbc64f188621c20d1c64f0fed05a64aa8875085605bc0a1869f0d36068c0b4880d1016204c3a086d1176a2fec60fc2e5181b0a4c6064bfb8d3e21925dac64f042a232c44b82e50526090418b8225162e047c0a380470de630bc35b41698c9e2ed417281690ce92ed60a1816f0d3e193c1398893172b14243fe4a978c9e232c54b8896968f0b9433a41a3828605bc34f81a310261b44603886493d70f9420c41a3848e1a6c34f8b450c9e19d433989cd0a12145444988cb180e068c2f5875d0dc21d043868a77014d)) (q (ReplayFast.packedGroup 6 0x199a579caf30c4d373e56a86729b9b06a40d7831c9b970f0c1de855e98f3144c63c4d3b848634ea6e4c69b0cbd371e06383169b8b109428c8a689b871314261890c9b8319d46dfc0f5089d36f620f8aee9b770aac6dcc4d30cb536de2688351085d36d601d89889ac307b46b04db380c2148c2274c9587c232524e4ca1d12d627223d4c01b0f5136c64b68b0693ff092c573804113fd36be08b855a942b06a418a46638d16198a3dcc7b9142936b605a828c9b57024402e4ca3994610126d4c41f15fd369e0908ade9b4b180430a4da3816a12ba669c21719a5368630e8670813b026c019809c9b3f10142ae4d9d80b211026cdc379073d3666014872702c1365e14b88629b2b07cc43b85df05ca2c1c40986d10629364e11a8d9185760af40114d8f821a00c2649c1c51925363632d85d705421b6a6c5c93b0b21362612f8261001d361e245800f0735361612d8c3d14de212a6c1c465087d10a621486be9b03197c2788d7f858219826bec41308ea15ea610cc210ab2156c1fc80c5121d151e01885471af70bec3404d7985f219fa4e9c6a3041a186a2a9c55313a535de33989cd1a62071c4804d7588261ab42c14d738ff635c63228a62994b32942554d6f808635ac5008a9a9adb0ffc2638d509ad7047c265855a9ad3214442d88551acf167c6b2c36d1ac7177c57e4d6183e2243a625c3431895357e33382910639357632685190ce1025623e8094842706e41094d5b8fd228fa6acc35d0889355e5498a91059e13d206ec0dd026935561648cfc9aa7148c17486769aa3143c2ac4d4f97f2198263ec15d18fa164a517ca2f086535362df86409a971a2433f4d49890218e26a3c36d0ea71094282844c85e31d4c1784d458a4227ea6a1c12b067d35062f68b069a7f048403d4d3b899234ea69ec2a303da2ee269dc9830c4229b269cc2e9121d34de34486809a6b1094282844e9a6713245544d3181d603b433a460b8d0a182c3404d2f8082347a696c7fb0eb534ae322865a9a53073c694413b828204ec1114d2983860c52693c34d1211349615f823a9a4719143ed4d21897e191c32d4d1f884212fc2184d1d83e6346e2008608834f0a8c11181a70629346623384429a2f13246734d1598ce001a689c3dd0b2134460f383029a1f1a7465c4d0d854e0c52654c14b19512fb61528bec93a718ac4e983169a1717845834d098cea27342924d07884226224c1c2a70082132411287430e82260c3ff84310c3a298a3c7c0410f1e29ba682c63d0c7216e41354d0387d6117a680c6a90b7a190267fc5b50b1933f6351866099f7138422247518d8a1d42520c6a314810eae1a283aa937f10844df42af8d8a1d441574cf98a721a024dfc041137d33de2c887bf0fde23ea67ac2b3050d316e1718c5a99e7193c1768b8099e310842184cef99da0c5c06380c3153533b606680c915352a7e54f831486d314841b44ceb8a5a1a02674c6a50cc52bae3278aea99cf190c5314ce582620cfa671c47319c309a431e4cdf86da1b2a4bdc41f12f527ae1ce89eb07413376090878b14dd336e017830099b30bdc349868099a304142584ca587da12ba646c10506012f0e2878bc2991711842204c1380b208da503ca07071530261b7837112052fe616782d100452fa61608bf897b710846094b99883e01043c78432970f07dc18e41c983d22e620dac289036a0a3a0cbc1c9027e065a569c1f30b561822556c101026527964868934937f0a7425f897d844a25f4218498d84b228324a8c69317b5253634c8b86926b0f7407c89009057110422180e3137d0b1e16389348eb316ec006839c850b253414c828510e6193c5f4882b191a2fa43f489df04921fec56d897f194a153c4a889e508da11e4457889f181226343ac49e592a22fa43f487fb15b60f0c4ef824912fe32942a78821103e11844f28c090eb2208a4a8c48308ea2082415c29d042a09242a78ae715a50a16439894d050a20ac645824904e6195c4a882d4905709244a68285105621a466887ff13ae2ab2668c24919a21d143f98aad955a219a668cadb053a12cc124821519a120ae33482730cae0b5441587ff0e8224f40a2886919af16cc4ba4c8f8a3a27ea142c285191e21ca645c86704920a74327821519162ab266ac42d0fb5323e4a682490c9e323a4a8ca7110570a6433486ad08262b6c25985830262003c4a84285929a19a414c828505ca153c4158899111e11e4569881c90570b7c2a786ad19aa21a4415887308f211d42308be9194a207c41187e9131a1fec4ef8adb12fe1d646044cd58a9e2b4c4394427884e1aea569c24717d232943f487e70ff6277c4b58adb14ee0f0c3278beb13ca27ea142c28516892546356864f082616cc1d083590c22186c2ee820b004604bc2c185810966140c5698ada850b19a414c86ad129a0b7c142886912a2219c4158873155a1fa43fd89df15b612cc66a482b847e092419d81311055335610a829d19a3089401d844092a316cc20986ad12a2003c098861b0b062fbe1058a5d89da13a40114285850a1d143f98bee9487102c52147ed88b61ca61f88376850b0a6433486ad00de003c123894d053a0b7c10a854f0fda089401d8a5d050a110427684e90046082c1378338850b091c32788b7113e16bc002862b0fd21fbc3f3898d0ff61ddc4b5867115b61ca414287b494bb) (ReplayFast.packedGroup 6 0x22ea743cadb1d0d3c1607080e304753c0e73688889d673acc42d4f019156231466f88dc9dff079c33e4efd86460c942c04efb9dca21da52ac68d14a9386634c8e189df30a644314ef7853a0a5c4274ef597961f7c44c4ef38c92218a593c1e7164d3bc60168105175a12c2777cd9104753bb605a8e789dd72aec6a04ee9923a00c41f68da288b700cc22d4ee7926e2b32772c84b09f6218a5becb7d0c4d3b8e1e3835e9dc3178c4424edf837a008a76ec87f09f621526b1c8ad11be231c1b6841f1ac53b6e47188a9118635041b68abb151d3b662e688969daf22444468cdf112d3b5610a829304fd3b4e14c888a9da3173446f4ecf806a39e2766cbad09513b2e325867491e323c44394ec98c96194c4454ec78c8a194c4444e939d26238216cc01f00420b62762c8ab118a37c446e4ec385fe00c2760ce550c513af63228ebc9d7f1f8432788889d3719d433985e31d353af632588e49d771ab430b4eb99066320440c4305805a00bc1824d4d90aa2164430885b10a235347594eb78532222275ac21514153ace42a8cdf10a13ac65b888b49d5f28bc3134ead910a225c42d88d30fee20a2755c869083e21aa754c8b5083e230274bce97118d3a9e43f841f10f93a961b68a8e9d472f1c3144c1384b2304a750c6950af538ae5e5862e86130c247154e9f84be08d274ec8e5118a143c46b4e9b91be230428788d29acf359c4634e999182237c74a85ed15f93a5e46c88ad117613244bd4e9586da229a6b3c8ad1ace237a57bc64b15ed3a4e2e688da9d23230c28788d49d1f28d433a4e8d8cce197c15c86b29d172fec43a4e8990be3a1e2e6885a9d0b0e4c1e5835e9d0714fc0184e818d5a386211ec15304ae08f273fc24b13b91ca622d872908b1045e08b855b01ee01f273ec15d1cf717c42c941f982b607e2667c6ad199d39e66528bad095d3226222803b191139de554842f084222f273ac3cf126d29262098a489ce701a40184d15823e048468a4e7180b23462737c5cd10e9306e1278c1a9cdb17344424e6b8e0e02926a5c5fd1a9538762318e1c8acb15a42b2843e9cd3173442f4e678b9a2312732c2a7062d320e2b0865e925f0fd4086892e8237046c6414e638d6a1a02730c4b318fd0ece14b83b31b861d6a72fc02306ba10fa72ec5cd114d396e0db82109cb339344624cb588f229742204acb86ea11722bcc0990126034409b85790cf90c3e1018614861b17d465a43098a1e190c264830d0cb60c2431587e70fe225ac3d98acb13e10c262878309061e2b7c4f8430d8992190c28787ff0ff2200c4eb896b0f6618ac4f8830d0ab5183e30781bc9a1b108425a8988977b0a9c321875d0ffe2034686831714c606a46bb80c71779395e23284568cc713ac3314e559032394e1288864955b160c556857a9ca3194c32888809c9f11ec2de8b109c9b17344604af78bda2bdc5444dc38ff61f62640c1f319011ed632a87e90fce1fec4b58cbd1b861ed42f48c9a8f6b0bb42ec86550f6a1b9c6c64dc38fce25ac65e87e90ff6176432a8675139a147c37389011b863632725c5fb006133e634b8e4b0bfa17ec01882fb19f10e6600783989c9719f433f810d0a6e2c72724c2b7056a008a723c7170249391648886669c871a24720ca911c7f198416084f4959308d4564823a9c7b1a846c04a15835e285271dc67f0d0207841fa803092c308fc11c8bc68fb312543ec89609c7306bc1574e3789c6137c0114e35848a23ea719c215048a2f7e5ef88fa858f01641634e318a8600c2717c5030d01105e2be8581079a105a163cc1304720b1c0dd8e2d81c60b62715c6270fe21ecc3f3896b0fd21fec287841f09922c3c3218b850ab6299463986751a62074c1ef49fd8ab227f46514e2987de389e258803712c5389643988f510e1388e01984589c430bf414381e10d092e360868b8c87f30dac1fc838a919f233c472864711a1233e321864d119d353e2728d4e9b431a7c52a4d4d8f7e203c3e087390bc6143c6d08a6881b309943548d4c8103020406c81329c3f043408284aa9c3b0dd422b4df58b8237d270dc1f10629386609885808947128c24e80f30149385e2fd867c9c2b0bec58e4e1384160d02708c1090071383e14c884c962b2c542ad4e0d883e108442a853d10ad382e2378dea9c1328a45a34e0787920eba702c2411065380e00e85009bf31a046fc867c96f32de445984bf119138066ff84b10952035c1e685009bff0f8c1e284188f1704843c58a6c9a7f01041218d3e827304dc09c80d9001a02626fec0df05b937ee0f385fe9bf304244984df7801a062a6fac00d031137ce432898310310a1610e82848cd305943344bc3860e2f0a573c24b15cd13ee3358df2804b087401244f789ee007c27d428582ca0a12334c66b0cd137ce10e86689963192465840258cd600925fec64b17f92bfe2d18afe9be3168c3dc49bf842a26fa56ec25115b92d1e3278b469307090c4c14c918c9232426f7c651185d337e2cf8cde991f19346474ded88c228c26f5c3eb06ed37a61ce83e50741379e15c86649bcb0d2c2c64de386b611126f0c03b0869377e4eb8c42945728ac2454ddd8a1e2a924e3c513138d376e23883a09bb316c44a34dd78a2627ea6eac25d0471374e0a9825704691d463548c0a85631d441584b4b9696001a0e2c317063a07140fb4dd18572)))) (q (q (q (ReplayFast.packedGroup 6 0x35fc32f448f90ee21cc7c085ed091e166c57f8e8d12260b0431387e712d63ea416f8b0695ff308c247858509b6197c4fc86a50b7617b42cd891d0a0614a42b28afe9847161c7c0848f0b36308c7468913058219843598db1141a02d419281b49b6317b47d482df1b623a8a611c4db0cbe27e43528c2312393e6e17a82f300613e067c088769f2700b41814f8190e6161c2478bb30b6a3e0415f8d25046a3e3e02682709f03123c5d985b50b363e04611c5031796308a7c0cf81123a139450d4f81805a00bc05a891d12260c0c0da4f6393f205544894f1793ae2a2a49ac0b5126a2472247c48f1d1526ae25989aa9e1f1b2c46e4f07816a24740da8289096238dc74380e307921402782cf091e4d3a1e26c8e869dfb11b47404edb9bd6117a247c48f10ed28d61798f9a891f166c75e848f0a0628d44394e2b8baa2422247c48f10ed380e21f844500b21242582c5ed131b3e4c5874969816a2474029893509be25960aa8eee891f21cc247859b0c4e1f9c4b58d4105be02d448e8905836a38da247c48f0b36259443b88730c4e1f9c4b5890505be3502482c0b51209259643b88731d7a16d42cd891d0966189c3f487fb10ea196c1488f1705be3ea2471c0211c05123e43b848f131a16cc2cd88e3116e22a44618e911ec5238e48e859b0b6a16cc247898d0c4e1fa43fd88e312ca3af4259865b052212cc05a84b10ae60f2478348e392ca25a445d88e311b2218444e8b050c4d25a64b28ebd12d23a442f68f8e92d32f2c71587e712d63b6c2f68b0f12d13b6e7bf8fa4931b263448e4b0589923e8a4c6c48f0b6a166c4c685871e0a140401080b512692636259898d11c62394430889d1f46189a4c6c873174a38ac3f787e70f7e25ac6a082df151e0d84582845e926b12c41e48d910ae70a2414681df0335123e247891c8ae332dc011448f89b213740118ebd0b6616d42cd85710ae624d40aa8d93131a123c05a8a1b036a340e2058efc926b1ab47d082df05e60bd476d8877178e18a43f3896b0ce6177465b840b006115ce26c84dd004615cc0aa8939016a286c0198d03096115ce2d985b50ae63edc22b457389b21374011820b0d5a39242b9846d1e1d15c675e85b30b6a166c2b8884711c22394455889b0bda3e0412786290fde1f9c3df896b151e39f463d8d4106ce1aec49a45718b3616d42d984d909ba008c25985711f4e3c1e6c881551b2608ec11f803b1f520b7c76d86290fd21f9c4bc896b1e0e2a6c46385ed17613ea605a82889f4f12cc7d388771f5217b47c445718b6615c47dbcdeb140515c626c84dd0046115c22f85710ade3edc0848b2706053ede01b81b49f6b22b446c8d1b11bd3ece20088669f632d1443b4faf8c4e3eb62f68db09f5715d419e4fa98f761efc3fd87ef1c5621dc42e8ce711313e9e4618bcb1f4b230c42a88910c523e8e6b987e89f431ab41058e49067a0ce4098826e9f2f3bbc0d98f969f3f21ec441897b10f93e767ce86270fce25ac5b088d9158622b27ceca3511bd0a2e160828a9d0714ec7414f9b840a0cf27ccc25b1df128d651a8b6095ff21cc7918c23115a231c4228afe9847192c6114f979b220a1a578caf10fe93d4e15a81991ea53e5620f8a689f1f3e3c33888a911863e4e40687bd14253e463478b369e3b17f434b8f1c9f1f2f2c57d4f8d8b763d2a7c5c64b15f5109e2138900973f1ab45cf4f899426219a7c3cf7911693e167a1886a9f070d74777496591c2239446288ab12ca189a7c0c8e1108e226c2f6824f15f53a862968ea08fc700bc3f14c0d90e220cc60688649ac7358c45d4f7f9e7a23127bec8751ef73d044344f7991ba13244694ceb8d2233aa704ce090e593dde3f0865a9eeb1cb45148aea9ee71f8432d8ef711162134673887892d3229445f884112d22162725c5fd1c953dc632d8ef7109a298c43c4f479dee3d1c4264f6f8b9a221439688969edb189c3f3896b1ed70d8c4314c6b8c9e2d1c63586709ed32bac4274f1f91063c7c44a496984920db44b449658bda25945094f6790f60b944464f6588f236727b1c5ed1b512df62818b7c9eb321bc7ac86709ec3221427d885a9ebf21dc7aecb4510c53d6e4448883099221f2798cf310fe93d66287886a9d233a444714845908a22ea7abc0990ce13c36587886e951b2a3457588891e1a220a7aac4fb10953d4e0fe81bc9ea3220c7a7c50f10fd3d360dc82da9e973d144394e338ca638ca0d4c1a90c113cbe3248f2e9e9321fc79e8ada9e8f0a9c43c4f4590ce21c46f8886a9e8729a44334f41899221ba79fc8af14d2227a79ec8bf099222ba79dcbad1e6615043414925924a18a279cc24b103102662f18870812b025404c8263026d3cde3428f3309513cd629484569e670fbc5d64f3190d6143c4374f2f853a0a0a546c89d1122225475f8a8c9e5b00d42574f2b80a61102794c03504753c9e4628a6911553c96592884a9e4723c44254f2191120b9444d4f1f8bda2baa78ec2050c2d3c6e44488d71136217c5ec882c957717b43398abb0ce6203c3e88609114e284c4604f1983be07640de4ef1860604347784f179d461f9c4b58f109e2b00dc22e4f138a7a115a788c5ed0ce53c3e13783409aff35fc4894edd9dba231a786cb0f10fd26ae4d586269e1721244308387105d3a1e26e80229cdb3a1c7364f099172107c4624f079a82) (ReplayFast.packedGroup 6 0x21fa4b4c4d7201124a634c8d7a87e70fcc7144659806e2a6425883c9095512361bb83af1c4d0e6624683988c1f3d2442a460b8b0e08d21c8c19d037903fe07f810901350b762ff868485b72a641c841358bfa0be4341409190e60cd404882c1026a15042a182db1f460cd216dc3350582161433c8d7e826b024409a83350b0a35fc16d8928826b0cd40488db1026a0cd434a901905b90b6e17f8f06826b0cd4160833512d20b72048c5b3066a182c2a085430a5a02443448a911526244c27281b905b5024619a860b0a5a16cc29e85430a82140c2da85850b36196404886270fce287478286270fce287480a87e90ff6192454a860f163a00c44358fb7040a196c148833d06723c7412c8415003e04d2307c6270fce28743f887b30fd21fec6538fa51f523dfa048c8751d8e14b429e85430a82140c31387e90fe21fec3d9860f0122380c71b84df04160b6e20a8e4b0c2d024658e8ca70966111421f84910122022c02b833f0676082c16d4ca79fa200c41fb8f1c95930a445664659866a182c29685b30a7a140c2cd869710ea196454ac6270fd21f9c3fd8a1d1f963ea480146598b360cd42c285b50b66182c34b8ec70c1f14b429e86270fd21fec3078e03152a12cc32d82911591183e3f487fb17963dc479284b30cb23224425460b8b660cd43078ca70d1229545488a932026244c27281b9082a185c2fe860b00620ebc668460f866a183c3054a9582aa38dc701460f866a183c80285b30b36189c3f787bf10ce2a544354fc3879212c254acaa114252a2e17d82f91ffd183e43a83350d2a1a5c30785b31d8e0b7c5458fc3005e06fc7bd8ec70b36189c3f487fb1f961f9c50e87ef0f7e25e47fe865b035e174c54a4fc38c1e166c19a86950d2e16cc31387e90ff63f2c7e190031ef63b1c2cd86270fde1efc3f487fb12f2196c0d785d3203a284a794c5871e5212aa54aca952006284c7d485ef0a22406c4344a958522161c1bb8a95047540762f885ef060221a4072901b99da243a7e1c33520220c02545c3350d2a166c31387e9151612cc7ad8fc310a6132442c4fc38e9631fc75a4af38c923f0a307cec710ea16148048e370966166c3078a8b02aa2bcc78c4a8b866a1a5c54589a91ee1183e19a858520121a5c2cd8ae3096638dc7b8865b02aa0a440ce860e9fcf194c7f342c19522244c1608a92920b129c4825019923a405e4718934887310e4711501590fe21ec7538a68a02700b401785fb06021a0a213c9df042a09141498c5b0fb604ec21350058a7a40146d8860b0bfa00c4808c53d0212041480784b09f7f3efc00281f6a01f0e4476d500d825e15fa805c263067d402663b84aa93ab029c4ea81f69de73bcc7b85007927a212a7e8c5591fa13f2e4558fa51f95401629e867ca00723147bf88910e5a21fa800c6891a9d3ffe6d880309ffb2254396888297a72f4c62e475f8ebe35027fdc62117d93fe620f8c008db31b643b34ff7895600dc1c84ff583ba058a600c64f18023fce3278bdc9fe30b9c5dc4f4f9e9e3c7a6a7cd4f0cbd39d67388fe91cea304a7f7c3f70c113fb64b58f569fd7206c40e872d10591b4e3698f949fd311f46ce41df83be0a227f3c2150ddd3f960cc82869fc73924179833c9fc31cbc0cb4fdf8c962d827eec03b12493f6e04f8ed49fb30a4c12283149faf220c10a88589fab21345a3884e9fa710545934fd191062b6c42c4fcf800e0e327e6c26302620d027e5c87b0e5a2232708cf071c2200c23b6c76d06e534e61738d389f932fe43334fc185422faa7ddc6430a261454480890d099e0aac32d4dc78fe61b443f487fb0556371c32d4db9855a36e262cc90d056231644804d399b7634e2225c4d319da196a1a4c3dd08960d241b94fb98d5a29260988a48826703ec06881329f5f104c234857a9f3b135c6be4f6980be01f27aec24f04a220527a2c05308890cd619a887696fb30242c849f582aa244c333448f9ed2213219ac873091e3eec2cd8b7d066a054c7d7825713e90cd65be8fb9091e3eec2cd85ed066a199c14882c910c63dac5a2881315e31b4443888331836219219ac4e51226136c5fc81550cc21acc49c8235047e0cd401a81bd033a00bc1d784b10a062bc25becfbb1f72123c7e085bb0b363d742cd8b7d095600dc2dd8f451db612a27aecec90966139448984db1f3a05442818f450c4e1f9c4b58f111eba0b3410381bd033a00bc1bb83af14a13f062f68ec90b363a8c43187e712d63f027d7c863168a3eba7e3c4d309a21b6a7e2c47d11f1377e6ef880c8723117c1c884589f773eec7454fa19f4238dc63b4fbd8d8e1e1c7de4fbf81ee3efa7e1c29d042a09f27e0c67310660a144254fbf81da01f27dec38907160ee42034fbb90ee3ee624785b30b6a166c43986270fde1f9c3df896b10c620cc5478a891a82219c1b5836705da30aa7d0ce37095535fe30585b305ba166c296853d0a0602d414482911f42380c43986271afe1f9c7bf8a1d1f6f3ea47d2cfa511553ea6534841f10d13e8625988731aff35fc31342dd8b6a166c16e82f71256150448e84b310ea21cc5e58fa110950b7630585410a860b7434b8fa285bb02d40da828905ba007c0718fa7875e368a7d2c89f099222927d1cb3700613e8631486450fd21fec7c0ca6310c936c62a08e169aff1fa43fd8d2b10e9308e2fd861695ff)) (q (ReplayFast.packedGroup 6 0x178c786880d1016204450f87fb0f6621bc2ec84c90a1e32445e9478f90e2178c786880d10221ecc40c886f1ef6143c58a4745830205a4191825b203a21da1c3c18102d2251c191c169151a21d443583870646218c35588770c4726cc7aa4323870e060460586ab19d619f431c863b13660c8c240823f14ae17744318dfb10960fa4555829d0f1e21a21c3c86b10c6407c43487e11e4a212c20f818118161aac14e88190c461d141c389b310652e5e2f68d2310162c1a546c875151a2e64792886b172e107c76885ed1e1a348c4054b99951a05a40c086930d0219f431c863b1366296c17c82670916099c0078f250bfe212c1f4839b069621ac7c4823f10d22e6461e4a8d82d23c945468efb110621fc753888b1fef143c5fe4efb82d22a3414c8e278d5226ca546c6a915172a2c340416982d221d23a1c4851fed05a6546816917f61d0c0c086a71c4e38b443181c990ca00444a188770fc207224a1c15304be062c0c3820302c507263ef81c910ce20cc2f685a71285072617282970eba203418a81c90ce538b624282610c811d0e67586910cfa079c7169023060105a64328743202a3bec546818102d2121480250158e862a34716c6911c511d0e54681810e8638b27fbc2690c8138b63538639090a21940b4cf2510c63bdc4348877109605a440c4e278d4e35223a1c6a719d624b46d8902483d70a4c10a841f0242010412187f70de207ac17182e10e7a1d0c4ef8a1d0f661d6c59a831d120207c46244a8d90ea38b47138ff7110621fc445850f151a252480a4ff79c5a3fdc815886e9fef22cc7bd8ff6a0672c443478a2aa0633b1c6508a62a04317f42fd90210d0140be134863a9c4f0dec71687e110d240bc4418f5b111621fc28788791d4e1ff4406880b10221e3450f87fb0f66389c554844d0cb635441dc8371055217344fe502f9c5a21a443784c910ca1cb43fc896b10d62f0c43b502b899240ac816c72d10c940ae3fc896b151a21da607cfd71dee225442c816911b127c645988af111e22ec429882105ca301c60789f0a04f09840a14e2da04e2fea16cc2d9095612c447183c90a0238b40708236a05309a40a150278d1e1a0449685fb204b17f4810d0210601408e3478681125a17ec810c1051c0f12ac70384b098171aac2428c0a872f0d841fb83968aef08340c4816303ca078c30c8577067d407e3538a8b19d505a6172816894c332c4530827ea03b1a4c31d4edb88de00c408281091db612c280dcc531019404e47288c51d3a3fe2808c7f704d220b20b4c243008205a45de500f883e2d1c701cff310150b6601a823704720b64701500584d218fa7ffcc090899260e10a89829fef3fdc43e49f393e634ea7fbc8b9117622bc447850f1c113ea61e6861a8ddb00d40494181830216c47d486ed0d0e29547144fd190fe22bc45f88910fee208a3c7c215083e1e3c40f8653192d3ab675688b49f6f0e442584fa983021bb468786ed030216e42db8fa3163a18c46a78ef89f4716dc6d085b10b3621dc7a7c5ed128620343fa83631e9d182e6a7865d0c153e3e34d8d4e9f1b16e427d46ed90ea1bb45fd4f89853a218a7a4c2471031325e64b8a1298ef31dc0c04f29895612a4782cdeb149d3ace0f181629d5323742f188e49d47222445c88e51cc3235c416889b10be3c843fb4943928621aa714c6810cfa2a646fd4cd189ae11dc21f4a07940e164263bcb1d0c620e5260dc4851459288e1b68a22963b2c7422c4a8d8bda2a3258ec4571bd60b6a578c5ed118d2a562f688ac92c317b445d49438f7a3e22376c5b1030115e637687bf1f1112360db81bb06790e5633e83950d010e662088936872b0fcc6fd42db806e12c20c0c18110e509e662988c283032c7419a809114aa16140c085dd1d520b6c2e28395095612347fb84a9074600d42cd858712c2218c1cc862f10d21fa43e186530b9621ac13c8be2891b024419a8395163a0b6c2e285851d5229547fb848c872b024416d85c5066a2c742c281811d52295448984e51cc212340aa82cf072912364318bcb1e4a21ac3298be310d10e5611d8391006a12c216dc0910b760b6c6688f4a85b70cd40488b1d0b76060427282db1e950e461f783ae85b70fcc2464181963a0cd404882db03020e441ca84ab14aa1a1416f80350733166c2c38f2912c20a44578862e872b12ac2c2859b18ee3a8c3f487e70fe61d2c36884ab013e295434282df0cce0a441ca86531c5209fc10a88311836213a1cac885106a306c43c4391963a024416d8f8c8303024458e833505b62954489818107220b3c0aa860b1f1e08ea1c8c33501222c746bf82db0302138427384e514aa09b42e28585066a1a1454c8419066a1a1432c83af06f212c41cc8035020a15e409b8395012d06064898a550b3616ec0a8867d0d0a197416f8f19072207a40c0860b0c4e250c3f78a950eba1efc7598fd91dad0b6e16d8cd1895612a401b900e85b70cd45ae8a5509ca33442e28a9905b5334633e865d122629540a88cd09d5313848044e6187e60b6a725cd29084d38a67548fe710b5389e43e8ea7086133464898b5d19a240445ae4e03837603540114d7f89b626e266dc869109629b440c4cd19e320c0258ecb1d10e92bc657887f2941708543fd874b1cda39845054ca7805a00ac2ff4b1d81222fea54cc02d19b52a56442887b1be2) (ReplayFast.packedGroup 6 0xc4c09d890885d70e1c037841f181e0baa623c487001a170c5df854d021604045b44c0f9c0631aa1c3c21d181e311c2f1838683d7384475b88691d36140c0f5886b083e21d434389e31da2295c4388d6510cd07ae75b886910d62194438881903d621ba768c26916b53afe44d88c5201e239275bce9b10ea2c5634d85b1162a18e275ac69b0b7e40ba756c5bd090e2c4274dc6571d3621a4435841f194221ba74dcea710f23d6c32b8b25206131fe103815118fd3a160dd858c9cc30d640114e4b85c63b52708c16910e5382e02184cb086130062f18c008dd317d43744d8d8bb2363204ac00d01290ece13983b29c03153c0124ccb8d42285e50b8cca831f0f840c74d398c8634e26c6c6491b1937de05a8e10812b11f404a42858cd60a12510c37114410d8e327836296eb136c5ba4d6f899635ba334c21d0cd137260108f96887b10f4767499f8c9a267a553c4b5154d2f0e1398bc2925314e44944d63842a3cba696c4611e69334e3248eb48493092466941358d2e04d21dac4e1087d0eae1da83aa99bf10f452c4cb98cd63afa655c90d0db624040af86b699430854264864919422b6a63fc2631bed31861e0835298a723d43f489df048a1fcc3688c5b0fe21ecc3f787bf042a167414989250fce27c47f386cb0d72108c216813b0d761dac480834907f615625e9ca3f0fe61b443f787bf0fd2091414986530d961ae41b88e4a8aab04642aa8ffe973314445a5c1190ab5057e2f3815f0b2527c62f38d290b2517962f289008cef0b9c2fc86768fef143c7ef47c59ee21ffc3a2cf250e1d1cee7b388a5111a21443fb881e870f193c10a8c61112a22442878ff882d30e1c0b4847308b2115c3a28b1c86c70b94575873b1da90bae463889d11b2237c45685df0b3e0db466f84011ac6281c3de850d0a221f3c7da81f303da2d2a0b4c38706c6409c0c0816905d61f145e9869f0d3a0d8c43b8b9913e2054c52b8f4e93e312a4771858c86c705a45e9869d05d63c9443b89f117a60bac0b4869f10ee17b41b1880b0e963ec45cc8ec918a6224442a8c7f1da9314e5e981690d3e0bac43b85ed06c6203479288691d92314a1c3cb99070e12ac254803708b2382c22f438790c621ac17587c502d22f4c34e8ec90d3e3ec443b8e9b101a287c438886910261b440c0841f070e1a7434f886510de2064640850f10663d0c0a9825f046a2d945fc43879d9221dc2f6838693e3220c43f8ea71fed0e1e6558f2510c627c47d8838706c52e660b48bd3122619745cc8cb904c2055411a4cb997322f4c0b4865d1226139434e87c5030205542c68e9f046a08ec1af800f0c6a00d42588dff175a0fac1cf4cab9176303c4454c6185ca2bac1c3d01b070d311e44b82e51d59303e463882f10c2227446c81eb11bd2e660b4891317a6139434e82eb03022e6477c826902a216340a1835e97330bac5e98169122612cc34e869f1d921f140c08b99181e054477c4c0f8b1a2a3452c4bd382d232e40b4865f05d63b243e28169030212cc4898da10cc2353c0dd858d0c722964237848717333c9443189f11f620e1c20f87db0dde202c3c48e9b086220bc02088608f8b05a434d8cb90f892c5634d86610cbe244c0dd81b9165e3a1430d47c582d23e3c34d82eb03021f146e48b75162a218a5bac4e5122619840dc8b12962b2db414c47c582d22ecc7c7869b03021f14599863b0cbe09ac272891304122c4e30d8b9b08291f160b4869b0302198432f89130c7206e40dd848b0c360e4c59743879fa22152175c1690d0e0bac6d08e2885d705a45d9868720422c4a16cc869109621bc630881882d305a416c846b030218e43538e8a85b30b641758169070e09947cc438783021a4c31c8b7507290bae16c816903020bac6c483870c6a116422b87c51c022c7416d8c6d06ea2eb23e2c87505b20e1c34782eb04c208fc434886310ee219443784c90f8a1cb46968caa870f21d45fd8875030205a431c8b7510c621bc43b886909921f82175c2d902d22c5443a82eb0c6a2c72175c38702d2060431c847305b208fc24a82ea870f05a41ca82d917321a3c1c34b9983020b6411f8169092a18e42398b7506460bac4448e6111710bae19182eb10fa22cc44788211dee0b94090875e96eb19f43408db10bfa3b6a58ac169151b11bc4c1c45908ae1d161ba8658870f0e1c44488b911ae226c42f88e51d6e3c84808438785b212541c382691df10e1e175886886470e1c45d42d990ea060416c8c470c750c660a9818b030e08040b142d990ea21bc431818102d218fc2398ac100220c8c16c831909921d143f0c5ed1eea21923e2c81d0bda3dd23a2c2d910ed0c6643e88b3111e208445d8961052e0b9457581210ebe204c12686d110760c640a98b7485b30c8c0c0863b0d260b62191c875030218ec6238322891f1734469432382d2060431f8473092a21a4191838705d6398444442eb85d6220c607882685d70e1c76384c91ee61ffc40087f910061e343e2896b0f6631cc5b085150bda123c17588791a76206a175c96b160e3f9c175842312021df4631819514f10e1e44e886111ca222c46c8983105d0c8e43a81810c761a3c5fd4169830205a419183870d56268a1c3c87510d61d140b48323070e21a412d878f10e21f844418f5b0a1e251e0a18f9e8fc305a41c388690e8a21c43c7806f060e))) (q (q (ReplayFast.packedGroup 6 0x27f635b876318c1251e3128101136e21d42e680868dcb40a443346c386de1642280c78d19b5021e50f878d10d2189408080870a02216442d8861162a31d442f805f09922a6c01d8a108a03021c4348a67144621ba043c50110d2189408089b70d861b94043878f11a51b962cd88dd108e1a3c2d3863b11563ab413540878f1a298469d86e510e2166c04346e58f1e20a2361c9fd1da21a3c43845018f7a287c434841f0c4a040413989470a022a2c42c88611062143c63d844d06de1b0c3728bfc951721bc43485011446299e54588749447132415386571d7a196c3fc896b161e21da280c6250202298431281010a0221c42d8808796221a3c31d80b5010d14063128101136e251c4348a2311a63e443478db10a0200c2511c9b710ea1ef43c68d3b105220547c8868f18f636c40188e7d01ca2df24a3ca1f10d2107c511894710b2216c4308b150a1e217c53484c9161e214440890290f662acc40b4947944621a44a3886f14ce2a2e58a887094cf21d43de84c920523af453187f912d62c3c50988ac928f21a45118871162a21bc3c68875099234ec4a3882e944721a43128101136e288a530c78f10b528f62a182ff0d01288e3de89fd20523b443478e950b2127f643a886f0f1a107c2648cda8aab07cc2d082411ade107c50f87bd089a31ec1b789fd101e204440987d10f661b443048d6d121228546e682e70aa927f66a9867718110476265811d0ab526de3438afe928f339c5148b0e8a03150c280492f8d362bfa3c7cf910d1e36c4718878e8a0300ac05984ab09620f2428080e11bed1e3e3478f910c833b0c340460f890216dc320438782d214ac12d86ab0a5a16c4320856b0ace0e1c102833f03ce18621c3c601125d0726431884b03921a746a742138b6e219a0e4ce8b02d214b429586a70b6238b410981c910e9084e3538481082619046c48d9a83af1a5c545418782a6062c0c381d702c5040643989b7042605a4281860f04b636841c3810113fa21fc43e8889128e1e3c44549fd9b4221d4435838702d204042818869083e19244fe8a2310e22ba44334a239d2e237a4fec877204e1e3a080c10102d20e1c2a683f507ce24be35485b10c21040643486a9070e368412d8169021a042c080833b067e0a444358875041a05a4281841f125e340443780130992024c7bb803b14cd24be43784c91eee1ffc401878d143e1ecc54d8c5d0ab601c440c43879b4205a4281838704b640747588e590b6e21d443784c90e8b24bc4384387870e05a2307c169109a183c42d8da11cd1183e1c3860e8e7f0f4c4fe421390c621ac4378213136e05a44348745147a298420f8fb10a063b2443888771eae288c40986d110ce21948138eb8842726dc0b488690e8a28f4530873f04be05a43f18fa302a6058c0c182130469298620f850310c23c943278bd71fa928f639f86871a9e212a39fc1690e8a140c39f47c58992107c324872d0ffe200c3c68a1f0e1e1ecc6998a9b189608646b5855b0d6e048437980448e7f21d43e28a3d117e3dfc45088c120061cfc55e4a3d90de21c47bd892f92f6219a3e2c84b1e8221bc813886510321cb40908cae8e8b05a428187c5125e3e3c43088550c9e3f5420f8744925f140c43a886510ee3dec70447c58f8a3e3c42547c582d21f1449785b1206524be0b485bd0a82150c347892f05d600c2497c92f16551f1642c8e0d10be192426487c4936f21cc0f5ce1103d614b4295852f0a0626dc43f8ea70062222c43e8d0f147a21ec7ca8a1f101a3f7a51eccb9043a28f444285e30ce21d163a2880c936f07ac6878e1103d621d4324821d0a5e14ac296850314c221a455d89b70b6e2b6c2dc8edc936f1aac60589b704ca19042b58481002200c4100833f13d2062256dc215083e1e4c1b68e95180222b24dbc649053a085410e84fb108a26dc7854abb8c9229844348215157621ac2d88adb083e1f6c3c9880b06da3f7c4564adb8902104c06c800f1b352aee605813104ce121468085bf00260272530c2150a9e12545308abb118e2244462864f1c120b9414984d109a62d1c406880b0e821c3c3a58423085a32c413e82290dbe04f435f4abb883e085475f86490e361f6c39c880b1f2a00c455d8a3d181e21da51ec6a70b7a104c51e4abb911a2d1c4564a61842a223c45d88b90526193c70482e5168e0f0c405874b14c1183e2d882990d5209941068b9d0a9a04345b941eb9c22140c10e81eb17662b6c55d887f118e230432785e30ce2202c3fd860f1b42231255dcabb10c5251e4428f5b128d2aee4348adb1766140c6d0841f161a2aec4698c0111b12c36754901295b72ecc56d88851b4217344444adb976615046b2850315b62c346d08e58961b368458688d317cf173446b4b0d883e099c3498abb1c2a4074586867f0b36121c2ee8afd06da22aa56dc5430a82140c6d082150d26311c45f88c51efe00c4411829d05f2010456d8c6f0cfe1ffc08881db0e822f9c19f4d659b423ac25d9cbb310c5340613384871a012ece5d98d6510d1380e537882e9acb21ac623c86f10ea2aee20f8ca0870f15042a1831380620be4175c68f0bfa19fa0f5c8631c223adc4348503043a07ac14c8387188e0bac45088c1118e22fc448859f0802178c3278c6b181e0a4c172880d101e204421187410f7a1f443d98abb0b26173c0d48d6b0aba) (ReplayFast.packedGroup 6 0x5a466c82f287930bdc3404323994e2482179c06d00ba14f40b489b71e52238c179819b153e2e946d642f3936e14f416cc2fd1e0d068e102861280bb017416c8e270346376477c42d9901201720d1c06d05b214fc29d81a300ba11bc56085b70c7202d4018832f03bd0b660368a8d034701b402e81a305b23a2c354853f0a7616c46ec863b0c72115405a80310072077c06f8daa85b3068c0368f2911c6017405a8f0709620bcc1e4819b1c9236b20d1cbaf00b904760b1818880bb047402e81a31f1e21a4431887510ee3d043f041a380da04740b4850300ba068c34d8b330cbe2dd42df8ef88347068c77c822d8b7e2ba20d1c3231d4632e443787fd10161fec6138f72823b01740d185bd00da11bc31f811d08de260c29d853f016a00c40ef8d91045a2a2a0efc1df0519068e43b805d125e3af40d182d90239076e30d861103b6083a16cc875153e140c5b088110f662194437886909920b0e2ad81211031068e036811d00ba11cc13085b10c7d047643b805d125e04744378875034621a208ec86510d221bc02e892f10ea3af426482c30a062d8440587fb02390b0e62f806c834713244328819109627cc673411d90ea298c425405d90ee047416c800f00da01740b4853f0a76140c0d1880f1022204c3e887b30da221c4305846f158216dc11f8abb168a21941e583610586168440a886f02421574303831a87970e7c1ce83cb08312aee2f1887d0062220c43c81bf1575182e16c805d023a05a428181a3101e1f4443388110f66178c52b886f10ca10042ae8d1d0242205216cc05d05b204748138ef885b3017408e8169002601b4239853f05b228b413086b10c7e182c33382d1026e027216cc05d1df2047602e806d023a11bc4e88af710ee2b0411f82d910c92c3638e814c85b33c944318b4505b12bde2e18ae984d22ed208ec05d02d2140c574811c8347068c431411d80221cec08e886e8e7716e435ec25f030d04760b2887110ee21a43fa88110f66203c3e885ed1032047439d859f0802173c5088af70f3e06a40e181210d791cee39d887a95d301b456dc47304d22eaa55dc835103616840f98c81024204743048dcd05d22ee254fc06d202e3ca202ec05d1d15294e7b4845e85873bac547405d80ba0b0c434405d94a601b4239846f00ba13944898a59122219846d686310366163202ec0b5123a368c29d8455075e00e400f805c947305442c6479f8aba27b47ef42c394a601b405a8a390a060b0c55d826b0f3e2a7c3944abb816a28e429d853f0062019c3948039158216dc4f1808d1576368c5d68dff18d90b0e03680b5147214ec29f80310a06294c2dc8bab0c7209a41618abb922619740cc8dac858702d433382c300ba00e454fc05f10ee3f7c406870114cf212c432886f1a7e206251cc45708b219641f584b0928711bc3c7c5c30c7101b6036886a8e231c4432d434986921662036c6250202250c3c7806d12863684434886f10ea132435485b110ee17b4587880d0f1a361431d494380da20266d08e8a8917099c0a1422f82a63a7a036c06d10d5023e51e8030810f1a3c51c406d8c4a0404036878f14cd01b63128101010e294c047848b016a01b40da815511c60aec70f8f191dd101b649a80b500da15cc11780388917023c0438a670b6218940808943004218fc2458a9f06b2103c0a98d87101224d24a1cd911b2608dc0aa80350ae5023e434887714ce021c2d882610c7e409c047886f0a1e20cc43385ed0b4e36a2047c5b102a6250c0478dd4953f364c545c359165d299e3128101010e294c7454a619b22364c11b815500aa008a529cd4f057e26dc4fc84e512263d8c6c980b51b5a18cc4e181991de21632043c08710d528462cf8d1a8007312c10b80028dab12cc54f40878c4a040404385dd0daa28442f688d917ce294c4694a118c4a04040438a1114c21e3c2ef889694c317b444e4a118c4a040404385dd1422177c53085410a8600c47c8887094c324b44384a539f221a3c4968db11c6128464348087142221dc2fb85f91096143c2648ce719ba1ffc4018a1f0f6631d45cc806294231894080808710ea1b5658a89b70bbe17b446f40878c4a0404043880d0daa2254508889b161e22743c78ed8944700c42a186809423225458a89b7112e377444e46d58daa21ba4fec1b503351b5631281010daa26dc4fe8e6914c127f631281010daa26dc04387ff10d221d415384c91a55251e4338ead10e11b5604386d48dcb168441946d5901a1b5236ccd611abd1b563fb8876827310046b08608810f2194425886f010e1b542d0883310d2107c50f80870daa167c2cd8603128e1b6443b850f18ea113402f836110ce09a4006848716d21d641cf813906b200b420c46d990d2021c36a859f0b42251c50f87010f1a20640208243024229bc4de807f098e1b645088c4a8dab21bc4348087128e287c3728a2314a6107c3c68e0b0f7a1b0c395883313fa09040f98c7b098e1adc36a86db0012052c0bb49fd8f7a20cc63d89fc94a7287c3c687bd0e020104121812114de26f403f84c70d86299c7ca8a530a1e2122533c6d918f6000a372c869128e287c5118869128e1b9453349fd883e1e3421786c313f9299e0b287bd143e1c043c688190082090c0908a6f137a01fc26386c30db2288e7ca8a118a1e21da36cc00b0db20d4a3f2c36d0fc9)) (q (ReplayFast.packedGroup 6 0xc9e1df83b90ab10c864448fe710bd0c062ac88d6858f2a345908666834702440d141338d1a26ba01ecabb007a135c2548deb1a5a00f40998abb09ae12a40478b2b01220b1c7999008858f1a6426b84a912d21a0c1af8bac852b16742d188a682672aec01e8b2b09ae12a4099841108160eba099c695132a135c750857f08f204ca128c1550b19075e1808f36807b00f40e1c08f10e500f61908e3709be00f456483331576070c58e8467064200f471b819f09c2137c259808f03ae180c16388d711562224416889b0b460944317812115ba1fbc3f887f30f7e1c0c3d986d10abe0f541fe83230b2217742f88b5d05be0c5c18d8295121a1cd47df890086470d841c08a5283af1ad41ca41c3807a0ccc1908e3715760c8c17b84391b9100f619983211c6e067c27084b3157600f41938b1d0302119c00881c303ae39b43ff89d70c4e18ac52b823f040e2e420e1c8d71156217c444882d1cfe092c3f487ef0fe2277c3e887bf0f6629dc0e181d711b9070e2d184010bbe2b0c2e78a110d961ae42af890d03860dac0768900864f00f419084e115760bdc783403d8642138419984491c6e067c2598abb0cd612541918b1d03023b1c21b8467007a3dc43ff89d70c56260c5e5403d91ae22ac44d885f111220b42d18293042a091473f812113ce24943f887f3007a1ecc368855f18b60f541fe87a90a4d0c8e047832109c20ccc26f8e3715760c9c04786b50dfa0c8c3408dfb12620fbc5284333949a0c8426f83331c6e2b260aa8ee686672934199832109c2137c57f82c795921ffc4eb862b047e0b1c5454ac989c23b1c71b84b30cb605545644aff864229f62708874949f0fdc53e4a4d864213841998abb0302137c71b84b31656109c34b820b1625109e76384271ee21ffc4eb86270c56168c446824510a1109e76388d7118a22ac44d885f1112168c51f836d0fd21fbc3f987bf0da2284c2ca85f1084d0cce190808f09be38dc55d8b2b064f024405a83331f6e12c41f18615036206e46d64321957612a42558deb149e023c5b48091157612ac2548aff0d2e00dc5b9843d175a3cec52684410642083419384910026024a5b9cabb20112bfe5b98aff157612a45d68a991e6d2bfe0478afe96e72aec48e4b69957612a46f584ab149e2caa5b3c5fd168b0bf43424b2b811e3d2a57bc1191ac12aee55d808f012214b42a08b2b09be105471b891b0bfa2bda595cabb011e024429e852d15fe39e41ae85430a8200c42968541082a17f430a81ff0156008a58acec711ae2314455888910be226c587c36d0b4628fc3f487ef0fce1fcc3df8d8b0da21654213c5ef084d2bfe222843f009e12420d1c5fd0d2e068a57bc1ff0c292b5619d8f4d067d2aee0478a9f8a7a3d2a546c68d14fd02c60588e06951739543154a3b97962492511c68914fd286e17e890493fb082430a48098e822024803887893e7047c18b49d19dde0aec0d9828c936f090440a498394723e824a7c2df16cd2506027844091f311fc13088f90b0a18fa047c08f0d1e1a1c745492f88f62742490cad90ab9202679287ff0e822484425431384be2d6a047c08f0a8219f41f78a03062519ee23f8ce08627023c2a0831305d736c4714408f85d6023c2ff8e310cf9023e175808f06260bac4048a23060219ec8114809925a19fc2a1830085d724bc4048e4f0bfa0bac0ec89410c26185c2c28415088a0f14796494189be3f4a497c4d719a214b47664921854e088a3c7c47b0f1d202653f8e8a862720241898e8a901f16dc4a748098d2629fa3f2c5a10fc90c4e40486931b620c4a404c6930a8635ea3f0c69d0c71115622a8ba51f4d1d0e4898ba48d930c0c30746258056183a30cc64315aa19c2307c9fd051d182e45d8e03118d15de1748028866702d4199891c88ab007c5d14387805e3e4a199cfc3143505a634f8de680db1b2446c405d80ba01b429681690a5a33ac348867d12560fbc50142d987ca16020e4c6a70b7e1d0a036c05d039201b423581eb8d4e16c431c406d80ba0724294806d02d1072602e862505b20ccc0f581c910961aac12d860e8667017416c848108aa16f44a042d980ba189430582d903d607241c3884a85b3182c16c8dd906650d7e205852b0c32082c1938e870afd0cce30582d90666081402e86a70b6226147f18b770c710cce30582d906be017435385b10c02102c2958b9b0d4e082c743857f066618ea1afc60b05b2017435385b1181600442bb86110822184c1af820b02ad15de35382650aee03622b3c6431b9d0b6602e860b0d4e16c416c852b0a5e159c3f080311012203c49080ad006a3724011841114762612490c289051e36440ea89848fc301743f0860a901f344459445678c16017416c86a70b621d0c008873b0a5e14ac01882030d4e16c43a1861b0ace341216cc60b00ba38f416c880f005e0c0c783480f80ba247426c8a1a901316c4353826b0c751f862d886a7090a18e216cc5b100ba1a9c016802b0c720b64300856f0c210d7e1af8b2e8c17115402e862503d6072442581690a06368430580110e76295c43488751c9a107c2e68e988c17302c1338131090a02742dc80128c0f00440c5445580ba01b60368e8a85e734c418b42d9816612aa036c69d15fd0176036805d0a7a05a4179846f1e2611641ba8df90d0e1a3c19182d900610bce036805d0a7a) (q (ReplayFast.packedGroup 6 0xc9c1548b09153601c6074807107bd0aa62648d6b17320aa213cc8951106235c7fe82191b76134471540ef807a059c29e822302020944301850301de107c2a087e90fce1fec7638321077e13247b841678a7a00f4111810104a24004473862b007a140c12885fd0a7a024411181010d12400413c841f0fce1fc43d98167077f21647f3888284f322cc4478853147e1fc43d9816782ce1842111c08f06f614f41288091007a180c0df8503094e0efc46a8899116e2384322822308722172111c4c91186298c3ff8803143e09e43d9822312a90efe01e8251094e023c048853d077e22447bf88c50c8a26c421c8854877f0944047809108720efa154c2a9121d0efe2a0803d0a06094430184a701de023c1bd81bf0fd21f9c3f88979143a1ecc4aa8c5d10de0efc2648d330ab2156c19383d3080a03a448343bf84a2129c43a422386de0dc410b8c090d6e2e6408c8783098e367a077c8b3111e214c45c82a7048a28fc32287e90fce1fcc4eb85d50ba6277c50e86d116121b1437186db0df21cdc07786ef089a085c09bc36f0d6d03be3108a87044608940a3804702420712047c03d0a7a09441df9001011e040407788a12006168c57140ef892a00f4281853d04a20efc800808f020203bc10e841f026e189c21385a3111a21ec3e288aa884f168c45241378fd21f9c3fd8a1d14d23f2a077cec7116622bc447887d113e22e414b85a3155e0db431387e90fce275c3a58a1d1b162c2479f85c90baa188414180ef190d023e12883bf200214f40df850303ae023c46a88c3113222a447084c91f2a19143ca8a1f0ff61ebc32d8b9905523082047c03d04a20efc800853d037e140c04788bf112222847bf88c50b46191431387e90fe21fec3d9865b0ab60aa408c8c20811f075c1df82fd04e600f41289001043a14f404886030a86140c047862b047e27dc17e81dd03aa2a2c4b88136811f107c3f487e70fe2275c4bc87fb143a1ecc04789551e4e13246998645161234ac2ac8a9b064e0df42ea873f1c710efe29e803d037e140c1df81010cf21ad458a8ec7084e149c7d284c9083e0db47eb87928d6b094404885fd0d12184c0ec8d4a8cf322cc457888f10fa227c4298653161d149e42a88910a4e356a2a0c8e70c550efe2a083bf04a1149e42a88911efe35cc46244a785fa037454844558fd21f9c3fd8a1d12aa400a21cc5fd05fa02d44fb828903aa2d346c843bf807a0bf405a8d4b08aa077a09bc0130912027409b80d101b60a22128c251060300f402e42518a7a00f41df810105fa0c0412843bf8a7a21ac1df84378b3a21c21dfc53d03ae107c28186270fce287422787f10f662554128821d037e3d2c1bd886f10ca35ac187886305fa0c02187c36f083e189c3f486530fb6086435b8c090de61d8c030804518c23aba180c543016a27dc4e186b51c7509464398871007a14f454f837b04a20c0418788bf10fe21546298890861f1674128803d0a7a0c0431387e71096107c7f38862860322cc457888f10a623ac5e9887c84a31674425853d10d621bc43281d70c4e1fa44bc8bc90fce28742818c5d00be2554122836f04a2085c35b828b8b9e2fda128c0b503be00e41488fdc83af00f443440dd9226129c145408f916622947ca88be807b00f406e808f0a5a1a547ce40958416184a044c33d01120ce2047c0dd007a023c0488301012a04d434b8251077e075c25442518602037404a8697026a023c01e8091061e075e71b820b14962cb204ac03d06b6075c71b8095011e0374048825083af0c04254830f175a00b401781d7060224720dec20903790efe34b8f33175a06de2048610812b00f41ad80950602023c01e80dd01220c3c71b858d036e02c42fd8b52816302c40184395872a12c204ac08f01ba288c180803d012200bc0158135061e12cc2718e37077e3b1c32c8e07006a02542c6814502a23bd443a8f7110121ffa04ac13708fa02521dfc0dd06022d9a187d009060300f41ad80dd007a16cc18084371e890c06047803d01ba16cc2a08543006217f42818a23061e12cc71b8a1b03fe3b1c2c686150c2605441fb83bf0d2e0c045e5862a86031fa43f887fb0f663dc4180430f81ba00f42d985fd088a3cb41d7858d0042103c1878156877f235442e888718762382136ca8b10e5025604a826d012d070e79c884a81bb037464c803c81bb00f41ad83bf038603740c09009086f094471b43bf807a0d6c06e808f2012138474980dd201238dc0e1818109c212cc51c8bc707fa18aa0c1c15103050e561f58e06858f098c5d041fd85fa3f920e1c0dd123a2fec53e40dd838600f41ad8503058e12cc71b84df09c203747e2815503fa3b9c2c6859b0c4e1fa43fd8f6f1fd6235c56e889a83fb129c71b82bb03be246a06ec2c71c6e067c27084b3007a0d6c2a185410a060efc21b839501ba00c40df82f903fa10e4313862b0b3608fc742833688731fa43f887fb0f6639b446e88d7177620b221bc3bf058e1384259839515160ff63f487fb1cda21d21dfc2c71c6e150c2a0803105fa06644fb4395807a0e061ad847d0667013c22142c7858e00f41ad8f44858f3a2c01e835b088a00d4257854106660b1c1d743338a8615040188871007a29fc33c835b13ee06342228cad08fa00d42578a55074600ec0ef829111ce2a2c3f489df0f86177c2e5861f0f91) (ReplayFast.packedGroup 6 0x2b64553431f8842107c45e4319801a098c2dd8318861f00bc0158201031227a419b430196f221d2175c3e907ea1602158c20f03aa076414341d78592265a0c0c69d142d05be2778bf881eb1ff45148f728177138427588810a12220a058c9590fe9024643b80178602005a047c0e7017605ba00bc091002e14b404780b10302075c07a85fb06be1a0a0ebc091002e14b404782eb0163075c058801710ca24a401840b18122023c0eb80170a5a1a041838c8d002e14b4703409183ae02c404785cd147a00c4438801701220ac216dc5d30baa1b7a129c83704a62072158c40b0bf618420ebc0170a5a023c05881d70302195c74585fd16521a0a0ebc08f002e14b417e86830bfa03d65fd80b190ea35fc00b408f802e1a2c34a8e8a807b04a48054017860221cc00b80f5016200f41f9867d061e1a5c5ae831f064a075c0478963006e00cc25584b3046e0ff4712408f807a075c763801701ea02c41f9867d061e1a5c5ae832906560c9416f808f06c20dd41f58c771e060ac425882db006a058c049801312e63a2471287e90fde282c3df82951e1d00f607a80b103ae00f417b8b5d0bf63a2a01ec1d7011e005c01e891d11c6066c49a87431b59075e52a80b101ea005c0eb830f87e62a645ae41d794aa02c407a8017007a0c3c4b1845700be0c842388033006e075a190c0f5002e02c4187896300ce0ac2187c3eb1405075e545891d0fe2244c272870313a2075a160c58d069610d2158c03d09262c720ebca6710d102c600b808f0161068e053813d050504e62ec8fc71b19040608f890c81eb00f407a82c1020103d643580170582060407a8ec70562023c24a8e8b03ae21d420f81390c4e1694437883310c60c3c650884a8273107c30183070fd21f9c4bc87fb0f8621bc50e8d3309922a6c69585d30baa0324486801b0f0a1e04691813903462c941d589011c72064c2f885ca861f08340b189728583005c15882f7061e0b04438430f81ea0ac42e682f7002e39bc46e82c18d2e1a02158c873007a03d4158886b10d221d476388651ef6218c39683bf13621ffc3f4884b0f1a18ac54d823f11da00ec0a98238856300f407a801710ea21947bd86451362212c01e901881eb295407a41f18d1a26d20d1c7e7143a14441878f950809059e0d9819a81eb21cc43580f503ae059c43888632002194c4738f2517c5059e07a82c110e104e61b882b081eb00f424a80f510d621a42ce841f0c4e1fa43f787e70f861efc50e886f0bbe1b0c4a5886510c6194c3ed82190d7e1dfc53c8193034503d6435859d0642219415f88e9007a18bc3f487ef0f7e1f9c50e886910de107c3f986d10fa225e410e82730cae19ac2ef8a130d86252c07a8cef0272059c4f841398c5e1fa44bc87f30da233bc3f787d10fe21ecc09c81f1023210e20f8c29b063607c462c432190ca167447380170c561fbc3df87e703ae21bc50e87d104e6023c335832107a2177c07a862b0fd225e43f986d119de1fbc1e887bf0d8611542e785d11955115631587f10f662e64259891c81eb37c436186b9039e04e462e80f505e110e648085cf17e50c8630185ff00620bfc342430f8fe21ecc3f38a1d0a223174074855c856314344aa42518b5216ac41c42238242207a0b3c5cf0ba20ac206ec03b1a49023e01e805d10e6059c00b8223026a0604190816701ba00f400b8223026a1fa43fd886310ea023c43240dd802e0374111c8711c4a088c2ce87ef0f7e005c01786cb06c219644b1422390d621cc01e8223002e09440c08869061e04d443a886f0992218c19083bf0fd10c86313862b1516168c2d2823f11ce0c844768867030f00340c343218c5608fc190888c877f1fec816430f84463a2a154c72d10c5094600b82fd04a217f43424251886e094213cc59d11a5094611181d704a2189c3f487fb12f2107c1398e6f11ba3de46918d2b153633b410f85d31c710946111801705fa0c1c7314223802e03741118a5510c908f6346868081bb17f404880dc844721c401e844903ae059c080886f037e218c0d1c41f11ea1f9c50e87f10f661fbc3df87d10b3a177c6f88e330d96252c3618139089e35ac187416785fa005c5a281e113ed04e628886c712021d9c6308dbd0aa206a462440ef8b9e04e206ec689165217f43448682802f005c48d407189921fa43f387f113ae25e450e87b316122a6c4aa8c5d0ab2156c1e98070811f3dec3964017807a0174047853d007a005c08080dd03463a4a00bc08f034614f400b808f118229547334017811e068c01e808f060e06fc28180ef06f6059c1118e6f11a63e1c46e864504a21694421823d0f2a1eb43f48c5d12aa156c2ac862b06e203a403a86c707be1e1c00b8404847b107c4bc87fb1a462a6c695803b0522087c11e88f284a3107c31387e90fde1f9c3f889d712f21efc50e87b316122a6c4a58c5d00e2156a111ca55011d037634682f9057203743324167807a22d452a8b7081df00f429e808f0a0603bc52a8167114e168c36941678b9a3b12077c8b511d61ee444f408f807a017429e886b0a7a00f41118101011e0944048850302ce03bc10e886904f218ac313823f0b4a0aa4190c8370406054c0c5800d15150aa643788750f8a218a13ccec70fd21f9c3f889d708aa28743d98c5d06de0dc44bc87fb083e06fc3ed827910ea1324699855b1a56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac29c85b915d2239c03d865f060605a443443038b72239c437416980d605e402e822f0d0e05a4181859f11a23064468864b119620940208893048604840b28b610e0a1e7c40684c709961004380807f00161744633459f80d612d42cf48a98a123f7a0b4c857096a05a2181c06b00ba21b40bc86511152142418149439152250a51ec3a7199128e65f8886a945f00b40158600945320e4752883c925b352c27b8d368d3700c419a85fd12590e4e445821510c105e634d85b1072618ec32f866101c606e41968023079e0f34597817903b50e4e2d8869b0c3618e432f86610ade3ea40718b1300460e4c0dd8b2e944704c435683408adb15b478e4a1b840a0be419f49ed8c2a0cc430847eb98861fac504499189e20b2c709497b8262120c2c149278fb605042ca47918b1a2964333453790aa2f44287801710c10f2e1e584568447088c44644f78a6e13da3a2c5ad1a390fd61fa83348a731a7c4d9421186760d040ec821089ef14e40184049809201fa0b4c16900f613dc1178a8110c113de27b825f1d1113de2dc8ae916ae004439d8e8882d301ec02e827309ee0c1c132816916ae16e45af8bb510ae216c42f8851102e10842848abd0f5e1eb43c687fb086236dc690803f1c7113de335884b045e097c3588b5a80f7017427b822f00f6212a07bcb57002101ee437886900ba13dc03d8687143608bc25980f710ee30643a287058e0a224a3a2c05d096613dc1178a1b00f61a6c43480f70d0e21dc60c84210c9a0c0c53687051039167e2108cda86073fb43c440f795b6017427b807b0d0e286c11784b301ee21a45e0892681ef017427b807b0d0e1a6c259886910de40a45e0874501ed04161468287020a0c0a07bcbc1117a22fc46388a10ca22d844f680f680f721bc434805d096613dc1178a1b00f61e4402e84f71d6a01ec50d805d09ee08bc25988690b3e338c493c86f0f232194382c86d10962064210878a8b3f21bc434807b1436017427b822f0966167c5b6881910ca212c66e886a8b3f21a403d84b310ce21ac4bd887081ef2af4460407b9436017427b822f0966140c03d8853111e22cc45885070a12142c28288bb115e19f4340894319c626442ee82df113e208445a859f16061ec43db87d10da203bc1528ba680f7140c50d805d09ee08bc2598a230cfa1a040f382df05fe00c44938a2f10de0c7c5e8807b1da2206203dc06f1452170c31d823f008229b4432879112f2048438286d10f5a21c403d80f7174e157c18d82a51a7928be4a18ce3145210844364a2999b625e43d68871103221bc4328b0310cd288e43b805d1831286e02e8baf09ed285e2108d1f085e36dc01f8d2694231ab48064a0b94ba397a501c05b09da11024fbc86d13b712d443749d9821a2c624d1c69f1345271672482f5067926be45b84bf1199265e0d88210932b11d4656498d8b4a20da4c1c6950a661a0a4bbce371fd125ce1e780e309f925c6327865512d3227400b889283a719c40e9867492c7098c4e249358b724072498c181109524a643b8d5d10d5246e34886389227181418e48e788d61f8231aca990cfe0fd4340422f9226266434e891b1252244c48d8931063e266434e88e70d0e2f0415f822f001e02a401a823713f218cc31a84f9079a0f3c1d088771fbe203450f8f849263239c15f822f001e246c48989990d3a24a40548037006a08dc69289f90c6618d42c484f9079a0e843944929857e15cc00e802109f227e248dc999057e014c566823702aa18d427a844092270174483891d1b46228c7a2490789c20172473c2bf04c2238e026823691531a1c43b43cb977e0f2a443c0051f7905be34589b902de1982440c6510fb521161228bbc901331cc62847ed9cfe010451747e5841a17045a747c9841a1ab44ed47b9869a1afc16d47a98042076a3c9c47509d632b23c2c63d0c7e16fc358477f93ae2a2a3bac8bb099223923a1c03f08611cfe1488d20808b1fec4bc86470842348421781af01920f0436286f9008a087c3ed472d8c8e1bca37ec50f0a0a1bce43b86d3802e21b235ac11f017e0c7233cc4b9096a21d4332c06b10d1196654b8876887310e43f2458f83e6167c20080050242157c3d787b10e561dd43e88ab50716163c50846538bc6167c4c645ff975223922f8c869024221dc4368bc3096a2b7a2e4c845002e0c7a2a8c8651b2e21d22a4c2df050e3d7a18fc549063e22ba2a4c31f16a1150e41188bf156622422a0c89b097e223a29ec88f02422082296c02f041d14462df897689df14cc2bd434f836a37f414440f581ea140c2778f7309660d3c60c44ef8a22201207ac64308ca13bc01d8441096603d2277cf2509de1d743a0884b10ca30a443144ef99721ff4406874109de3c8478d44ef9e4a212c11282a7053a21e2035c4650b7225dc57484ef0d3a1a7c343853d06b611540358033164501ae01b865d00d614b40ef86c88a7b16e46c18a3909e914b643b85278bda3dac40985118da221bc425881910ca301c431450d8b0a0ed222ac46508a913be2dc8c32894f110c01984558fda24ca21cc771143a351a1fec4770fc10fce0a2822a86cf0d9c1b5890287d71aa44ec43e98a622b2a1e8c69d1b010efe0858334875731fc730437196ca008a08ec263001a04721afc35907410cd62a480170a990cae0968b928653005c19a43219a6a) (ReplayFast.packedGroup 6 0x16428b480f8d560a6235ac3b510da084c34f886f10ee1bfc25a850908423f7c40588130ec21b4424f849d110221941d283a9042e07cc12085d10d6a2422109c2130c72121c433448b901e240c24586b09207203c3d386b104b609940078416905716dc1ad89a5011a3462030c06112051f4e34386388f73096c80e4773947e25246d9411585d2045473247458bbe21c238dc8930972226a348c5df11b919fe36588708c830b2431ac701046917a612c87d28bcb29dc373830d193515e601a834e8a2f08e40aa882b046d1146282850f12d1105e1ad85b708f60e841ce83e514a90e2632685e90a3a2bea167c4f5059e13d40aa8acc8627262c11542d99066219c3a28864823713dc32040838d22046c0f5891b0c7a16dc18983891336020c16c43898dfe1a44189811b03d621c460d891b0b6e21ac1c48f250b3619ac2ef8417137639ba20bc5c90af10e2608d81eb07110b66299845705b2105a189c11b06261e6c0f58e8a87130f447454313823607ac5fd867f0d22046c68242fd8bce179208dc46b10d60bf4431866b08d611dc2e48481090a1a4422887730f2a1eec7a1850302363d0c281801710d2219c436881906da146c28b83131066169c0028389069a30ac55085968627059418985b9136610f43dc411b85fa046c34881790cfa1e6c31a8dfa88a311ac17e88630cd611dc2e48481090a21a44338819002e21b444084511e4a19fe0b7887485fb0bf42b0c3d110e90bf608d82ff05fa00c434884f70cfa17ec5fd411b88d611dc24084850d222b6c08d867f12f61a042ee85030ac221a438d822f10ea0c4c52b8da91cb91c6e33585c90d02140c7a187990f7e1c6c32f8f008e3719ac2e48f430f2a25e443480171ad2206453784bf10d918de7a4884a823718dc2e6811a8c6f21d43488adc8237046c4384451897e114208dcadb0dfe11ac23b8481090a1a442a7811a88a325e444082190baa285a08dc17910c619ac2e4801702361c6c228823f0c6e1ee643a881910da21a441989bf16791c6e79280871065114638d87391e86140c34185dd0c76166c2df8c971071046e0bc8c6510c619ac2e48017047e046c12d8f250dde1e244348875109630f4697886c823721d44328867103221b443485a7000a114425f811b12f2220473b82190f7125ee3488f9112f52b76641868095b711ac4354451800a1eec228444f884a146c030844e95b30ba45c041d18b2a07442c842f385d20bca074c68f1f22097c58d40cd8a0a12e43f487e70fe21fec50e87b30cb606bc3b08425089e03342ad87db093e03a436d82771cd52b2e2ea8fdf1a8227945474abb898a2e0a54cc40b1531151e12f8546956b1a5459b8a9f89ee19f2306c12b0d5a183420889c492db18ac4b68d5c95331a5c6114a8d8c262e6c3004045897e0112543c5231b812a0e1058022950313dc34149fb93f617dc6894a7d8c4e26a46dc4a778a3e0ba433a4a6d82621ab44b14a67854e348252cc4850fc1269e23b89a68fc7142456f87e288a339f42284a5586b610642c6802102ad14466fc8e5688a30db421287730f2a11444a280611f7908b628787ff101a2e146a28a3f03a6243a07ac46502f208b42888e270b7e10f44c980f494a711fc31f4a5190f6351c43f47e3978a14243f146118b6618424dbc9b71ca129363358ec887c30f840e386e6880b0d4c5b7840489a3134c01f8988886713441e08432947736ec2e986db1a720c3433945f98bf228ea51fc2e9168117ae2f58a3b85ce19ca507cd310245280628a8d310ab501164bc80451a3d26de00b8ec892f713dc340491d8d3225ea48cc4791281114e3218452831f2ffc0c7411b807e046a48ac21d147518963278a82815f02bc312458f849a163a2a0c5411125241e47d862911cf16944214837896a2d2a40ec421097a0d4457747e38ce231ac77047df8fbe21923cfc51910d51c061a0870106751cee20f89150c551c1620f89c88867107c576862a87e7199c2c6829107e50fa623483e8844f089c2198c4b19511c060ec8e5a80e31f9c038896b03a5033606280cd0ab5034e71b843f088239e41ab80d28dfb17b446c454d9fbe1534547463188ca30cc31f82650d61153628183611cad10f640c884b048621921ddc86f0dfa21aa1dac05d09c2199c1dd83b50a9a33ec53f86310d3e1634169c0df037608cc16943bb8e02153453f869d09c205e400b843d1cf20eec591809f08f60d745078bf91a9a21dc43185ed06c51c0653f869d0d3e13840bc8017112e227444a8705087a0eec59187008e0b29fc34f8179002e227434e8895112e13841da8d830e0311ec4488ddd101a1ef476b454d8e021a74382846509c21532382c4e10e091bfe30e86ff002e3af4764817900ba241c39d846508f6192c6b3850312391cee37f80171d7a3b24483805d0e0b10fc1ae8e448a9b005c05a891d194a1f8c2a68e1f0c1d1c0653f805c8dff194443646799c7e197a332c64d13dd167e2d88b108a4f3d2441944c79a4221a2181c75b183d046e08d84c112321bfa123c247103a26dc40b42478606091c12188368607213c126883084bf151470b416985be38ba03dc5b911ce21bc03d806b02f2017429c85b915d203dc332816910e2219443688191096219c33c8bdb14022c0a0b4c0f70a7216e457488e70a4e250a07bc5b915d21cec12f80f680f7)) (q (ReplayFast.packedGroup 6 0x192414e8657042a087413980b9099e03044bf88d504fe08fc356813105be2b520d1c3070e96277c3fd8649053a085432d8bfb0346133c060897f04fe0b7c11441a38ff6192414e865b078606940d6874b042a1b1438681a3004a0594053c4ef03ba04f413e828305da029a0eec1a50ff606b4324829d0cb60f0c22641a3834a1fec324829d0cb60f0c0d686db17f602ac3a58215043a153c3568131085a1f6c5e3896305be2bcc669813d093230fc66240ab834a1734062874b13be1fec324829d042a02ac46d88290cd2196c277824b15ce2dfc0d683c30d8a1b7c662870d0e4229ac0a687e7027a25ac1418cf3014d02ae2a0860b015613bc3fd8649053a196c0128165078606940d6874b13be085441288c904962dfc53586c503461b7a055c541018a182c012820d0ff6192414e865b096606940a28979092a0ca42c6834b0e361dcc214897506ba00440c2818b1cf20cbc0b180ab03ba3b7a3b9c02502ca1fec324829d0cb60f0c0d281ad0e9608544598821170a29ac16d86c503471f9c390870d12d6053467981a28e3713244ff88268c470db45034541818a21cc4ef87fb0c920a7432d8f390a6725fc216c649042a06943fd829d0cb60f0c3ed81ad0a9e277c112842d198a13be06c81a5842a19240d287da845308745e3886f10ca29b479c41a593be085414e82290ff6192432d80cb162e03143a5842d0a660694658828301e21264053870b0dee13ba299c42d01960f0c36286f909df011c12588728603153c662408181022fea06cc7fb0c920a7432d84c509dd020606c801713be1fec324829d042a196c040860b0a8224f4112897f05b614cc324821506023354458453381b2020430585330a831a5410e823f178e08342da8a990c2617f401882fb1a8514ce3fd842b0baa0a74324865b0786153c4ef893d12fe3314277c2db06031d2c324821506021f6a07eca1b09ed0206040864917b902063fd8649053a196c25980d90d2a005c3a58657042a02042a08893084a1264448827f0a6611844ce82df09de15f44c1840b01fa263a040c7fb0c920a7432d83c301b2153c00b80c50e96277c10a8081135e091453a822512fe06b4216871a81031fec324829d0cb612cc06c86950856188c2998461133a15f407e80811915188e06c854f002e031431187fb0c920a7432d83c30e96277c1228a7512fe06b438dccc506021b7a311c8cd084a230a305c0c510e511de2da8b58885316d4106858d1736186c1ae835b08290c0624c8429027a358a06cc4770da50316062801701b221da062c86d053a036418080c5010611de61c84b910dd03163fd89790cae2344062847708d6121445d84bf0c150c0606c89df0ff6192414e8657042a135431c863f047e196c11284b30076110402e83010b9a020c35388de89ab16c45fd41c984ca2eaa06cc0d903921aac26a821d0c45072626a81c91db1135606c84d50c0f11dc0f540d990de2fec26a81c90e961fec324829d0cae08545c2865b078612cc3038145035a2cbc3718723004a059406c814d0e3604f45e68e788c0f2fec3fd8649053a196c25984d513be085458b8229007608fc3d3821d088a11041ae847f087a16c43548b13041a009226ac05d10da21a43fd829d1a4107263fd8ce705ca08544ef829d0392089426a842d172d13563fd82150e960b946588ce70786334c06089df03921b8c49e8af30e4604f40a6816500361e94120c7fb19ce1d2c1728cd301820f0c3248215004a1f6c2a7849909a9072670287fb19ce09040e48243047e16fc40c8a5310d1072612186570856381440c81c91ef909063fd8ce70e960b9466980c107862bcc10a8cb113be192414e82410dc61b7c39186f70c0e2c5c12186e599aa011a303c13d029a087413981650b9a3d82120c2250452090409e844d8dc6113206cc0d90b7e0994106847f08f6181a36ac4c513591ad610286ad02622c9c19f401d8042007427f41b59c6e24140da8037126517fe1a58de08bd316944244555843e2c2a1fdc3fb0a0e15622a1c47d0bd114f623184bd80a6110a251c35b059e3d12243c50b106d086610c86ee889b1c8c0a643cb8d8a1b7c38686bf068a128a062c8cf0bfe196c472407f818a032403f43978ba62b2a1afc05d119d091e0018e8a844f10341af4003879617c43728003044e212c419887106f61ad4434422784d62b02001c8770b6e0f2c02e80990dfe17c4372837b063e2f041cb8247089a121c46488411166209c45f88591246357425e84c1101a1e343a08a1f044e000c4de4487890e12d4449883f117a232c42b8ddd0aaa2032243c247063e22d4447883b10a622bc41088b1154a07cc09087730976204440987b30da215743bc86d505463fc21cbc05d0be20f2c1bd8397090e21a443884b5107e1ad442b4487890e21c21cbc5f1079621c41bd8397090f21a442086b510b10e5e243805d0be22f042db88770fea2034408878d143e1ecc434886b15520d2c2ac839712a911365e0831f001e113446488b3104e22fc42c8d5d122e29ba226c671122e19c44068811143e1ecc2a1855b0ab211341fb836107360d2c217853c8dcb2ebc1e58863053217c62db869d1a910f2e1da822f204e16dc4d1818110ee0264431800f1ed620343de886f10e221942f8846f07960d8437285908be32f0443585f11031240e02287948a2f) (ReplayFast.packedGroup 6 0x21c07485bd16661ee40c982fb02d22e346c882bb081e076a0c9c0bf014a1a3c0748b33077616f43dc821d10de218c43587c510c905a634782fb0b7a1a6c1fa81b681d3029434780bf085603a42cf85b1145503a605280bf010e1a3c5628dd90fbe03a4431801710da191c43784c90cae219440c855102420ecc0b48ac6817f212c5fd80a503260fc405f89510a4e005c43680e910c626fc40c4193817e02945fd8193017e02944378df308e6167c5fd419381d22c9205fc86b10de02fc03780a5002e21b40c980a50b9a251a0c9c9031a8d02fe42588190776029400b886d0c8e108443784c917b61e243c6874f0ffe127c531809f10ca1a4c05f8527137e218c17b83c9005e183a05fc0a5002e21b440c886f17b61324323878d0ffe298c1f88864814b10ac052805d10d902960c988110f662034405886f099221dc3fd865708560d7c28484210ec212741db865b035e127c05f86db0e0e1c3c13b80a51b5e01120c9c86f10ee142432b842b06be2d820c0c0bd014903c60d7849f017e12741db86750ce2074c07883db121d029e0208044811f3e04425407b90ea24c42b0844d10ea06040bc8871010621dc687886305260854172864f07a2153c0bc83fd00f60c7c1f580a70e8a08fc5758363101a202c40987410e961b4443486f104fa0c5c40f882303260da4047407b810621dc431817900f613ea1fec08310ee05e47c683fc889b21d43cd886487d73e3443b43d18d3a1214041817919c2306c43b8d811dc9060643a869d09021f842e181811836212c041887702f213ec1e8418190ea327434e84810c7a1f842e1818104d50bfe23d8b54839316dc17f83eb0392113217fc6ab1a9100ae01582ff0c1d184616f827c87c70f8c4fe42fb8d0219f417f85fb0c2100f617d803c8dcb015c081432b86b60cca131c5c1081e0e82081c263065503ee07d810301351b7e17e8ad287cb0f9459146b584d2294a352c4651b061f7427e4635924229a2017c02f00560cd2305c2cd19d10fc6132893487cb00cc22a439d87e2388a1bcc35b073a0e841f283788be317c423284a70b0a18d22f8c06b02f217c420b860b001d192616c88708a23144449943298b760ca2320c5bb065223fa2a2c5451c3918d6619806b134a1a7c13546199e323f92308c33500623bfc340460b9056105a2b3c4eb0ccd14b60ed8b130a5a10522a1c81910ce219461888328a8305444ba417d86b60f340be89748a6f054c67f44ef82a616ec4ba44038dce100a1cace83072a395a25ec5d50ba61b6a245c8d511863a442828017119911465e38872858b1ebc162444d8916091a223c2a513e50f461e88862885b22542288890881b351c433435994ba322a1abc4710859095e34b825f04ad0c660ea8996858b074c58488088347190c39640718b4a20ca00ec307003a21bc0d1847d08e221a41ac886b07760d5c436801710ee0b14038831910e901c63218070834709640d188e28633096418c4357982621a4210801d10de12d412c806f058a1fa44bc8045086221d401d8a46863327d411a42c5863213ba0d1c01d10de0a4449b82b305920b1443a83591cea01641ab897703460eec223886d022212cc65787d886b313bc16488750566218c324801d05223df432d87ff13ae0c662d2862683470b2443a82c505660a4400e886f1cea150c4bb886b00be21b41ac8d34803b0074356848303463a2a07ec25911c5007624181a310ea03f443b864304b204c403784bd0a060844434801d10e2104c6ba831906820cec10582df1d0e19d4436804510150c6625986430522186432d85dd0ffe3c5c4f6421180b2304c1628cb4803b13bc2d58603097a03f443b82590906068c43a81310632007449b82b3081a218c2c184d9089a21b200ec70104220cec78c810d00620f9c295801d0b0512f62418131063209642c08a49081a24dc31a40fd89de120c0d1887502620c6412c80170d3203f443885ab0a6e38642be840d126e304c25e4537802e21b4323869904b204c427b82f906760a4449b840d1356247207ec699026203f45244533808a28da277c319106512f600e8210889b1ed4313442d88263a0435a8c1c834704c418c82590d4a068c32043599b861e5212bc1350061095620986108317095c12a82570b6a054c106818b126e163411c8359009a0042214c46318990cbe1ad84bc865325d40a884f48443088432d43018a6e2162005cc6700150a76231835b0fb90a162748cce82371a5455a8b370bf6046a0fac20d03e909560a98234848302044c341f584c637d20eec4b315ae159a0d2c5b51309068e4c88d7481b314245b040c1992607d205cc5a30c4d02ae12c8a22814f1a7431d4081810221dc05380b90ff6192414e80ab0cb6277c10e8bcb0a660092053c7fb0c920a7406280ab0cb6277c0b280a711e225fa053c7fb0c920a7432d83c3034a06b43a582150d8a1c3405340b98ff603140558649053a196c1e181a5035a1d2c10a889905ca2bcc669813d01821b1436d87a30fb630fc0ee8165048102ae0d180ab034a1d2c3fd8649053a196c05c825515e604f40ee8165034a1fec324829d0cb60f0c0d686db0102085410e80d90fb60a6461f830084ab06943fd8649053a196c1e181ad0156068c05c86c50e8e1be4062806f060e277c10a828504aa1b9411240b9818a173446d874b13be))) (q (q (ReplayFast.packedGroup 6 0x1ae0a1808f00d6099471381b705fe21c44358867020212e432986f280d7023c2598143092e023440c806b10d6153c1dd88650242219c048817910e2100431a80f10aba187400b87ab1fda21da048c06b10d6219c04680110a9e0eec04784b3028621d425c84cd10da005c43b865310e216fc35e8875002e21dc0d1808d10322194090884b087a0a9c6088f5f01221d746e6822c81231d0450f8f430c42089401d8eed088901ae04784b30a9e050c035809107c9023e2a78143011a05a443a8171011e1194048886701ee212c10980c481ef03dc04740918286119443a808d05fe170c497884b018a005c656835b02fa1a92047c08d103205c44328121012205a443a81a30a9e050c1dd886b0ab61ebc3d68a1f0ff63d0c497808e82e302442a7814304ca389c0db82ff10e20eec43588670f2e3d0a048c16910ea068c2a7814302e2099471382ff10e2219c0db83bb147227bc04841b784ca050c2dc89a482e305a443a854f028602340b883bb08ca06dc0628b3b0f0906de0b488750286153c0b883bb08ca06dc43380f7042721940b488750346023440c808f0b72200c58887b3160621c20dbc8650c42068c109814282e305c40db886a84270bfc497823f10960a9c388803b189906de046881910ca04840b4887503462b1c15380f7109505c6046881910ca04840b488750346112451c855b002e1eac622887682d3153c0a1808d103205e403583bb02d2187451c80171b4221dc4328da71ead05a629c808d1032050c035886b0a9e0eec43281210ab61ebc3d58a1f12d63d0c3c786871fbe21da0a1c08d103221a402e808710da21d403d842110de27dc0a1886502d2219c0b8884b0f1614244a183ba82e321a402e886d010e01ec4fb814310ca16e4437808d1032048443a8179153a08bc34387e310ed05a6434805d10da021c03d89f7028621942dc887502f221c44378421011a20640b88b030d0e1ebc54e8500828721a404381018a7221d2078c86f077621ac51c8634811b050c046863301e205a4425810110ca1aa423f89811d1505a647c80f0820302342dc83070286023431980f108fe1e9c2d8887101d221bc080868710ee178c16c87cb12d605a2080c87110de381418388750d62068c153801710da12e45318801100a1f4436886490bb2244c17e85d702010236078847f011a18fa0b4c6590a1a21b20a1c21301d221bc0788be508fe28b4425867b0c7a08fc0a1887514fe21b4419886502f221c40f9837b0e8a1bfc16c87cf0f9a1f2c3eb8a1f0ec21f0c4b586d11a8e196443586790a22218c2818c0d05260b84171831d023e197c25984f5033e28f42e5827b0941050e078847f09aa18e2078c0f110d2021c43a814310ce05a4343817190ee21a4043887502f221c403d886f00ba21b44fb8c190cc905a6078814310ce21a4043887502f201ec31e863b08e6166c3a283bb1b5221aa078c869010e21d40bc887100f621bc11f826104ce09a44258865106607cc02e886d13ee1084078868713c6219c3a285ad0c921f3c3ea878d0e561ecc2178e0b090e0fec1a8834d195230ac0b840f190d20174043807b04ce21d40bc826910ee30641d9800310cd0236134883304ce2194130884b08fe18e41238875011a03c41db84b304ce2194130884b054e068c32d87f912d61fec00b887704d220cc1c0886716c2169c0db83ba81e3005c43b86a710e205a40788862811b03a413482611096099c432824710ea068c1ca886d054e21bc25c865b10021f441958417011a31a2123ca59076a11fc3e9839504d2091c23f87d310ee30641ca887104ce21bc134874505b22be43e543b788fe25021d9c65700f610ac1d9805d13ed0ece1bd817910e2195c03d886f157a1ec43e8832b8e8a1922123c32b048d0e560bc8875010e21a423f886d03461d44529863916220984353887710de306425c808f0ff225ac0bc887503462d821b4c8f5031621c21b1c6430f5e1ffc4068b090ab2196c22983bd1c710d7e1d2849c863f097c59c430388422202129cf5d04a50bf630282fd05f70c54075831c8587013411c40e981d201ea13bc2f7150217ec018812b0c1a15fc52e84e9041627120f5c44500760fca0f1c5b306b611d420981e30742054400741e388ea297465641b38fe21ecc3f3896b140103d61068fcc818b21dc0748657010e21a406280f50776129c60c85b9036618c207ac0e9010e219415388770c8621a4437881902422b1c25984b9088210fc069cecf10d90316074887710ca034c1dd80c510c603d42598ce710061ecc161886e81eb190c153821d0cae11042bc82df10de2064608886a81a703a410e88770cae170c31c86b101ea078c1c38b4303d6150406941eb8062152c22c8033006e1104221897303bd078e2bc8441088606d41e784fd01ae247a062c8770c8609cc062880b0ff906de3dd880b0a9906ce2df86b5002221dc07a83e508aa38dc01b81b50b1208241ca81e30309064e32187ff101a339c2f284c5097905a6062830281e3135c7768cd081d303a43038bfa81d3021c43440bf836615ca052c031081614c477e4087810e02fc23580a4817f03a443684bf084202fc32b842b010e020c1af887710d614647a18795143e1fec3b0880d01e23482074c42b00b902fe0438481014b07ac5fd4087810e2fea04bc111012d021e05f80a50d1e) (ReplayFast.packedGroup 6 0x9a6001849284cf000c45b426580062172130c0030b89096e4258a2510dd095e0018e5510e5091e0018872845f0e3c2c6404b809600e20d1c1a310e908b623e83788447047c57b42219fc21662109c0670e51075e2ac855b0802088a08cc11905d20c5a0e6c053039907460f9859d13e20c7417d811f17721b7a0e6c44506ba3f220bcc245136218ac26784cd0fce275c2ea896b177a243456c82e702f107260b0813f000229e20e0cb0905361b6a0dfc2e51aee0c44384890d03420f5a0dbcdcb0db506d617289590aa62d1a0d2c0530b123e0a0c8c0671489061e1ba803082fb199c1488c8882f305c4289890082e31fa43f387fb12d61ba4338416d8b9e1b6a0b4c1cf1431050e34b8143166217f46bc41438d2e35ec12b402b820e00aa021c2450c521fcc36887e913be00541528bed00860c4c31082171d5e26241a680c70d6e0c7438e81f3029904e62308a0a822f16ec2a041018d5a2e2430540f7841a0692079c5a51cfa27ec6a08fdf01f22862078c13108f20a1449b8c1281df32f4373813881d3088454d40e782a60b0a067c25d0b76061a064c0c9055d02f614982150eba1d6c3a0874b044a09f476a81cd01e602f44e540c385260854122880d1016204c3a089d70e961b4453a82250c5209f476a8317034e0c540b680c30382039c4ea40c58c561f9c32189c90866243a048c8b9116e26c4447408d8a063e845e0407f8fe21ecc0d98c73143101de1778a190eaa31e438c8a0e80eb275c0d982c480e7000c439807308fa11d42318819002e1f9c535884b193e13bc4194017877621bc03a8871002e28e44358e6f10e220640018873002e21b450e844f00ee1a344328e53151604844f387f10fe612cc25d84b70f661b4459a86d880ef005c43686510dde19e42518f2480eb005c51c886d0ca201d443a808d0ddd01d6437886b000621cc00b886d0e9e0eec51c88190ca212e44f3849d10ca0e940438c9f14d620cc1b4884a80e7005c4368651000621cc433806b0a9e11e4230881910d628e403f860300e601d450e844f0122287464a893b0b460db403b85948123177434a81bf153d01de37781411b322ac44ae888680eb2064433800310e61f9c73f884b01d22ac40c5883280e701ac230886b10ce000c43980730f321efc041407380d601fc230886b08f2219c0018873018a03bc03b80910d2a005c51c886b1032219c436800310e61f9c7a185a315ca39fc041850310961f04665887501d21314316813504ee01d4039886301420a8406740ef9376174c43a40c5802e21b432880c50e92046c43181910baa21d4331808d125a0a4430840c59032219c00188730fce39fc4258ccb0baa21d203bc01710da01ac23c8819000621cc230886b00fe180c51c854f10ce006c3c380c50fce1dc42d1836d15ca2514203838b00ee18b2074c00304d90316001887310ce01ac230886b012324ec041c5a3142501fe4388e6f137601ae433801710da000c439886f0106206403f88710b52100404888651ca6048431787ef0fe21fcc3e887b30da22c0450484bb096e140c283850b01de358403540918b9a04cc43a407f8006020c248886710de20640488875018a1a5c00b886d0972000c43986510b46189c3f487fb0cb601fc23b85fd0a8d01fe00188730b46189c3f887b30e061fbc3df8777103220cc5db80051cfa0fe403f80cd822e1b72062c01710da12e40018873103219444328e53151604844f387e90fde1fc43f985030a0e142c3fd87bf0e061ecc368865b160237342e982ab0646243448085a303a1024600188730d12355c52f831f109621944318a6b0fe61b445ec82df0d02352c598408388ce0eec00b8a3901061f9c50e8f84811f06a4486408d9aae1a247208f24810f19440664083800621cc03dc0b910cd01ae4a7831a80bb12e45614003800601ac419808d00f621d40418877010e219c2d3805d10d603a4582886e80bb01ec43a84d500060234035807b0106021c1f284b308ca219c43b8875034618e44d2808f04d6203c4d386a9064a218c4378871036a0172047c003011a01ac03d8083010e023c22a805f07ca337c1ae89a5047e21dc419881904b62194048815504763bbc14888631ebe36543af88710242264c437409190ca12cc046806b000601ec041808710ee206452e8e3710de30640908543199a156a047c465094d021e3d3847b03920cbc135408380060234035800f0106021c43385b708f60d6c727837918da27ac1e68d82810f01ec43a808310de005c43684b90346000c03588331d1616c43478c3310d628e41dd8d470f2a1d8424e85a706da171c57e407b80060234035800f1066206432b817900f621c4437808f10ce021c00b886d087221ac1f282cf0be1023e32b807b02f2105c23d835b059e10fa043c17910e221dc2f1806b1066168432b807b10de000c046881910ce001420086ff010e0f94311886a810f195c03d886f02f221c443b80030966138402ecc1913dd000e0358869010e21d400188650d3e20cc046881900f601744fb886d0842075c5d7884b0c6e3c940208a2712f9000e434808d1032021c03d886f10ea05e4438805d13ee21b4210806b1066163c43385b700061f4c23786ff077621b4437806b1066023440c89f70f162acc42587ad0f6e08bc3b086d110c6127c64082750ef101ae03580e910dd)) (q (ReplayFast.packedGroup 6 0x8c43483b10b3a108425c85d914fa189c577801b0fd21d9c3b0808106a600041e5408585fa091c0e1808f05f61a3409686d3001a0c742dd89530656008c1e683a1073607c4045808514b602dc01c408f848e21c4048886f0da6023c01d809d10d2108425a8096813b027409982fc813b1b4c048808f1096093443786d310ea12e401d824710e221a42108097886225e43f488f4811f0244437884b05f608fc5c98b6b08fa11c402f886910d60eec25a8d35011e1e540d1887512f21fec0744091848e070c17d800d05fa120c098823f0139023e12381c310d20bec11f841f011e02442cd86270fd21f9c3f88979143a1ecc2188c5d12aa156c01d805f06fa04445b588668123023c12381c310d20bec17e823f01220fdc01685590f5e287c4eb89550c4e0dfc43381f5081e0b347598a408123023c1a58247038621a417d82fd13a621c45618867001a0e6c1b089550e721fc447a408f848e21a417d82fd1b7a2aa42cd89790f5a15641fb89d3086e091a016c86905f6070c2a782fd07ee37fc048802d0252106420d83cd001a023c08380970f5e2a9c1fe40978386153c17e809102520bec016841b001a08fc1fb8dff08320f34047810b012600ec08388690f1a2a6c25a83fc811f21a40e1809700be00dc190808e812f21a411f809304da00ec01a87af011e1e345e740918a9e37fc1fb886910e2070c11f844904ca02441f382770586219c20e8c43079a1fc43d98aa70da6023c43b80350a1e025c3f5427781220f9c43483f70a9e37fc438826505f6070c006826d0f5e275c47a426d90d208fc55386d310ee143c6a8855d09660444376808e8123153c17e82fb006208040e1841b001a10641e68449066a37fc438823f0b7606240f289e910d2107c048866712a60ae443b89b71e4a143c60140918d0a0fe443b85050b9a0242132c4490a9e017c01b83bb18ba287c3d78aa70ab212cc1fe41eb875a26520b5ce8b065205ac13681cd03d6070c12341eb9d160ca46f18667052216ec1ad858d028a073401d81eb0626212a0f5ce8b065207340b5826d0f2616ec1ad827704ca0bbc0f5873d12d62a9400b887684db16ec006822c849b0d6c123807306663ce20b5c6410852014c231835b0666116c1b088710b9a09b442f882d0d2223742ce824b19ed04fe2598cf10769009e01383dd07b22a3c2cc85cb032e04fc14b82e502c209340b5831487c702d41fa43c585ce14921dbc7ff101a11ca10cc2190d6d0ebe1d983b700450e8e356840b07de28442b840f78d5a03da1c8c3b3076e2a0c3568b9b0c363e6c7d540b381660f441fa41ff88160f242bf41b1876a27e2082c1b103fe0412169c41315c10a1e2da86ad041a04ac4c289c481eb1ab407a85b5041a11dc0088a8d03ca061211bc66705a61112101c4671ce236741e7843901ae012a0f0c2370476054c13841bd8b6a2a3430981e703c20a1a0ccc64b0cd611ec13d85b50722140c13f8fdf0406202c3e180b507460fac1ed865d004605440cc81bc8747199c1fe891107460f142e58615031a079c1474391816a16d41fa831107d60f6c1d7839107c6008a23fc0b5051111ee32f866107b624421d5c3b10756313a237c5b508dd11ce69c8d4088df054c0d2858c85030fac1404235846e08d4235c035017d11961ad853c88ab0d74777858b02aa14b2228c059034a3462067c2fd019e0ef21d5c18d12220a1a1b9c50906c50a061ed8022817f02fc146427f87ae0eac01842518d4632fa0d0c4cb0e8502de08380b6832b00bc1fa415f84a2210c2d788a682270dcc3b5876f0d76057c36340ed85c6028c328828104fe0c5418b81a1032a188408980ed0ef612921c5cd291cf5088e2f7895e833b16d41048613033a05440de419d83c206720f1c38103c6335a0f6c40115a618240f6838b06d6114428586eb0dae1154111812107823f3a22ac55f1b9612ec6b0438b880218240f681a915a60e2c1c283c11a2a28242af850b0a0e12ec487445188021574612822285f30bec34c82f904021142229c9b51e49114611f8ce5038511362e98086877b23b412341fb877a1822060c0c103f510f63278f58808716a40214439892a13f2213c4950a95105e24a84fe880b125427c40b7892a02da1fec4af10d90fe6254886c87eb12ac43640b5816a21b21f9c4df10d90fc6271886c87d7139c43640ad815a21b2059c0b310d90f96270886c87b7139443643d78a7e21b21e8c52f10d90f26295886c877314a443643b789ba21b21dac4db10d90ece26c886c875b135c43643ab8a7621b21d2c3ad10d90e5632b81a3170907761e681dc871f11c462b41798c8a05e21c6c9b716c10de614f8fc0848719342f240038346000a08ac243022909161dc8404845309141144369879a1ea2197c64d14ed0cae2dd83aa864f00844e8432388fa1b9218ec5bb18fd0c6e173857684bb097407342a5884e0a9213cc2790549099e4758266824723cc132408f895a21b2003c40102461c4c38a86d7000e0fe41c683df064e179c0474311896221b217fc64f0ce902460d188dd15a209b2025c0670095000e001809085fb000c79142fb80061142177c00309150b660018b9e858b000c74642c380061222138c00304e10a9600188d48537000c44c427b80061aca137c00304dd09de00188da84eb000c357426d80062382135c0030921) (q (ReplayFast.packedGroup 6 0x30417e8957018201dc03185090c9a31c2031c2fd054a18a43f3896b01fd018602e80db018201dc17e83e50cce0a44590810b0c561fa43f787f300c2277c3a587bf0da222b44458ed30726168c53a8c5b02ca05f44db80d50222008c04f838b0446067c14186eb027a3152030c0c100ee036c02e83e50cce0a4408580610fce25ac03185030719018e1fa8f0507f1018617e862b0fd21fbc3f387f313be1d2c3df896b143a1b440ac8119168e21ec43f86770b462abc1b68a1306ca17dc2ca80630276018202ec87701820bf431587e712d6042c454805c820f085c35f406d9b8a22fa02ec0db01820bf41f2866712220d740be861f0c561f9c1f1896b0a062d8443b4047818201dc17e887704f6011c33c816b0bda017427d8f610b3a3e2c05d865e80bb26dc17e885b109a0b944b74047818201dc17e842b10ee09ec33c89b700ba0b940e68215052619a40368107101a202c409874113ae1d2c3688a75044a069c55b827d088e04f40a687230df6011a036c06d11a6201c45241cd818201dc17e885912b2041a02ec883110a21ec2f085a900ba0f9432f40a38caa028c72541c38d761adc0e88b0c81430a4c10a865513be1d2c61787db14ea089476a827d0936028424c813d13ce1b04659411f823e31020d4c5df03d906267218870830f047c25d8a3282b33d443278503060210b47a883f505ca3f6a085c07710dd03ee3bf880c80ef13ac4dc807681bf195443140db8182212a03bc07708f213ac4a040d392b203ea03bc4eb00ee11d406986a108262ab42c180db1509034e123807709d623fc03b847501a6037c54540d389d610fc0698a3080ef13ac4e0824700ee042c6f68461025b00cc394410b8182001c31580df8fce25ac08540778182001c31587e70ace01dc7af896b10ee342c43840d581be0354088844480ef13ac488807717d1005e00b87e68253256408ecd5d0ce2142445f411187fa228c1fa40ff81fe3c7a085c0fb10ed041e01e88768203141428488c681ff14241c6406d910601b457540fb90d614643fa40eb9ebe267c37e8f6a81d315140fe892b16620b72060c2cf039902761de88ef0535024607c8dbe80ef01dc01a83fd07ea0f1c2b24077888211142b483c707f10176326850915f500f64cf805d007a0ae45268f10807b267c01e405d87ca19ac13d865e807b0f94333401b8ce2293c2ac400d801a16ec6ed400785fa0bec12381c3000e21c410685b5003621dc34b803d005b1a5c1068b591736263a00dc5ed0036219c123802d10ea01740488bb080bb006c433824700ba00b443a81a31096092c17e83070b4602e43f487ef0fce1fc43fd80810f7e25ac3d983950ce203e403b81cf1511024640689d701710176123802d10ea0bec003887105fa083442581c3047e21bc11486ad144603dc16f8e4910c602044058bb10bba11da016c66b05f6001c43885b505fa083400d8867048e212c0e18307047e30b43098cbf0bba01744378229026200b4511405d848e168c5674007848e006c433800700ba21dc62187e712d6342a02ec2470036219c425809110de310c3f887b30fd21fec200824b05fa0c1c369809d10ea12e402e83950bb2157c28585d717a9027636982470036219c425809110de310c3f887b30fde1f443f48979080216a412582fd060e254c099868d096621a455e855f103a1084281850b1c1619f45ea85dd0351024612381c305fa04c400d88670b52212c11f809d10ee0be43cd81a310ea189c27b86990fd21fbc3fd80810fa2218c17b833b067e2a040f480910bba3fba04ec0071a16091c00d8ddf10cd001e17e8e6f0f3639bc00d8867048e16a4425824b05f6059417e830710de310c20087ef0fce1fc43e8877712d61ecc04e8ac31412031c0758006813b21bc16f83070a06022c11e887680af282c02b8358812f0ad415b8a0a81230a441988aab0cb5022e28a85130cda19bc30481a919262d24060402d8d5a0b3415c8cbb08220c145938d8f0201006e0168247011621c40e1809110de006c43b884b05fa16742f1838110d223d456787e712d6025c435843d0612218c15c8874812f070c17d800d05fa08fc238809d012e037c081409d80d204a407f80fb07ae043a047c5e30b3a23d44b38c1515a21fbc211841f07ba14543df8112805b091c04588710386006c43b82fd011e04a4096802d0bc6025e2ce81c308e20bec00682fd047e16ec19587591bd20d8401882010312056447a402d85fa091c0e1808f025a0bec195802c811f023c12381c305f6003417e823f0b760cac187802d08e20b1c6f48e72805b0bec2dd8247011621c400d88770bc616740e1809110de003443583bb045a3aac0168aa315f9023e12381c305fa0bec0458871003621dc006823f0b760c3c08e859d0bc623d40f487ef0fa218241fb808f10d611c4163839f00d2061a047c2470386024443782fd05f60c8c434808b10e2212c00d88770bc61674567830910ea0fac333408b848e070c04882fb10960bf411f8381063a022c2e081f5041a21bc23b86150d460fdc20788751efa008c759812d066e037c15b8b9310c611c41dd8c3a811707d42e0820d03ca0472042c08110c5006e12381c305f60bf400d820d0b8207d434b803d1496242c5ac401b848e070c048886f0da6021443a81a305fa023c096887105f60dec425831d049a) (ReplayFast.packedGroup 6 0x16741fd888118fa31ec10d890080c7219406a80d300021b4c0238421017605bc03d87e90fce1fc44bc8a1d0f6610bc1a580d90c0614dc04e886b0a0a1d4c553837d1896018c12240d988421fa44bc842f0fe21ecc3f38a1d136e21c443183bb10d635ac62582190515035606980470176000436982bf11d23434315803b0fd234943b080bf013e1944502886a817702ec00086d30016276c43440d390de02ee0b7800080fb0a440ef40018002091a004c7610ca2108424e80090752041c3854009884225e405d4001801201f4000800b01aa21dc7af89b70c0621a4075880b10221d843d9842110de142425a80d901a63a3a06cc421133e12d455c40d590ee002432880d50fce25ac00080d910dd035603e862b151608fc17e809d13f229841e78536819f22543fb8890801321dc432800b000221bc32580cf05fa18ac3f3896b16c2145428987f30da21fbc3df86cd0fd2277c4bc804701aa212c04c85ed0bf23dac37581990dae20cc2d28a8f18f630dc151814b03de05dc3ce83670011033e432864b00f61f9c4b58b6101b601ee3158a8b019e01ea06dc00110de144c325807d0c06195c3f487c30bda35047b582df063627e41d587c707d60f6c011819f0bb50356432864b07762d844068a1f13ae18ac54580cf10d63aac7a140d3893a15641a283a70706091205dc7610862060466340999ff6382a03ec24700fa23dc03e80990b3a01f43134099956e189c414862b019e0a5203ec7e712d6000443b85ed04f601f4454847b1ed501f6437800190ee000404c807d136e3d7c005886908423504406870f19963c92051c5dd04aa2a5204cc3b5138101f671e8001848e00047af800b013201f443b8007136e17b4339880d13ae18a4133812312de17b44db86731016225c44280c308423fca04ccf5f10ee02744db85ed0ce620344eb890680fb00044db8f5f04ba095c43b80258bda256a000c025013211a4000800701460272000c877000200941bd854f10e221942f688fb0b3a1fbc3f387d10f7e25ac7ef88330cfe39f46858ad303e60f7417481fb0805000643b886510e2059405d80990892153c005886911f616743f787e70f7e25ac7ef867f0c961ae468583dd0bd60ba42928d990842000403e40bb804a0264224837b057e06c443b88650c9a17b443888fb0b3a25bc3f487ef0712152417482e70f861efc365818d0dd6172c1a3876c81470afc2dd825d02a6078401a89c3051a077c1c389cf0eae3fd40188185021208bc22e40998132001c12b80a184ba027204cc24710ca028443b895901323daa050c8770016028406981b0814317b443488710b3a23ec3f787e70f7e25ac4358d531fbe107c36185210c9601f647d87e712d617ac42586eb020e2f7a03bc0f902d1018e1e983d50e75018620f8673150e05a202fc14102c1010e1e88030804b21dc1238295004a21c42f08f6c804b091c43b88710086002c434886718861f9c4b58aa50a06017c62187e712d62a9428e85cf0c96009202fc3b507c5010e4388867008e010c6214047801621a2021c0430fd100964258865154a342c07c8024808725e44fc84f1027e055406e40258bd6010c5fa400b848e2194060807705fa0094369884b0016017c030804700c618ac3f487ef0fe6277c3e887bf0da2218c10a829314ea37bc2ce86b90ba204ec0e1404782d6221442182150526241c2d289150fd200ec4408429008d018e0b589b705fa3f5c441829311a609e448a8bdf0076109421488be80c32a4454984f50376335a02fc0c1004a1b4c03b82fd10de017c2ce88670c521fc43d987ef0eee1f440d4405f818201dc012800b10de26dc42586d305fa10ac02f8061110a229c2d180b9042a0a4c49287e90fde1fcc61780a113be1efc36882e305c229d4111890100521bd435d8737023e05240a381c480c31a245488a9304be13d427981b9082a185c1bb85fd166200c44ec8d3680bf0304012807705fa017631587e7143a21bc369840d10d5002e085802500160dec33c80c10da60bf402e84b309ea19740cf805f10d618ac3f887b30fce28743f487610a0a10940c389450ab2018431587f10f6614142ac83ff0b3a1f9c50e875306de25145cc81870fde1efc6554061994619441af405f9c8603a202ec02500e632b2023c4251181002e06082fd004a042c721884b0da6017445382951c6a177c3f787e70fe21efc50e87030f66011c2e884b300c2228436583610da6002c0c881d680171b2c1b085030a16115c22f846700be207c0908a7b00fa157c1ff8bb91cfa002a030c505030e25143618b990ab20ffc655405d8b46030417e8025021618ac3f787d10fe21ecc3bb86d303520622023c66712220d74039843e804b030403b82fd008e213c44e805d10f208540128061111a0d6c194817c80c3011c03b80c1113a017443c8971112a0bf431587e712d62e54023805d10f201dc44a889d0182213c17e862b0fce25ac67987ef0f7e1fa43e1802502ca25c42d186251bae1bac48087250efa17b40e48a88808f01dc060804700ba01841ad838119ae08dc25983291da60a6405d888313ce206a030c05d01b6011c30180c100ee0bf4215806100c62364456888b1da60e4c2d182930caa059405c89250fd21fbc3f989df0e9630bc3df86d114ea028c1c582230dd600a437b86bf0e6e047c0a48b8680c7))))) (q (q (q (ReplayFast.packedGroup 6 0x48c16f85dd051218542078e48825318ac00d86fd025102be23188ff053a10a4019845b022e11641ce80231f360fcc057842683af18ac0e9c0850fd101de6a08fdf00ee2a220e8c51f05fd073625c81cc8017002c10c40278016009a0e6c00b140901860058060800300041014129801604a20e4c00b1575071e00084388387000420b41c180163a3a0dfc00b04b506ee00581c082e3002c0b841b3801606ca03ac00b00e9030e00580c281e7002c07940038002000a0d8c00b089506a60058a7c834f002c68441a38016375a0d0c00b150d067e0058ad88333002c2fc4191801628fa0c7c00b0e0906360058a3a8313002c4934187801626b20c1c001069d06060008f0882fb00042a8417780021dd20b7c0011ef905b600589b082d3002c6e34163801629e20b0c00b1b71057e0008e9c82b300047ad415780023c820a5c00b17c505260058dba828f002c6a241418016288209fc00b031d04f60058c728277002c3ed413380162c22091c00b0ce1047e0008274823b000444d41198002217a089c0011059042e00088b88207000446e40eb8002235a071c00111c9037e00088aa81bb000446240db8016172a06cc00105a9034e00088468183000444440bd8d5a02f200dc509003502f623083ad077235f406a40bb801618a43f3896b04861b6c15586d4812b025401140b79ebe003631587e913ae020400640158002002c44d88891e42085414980c315d62d1c4e680bd1fb2028418b81c707c21ccc0fb80150032069c3a681be8037002c3f887b30fce25ac25c801a81630cbc121830d05ce2ec201ec12f0079028600582f2813b029c3f4408f951e2a246a081cf1811022e00582ad135a032c492407f801618ac3f38a1d12d62a1c06240638c5601143f4403d856e00f2012c00110e9003642288788017068c000c0010f36091c000800d1aaa002a006c247004a003400086a3011601fc099886f00c6383c047887680ff212c00680010d46022c4db8f2500c6001c012809d00fe254c5498009059a0b2c1e780a10b3623f2050c1570b19027643b886f00020034351808b00c6001c01283071c0221f4284864d0c561f9c4b581d301b6267a047ce01106a17b42d28ace811726d4000402580021e6c00080250b6a274c351820d011600043518b1f1625022e5b182cd19f901fe0a1800080c70944000403d9f360cf2012c24700170004005893f001b001c315800100161a3422981330da630d444087e8801721dc012800d0016000400e803d02be189c3f3896b016e030400082c904c2199c3c88155050100f60008063001b21c400389590016003414c886301be002c006829900020c1c05084b3000e1674315864b1a161fbc3df88331cfa01fa006c007007a0094005800101be022c18e828112b21fd4281850f10d611c41fa83f9006a37fc081832b0019022e06f8165000e0004183862b0fde1f9c3e8896b01161fd44db829510ce0374788408b800e18ac3f3896b000200f415c8d0b05be11fa01ec08b10e10096438800b004a2edc01e862b0fd21fbc3f389790f7e25ac04780b710de02744db87f510d2271c28a85ed10c63c4465e883313c21b9c2d5881918f6174463181a102d9027600082c9133203641928289006a0b146e48280811f037c005803d004a2edc31587e712d60a6455285130a2a17b443180d3096621a45db862b0fde1efc3f4897919b620cc211859d1856164a045c00b01c621ba01ec0c1004a002c01e83e510de034c4318e01109500f60128bb700162564454886e806f193408e4025813a0094003862b0fce25ac05d40259096167406f803d000e18ac3f3896b11521fa44ef8025028a054414080d31e4a21a455f8818804b002c06f803d0162140c003862b0fce25ac45487ef0fa205940008307006e3c9443489b7004a022c200808e806f000415c847b006e16ec0698281040e3d4c0b1847f01d30c940c1403784d200da058c007016100f606f800702ca002c00083070c820a5431587ef0fce1f444b5803d154a3ecc04540e3800e18ac3f3896b152d037e005886e81bb100404540db896a01fa06cc001059228342358a46806f115c22c8deb006e0c4206ac3f907ea37ac78a40d39ba2000205dc00b1e6102de60b87f48143002c162409d8002018e1648dd2808f214c20f885480171e6c000400988422e2a000c24710ca011c0008a931522038c259806310960bf4369866b001602dc2a784050c562c843f487f104e602743d985c910d2121c44083bb001102662d1889e808f2194031800105fa1b4c02380990c560c0c3f4409980c6000442582fd016e18ac3f986d10fe21ecc3f787bf0fd2277c4bc86d30cd6085410b80470132343410f8487096a21c41fd80a10b3a27c205bc86f008e000436984210d16360406f80631e4a0bf45f040a1986e0bc470d409d8d120c7a03dc2710469018e12380630c560284545406380f6000403184490da6011c21080bb02de1fa43f787f112f21f443bb87bf0f6610bc218834b007621bc04e868915262a4412f853705a22fe41b485b30b0e0ddc11c827100ce00e405b845e813b21942108979085e121c43885df0b3a0fec36581ed0686044a03dc0010da6011c21080bb02de087413982bf152623a44c4803b1a4a05140a9886f10ca18ac3f887b30fde1efc36684210fd2121c43888330bbe) (ReplayFast.packedGroup 6 0x180c05e80610c560a9c3f487ef0fce1fcc4eb87fb0f861efc4b586d102c235c40cc80a1078617b42ea8fdf072e0b6c25e83b70dc61b142d287250e5e1cdc38b8027024a0712030c891083e10cc31585ed02821fa43f787e702961fec3df896b143a085c0b085d500c21b6c09b8598817b153c301888f115e18ac15387e90fde1f9c3f987fb13be1efc4b586d11ae217540a3819903220f0c0148cc50e6e032c0638225038a085c2d2808e816f00943158015001a006c0578869089209cc2a787e90ff605843f986d10fce25ac3f787bf0f863f7c43282a7033202840d385250cde0f641ee85d5097a088406d40af802a006c07d8273015d021606a8a28808f20ec2d280b6803721dc123800d002a006c04280250a9e180c31587e90fde1f9c3bb87bf12d628740eb8853109a215402388510c4a10cc1b681410342168c48086c703121e1c2038385069a1aea042c01b001a00543018085017a046408e810b0182055c315829301861fa45a38aeb13be1d2c09f40bd83ae214c427884d10aa011c172862b02d21f9c3f9896b0da2189450a807e810b021408c818101823f9c3f3862d0b4a1f240694085930e25e43fd808510a6213442a80470c5606c43f3896b143a068431285d50189006e00d8091109e2134172809d9f5a18aa048c1d70049006e22480150a9e022c00d884d10a217b42d189670c4e0dac3f3896b00ed006e00d802480ef3e2c583862505da149200dc01501160c1c00680770c561fa43f787e701021efc4b5801a80ef08342da80150d5a2d6454681e703ca29b4008862b030a1fa40a289df00ee02047928abf1035022e35683b91f5e0b4c10583ae801b091c04e801503c610ac2a7800d01c6218444e88ad054e168c0c386290fd21fbc3f387f301021efc50e86d1078602f4463838b04461754662808b02d2188404882f0801b0054006862b0fce25ac1d68fdf0a060f8a07fc5a501ab168c41c40bd83c602ca006c09d1ebe212c006802481670eb423083b901a902761238025002a02f407f80b31096078c31587e90102027444540b38d5a0eb4059810d006208147cd891904de0cfc19c80970ad60f8a086c3ad07920fe41d283a281ff005405e81e30c561fa407d80ff1116020443040ff813a212a07dc20d01ee1ab472481bc813b1fa43f780810f7e21ec43f85ed0105023625f842100fb18ac04e8988809718ac0e9884a802b091c02580fb002a038c46c817710c205b444e401590de012c00a80fb00fa0a64012808d10c501f603e88b281f700540258603060e03ec45d80e311b205dc43088490c5616940d487e90fde061c4bc86cd0f7e06bc2aa85d31a4639f425e890d187e1e8439a81f881f721bc012804b002a0a64434862b0fce25ac3f787bf060e03ec079883081f71fa44bc87fb099234ac2aa8307060603ea074c0f31029006e0798834802b091c43b886f0c06012c00d801500fa0094046c62b0fe21ecc3f3896b0fd21fec26481b31a5604f40d7808d031a213a046c7e90ff6132469587e712d61fc43d9813d036625e43e182731a2e15546a085ed1152023203ec853021605e4447401581d2059431587e90fce1fec4b5807d01fe01dc00a84c91de501de085808110f9006e03b804b10d221bc2da862b004a09cc10683070036212c07dc7e90ff6132469587e712d61fc43d9813d036625e43e185550bda3504046cd23011a286421182d70396058a03bc07701d321640758241110501de183804b00ee214c08c884d0c5613243f487e713ae0d8c2ea85d30ff625ac2898c9117d6350203bc30701d221f40ac80c10c5606cc3f487ef0fce05c44bc87fb0f7e25ac289808d1eee350403b87690dce15542d181cf069204ea074c2410049012e0258246811b0e5425e404b90ee03a402580fb0c561fbc3f387bf12d6023445f8895108206640c885a50bda2a3c63d8c08811b25ac067808d0fee05e442a40fb90de18ac3f3896b01f600943f3896b1fbe219c3f487fb0ba61f9c4b587ef0f7e17b46a085a30b22212c2c983950baa073c4f240fb88c610a401984590a063f7a074c0e910ed033625c80cc81d3012c14c80ae816f18a43f787e70f7e25ac07940af8c560c1c3f787e70f7e25ac027c0f31065012e025804f10c2046442c88550bda2e3a027c04b0c561fa43fd804f015e038c46c889d010235c444584b309720f8c05a83fd07da0cd41df810d030600e2057c025009618ac3f3896b009e21bc0bc80ce815b0eec7ef408d82be3f7a025c04b109501f64278859023221347a381b51de5012e0128877009e047c05b807d10de02341ae85b51626082401180ad0152142402580fb1fbd01f62da80af15161f9c4b5886f1fbe14242c6814502a201f2046c5b506b6118c47f829d022e25d4011826302f63ea2027c84b004a075c046862b009e0d740748876809f066c315808d03ae08342da88770252013c135843f07e603a2027c5b50c56075c106812901d2013c1f98444833702340f888770c560d7407481d6815b02b40f940e99c9208342da8b1303de02d414681df05123fd4074819a83e70fc408841f190ee16d431581d7041a16340a2815100fa07be00d886e80fb02d403e81ed87e20fcc011407d888a0f8c01d827f00fa0c4a057c4670665023643b81d7015e18ac3f3896b0b6a0d6c10681290b1a02d40a8808d1d96)) (q (ReplayFast.packedGroup 6 0x2431587e90fce25e43fd896b007a24a443484bf0102348421783c10be601da00fc0030c561f9c4b589290bba025400f805b09da11142c48938812b1ab404b835d0b0a025204bc0030d5a014c222844314ba15bc65b4091812e02440014097800a218c31487e90fce1fec4b5809710d6029c4348081031e107c2198007014217542fa80c4814f0eb4051c00300a63cac2228589087502865d885d517d5025e00286290fce25ac43185ed08790236046862a809301243154005800a10dc00180050123062c0384077853e1b6c1bc830d1761001603b800510c621a425f80a0811f01bc045c53310d101de5fd86290fce218c224808f0a9e25ac3f787bf0116219c2f6822300ed023e43186290fce25ac31287e90ff621bc6488cf303461b72002c629000a01b4024408d8f6a21c2036c00308c2280c5058021159101264eb830710de0066025806c800b021c059886317f6000c044808708560c1c301818b1032219c437804b0c521f9c4b586250fe21c0c3f787770d9a1fa43fd8c9119e6068c48086e70dea1c7c3b2873310660014642804902b6023400c829f06aa155c0c3408d8096053c0b94089800609642338516810f1194001408189a60a84695407d809634840648d1e80f33eec37381ba80db12e41b9404b843a000a01ec2ed03a100ae17b894c804f0eb44ca80b2800f148c17682fe800700942e68871000e000a00bc06d1149000e12380250096000c42586d3005600f400186d31096012c0f180170236009a00bc03d0006046c01e804b00061a5400b884b0da603640f180790c561fa43f787e70ff602043df8a1d039221ec43f8835016e12f41b6894516f639f428d86e680f324640ce8a5c80970094001803d0d2a0c7c025403d807a0092023c5b308c610a41ad88ff01c20e8420781c6807b005c00186d30c561fa43fd81bf10c9005e00b824680370db400d4017802e33e400140279e4a00f421288a110fe009c411403d91021fa4316802d8b46219a00bc025008e005c00186d3109600ae0048869097e01f200bc02500061b4c4258047002e00f403c85b505ee1a5c016802b0d0101e607f886f0c5a01862e9808710d5005e1c08003008e005c3154047848e0094001884b0d2e0c7c0eb4041800a033201ec62b0fd21f9c0408a1d14a2220a013c0810fd239fa00ac06f0081004614884c6801b29c46954003848e00340088003004e00f400a886110a2023c42a403d8122038a00ac015113a231c45682a7084a168c05c81870fde1f9c3f984c50f7e2874368894514d2146c36e82a70715005601e862b0fce275c4b58014807b2244047888c800721dc001884a802b06640c94003804e00440068015004a153c301803d008e18ac3f487ef0fce1fcc4ef877712d61b4464780a71042223c44f8003022a0a9c0cc85a309861b9c05d87630f0637340d68407045601e41aa404788c2219415388670b46061c259812d088100f62368212804f212c00a800d0022078c012862b0fd21fec4348a6710c9006e443800502ba05d42cb401190ee006c0068015004e004442a808f00c22142008c119060e09cc00a803d10a2168c31487e90ff6004417a8097015e011a008c119002a00f442885a30c521fa43fd830704e60044044804790a6205c2108d21103a134471c404180c621a2013c0a3004e006c00a8041060e09cc31587ef0fce1efc4b580f30109010635680f7041a3924023812f1fc60102023c0f70046054407a4041841a1ab4060402781460c1c00d800d002a153c01380e5050e0bd404b80af008e044c06f80d3021639fc02085a308421fa43f88a650fda277c38184c1069a09240468cc0808f0a1c18382730c561fa402380a792f2029c68f40af8a6a04ac356846d00d23bf42be810f0822035c0e140978a6a04ac3568461050a15f45f789c4804f009c012408d824e030c0838714804f028c00d800d0022009a044c6ad08da04c40528205146a3f8c1488985199e166c2598186804f02344344011802a1ab42308097017a022452e80110416166c31487e712d6031c05785751d7617745d882df004d031e3568131144628d419e8031183a340a044c461012e1ab4521844100623e6c1028089004d02f623080970d5a16d40088a4308823e6c01a8288807b02f401e40a3802a006c006806180c200543568a2f04a9018601e837b0d5a0c1c13987c90c561fbc3f387bf12d6028c6ae80f3107900f62d986ad00c2031c01e800f06ae032c724832d1f5100f6030846903c616cc20986ad073e089c1ba81c30062081401e40cb8d5a3ee40988a351839031e030846903c61ab407b820d0fca070c09782eb007902f609586ad082602f2061c9dd0fe21c0c3f489df00821fb455f822506a206ac48686e30e261c8c0938cc1029903062da8a8c817b14d423485808037006c123401188c22974105861b0c262e6c54680bd0aea242c0f38011067e12340c2826e817b186c5cd80670ac60ddc22e40b78b4621ea057c26f0681028631481870fde1f9c15087bf12d618941cb409181ba037c047c5a30d9e3712030c46908261ab42bd8c1d040a0b4a02fc1b90209009e137833880370244425400d848e21dc425801b04e6003400a80af016e009c08e810b01ba060431581410fde1f9c0a587bf12d6085c0cc8191011e302401485a50b321c9c02f40278a9e) (ReplayFast.packedGroup 6 0x1ecc3f3896b0fd21fec4eb8819003306640d18121033e373400c401f905e212446c889d115a007c0204081897205fa03dc8a9104d01e6148818680eb18a43f487fb12f2001413984bf084234842998c0509a201861e080608027275c009406f80e2014c003c0070889013e43b800500b20c1c31487e712d61fbc3df8273009d018e0cb816280bb1f9c4b587ef0f7e0004002827301d220ba01ec1df007a0fd200fc4c50556061a00ccdcb00f1004e00c887680030004012400b8b3a239a003c3f307e2019400d802280032fec01280050002046c000800b003e23bc369806f0c561fa40098381003e002c00088ef00ba001400080750016007c47786d300de001c0318016800701ec001407f88de000a03bc537000501d6228800280e707840014071834a000a036ccf5000501ae4d0800280a30144001405380a6000a034ca030005012e02582ae80cf372400140659dde000a030c04b1c71017e6c8800280b7364c001405996be000a02bca0d0005015611d8002809b0aec0014045857a000a021c2b3000500c61198002803b08c4001401b82aa000a00ac1530005001e00180010da60014228808e8003009443b8015003e03fc0038005003e002c00088ef0c521f9c4b5808f00361e7c7ef401b800611b402c8e7100ae0d744b240018006001c00f800b11de18a43f3808f000200c2003c015003e002c037801b0086153c00e86270fce25ac4328d410c4e1fbc3df8085049e0ba417386270fd21fcc36887ef0f7e1fec3f380450292001c4508af11f16088c2924045913e22bc4b08a128087006c31387e7006325ac056401b802a007c00588ef0c521f9c4b5801b1a82153c47786290fce25ac3f787bf08923f7c4328867044603e41e2401b8016007c47786290fce25ac00a811f0036350447786290fe21ecc3f3896b0fd21fec434886505ce0ba40a4886f02de04f40c386e7035e0c2c0db401b8006001400f800b00b211547384015800609740388014802f169441d40158006005412e800b11de0e0403780170c51005643b8003000a005401884130a9e097400588ef0b660e0403780430c561fa43f387f310d21fec4b586d1131a052400d8b070bba185405a805f041e07640ea828e8087000c00280150062104c2a7825d001623bc2d9838100de18a43f487e70fe61fec4b586d110d201140a4804300370b9c174886b000f063c003801a808b002c4324043960e177430a81e900be0c5414882b080630ee41c7401580060014005803104ba23bc1c080148073169442040318006047c2d9825d009a02d419380390ae601940338d910d920da40ca401d80060eb47b2401780261fa2005c003000a0acc07e40099a3e21a2002c0050012095c0048005003e23ba004c005002e2edc0128003002e002c434801d001201bc36980ff0a6500b64d48d2a8017000c0048005047e0e0428b800b00d5005e001818b002d0026004801797f60092009c04510d100260018005047e002447780e704ad00260128003000a005c016803100122edc43b806f003a03c407f86270fce287429988af1b8a227a004c003006200b400b86ad000a08fc5db8877003a04c400980ff0012288c19f8291126e0b7c0ee841114e60702004c00301e20814105803d075e00241cc82d8807b0f24021402d8006005c3568005047e00c45db8877003a11b40988013013601a4052820506820cfc148893705be0774667401780060c1c002802d00622edc43b801d002e000c0168031000a2edc00e80ff0c4e1fa43fd886f0fe21ecc43b806f060e218c3f3896b19e6324431281a307be372c11f803d0006016411c815503da028a00bc0ff0c4e1f9c50e801713ae006201ec7e90fce25ac3fd8c9119e6015428785131e7a00f202ac7e712d601d409184c912c100b643b886f000600c40028bb7003a03fc31387e90ff602244318c910fce25ac037830719e600b42898c270ba600f603b8f768063062c001402d8fce25ac0b780748037107c03f400b8422000a004c0030d5a09640558131040a082c0ff833b006204241e8809305b201546614005804a2fec012800b005a0014004803d03c61b4c00d862a807b002400286d310ca18ac3f487fb10de12e4154400b80120014369800b0c5a1fa43f787f30e961d843df86d110c6219c432822315ea0a5c1c585d509861314076890e803f0974001400b8012002c0f180050da618b400dc7e90ff605f4263400b8012001436986290fd21fec437817d0fb10026001818b00e2000c0c580050c061b4c00f803d0a9e0024005862d0fde1f9c36687770f7e28744338223103220cc00d886a80170024002803d003e1b4c036862d0fd21f9c4bc8863103221a443384bf084210bc218834d007e002c25e40098006001401e801f03161b4c0f18143001218b43f487ef0fce25e43df8a1d103221ac4a5844f10d220cc25f8a9b1cfa00fc36e403d807a21bc316800500c21b4a024c44d104501061118e7d008100f60a18004803f000c12c806f000a007c0398516803f001404586d28037113c00d400590ee00147af809c800f1b847238dcc800b009443b8863003e02344318005003e00f4024862b0fd21f9c3fd896b10d621a4003818f01de21c2024c1eb052a17b431487ef0f7e21ac0418866807b007c002862b0fce25ac798401f800a218c0488049003e))) (q (q (ReplayFast.packedGroup 5 0x1cfc03940218132002200cc01d002a0044000801b04ae015401d80231a0e0064008800104ae0074003802080470064008800104ae007400384bf004322ec4b0896d115e0054004859b0036104c002805500a200cc1b883e9041218646d2401d802a00242cd80050032007401083b300ca337c2c64021800a01dc05a8110803b00640028015002200242cd8413003601542c6803503be0a240888387075e18044fe401b8012166c002804d008a0dc200cc001000e005400880090b362a2c3f489790ff621a400c8d2b052201542ff858c8033001c7bd4011800e002400280590016004400c8017097e1084010830704e618ac4c487e900ba00fc4bc87fb180a01846954019800a010c004859b072202d401e4011800e00240028059002e00841838273007218ac26487e912f21fec69581af002230141e0807c8023001402180110027015405a80be802300140218035002202fc02b40118012166c01d801d0581001e0048007052a05ac005400780220024000800500fe094c07f898d010e0d6c0f180390c56014c00384b90202279c024401180120004002830700b2002c07f81e3007201bc5db80130c55002601280230036006436980011d821fa44bc801100e600ec0044011803600640008ec10fd21fec01180110da5008e00d800104ae00140388053088a01cc25980788037008c01086290fd21fec4bc80190da60c1c013801b0bae001413985d900fa21a2011c00500b2006417b806d004e0c64035804300521a6419e80d100a6019c52e8d59004500a60148001000a016400c8bb700d6027c36986290fd21d8443581cd10dd00a6000800500b2006417b806d004e2edc0358043060e09cc015807100a602a4222805500ce18a401184b302ce275c1d881871c42123c0d785030266012a013c00500320bdc036806b0086050c34b803500aa019c59f81670d0628d42b6802e8033009400c80210002095a010c005000201645db401f92d602c425e401b80ea22d200ccbfb0032013c43b86290fce25ac3f487fb10ca05240cc87e712d61fbc3df8396803321a400f804f0002001403f8271003621ac43b86290fce25ac0028fdf0a06006428c8a5d07c5006631487e712d6033c00c8001019e00dc03d80810df9006631487e712d600843f880050fe61b443d987ef0f7e1fa43e187fb13ae09cc0cc8019117e1bf40c8814715121b0c01486c70baa1cc43c080628043000441187f7104d007e02786290fe21ecc38187ef0f7e0004002886900fe009c0078271003600840238041003d008623080690271006e010801b00b5009e027802710ee0106432886f000218a43f887f30da2) (ReplayFast.packedGroup 3 0x8a009c0070da6108400280590002095c00a801b002336d402a400f800a001c03f80150012166c010801b00aa00d4144892b0bf6102430a82090ae5001e012800717f50036000877e800f00440038009000200641298017131a003c25f80130c5600343f382ab003d004e2f48008801f004400c80070002094c00780050012005c31587e912f21fec6958291002600242cd8005007600d421a80bf1bc9003e0028009002e03fc25984c90072007400984130002003c004859b000a017c026822703b615a41f1401d800a00d401e80310035006600880070002007400c8021084212fc011c257151626243f4803b0ff6)) (q (ReplayFast.packedGroup 2 0x2edc07f86d300a6078c03980390c560a4425c802c801f001c004800b01fe00142cd804300d60bdc0a1806d006a01540338167167e081409a8b4f005d003600386d3001200040028059002a003c00c8267084212fc00687ff1a42095c1488010803300240b58294801f001c369800f097e108400280590002) (q (ReplayFast.packedGroup 1 0x168c08180d301be01fc0858013096a046c0754001800a001c369800900020034007800b002e000c25f8a8b052200b2005c00d0012003c00080070016) (ReplayFast.packedGroup 0 0x91c0048005000e1b4c000859d0b4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h54 h58 h59 h64 h91 h113 h114 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have u51 := (R (R (R Z4071 u27 27) u91 91) u115 115)
  have u53 := (R (R (R Z4072 u27 27) u91 91) u117 117)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z368 73)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3877,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1194,Z2028,(R (R Z2858 u115 115) u117 117)⟩,⟨⟨Z554,Z4081,Z554,Z554⟩,Z1452,Z2266,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z721 71),(R Z1581 u91 91),Z2381,Z3434⟩,⟨Z995,Z1806,Z2486,Z3670⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4021,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1281,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨Z590,Z4103,Z590,Z590⟩,Z1491,Z2300,Z3304⟩,⟨Z758,Z1618,Z2399,Z3491⟩,⟨(R u6 Z1060 6),Z1851,(R u51 Z2654 51),Z3737⟩⟩,⟨⟨⟨Z437,Z4040,Z437,Z437⟩,Z1386,(R (R Z2166 u105 105) u122 122),(R Z3104 u122 122)⟩,⟨⟨(R u6 Z642 6),Z4128,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1516,Z2336,Z3323⟩,⟨(R u1 Z806 1),Z1639,Z2422,Z3566⟩,⟨(R u7 Z1113 7),(R u54 (R u6 Z1924 6) 54),Z2692,Z3791⟩⟩,⟨⟨⟨Z481,Z4062,Z481,Z481⟩,Z1417,Z2250,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4165,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1536,Z2361,Z3376⟩,⟨(R (R Z919 u3 3) u27 27),Z1746,Z2462,Z3620⟩,⟨(R u71 Z1152 71),(R u7 Z1978 7),(R u53 Z2808 53),Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3881,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1202,Z2043,(R Z2884 u64 64)⟩,⟨⟨Z565,Z4088,Z565,Z565⟩,(R (R Z1477 u89 89) u125 125),Z2270,Z3292⟩,⟨(R u71 Z729 71),Z1588,Z2385,Z3443⟩,⟨Z1002,(R Z1823 u44 44),(R u114 (R u113 Z2577 113) 114),Z3707⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4028,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1294 u58 58),(R u57 Z2081 57),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u73 Z612 73),Z4110,(R u73 Z612 73),(R u73 Z612 73)⟩,Z1496,(R (R Z2323 u105 105) u125 125),Z3308⟩,⟨Z771,Z1622,Z2409,Z3509⟩,⟨(R u54 (R u6 Z1073 6) 54),(R u53 Z1869 53),Z2664,Z3757⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u9 9),Z4047,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1390,Z2170,(R u57 Z3112 57)⟩,⟨⟨(R u6 Z650 6),Z4132,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1520,Z2341,Z3331⟩,⟨Z850,(R u1 Z1655 1),Z2430,Z3589⟩,⟨(R u7 Z1122 7),(R u70 Z1940 70),(R u54 (R u53 Z2704 53) 54),Z3823⟩⟩,⟨⟨⟨Z507,(R (R Z4066 u27 27) u91 91),Z507,Z507⟩,Z1421,Z2254,(R (R Z3210 u118 118) u122 122)⟩,⟨(R u7 Z691 7),Z1544,Z2366,Z3384⟩,⟨Z957,Z1751,Z2467,Z3642⟩,⟨Z1163,(R u71 Z1994 71),Z2814,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3885,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1212 u72 72),Z2051,(R Z2906 u118 118)⟩,⟨⟨Z569,Z4092,Z569,Z569⟩,Z1481,Z2274,Z3296⟩,⟨Z739,Z1601,Z2389,Z3469⟩,⟨(R u53 Z1013 53),Z1833,(R (R u51 (R Z2615 u49 49) 51) u59 59),Z3715⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4032,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1309,(R (R Z2140 u44 44) u58 58),Z3095⟩,⟨⟨(R u73 Z619 73),Z4114,(R u73 Z619 73),(R u73 Z619 73)⟩,Z1506,(R (R Z2328 u105 105) u125 125),Z3314⟩,⟨Z784,Z1628,Z2413,Z3524⟩,⟨(R u70 Z1086 70),Z1905,(R u114 Z2684 114),Z3761⟩⟩,⟨⟨⟨(R u73 Z453 73),Z4051,(R u73 Z453 73),(R u73 Z453 73)⟩,Z1394,(R (R Z2194 u44 44) u59 59),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u70 Z661 70),Z4139,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1526,Z2346,Z3339⟩,⟨(R u114 Z884 114),Z1704,Z2437,Z3602⟩,⟨(R u7 Z1129 7),Z1958,(R u54 (R u53 Z2757 53) 54),Z3829⟩⟩,⟨⟨⟨Z528,(R (R Z4073 u27 27) u91 91),Z528,Z528⟩,(R Z1426 u91 91),Z2258,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u7 Z700 7),(R Z1560 u27 27),Z2371,Z3390⟩,⟨Z973,(R u51 Z1763 51),Z2473,Z3652⟩,⟨Z1178,(R u71 Z2002 71),(R u53 (R u51 Z2819 51) 53),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R Z4017 u27 27) u91 91),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1234 57),(R Z2061 u72 72),Z2910⟩,⟨⟨Z577,Z4099,Z577,Z577⟩,Z1486,Z2283,Z3300⟩,⟨Z749,(R Z1611 u64 64),Z2394,Z3473⟩,⟨Z1032,Z1847,(R (R u51 (R Z2620 u49 49) 51) u59 59),Z3721⟩⟩,⟨⟨⟨(R (R (R u73 Z417 73) u89 89) u105 105),Z4036,(R (R (R u73 Z417 73) u89 89) u105 105),(R (R (R u73 Z417 73) u89 89) u105 105)⟩,(R (R Z1319 u89 89) u122 122),Z2156,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z633,Z4121,Z633,Z633⟩,Z1511,Z2332,Z3318⟩,⟨(R Z790 u72 72),Z1635,Z2418,Z3555⟩,⟨(R u70 Z1097 70),(R u6 Z1918 6),(R u114 Z2688 114),Z3784⟩⟩,⟨⟨⟨Z463,Z4055,Z463,Z463⟩,Z1413,(R (R Z2219 u105 105) u123 123),(R u54 Z3178 54)⟩,⟨⟨(R u70 Z670 70),Z4146,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1531,Z2357,Z3359⟩,⟨Z898,(R u114 Z1731 114),(R (R Z2456 u44 44) u64 64),Z3614⟩,⟨(R u71 Z1144 71),(R u7 Z1973 7),(R u54 Z2768 54),Z3833⟩⟩,⟨⟨⟨Z538,Z4077,Z538,Z538⟩,Z1439,Z2262,Z3247⟩,⟨(R u7 Z706 7),Z1569,Z2377,Z3417⟩,⟨Z988,(R (R (R Z1798 u67 67) u97 97) u115 115),Z2480,Z3658⟩,⟨(R Z1187 u8 8),Z2016,(R u51 Z2824 51),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3878,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,Z1196,(R Z2033 u8 8),Z2859⟩,⟨⟨Z559,Z4082,Z559,Z559⟩,Z1453,Z2267,(R Z3261 u125 125)⟩,⟨(R u71 Z723 71),(R Z1585 u91 91),Z2382,Z3437⟩,⟨Z999,Z1811,Z2487,Z3689⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4022,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1291 u58 58),(R u57 Z2072 57),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨Z596,Z4104,Z596,Z596⟩,Z1492,Z2301,Z3305⟩,⟨(R Z760 u8 8),Z1619,Z2401,Z3495⟩,⟨(R u6 Z1063 6),Z1852,(R u51 Z2655 51),Z3746⟩⟩,⟨⟨⟨Z440,Z4044,Z440,Z440⟩,Z1387,(R (R Z2167 u105 105) u122 122),(R u57 Z3106 57)⟩,⟨⟨(R u6 Z644 6),Z4129,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,Z2337,Z3325⟩,⟨(R Z814 u49 49),(R u1 Z1644 1),Z2424,Z3569⟩,⟨(R u7 Z1116 7),(R u54 (R u6 Z1925 6) 54),Z2693,Z3803⟩⟩,⟨⟨⟨(R (R (R Z495 u3 3) u9 9) u27 27),(R (R Z4063 u27 27) u91 91),(R (R (R Z495 u3 3) u9 9) u27 27),(R (R (R Z495 u3 3) u9 9) u27 27)⟩,Z1418,Z2251,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4166,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1537,Z2362,Z3378⟩,⟨(R (R (R (R Z950 u67 67) u81 81) u91 91) u115 115),Z1747,Z2463,Z3632⟩,⟨(R u71 Z1153 71),(R u71 Z1988 71),(R u51 Z2811 51),Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3882,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1204,Z2045,Z2890⟩,⟨⟨Z566,Z4089,Z566,Z566⟩,(R Z1478 u125 125),Z2271,Z3293⟩,⟨(R u71 Z730 71),Z1590,Z2386,Z3445⟩,⟨Z1003,(R Z1824 u44 44),(R u114 Z2583 114),Z3708⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4029,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1295 u58 58),Z2117,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u73 Z613 73),Z4111,(R u73 Z613 73),(R u73 Z613 73)⟩,Z1497,(R (R Z2325 u105 105) u125 125),Z3309⟩,⟨Z775,Z1623,Z2410,Z3510⟩,⟨(R u6 Z1074 6),(R Z1874 u5 5),Z2665,Z3758⟩⟩,⟨⟨⟨(R u73 Z448 73),(R (R Z4048 u27 27) u91 91),(R u73 Z448 73),(R u73 Z448 73)⟩,Z1391,Z2181,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u6 Z651 6),Z4136,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1522,Z2342,Z3333⟩,⟨Z856,Z1693,Z2432,Z3591⟩,⟨(R u7 Z1124 7),(R u70 Z1944 70),(R u53 (R Z2726 u49 49) 53),Z3826⟩⟩,⟨⟨⟨(R u73 Z513 73),(R (R Z4067 u27 27) u91 91),(R u73 Z513 73),(R u73 Z513 73)⟩,(R Z1422 u91 91),Z2255,Z3211⟩,⟨(R u7 Z694 7),Z1549,Z2367,Z3385⟩,⟨Z958,(R u51 Z1752 51),Z2468,Z3644⟩,⟨Z1168,(R u71 Z1997 71),Z2815,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3886,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1213 u72 72),Z2054,(R Z2907 u118 118)⟩,⟨⟨Z574,Z4093,Z574,Z574⟩,Z1482,Z2275,Z3297⟩,⟨Z742,Z1604,Z2390,Z3470⟩,⟨(R u53 Z1019 53),Z1836,(R (R u51 (R Z2616 u49 49) 51) u59 59),Z3716⟩⟩,⟨⟨⟨(R u73 (R u65 Z396 65) 73),(R (R Z4033 u27 27) u91 91),(R u73 (R u65 Z396 65) 73),(R u73 (R u65 Z396 65) 73)⟩,Z1312,(R (R Z2141 u44 44) u58 58),Z3096⟩,⟨⟨Z622,Z4115,Z622,Z622⟩,Z1508,Z2329,Z3315⟩,⟨(R Z786 u72 72),Z1630,Z2414,Z3545⟩,⟨(R u70 Z1089 70),(R u6 Z1909 6),(R u114 Z2685 114),Z3762⟩⟩,⟨⟨⟨(R u73 Z457 73),Z4052,(R u73 Z457 73),(R u73 Z457 73)⟩,Z1395,(R (R Z2195 u44 44) u59 59),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u70 Z664 70),Z4143,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1528,Z2348,Z3341⟩,⟨(R u114 Z886 114),(R (R Z1716 u2 2) u50 50),Z2439,Z3610⟩,⟨(R u7 Z1130 7),(R u7 Z1965 7),(R u54 (R u53 Z2761 53) 54),Z3830⟩⟩,⟨⟨⟨Z530,(R (R Z4074 u27 27) u91 91),Z530,Z530⟩,Z1428,Z2259,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u7 Z701 7),Z1562,Z2372,Z3412⟩,⟨Z975,(R Z1768 u3 3),Z2474,Z3653⟩,⟨Z1181,(R u71 Z2003 71),(R u53 Z2820 53),Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4018,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R (R Z1237 u9 9) u27 27),(R Z2062 u72 72),(R Z2911 u118 118)⟩,⟨⟨Z578,Z4100,Z578,Z578⟩,Z1487,Z2289,Z3301⟩,⟨Z751,(R Z1612 u64 64),Z2395,Z3483⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),Z1848,Z2647,Z3722⟩⟩,⟨⟨⟨Z421,Z4037,Z421,Z421⟩,(R (R Z1320 u89 89) u122 122),Z2158,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z635 6),Z4122,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1512,Z2333,Z3319⟩,⟨(R u1 Z795 1),Z1636,Z2419,Z3560⟩,⟨(R u70 Z1100 70),(R u6 Z1920 6),(R u114 Z2689 114),Z3786⟩⟩,⟨⟨⟨Z466,Z4059,Z466,Z466⟩,Z1414,(R (R Z2220 u105 105) u123 123),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4162,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1532,Z2358,Z3372⟩,⟨(R u51 Z902 51),(R u114 Z1733 114),(R (R Z2458 u44 44) u64 64),Z3615⟩,⟨(R u71 Z1146 71),(R u7 Z1974 7),(R u54 (R Z2779 u50 50) 54),Z3835⟩⟩,⟨⟨⟨(R Z550 u44 44),Z4078,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1442,Z2263,Z3257⟩,⟨(R u71 Z714 71),Z1570,Z2378,Z3418⟩,⟨Z989,Z1799,Z2482,Z3661⟩,⟨(R Z1189 u8 8),Z2019,Z2840,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3879,Z161,Z161⟩,Z1198,(R Z2034 u8 8),(R u54 Z2863 54)⟩,⟨⟨Z560,Z4086,Z560,Z560⟩,Z1454,Z2268,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z726 71),(R Z1586 u91 91),Z2383,Z3439⟩,⟨Z1000,(R Z1820 u44 44),(R u114 (R u113 Z2570 113) 114),Z3690⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4023,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1292 u58 58),(R u57 Z2076 57),Z3052⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z4105,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,Z1493,Z2302,Z3306⟩,⟨(R Z761 u8 8),Z1620,Z2404,Z3501⟩,⟨(R u54 (R u6 Z1067 6) 54),(R u53 Z1860 53),(R u51 Z2656 51),Z3749⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u9 9),Z4045,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1388,(R (R Z2168 u105 105) u122 122),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u6 Z647 6),Z4130,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1518,Z2339,Z3327⟩,⟨Z845,(R u1 Z1647 1),Z2425,Z3570⟩,⟨(R u7 Z1118 7),(R u70 Z1935 70),(R Z2698 u115 115),Z3806⟩⟩,⟨⟨⟨(R u73 Z501 73),(R (R Z4064 u27 27) u91 91),(R u73 Z501 73),(R u73 Z501 73)⟩,Z1419,Z2252,(R (R Z3208 u118 118) u125 125)⟩,⟨⟨Z686,Z4167,Z686,Z686⟩,Z1538,Z2363,Z3380⟩,⟨Z951,Z1748,Z2464,Z3633⟩,⟨(R u71 Z1155 71),(R u71 Z1991 71),(R u51 Z2812 51),Z3854⟩⟩⟩,⟨⟨⟨⟨Z187,Z3883,Z187,Z187⟩,Z1207,Z2048,Z2895⟩,⟨⟨Z567,Z4090,Z567,Z567⟩,(R (R Z1479 u89 89) u125 125),Z2272,Z3294⟩,⟨(R u71 Z732 71),Z1593,Z2387,Z3446⟩,⟨Z1004,(R Z1825 u44 44),(R (R (R u114 Z2593 114) u118 118) u122 122),Z3710⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4030,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1306,Z2124,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z616,Z4112,Z616,Z616⟩,Z1500,(R Z2326 u125 125),Z3310⟩,⟨Z777,Z1624,Z2411,Z3512⟩,⟨(R u54 (R u6 Z1076 6) 54),Z1880,Z2666,Z3759⟩⟩,⟨⟨⟨(R u73 Z450 73),Z4049,(R u73 Z450 73),(R u73 Z450 73)⟩,Z1392,(R (R Z2191 u44 44) u59 59),(R u57 Z3117 57)⟩,⟨⟨(R u6 Z653 6),Z4137,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1523,Z2343,Z3335⟩,⟨(R (R Z868 u2 2) u50 50),Z1695,Z2433,Z3593⟩,⟨(R u7 Z1126 7),(R u70 Z1946 70),(R u54 (R u53 Z2755 53) 54),Z3827⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u91 91),(R (R Z4068 u27 27) u91 91),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R Z1423 u91 91),Z2256,Z3227⟩,⟨(R u7 Z695 7),Z1550,Z2368,Z3386⟩,⟨Z964,(R u51 Z1754 51),Z2470,Z3645⟩,⟨Z1172,(R u71 Z1999 71),(R u53 (R u51 Z2817 51) 53),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4015,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1223 57),(R Z2059 u72 72),(R Z2908 u118 118)⟩,⟨⟨Z575,Z4094,Z575,Z575⟩,Z1484,Z2276,Z3298⟩,⟨Z745,(R Z1609 u64 64),Z2392,Z3471⟩,⟨(R u53 Z1022 53),Z1845,(R (R u51 (R Z2618 u49 49) 51) u59 59),Z3718⟩⟩,⟨⟨⟨(R u73 (R u65 Z399 65) 73),Z4034,(R u73 (R u65 Z399 65) 73),(R u73 (R u65 Z399 65) 73)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2143 u44 44) u58 58),Z3097⟩,⟨⟨(R u73 Z625 73),Z4119,(R u73 Z625 73),(R u73 Z625 73)⟩,Z1509,Z2330,Z3316⟩,⟨(R Z787 u72 72),Z1631,Z2415,Z3546⟩,⟨(R u70 Z1091 70),(R u6 Z1912 6),(R u114 Z2686 114),Z3763⟩⟩,⟨⟨⟨Z459,Z4053,Z459,Z459⟩,(R Z1400 u27 27),Z2203,(R u57 Z3124 57)⟩,⟨⟨(R u70 Z667 70),Z4144,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1529,Z2351,Z3351⟩,⟨(R u114 Z889 114),(R (R Z1718 u2 2) u50 50),Z2444,Z3611⟩,⟨(R u71 Z1139 71),(R u7 Z1967 7),(R u54 (R u53 Z2762 53) 54),Z3831⟩⟩,⟨⟨⟨Z533,(R (R Z4075 u27 27) u91 91),Z533,Z533⟩,Z1431,Z2260,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u7 Z703 7),Z1563,Z2374,Z3413⟩,⟨Z976,Z1777,Z2476,Z3654⟩,⟨(R Z1184 u8 8),(R u71 Z2004 71),(R u53 Z2821 53),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4019,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1269,(R Z2063 u72 72),(R u57 Z2924 57)⟩,⟨⟨Z579,Z4101,Z579,Z579⟩,Z1488,Z2297,Z3302⟩,⟨Z752,(R Z1613 u64 64),Z2396,Z3488⟩,⟨(R (R (R Z1056 u69 69) u81 81) u117 117),Z1849,(R u51 Z2652 51),Z3733⟩⟩,⟨⟨⟨Z433,Z4038,Z433,Z433⟩,(R Z1321 u122 122),Z2161,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u6 Z638 6),Z4123,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1513,Z2334,Z3320⟩,⟨(R u1 Z798 1),Z1637,Z2420,Z3563⟩,⟨(R Z1105 u118 118),(R u54 (R u6 Z1921 6) 54),Z2690,Z3787⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4060,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1415,(R Z2221 u123 123),Z3200⟩,⟨⟨(R u70 Z674 70),Z4163,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1533,Z2359,Z3373⟩,⟨(R u51 Z905 51),(R u114 Z1736 114),(R (R Z2460 u44 44) u64 64),Z3616⟩,⟨(R u71 Z1148 71),(R u7 Z1976 7),Z2806,Z3837⟩⟩,⟨⟨⟨(R Z552 u44 44),Z4079,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1450,Z2264,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z717 71),Z1575,Z2379,Z3427⟩,⟨Z991,Z1800,Z2484,Z3663⟩,⟨Z1191,Z2022,Z2841,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3880,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1200,(R Z2035 u8 8),Z2878⟩,⟨⟨Z563,Z4087,Z563,Z563⟩,(R (R Z1476 u89 89) u125 125),Z2269,Z3291⟩,⟨(R u71 Z727 71),Z1587,Z2384,Z3441⟩,⟨Z1001,(R Z1821 u44 44),(R u114 (R u113 Z2571 113) 114),Z3696⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4024,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1293 u58 58),(R u57 Z2078 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z4109,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1494,Z2306,Z3307⟩,⟨(R Z763 u8 8),Z1621,Z2408,Z3505⟩,⟨(R u6 Z1069 6),(R u53 Z1866 53),(R u51 Z2657 51),Z3756⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u9 9),Z4046,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1389,(R Z2169 u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u6 Z648 6),Z4131,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1519,Z2340,Z3328⟩,⟨Z847,(R u1 Z1653 1),Z2427,Z3585⟩,⟨(R u7 Z1120 7),(R u70 Z1938 70),(R u54 (R u53 Z2703 53) 54),Z3816⟩⟩,⟨⟨⟨(R u73 Z504 73),(R (R Z4065 u27 27) u91 91),(R u73 Z504 73),(R u73 Z504 73)⟩,Z1420,Z2253,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨(R u7 Z688 7),Z1543,Z2365,Z3382⟩,⟨Z952,(R u51 Z1749 51),Z2466,Z3641⟩,⟨(R u71 Z1156 71),(R u71 Z1993 71),(R u51 Z2813 51),Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3884,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1210 u72 72),Z2049,Z2903⟩,⟨⟨Z568,Z4091,Z568,Z568⟩,(R (R Z1480 u89 89) u125 125),Z2273,Z3295⟩,⟨Z735,Z1599,Z2388,Z3456⟩,⟨Z1009,Z1829,(R u51 Z2613 51),Z3713⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4031,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1307,(R (R Z2138 u44 44) u58 58),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R u73 Z618 73),Z4113,(R u73 Z618 73),(R u73 Z618 73)⟩,Z1502,(R (R Z2327 u105 105) u125 125),Z3313⟩,⟨Z781,Z1626,Z2412,Z3517⟩,⟨(R u54 (R u6 Z1077 6) 54),(R (R (R Z1901 u69 69) u97 97) u117 117),Z2667,Z3760⟩⟩,⟨⟨⟨(R u73 Z451 73),Z4050,(R u73 Z451 73),(R u73 Z451 73)⟩,Z1393,(R (R Z2193 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨Z656,Z4138,Z656,Z656⟩,Z1525,Z2345,Z3337⟩,⟨(R (R Z870 u2 2) u50 50),Z1698,Z2435,Z3596⟩,⟨(R u7 Z1127 7),(R u70 Z1949 70),(R u54 (R u53 Z2756 53) 54),Z3828⟩⟩,⟨⟨⟨Z527,(R (R Z4069 u27 27) u91 91),Z527,Z527⟩,(R Z1425 u91 91),Z2257,Z3231⟩,⟨(R u7 Z697 7),(R Z1555 u27 27),Z2369,Z3388⟩,⟨Z972,(R u51 Z1760 51),Z2472,Z3651⟩,⟨Z1174,(R u71 Z2000 71),(R u53 (R u51 Z2818 51) 53),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4016,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1225 57),(R Z2060 u72 72),(R Z2909 u118 118)⟩,⟨⟨Z576,Z4098,Z576,Z576⟩,Z1485,Z2280,Z3299⟩,⟨Z746,(R Z1610 u64 64),Z2393,Z3472⟩,⟨(R Z1025 u5 5),Z1846,(R (R u51 Z2619 51) u59 59),Z3719⟩⟩,⟨⟨⟨(R u73 (R u65 Z405 65) 73),Z4035,(R u73 (R u65 Z405 65) 73),(R u73 (R u65 Z405 65) 73)⟩,(R (R Z1318 u89 89) u122 122),Z2154,Z3098⟩,⟨⟨(R Z630 u69 69),Z4120,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1510,Z2331,Z3317⟩,⟨(R Z789 u72 72),Z1634,Z2416,Z3550⟩,⟨(R u70 Z1095 70),(R u54 (R u6 Z1915 6) 54),(R u114 Z2687 114),Z3764⟩⟩,⟨⟨⟨Z460,Z4054,Z460,Z460⟩,Z1412,(R (R Z2217 u105 105) u123 123),Z3158⟩,⟨⟨(R u70 Z668 70),Z4145,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1530,Z2356,Z3353⟩,⟨(R (R Z892 u66 66) u81 81),Z1730,Z2450,Z3613⟩,⟨(R u71 Z1142 71),(R u7 Z1968 7),(R u54 Z2767 54),Z3832⟩⟩,⟨⟨⟨Z535,(R (R Z4076 u27 27) u91 91),Z535,Z535⟩,Z1434,Z2261,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u7 Z704 7),Z1564,Z2376,Z3415⟩,⟨Z977,(R (R (R Z1795 u67 67) u97 97) u115 115),Z2479,Z3656⟩,⟨(R Z1186 u8 8),Z2011,(R u51 Z2823 51),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4020,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1275,(R u57 Z2067 57),(R u57 Z2925 57)⟩,⟨⟨Z580,Z4102,Z580,Z580⟩,Z1490,Z2299,Z3303⟩,⟨Z755,Z1617,Z2398,Z3489⟩,⟨Z1057,Z1850,(R u51 Z2653 51),Z3735⟩⟩,⟨⟨⟨Z434,Z4039,Z434,Z434⟩,Z1375,(R (R Z2164 u105 105) u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u6 Z641 6),Z4124,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1514,Z2335,Z3321⟩,⟨(R u1 Z804 1),Z1638,Z2421,Z3564⟩,⟨Z1110,(R u6 Z1923 6),Z2691,Z3789⟩⟩,⟨⟨⟨Z474,Z4061,Z474,Z474⟩,Z1416,(R (R Z2222 u105 105) u123 123),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4164,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1534,Z2360,Z3375⟩,⟨(R u51 Z911 51),(R (R Z1741 u66 66) u97 97),(R (R Z2461 u44 44) u64 64),Z3619⟩,⟨(R u71 Z1150 71),(R u7 Z1977 7),(R u53 (R u51 Z2807 51) 53),Z3839⟩⟩,⟨⟨⟨(R Z553 u44 44),Z4080,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1451,Z2265,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z720 71),Z1576,Z2380,Z3433⟩,⟨Z992,Z1802,Z2485,Z3665⟩,⟨Z1193,Z2025,(R (R Z2855 u115 115) u117 117),Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
