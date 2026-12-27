import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 69827176546398) (lf 286739) (lf 286739)) (node (lf 128104984289445) (lf 131956025983066) (lf 128104984289445) (lf 128104984289445)) (lf 5570617411) (lf 69825364418639)) (node (node (lf 99516339658901) (lf 3277077) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 468418346611163144) (lf 127558718357668)) (node (node (lf 120409073868947) (lf 3285391) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280873) (lf 16040845519) (lf 7449960523)) (node (node (lf 1008911880453079196) (lf 1917034) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 9298023808194401697964) (lf 119311441666201) (lf 9372026984762366017710))) (node (node (node (lf 13423149193) (lf 141304359002361) (lf 13423149193) (lf 13423149193)) (node (lf 10994520702001000833058) (lf 139653278580836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042086981) (lf 140202699612367)) (node (node (lf 118208171532435) (lf 3309861) (lf 118208171532435) (lf 118208171532435)) (lf 132503030849705) (lf 58829979623499) (lf 1908841)) (node (node (lf 10805813397) (lf 123155503644696) (lf 10805813397) (lf 10805813397)) (lf 4501284810151336230938) (lf 132506252353743) (lf 7181475917)) (node (node (lf 55528894275619) (lf 138550948364346) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405471) (lf 52232909905947) (lf 1085498367650955440))) (node (node (node (lf 13825851550) (lf 141303419248833) (lf 13825851550) (lf 13825851550)) (lf 3288703013) (lf 1026937276696404162) (lf 17248821471)) (node (node (lf 101715631349911) (lf 3162431) (lf 101715631349911) (lf 101715631349911)) (lf 1482805) (lf 1053962173398221003) (lf 57731139051561)) (node (node (lf 6375858207) (lf 123156577386536) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 6107586627) (lf 62129856929895)) (node (node (lf 125906229469349) (lf 119860189937736) (lf 125906229469349) (lf 125906229469349)) (lf 292768064666533936) (lf 16980336853) (lf 1892567))) (node (node (node (lf 46730922074131) (lf 3227913) (lf 46730922074131) (lf 46730922074131)) (lf 4228243499) (lf 118210990497987) (lf 6913024067)) (node (node (lf 7969822190145161560200) (lf 3342667) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163456660) (lf 7449747535) (lf 132506789388489)) (node (node (lf 53328528777241) (lf 125356405981236) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187757) (lf 52232641372183) (lf 110621361578709332299202606)) (node (node (lf 126455112851618) (lf 136353669906516) (lf 126455112851618) (lf 126455112851618)) (lf 141300197728433) (lf 1135030265628426396) (lf 8523833435)))) (node (node (node (node (lf 1335443) (lf 572024230268092478) (lf 1335443) (lf 1335443)) (node (lf 128105521225897) (lf 125359358771296) (lf 128105521225897) (lf 128105521225897)) (lf 13356277955) (lf 105785658223678075989245982)) (node (node (lf 810733705035423890) (lf 3162395) (lf 810733705035423890) (lf 810733705035423890)) (lf 35737416605737) (lf 128107132035271) (lf 61029808365639)) (node (node (lf 981886983818403986) (lf 3187075) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184537) (lf 62127843434569) (lf 4501501008774590709802)) (node (node (lf 2885984291) (lf 2080894) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 119311307448473) (lf 7584211025))) (node (node (node (lf 147339658756124) (lf 141304358904033) (lf 147339658756124) (lf 147339658756124)) (node (lf 102815948431523) (lf 138553901154406) (lf 102815948431523) (lf 102815948431523)) (lf 112713432342723) (lf 9371954918371161194654)) (node (node (lf 117658348609682) (lf 3162411) (lf 117658348609682) (lf 117658348609682)) (lf 132504104607917) (lf 12175328519692063703115) (lf 57731273498665)) (node (node (lf 1286293) (lf 131951596797976) (lf 1286293) (lf 1286293)) (lf 105016045559963) (lf 132506252353737) (lf 8389533797)) (node (node (lf 55528894341157) (lf 117660629778496) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866543) (lf 549490837693218842) (lf 1007715))) (node (node (node (lf 3422724115) (lf 9482770504547611443392) (lf 3422724115) (lf 3422724115)) (lf 11879686315) (lf 47833655337027) (lf 141302345490593)) (node (node (lf 101715631349909) (lf 3350935) (lf 101715631349909) (lf 101715631349909)) (lf 33538661720085) (lf 663629) (lf 66527500509225)) (node (node (lf 14966595743) (lf 131952670539816) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 46734814781461) (lf 62129856897103)) (node (node (lf 1026919682362613922) (lf 128656283091016) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 106115691421881) (lf 15101239501) (lf 17249018073))) (node (node (node (lf 46731190542357) (lf 3260685) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 118211393151171) (lf 106993846205060452603936802)) (node (node (lf 50031738740763) (lf 3277139) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023605) (lf 6375989319) (lf 128108474212521)) (node (node (lf 10625756950164884652056) (lf 136351522422836) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 103916399665309) (lf 51682885550102) (lf 132507192090799)) (node (node (lf 22542605918217) (lf 123159664394326) (lf 22542605918217) (lf 22542605918217)) (lf 7121298999747529801888) (lf 69825498701915) (lf 8255135803)))) (node (node (node (node (lf 1122313) (lf 141304358887647) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 136354475212896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 123710025195679)) (node (node (lf 1237015) (lf 3326235) (lf 1237015) (lf 1237015)) (lf 11215908654132681343016) (lf 128106595131529) (lf 495453140528185382)) (node (node (lf 4093878299) (lf 98966247473176) (lf 4093878299) (lf 4093878299)) (lf 1116998273120764056) (lf 62128917192777) (lf 130857655943338)) (node (node (lf 3615787041520735256611) (lf 117660227125306) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 69823350956079) (lf 136903761928345) (lf 141303419363561))) (node (node (node (lf 13691617436) (lf 141304224751841) (lf 13691617436) (lf 13691617436)) (node (lf 129204361715875) (lf 138554169589866) (lf 129204361715875) (lf 129204361715875)) (lf 125907840311491) (lf 1843297)) (node (node (lf 18143619751945) (lf 3178801) (lf 18143619751945) (lf 18143619751945)) (lf 1080969475564880044) (lf 129206375243971) (lf 66527500755017)) (node (node (lf 2214846487) (lf 98967321215016) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 1080987069898653896) (lf 8389533741)) (node (node (lf 95119098552483) (lf 126456722931776) (lf 95119098552483) (lf 95119098552483)) (lf 1144019871287689374) (lf 14967070875) (lf 811059))) (node (node (node (lf 5570224147) (lf 3195139) (lf 5570224147) (lf 5570224147)) (lf 12685025453) (lf 56630687899719) (lf 15101206689)) (node (node (lf 119309428007061) (lf 3342661) (lf 119309428007061) (lf 119309428007061)) (lf 270245118056103956) (lf 1679563) (lf 128108608659625)) (node (node (lf 12819095703) (lf 1474612) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 5704810516) (lf 69826438324327)) (node (node (lf 56628003282983) (lf 139651399532616) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389105) (lf 16980385949) (lf 141303956185273))) (node (node (node (lf 10182981046451145187346) (lf 3211535) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040468655) (lf 1035945575462789314) (lf 55531981545509)) (node (node (lf 102815008792731) (lf 3342687) (lf 102815008792731) (lf 102815008792731)) (lf 35737953443865) (lf 14027448519) (lf 136904835670185)) (node (node (lf 106113677910169) (lf 1572928) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138605) (lf 14430036119) (lf 140203907735759)) (node (node (lf 3837174995301750325256) (lf 131955757547606) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9445602264933327044768) (lf 53332690001951) (lf 8389607484)))) (node (node (node (node (lf 145140367032329) (lf 17114718399) (lf 145140367032329) (lf 145140367032329)) (node (lf 8560118009301034107016) (lf 128658162139236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042021443) (lf 140202833862815)) (node (node (lf 1252017190694215698) (lf 3293473) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 97318524526761) (lf 8560262138234951729288) (lf 16040911015)) (node (node (lf 10805813403) (lf 109961363914776) (lf 10805813403) (lf 10805813403)) (lf 34638710399003) (lf 114912858317001) (lf 8389533803)) (node (node (lf 93469629776035) (lf 126456320278586) (lf 93469629776035) (lf 93469629776035)) (lf 11732417495893935505438) (lf 9150562459341049888920) (lf 141303419314353))) (node (node (node (lf 148439304618014) (lf 141304224555201) (lf 148439304618014) (lf 148439304618014)) (node (lf 1053937981860438178) (lf 139654083887216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377215173) (lf 53332622835744)) (node (node (lf 88520954929301) (lf 3162419) (lf 88520954929301) (lf 88520954929301)) (lf 3557187603) (lf 129207314800843) (lf 62129454227529)) (node (node (lf 4228112411) (lf 109962437656616) (lf 4228112411) (lf 4228112411)) (lf 35738222026805) (lf 5704933395) (lf 13429788193594112835628)) (node (node (lf 125905692565667) (lf 138551351017536) (lf 125905692565667) (lf 125905692565667)) (lf 1581121) (lf 15101288653) (lf 2040039))) (node (node (node (lf 10403111059) (lf 3326211) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 12027664488512367419458) (lf 7181475939)) (node (node (lf 7969714099905612644488) (lf 3342663) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366442524836) (lf 1695823) (lf 136904835915977)) (node (node (lf 1318945) (lf 116560312827956) (lf 1318945) (lf 1318945)) (lf 95507501207548606221221916) (lf 14295802005) (lf 69826438324271)) (node (node (lf 96218610196643) (lf 125358553464916) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744817) (lf 1008926177527169180) (lf 8389615723))) (node (node (node (lf 117108257235091) (lf 3326223) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 44535120453701) (lf 128108474179749)) (node (node (lf 120409073885339) (lf 3244397) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703145) (lf 14966972619) (lf 9150634525732254580904)) (node (node (lf 123708011454621) (lf 1785946) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472861) (lf 119311441764505) (lf 131407411994799)) (node (node (lf 92919941079177) (lf 123159932829786) (lf 92919941079177) (lf 92919941079177)) (lf 5033730115) (lf 69825364451415) (lf 69827243663455))))) (node (node (node (node (node (lf 548883) (lf 69827176546366) (lf 548883) (lf 548883)) (node (lf 128105521160357) (lf 136354072559706) (lf 128105521160357) (lf 128105521160357)) (lf 6644359235) (lf 69825364418591)) (node (node (lf 117108525703317) (lf 3211543) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622121) (lf 468418346611146760) (lf 15369535652)) (node (node (lf 837756402579759250) (lf 3309935) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280857) (lf 8781650092566125297862) (lf 7449960491)) (node (node (lf 1008911880453062808) (lf 1966192) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 9298023808194401697948) (lf 123709622493385) (lf 9372026984762097385646))) (node (node (node (lf 368669) (lf 141304359002353) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 128658296356966) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11953868503918762827842) (lf 140202699612319)) (node (node (lf 86871620378770) (lf 3211559) (lf 86871620378770) (lf 86871620378770)) (lf 132504104607919) (lf 58829979607107) (lf 62129454243941)) (node (node (lf 12684894365) (lf 125354526933016) (lf 12684894365) (lf 12684894365)) (lf 4501275802401721630746) (lf 123709085556937) (lf 7181475885)) (node (node (lf 29140078370853) (lf 139650460008506) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117051) (lf 549490837693284426) (lf 1153054011731607728))) (node (node (node (lf 1204243) (lf 9482770506747171700960) (lf 1204243) (lf 1204243)) (lf 401453) (lf 1026937276964839618) (lf 123710025179345)) (node (node (lf 119307817394327) (lf 3211583) (lf 119307817394327) (lf 119307817394327)) (lf 33538661834773) (lf 1679437) (lf 66528037642313)) (node (node (lf 10805829787) (lf 125355600674856) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 6107586579) (lf 69826572574827)) (node (node (lf 125906229502117) (lf 123158724870216) (lf 125906229502117) (lf 125906229502117)) (lf 292768064666533920) (lf 14698586269) (lf 139654621610198))) (node (node (node (lf 46731190509587) (lf 3178765) (lf 46731190509587) (lf 46731190509587)) (lf 7449468971) (lf 127007083520195) (lf 6913024035)) (node (node (lf 1269787) (lf 3178833) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 5302214727) (lf 132506789388457)) (node (node (lf 53330676293661) (lf 126455917625396) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187741) (lf 51682885648454) (lf 132507192090855)) (node (node (lf 126455515512999) (lf 138552693194836) (lf 126455515512999) (lf 126455515512999)) (lf 141300197728417) (lf 1826911) (lf 8523833403)))) (node (node (node (node (lf 1597587) (lf 17249067247) (lf 1597587) (lf 1597587)) (node (lf 128104984289417) (lf 126458870415456) (lf 128104984289417) (lf 128104984289417)) (lf 13624713411) (lf 123710025195735)) (node (node (lf 954848893111279762) (lf 3195163) (lf 954848893111279762) (lf 954848893111279762)) (lf 62125695672361) (lf 119311039013061) (lf 495453140528414790)) (node (node (lf 1286173) (lf 3219847) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 62128917192783) (lf 131407411765419)) (node (node (lf 6644080675) (lf 105565599039546) (lf 6644080675) (lf 6644080675)) (lf 35738356244527) (lf 136904298930377) (lf 7584210993))) (node (node (node (lf 1417373) (lf 141304358904001) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 139653412798566) (lf 129204227498147) (lf 129204227498147)) (lf 117111478853827) (lf 9371954918371161129118)) (node (node (lf 1253401) (lf 3195179) (lf 1253401) (lf 1253401)) (lf 132504104607913) (lf 113813212455107) (lf 66528037642343)) (node (node (lf 1548445) (lf 136349643374616) (lf 1548445) (lf 1548445)) (lf 105015911211163) (lf 1008921229322191048) (lf 7584129101)) (node (node (lf 10773132750418941878306) (lf 119859653066816) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 140200551866527) (lf 549489187821797402) (lf 1007699))) (node (node (node (lf 5570207763) (lf 9482761497348356702400) (lf 5570207763) (lf 5570207763)) (lf 11611234469) (lf 56629748359235) (lf 15101272273)) (node (node (lf 119307817394325) (lf 3178821) (lf 119307817394325) (lf 119307817394325)) (lf 270246767524986916) (lf 630853) (lf 132506789404901)) (node (node (lf 10671579287) (lf 136350717116456) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 5704925252) (lf 62129856897071)) (node (node (lf 1026919682631049378) (lf 131954818023496) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115691421873) (lf 16980386005) (lf 17249018041))) (node (node (node (lf 46732801155093) (lf 3293453) (lf 46732801155093) (lf 46732801155093)) (lf 11879702699) (lf 127007486173379) (lf 1876069)) (node (node (lf 50031738707987) (lf 3162463) (lf 50031738707987) (lf 50031738707987)) (lf 31339638497305) (lf 7449731143) (lf 136905372803273)) (node (node (lf 10625756967207516225564) (lf 138550545711156) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 139100906021045) (lf 14564384967) (lf 140203907735783)) (node (node (lf 2066251531580122365960) (lf 125358687682646) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 9445602264933595545776) (lf 53332690034719) (lf 114248139091603012690067514)))) (node (node (node (node (lf 40134926082057) (lf 141304358887615) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 138553498501216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734143692867) (lf 123710025162959)) (node (node (lf 47830433718291) (lf 3178785) (lf 47830433718291) (lf 47830433718291)) (lf 11216124826914795126824) (lf 8560262142083443769540) (lf 495452590436827174)) (node (node (lf 2214830101) (lf 1245208) (lf 2214830101) (lf 2214830101)) (lf 1116994424494424216) (lf 12396644407632502292552) (lf 15772237994)) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (lf 69823350956063) (lf 9150593986187843240136) (lf 132507192074449))) (node (node (node (lf 385055) (lf 141304224751809) (lf 385055) (lf 385055)) (node (lf 129205167055019) (lf 139653681234026) (lf 129205167055019) (lf 129205167055019)) (lf 125908377182403) (lf 53332689952801)) (node (node (lf 252215324504653832) (lf 3211569) (lf 252215324504653832) (lf 252215324504653832)) (lf 1080969475564880040) (lf 129207314784459) (lf 66527500754985)) (node (node (lf 4228128799) (lf 1376296) (lf 4228128799) (lf 4228128799)) (lf 103366643761306) (lf 5839167571) (lf 8389435469)) (node (node (lf 99517145063587) (lf 128655746220096) (lf 99517145063587) (lf 99517145063587)) (lf 9371810785588751483038) (lf 14698504347) (lf 679987))) (node (node (node (lf 3422773267) (lf 3219847) (lf 3422773267) (lf 3422773267)) (lf 12684992677) (lf 56630151012419) (lf 123709622460577)) (node (node (lf 101715631349897) (lf 3162439) (lf 101715631349897) (lf 101715631349897)) (lf 270246767524872212) (lf 14027432133) (lf 136905372803303)) (node (node (lf 14966579351) (lf 102266661453876) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 14564368581) (lf 61030076833871)) (node (node (lf 56628003266595) (lf 117661971955796) (lf 56628003266595) (lf 56628003266595)) (lf 106115691389089) (lf 16980287693) (lf 136904835801273))) (node (node (node (lf 10182981059645553156114) (lf 3244303) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11745452199) (lf 1035945575865450695) (lf 7047258181)) (node (node (lf 120407194837147) (lf 3228003) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023593) (lf 14966989007) (lf 9150666052579048063176)) (node (node (lf 123705863954585) (lf 1638472) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138589) (lf 999917878962077846) (lf 140203907735727)) (node (node (lf 3837174995301750308872) (lf 136353804124246) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9445602263833815416992) (lf 69825498701903) (lf 17249050813)))) (node (node (node (node (lf 110512261243017) (lf 17114587327) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 131956697071716) (lf 1400875) (lf 1400875)) (lf 46734412161093) (lf 122610245099727)) (node (node (lf 87421443301523) (lf 3178789) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783085) (lf 8560262142083443769480) (lf 131407143297191)) (node (node (lf 10537361557) (lf 116558433779736) (lf 10537361557) (lf 10537361557)) (lf 33539064487963) (lf 132505178595533) (lf 7584178253)) (node (node (lf 1351717) (lf 128655343566906) (lf 1351717) (lf 1351717)) (lf 11732696719620923932702) (lf 9150593986187843141784) (lf 132506789224625))) (node (node (node (lf 1433759) (lf 141303956250849) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 138555109113976) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377247941) (lf 53332622835744)) (node (node (lf 84122774184073) (lf 3195187) (lf 84122774184073) (lf 84122774184073)) (lf 3959840803) (lf 129207314768067) (lf 62129454227497)) (node (node (lf 6375596059) (lf 116559507521576) (lf 6375596059) (lf 6375596059)) (lf 35738222026797) (lf 6107619411) (lf 13429788190295175299116)) (node (node (lf 125906229436579) (lf 139650862661696) (lf 125906229436579) (lf 125906229436579)) (lf 35738356260897) (lf 16980386011) (lf 2040023))) (node (node (node (lf 84672462880915) (lf 3350935) (lf 84672462880915) (lf 84672462880915)) (lf 4228259887) (lf 12027736546106405347394) (lf 6778806339)) (node (node (lf 7969822190145161576596) (lf 3162443) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442524820) (lf 5436465227) (lf 136904835915945)) (node (node (lf 53328528793625) (lf 117659824472116) (lf 53328528793625) (lf 53328528793625)) (lf 95509714830349899919622172) (lf 118761551593620) (lf 69826438291535)) (node (node (lf 127004935774371) (lf 126458065109076) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744801) (lf 1135030266031145116) (lf 8389615707))) (node (node (node (lf 99516339626131) (lf 3178773) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 44535120453641) (lf 15571132612)) (node (node (lf 102815008776339) (lf 3309933) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703129) (lf 16040714443) (lf 9150666052579047833768)) (node (node (lf 123708011454617) (lf 1835104) (lf 123708011454617) (lf 123708011454617)) (lf 139100905971885) (lf 123709622509769) (lf 140203773485263)) (node (node (lf 128104447402149) (lf 125358956118106) (lf 128104447402149) (lf 128104447402149)) (lf 5570601027) (lf 52232909938719) (lf 69827243663423))))) (node (node (node (node (node (lf 548899) (lf 69827176415294) (lf 548899) (lf 548899)) (node (lf 128104447385737) (lf 138553095848026) (lf 128104447385737) (lf 128104447385737)) (lf 6644392003) (lf 105784551419033653416149022)) (node (node (lf 117110136316053) (lf 3227927) (lf 117110136316053) (lf 117110136316053)) (lf 62125695688745) (lf 114912455614661) (lf 127558718357668)) (node (node (lf 981871590655615122) (lf 3252619) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288604825) (lf 1712209) (lf 7181459531)) (node (node (lf 1335331) (lf 2031736) (lf 1335331) (lf 1335331)) (lf 9298023808194401632412) (lf 136904298930389) (lf 9372022478413690945710))) (node (node (node (lf 630813) (lf 141304359002337) (lf 630813) (lf 630813)) (node (lf 102816082665643) (lf 131956831289446) (lf 102816082665643) (lf 102816082665643)) (lf 11953940561512800755778) (lf 9371954918371161194702)) (node (node (lf 117657945956498) (lf 3227943) (lf 117657945956498) (lf 117657945956498)) (lf 106114751766697) (lf 12175256455500821782594) (lf 66527500755045)) (node (node (lf 1319069) (lf 126454038577176) (lf 1319069) (lf 1319069)) (lf 4501284809600976371738) (lf 132505178579145) (lf 8389484621)) (node (node (lf 55528357437477) (lf 109964048269376) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117039) (lf 423388398255423514) (lf 9445818464106941382832))) (node (node (node (lf 1543675923) (lf 9482770506747171700928) (lf 1543675923) (lf 1543675923)) (lf 368677) (lf 1026937276964864197) (lf 123710025179297)) (node (node (lf 101715094462601) (lf 3277119) (lf 101715094462601) (lf 101715094462601)) (lf 29140480991253) (lf 630859) (lf 66528037642281)) (node (node (lf 10805829783) (lf 126455112319016) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 102157552558725185994768402) (lf 62129856929839)) (node (node (lf 810742502202319010) (lf 125357748158536) (lf 810742502202319010) (lf 810742502202319010)) (lf 292768064398032928) (lf 16980336845) (lf 2039929))) (node (node (node (lf 46732801122323) (lf 3195149) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 118211393167559) (lf 7181459523)) (node (node (lf 50031738724379) (lf 3211601) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542185) (lf 6375989323) (lf 136904835899593)) (node (node (lf 53330676293657) (lf 128654940913716) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472891) (lf 51682885648406) (lf 140203907735787)) (node (node (lf 126455515504802) (lf 139652204838996) (lf 126455515504802) (lf 126455515504802)) (lf 106115288670369) (lf 53332690034775) (lf 8255266907)))) (node (node (node (node (lf 1597603) (lf 17249067231) (lf 1597603) (lf 1597603)) (node (lf 128105521160329) (lf 128657893703776) (lf 128105521160329) (lf 128105521160329)) (lf 13624729795) (lf 123710025195727)) (node (node (lf 954862087519248530) (lf 3244315) (lf 954862087519248530) (lf 954862087519248530)) (lf 62126769446957) (lf 128107132035269) (lf 495453140528414758)) (node (node (lf 2214830107) (lf 3277179) (lf 2214830107) (lf 2214830107)) (lf 864792845361676440) (lf 53331750395977) (lf 15973834954)) (node (node (lf 2886000675) (lf 109963645616186) (lf 2886000675) (lf 2886000675)) (lf 35738356244511) (lf 123709622395033) (lf 7583965233))) (node (node (node (lf 1679517) (lf 141304358772929) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 131957099724906) (lf 129205167038635) (lf 129205167038635)) (lf 125907571876035) (lf 9371954918370892693662)) (node (node (lf 18143619768341) (lf 3244331) (lf 18143619768341) (lf 18143619768341)) (lf 864788446912544936) (lf 129206509478091) (lf 62129454243913)) (node (node (lf 1302559) (lf 138548666662936) (lf 1302559) (lf 1302559)) (lf 104466222637226) (lf 1080978823360118984) (lf 7584129069)) (node (node (lf 10773348923201055662114) (lf 123158187999296) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 864796144299262110) (lf 4501428942383386017818) (lf 1007667))) (node (node (node (lf 1812127763) (lf 3162371) (lf 1812127763) (lf 1812127763)) (lf 12684992683) (lf 47834058006599) (lf 17248821465)) (node (node (lf 101715094446217) (lf 3195205) (lf 101715094446217) (lf 101715094446217)) (lf 270246767524986900) (lf 14027432139) (lf 136904835916005)) (node (node (lf 12819095707) (lf 138549740404776) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 5704925204) (lf 69826572574799)) (node (node (lf 1368103) (lf 136352864600136) (lf 1368103) (lf 1368103)) (lf 106115691421857) (lf 15101239453) (lf 16712016089))) (node (node (node (lf 46732801187861) (lf 3326221) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 963883583378350274) (lf 7047258211)) (node (node (lf 10404224882845128286226) (lf 3211615) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119913) (lf 7449862223) (lf 136905372803241)) (node (node (lf 106113677910173) (lf 139650057355316) (lf 106113677910173) (lf 106113677910173)) (lf 139100906021037) (lf 14564384919) (lf 132507192058063)) (node (node (lf 3837174995301750325284) (lf 126458199326806) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9445602264933595545760) (lf 53332690001999) (lf 2072701)))) (node (node (node (node (lf 145138219417609) (lf 141304358756543) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560118005452542083208) (lf 139653010145376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530236715075) (lf 123710025162911)) (node (node (lf 47830836387863) (lf 3211553) (lf 47830836387863) (lf 47830836387863)) (lf 11216124835161333678124) (lf 7969930299079227113608) (lf 16040927463)) (node (node (lf 4093911069) (lf 102264782405656) (lf 4093911069) (lf 4093911069)) (lf 1116998273120665752) (lf 12396716465226540220488) (lf 130857655943338)) (node (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (lf 69823216705583) (lf 8265118743802991411352) (lf 132507192074417))) (node (node (node (lf 647199) (lf 141304224686305) (lf 647199) (lf 647199)) (node (lf 129205167022243) (lf 136355548954736) (lf 129205167022243) (lf 129205167022243)) (lf 117111747322053) (lf 6510329936)) (node (node (lf 252219172996694024) (lf 3244337) (lf 252219172996694024) (lf 252219172996694024)) (lf 3959857203) (lf 120410416439491) (lf 57731273269289)) (node (node (lf 6375612447) (lf 102265856147496) (lf 6375612447) (lf 6375612447)) (lf 104466155389082) (lf 6107603027) (lf 8389435437)) (node (node (lf 125905424130211) (lf 131954281152576) (lf 125905424130211) (lf 125905424130211)) (lf 1144019871287591070) (lf 122060489179290) (lf 67076786634802))) (node (node (node (lf 10134659219) (lf 3227907) (lf 10134659219) (lf 10134659219)) (lf 846773498580123812) (lf 56630687883331) (lf 9445746397715736690848)) (node (node (lf 119309428007049) (lf 3211591) (lf 119309428007049) (lf 119309428007049)) (lf 101716973625493) (lf 1712333) (lf 132506789404873)) (node (node (lf 14966841503) (lf 105565196386356) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 14564368533) (lf 61030076833839)) (node (node (lf 1324083581899038754) (lf 119860995244116) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 141300197744825) (lf 16980287645) (lf 1153058409375531192))) (node (node (node (lf 86321931657363) (lf 3260687) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 1035945575865442498) (lf 6778560549)) (node (node (lf 102814874558611) (lf 3178861) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023577) (lf 16040730831) (lf 9150666052579048063144)) (node (node (lf 123708011454623) (lf 1736788) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472885) (lf 123709622509781) (lf 140203773485287)) (node (node (lf 97318121824421) (lf 138552827412566) (lf 97318121824421) (lf 97318121824421)) (lf 1597507) (lf 69825498701855) (lf 17181941948)))) (node (node (node (node (lf 11275534473) (lf 140203773386943) (lf 11275534473) (lf 11275534473)) (node (lf 58827831894059) (lf 136354743648356) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 140202699612375)) (node (node (lf 118207768879251) (lf 3195173) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849709) (lf 8560262142083443753096) (lf 15503777959)) (node (node (lf 12684861595) (lf 117657945423896) (lf 12684861595) (lf 12684861595)) (lf 34638576115755) (lf 123709085573321) (lf 7584178221)) (node (node (lf 29139809902627) (lf 131953878499386) (lf 29139809902627) (lf 29139809902627)) (lf 11732696719070832476190) (lf 9150593986187708924056) (lf 1153054011731804368))) (node (node (node (lf 1695903) (lf 141303956250817) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 139654620758136) (lf 1417261) (lf 1417261)) (lf 954875284611965122) (lf 6510215200)) (node (node (lf 101715094462613) (lf 3178813) (lf 101715094462613) (lf 101715094462613)) (lf 3959840787) (lf 981897982156300482) (lf 66527500738633)) (node (node (lf 4228112407) (lf 117659019165736) (lf 4228112407) (lf 4228112407)) (lf 35738222026781) (lf 5839151171) (lf 13429788193593710182444)) (node (node (lf 99517413531813) (lf 116561655005256) (lf 99517413531813) (lf 99517413531813)) (lf 35738356162593) (lf 15101288605) (lf 2089191))) (node (node (node (lf 1220629) (lf 3178761) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 12027736550504854511682) (lf 6778806307)) (node (node (lf 7969822186296669536392) (lf 3195211) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101167217803412) (lf 5436465223) (lf 128108608430249)) (node (node (lf 53330676293663) (lf 119858847760436) (lf 53330676293663) (lf 53330676293663)) (lf 95509714816837451367415836) (lf 1761367) (lf 69826438291503)) (node (node (lf 127005338443943) (lf 128657088397396) (lf 127005338443943) (lf 127005338443943)) (lf 106115557171377) (lf 1135030266031079580) (lf 8389615675))) (node (node (node (lf 117108525670547) (lf 3195157) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 468418346611163204) (lf 15571132580)) (node (node (lf 120407194820755) (lf 3342701) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184565) (lf 14966972615) (lf 1925227)) (node (node (lf 864779649745649816) (lf 1867876) (lf 864779649745649816) (lf 864779649745649816)) (lf 139100905971869) (lf 136904298930391) (lf 140203773485231)) (node (node (lf 101716168335497) (lf 126458467762266) (lf 101716168335497) (lf 101716168335497)) (lf 6644342851) (lf 69825364451407) (lf 69827243532351))))) (node (node (node (node (node (lf 141841429446674) (lf 69826371108926) (lf 141841429446674) (lf 141841429446674)) (node (lf 101716705222793) (lf 139652607492186) (lf 101716705222793) (lf 101716705222793)) (lf 3615931174303144902723) (lf 105785658228184424664121374)) (node (node (lf 117110136348821) (lf 3277079) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446959) (lf 128106595147973) (lf 1892455)) (node (node (lf 981886983952629915) (lf 3162491) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184553) (lf 53331750412361) (lf 61030076801099)) (node (node (lf 2617548835) (lf 2064508) (lf 2617548835) (lf 2617548835)) (lf 9298023808193998979228) (lf 123709622493337) (lf 1974385))) (node (node (node (lf 630829) (lf 141304359002305) (lf 630829) (lf 630829)) (node (lf 129204361732267) (lf 136354877866086) (lf 129204361732267) (lf 129204361732267)) (lf 11953940565911115702338) (lf 8265145767599913156766)) (node (node (lf 117658348617879) (lf 3309863) (lf 117658348617879) (lf 117658348617879)) (lf 132503030833321) (lf 12175328513094859710530) (lf 57731273498697)) (node (node (lf 12684861589) (lf 128653061865496) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 132506252353741) (lf 8389484589)) (node (node (lf 55528894308389) (lf 116561118134336) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117023) (lf 549490837693284378) (lf 1153054011328954544))) (node (node (node (lf 1812111379) (lf 9482770506747171569856) (lf 1812111379) (lf 1812111379)) (lf 499757) (lf 1630279) (lf 123710025113761)) (node (node (lf 88520954912905) (lf 3309887) (lf 88520954912905) (lf 88520954912905)) (lf 31339638464533) (lf 5436448837) (lf 62129453998121)) (node (node (lf 12819112095) (lf 128654135607336) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 1744981) (lf 69826572574823)) (node (node (lf 1026915284316102818) (lf 126457259802696) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 292766964886405152) (lf 16980336797) (lf 17249018089))) (node (node (node (lf 29139004497941) (lf 3244301) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 127007486189767) (lf 7181459491)) (node (node (lf 32437673615379) (lf 3342673) (lf 32437673615379) (lf 32437673615379)) (lf 35737953542169) (lf 7449731147) (lf 136904835899561)) (node (node (lf 10625612834976808796184) (lf 131953475846196) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 103916399665325) (lf 47834259308566) (lf 132507192090831)) (node (node (lf 1384489) (lf 119861129461846) (lf 1384489) (lf 1384489)) (lf 141300197695665) (lf 53332690034767) (lf 8255266875)))) (node (node (node (node (lf 13020446866) (lf 17249067199) (lf 13020446866) (lf 13020446866)) (node (lf 6789194545579406164104) (lf 131956428636256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 111063963566275) (lf 140202833862875)) (node (node (lf 954862087519273109) (lf 3277083) (lf 954862087519273109) (lf 954862087519273109)) (lf 62126769446953) (lf 128107668906181) (lf 468430992672604198)) (node (node (lf 1946378261) (lf 92369177608216) (lf 1946378261) (lf 1946378261)) (lf 1116998273120764072) (lf 62128917192781) (lf 15973834922)) (node (node (lf 3422871587) (lf 116560715481146) (lf 3422871587) (lf 3422871587)) (lf 69823350956091) (lf 136904298930329) (lf 508967238012370992))) (node (node (node (lf 1679533) (lf 141304224751857) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 136355146301546) (lf 102816082649251) (lf 102816082649251)) (lf 117111747289283) (lf 9371950412022486253726)) (node (node (lf 18143619768329) (lf 3309867) (lf 18143619768329) (lf 18143619768329)) (lf 1080961229026328744) (lf 120410282221763) (lf 62129454243881)) (node (node (lf 2214846491) (lf 139648178307096) (lf 2214846491) (lf 2214846491)) (lf 104466222637210) (lf 1080987069898670284) (lf 8389533773)) (node (node (lf 10773348927599370608674) (lf 125357211287616) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 1144019871287689390) (lf 14967070923) (lf 811091))) (node (node (node (lf 3422740499) (lf 3187075) (lf 3422740499) (lf 3422740499)) (lf 11879686309) (lf 56630151028807) (lf 17248821457)) (node (node (lf 119307280490633) (lf 3227973) (lf 119307280490633) (lf 119307280490633)) (lf 252230719546621972) (lf 13758980293) (lf 128108608659657)) (node (node (lf 14966579355) (lf 139649252048936) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 46734747664404) (lf 69826572574767)) (node (node (lf 56627600613411) (lf 138551887888456) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744829) (lf 16980385997) (lf 16712016057))) (node (node (node (lf 10182836931263069331474) (lf 3162383) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12819243183) (lf 1035941177416278210) (lf 6778806341)) (node (node (lf 10404368998033204142098) (lf 3318163) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119897) (lf 14027448523) (lf 132506789159081)) (node (node (lf 123705863954589) (lf 1523770) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021021) (lf 122609976533143) (lf 132507192058031)) (node (node (lf 3837174991453258285064) (lf 128657222615126) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 9445602264933595480224) (lf 69825498701911) (lf 8389615677)))) (node (node (node (node (lf 145140366901257) (lf 17114718431) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560118009301034123400) (lf 126459138850916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412128323) (lf 140202833862863)) (node (node (lf 47830836371475) (lf 3277089) (lf 47830836371475) (lf 47830836371475)) (lf 11216124835161333661736) (lf 8560226109437932765320) (lf 15638257831)) (node (node (lf 4093878293) (lf 105563317338136) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 12396716473473078771788) (lf 7584178277)) (node (node (lf 11476983971) (lf 125356808634426) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 9150593986187843240088) (lf 141303419314385))) (node (node (node (lf 647215) (lf 141304224686273) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 138554572243056) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840344261) (lf 6510329888)) (node (node (lf 252219172996677640) (lf 3309873) (lf 252219172996677640) (lf 252219172996677640)) (lf 3557187619) (lf 129206509461699) (lf 66528037642341)) (node (node (lf 2080595991) (lf 105564391079976) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 5704933443) (lf 13429734147099646853164)) (node (node (lf 99517413499043) (lf 136352327729216) (lf 99517413499043) (lf 99517413499043)) (lf 1144019321196232862) (lf 15101288661) (lf 2089209))) (node (node (node (lf 10403094675) (lf 3260675) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 56630687948871) (lf 6913040483)) (node (node (lf 6789122479188201341064) (lf 3227975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 1679557) (lf 132506789404841)) (node (node (lf 8191210140627843104918) (lf 109963242962996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 119311307415701) (lf 69826438324303)) (node (node (lf 1324114368627269666) (lf 123159530176596) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115691323553) (lf 1135030266031145164) (lf 8523849851))) (node (node (node (lf 99516071190675) (lf 3293455) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 1646665) (lf 468429893160960036)) (node (node (lf 120407060603027) (lf 3195245) (lf 120407060603027) (lf 120407060603027)) (lf 66524279021593) (lf 13893198023) (lf 8855486620552901755048)) (node (node (lf 106113677893785) (lf 1753174) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472877) (lf 119311441764553) (lf 131407411994831)) (node (node (lf 101716168335525) (lf 139652339056726) (lf 101716168335525) (lf 101716168335525)) (lf 4765294659) (lf 52232909938767) (lf 2089087)))) (node (node (node (node (lf 13423018121) (lf 1153061708313116862) (lf 13423018121) (lf 13423018121)) (node (lf 58827831861283) (lf 138553766936676) (lf 58827831861283) (lf 58827831861283)) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 118208171548823) (lf 3227941) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783081) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 1286299) (lf 119856968712216) (lf 1286299) (lf 1286299)) (lf 4501284810151336230954) (lf 132505178595529) (lf 8389484645)) (node (node (lf 55528088969251) (lf 136351925076026) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405487) (lf 1794139) (lf 1153054011731804336))) (node (node (node (lf 1695919) (lf 141303956119745) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 139654889193596) (lf 3020251173) (lf 3020251173)) (lf 1026932878649893058) (lf 15101321425)) (node (node (lf 119307280507029) (lf 3277117) (lf 119307280507029) (lf 119307280507029)) (lf 11289668610479358230546) (lf 1053955576194228418) (lf 66527500738601)) (node (node (lf 6375596055) (lf 119858042454056) (lf 6375596055) (lf 6375596055)) (lf 68723839311931) (lf 5839151123) (lf 1957999)) (node (node (lf 125905692598437) (lf 117661166649416) (lf 125905692598437) (lf 125905692598437)) (lf 35738221944865) (lf 14698586317) (lf 2089175))) (node (node (node (lf 29138736029715) (lf 3211529) (lf 29138736029715) (lf 29138736029715)) (lf 3154468903) (lf 113812943986883) (lf 7181492323)) (node (node (lf 7969822190145161576584) (lf 3244363) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366241058964) (lf 6376005711) (lf 136905372803301)) (node (node (lf 35736342732825) (lf 123157382692916) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187765) (lf 52232641470535) (lf 110620845065368920025317422)) (node (node (lf 95668787273890) (lf 131955623329876) (lf 95668787273890) (lf 95668787273890)) (lf 106115557105825) (lf 1135026967093543068) (lf 8523833451))) (node (node (node (lf 117110136283283) (lf 3227925) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715651750) (lf 468414498119122952) (lf 127558718357668)) (node (node (lf 120409073901723) (lf 3162479) (lf 120409073901723) (lf 120409073901723)) (lf 101716973658265) (lf 16040714439) (lf 7449960547)) (node (node (lf 1008894837821505688) (lf 1884262) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 7084401006900703232156) (lf 123709622509721) (lf 9372026984762366017742)) (node (node (lf 97318121808009) (lf 128657491050586) (lf 97318121808009) (lf 97318121808009)) (lf 5033746499) (lf 69825364451359) (lf 69826438225983))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c2c880de98b3092c1964c578e3e277233fc1b50cfd315629287a698a71d444004c518a2a29ae535803897b317a45ec4c4f846a0cb2626c19b0595312e216867a9893070458c4c47828604640bf4c4582ea03fc0ab4c438822141424a4c4185561e7a61fc71913b930ae4ef8c2b13c530f625b840e987714ec4ea4c39908214a43d24c378a4a1e825e0cbc1100130d60188c33886e19ea618c03910de2172617c291185b00e443788b091a724244694c2b8e522762614c72913bd309e40183b1871e25c21d7c3b100760eba612c4510ad1308e5f287f09843180c4024c1f8f5a200a60ec46d09e213fc3d04c1b84ee08e260cc7ad0595305e2ea85d3006117462e785d1006130562f48b9c982700b4017837e98231a943474c0f85ba0b64093808a981b266c19f89b2981711e431a4c098dbe25f2603c98f131a264c602c535152d300e137879e980309bc3d14bff856a25ba5fec3a500812fee32b8659144521be484886e97f3102c25f48ff921223fa443c039013221d4480888697ef0ad41654bf58d462fce20f847c97e31f5c5c14bef846a1c4a5f6c7630f412fae25d870c97d31ecc2a64b95888e2e525f3c7910e192f9608a863697c707043414be18fbe200a5cacb950e192f7e18283e897bb0e241e24bdb8a22059431e4bd98fc220025ebc4110a952f562f48ba497a71144288847c97a31b8452b468183821b443404bcf871e200a5e6c6d10cf521ce4398038979711442b34bc98d9619ea5e3c375170d2f1637087a6978720dc3d14b89801604045c44bc18f5615925dfc7dd068a1fc256ec7dd15b92ef63ec87f097771cfc3d14bb9810a03825dbc74710012ed63a08bb38cbe1a2a5d5c05d17552ca659482ca976301fc16f4baf877618da5d6c30f010a0c525d5c4110ab52ea60d38676974f1cfc4004b938fbe2e4a55dcabb00712e9628886349747069c1654ba18a662db25cfc3370fe12e760b28636973714cc2a54b998a222e5e2f28634972b1cfc3454b938e8620025c8c447092d2e3e35e8aaa971b14cc2a64b8b82b618ea5c4c4bf0b692e1e41187f4970b1d443454b838bde20025c0c7510d192dfe29e884e96fb14dc29c8a6e96f71cfc3d04851921621425bcc16315032a0401c4b778e1213142524b7580ce0b3256fc06b15bd2dce1748b71856a0ce4165486390c600a25b7c53316d529de15c884f909e29da5b6c4510ac52dae035854c96d30d3c3f84b6780d60b325b2c0390ebe21dc477890291b7242446d43838816133c2214381870600ac1c04b63906e2d863fa85d315892d7e16782d105c60cdc1f94b5d8a4e1e9a562c37915892d6e269867a96b3173c3fa85d115892d5e26884bc96ab135c21e4b5389ae110a5a8c9eb0d4627b25a7c7f5169b0ddc5454b4b9692271c360894496931a9c3548938968f05140a883ee9517171c5454b458ee2147c3d24b43860a05ec06f4b418b1a195259fc37505b52cf63b5879c954b1dbc5524b3b85560faa59cc7a7166f09c43ce4b35836a19f2599c1d904292cc636b87a0965f179431b4b2d837619f2595c25300612ca619b87f4964f0a3c0f94b2580720e64591c87512022312590c37b0fe92c7e32f86ab163b11443454ac983822b2257dc4df15f52c6e17c8aea959f0be456748eb921223aa58cc35f05b123c617c82ab07d121e6478885b8072216c43c4b178a2218ea58ac53b0bca169a589c1010b692c46204846e961f1d6c4004b0d8be6201a585c03108761a0a584c747160f195c3454b058cae1a3a581c6570e8e1a8c3464b018bde201257fc27900812bf62f9863b15f713844004af98a521bbc3d34af78e8e200a349c7510d252226484888895eb05541da4af3900a13b44014af1807203bc438888b9216222a577c56309d62002576c74d10012bae15583f095d30dac1974ae78ee214843d14ae583822b8e374867c95c310ec0184adf8a66153a56ec33f0fe12b6e30d84b90b692b661b287f495af0e8c5344ad58bd22012569c36b0fe92b460e0867c959f0aac1f94acd86720c7a565c8330fe92b26371867c958f1dcc0204ac586ee00c2561c4390d092b06216800e957f113c34548a5920a229255ec4570ac613b43454abb90e6235e48288d69573197c3da4ab78a7617dc22b8562956b111c3454ab3904e2ac61ba87f4955f0ad41a282ca955b135c0184aab883e19da554c2df154f0dcc1b88030954b1db40204aa38cb21c22550c22506612a7e1d583a900812a7602e854c952b218c54a4a9b82560cba54cc7ab152f107c2a54a958e5a00a2549c80b0fe92a463118a8f8c420102546c0650a9929b600381a914d92a2e2e2803095130dbc1b68030950f12cc0184a858efa2a0e3bd8040950321c453fc02910a7214c4324a7d84f6010253dc7410d1929e638b8a0c94ef21340034a7589761c4a539c06514e301b4537c00714db00a4426890910c529ae437890911c529a61af832e94cf107c4e14a6588be12d42074a63800e00e4428890b10e12986438803894bf1ca45074a5d88161c3252dc19b0d052966219868294af10e433d4a55810a156a529c9630d56259a527ca4f148929461748970949f291c0e08a4d92e2292e17989329493276c35589de948f0b8c16c8a4592e20ba44a84a439486287451386a31469290e5218a170d56286a521c6a50d6e2892520c11b0061) (q (ReplayFast.packedGroup 6 0x24f44f3895b05da069c29a8d18980f14cc6948d1712ba158c60385649a7724fc50181a705da346268bc2b50a661ed432b87bd0a66289c68b89449a53257c15a8d28800f109400388d09a6f100c26e854d0a96019423c84c71a6d34b66968d3a980f15342d18c070a95350615a87b49a7734144d18d09100934b66828d391a5a20144f24d2d9a723414696880513ed34b669c89791a5a20145104d2d9a5a20144b64c078c6e107c21084190226011469d44db89b61edc6034d338e2e28da603cd051a66263c4d1899712a6264c4c88d090a6a301c2a58b8d0b4e168c23b841900da01942b185651a5604dc3da80ed056e34fe42a888c9a7b04c4026810d01d934ce69c8d3312a134ee2718d2b0f6a0aec42a88df10ce1c8c2534d2b8cae19746954d398fc61fa45034d3392ea34cc4be4d37884a232c469884f0cc6116a69ac395071e344a699c9791a0a34b44bb4d3182ce34be42c88969a5b14d415a87b50a962e342d186570cb6197420f80650ac634ae271845b000e2362693c7b913d9346615a87b5059e2fdc32d865d00da01941a0884f10c63436210854a89b7261426d8d1912de348c68689d91a4327544e989590a760ad43de87b50cae276a686c951056a343429a8d211a4e2824694c7bd1a4a282a693c535056a349c3de8a170f6a198c32f8661171a152c2d18ab70c6a019426384a710aa237a693c2b51a2e1ef44a28d258cae1ed268bc2b505da069c2a5842108321ed45c682cb0cba01b40328d169a4327ac3de87b50cae27b268cc4db1a3a34644ca89930bca264268ccd211a32348e3f489789a43257c68fc95d0bca256a68cc2b51a3134764eb8d1b93aa17944e94d19903e343429a87b51a3228242f289ea9a33195c32c8d190bca282c3ba8a0c9a3327bc3ba89ec9a1b27ec4f385330f6a1ef432b89fc89b7261468c8d091a0a34344ca898f12a6264c4c8853517b22e342d385a30aca201431a806d00ca136a686cd191a1234146864d199a0a28f4510894f134627dc4f28a0712da069c29d87e905da0ad42a587b5084210642a682cb0b4e1974023810f1a2f0d045374d159126059a689c5350c6a18dc57d8869112e059c08685a689b704dc07684db04d2222c5304d119a220bcc17489309a2324dc17689549a1f24cc17689509a1b20144ba8977126625444be89790a660bb415a81a705960c642d34d0b86722402684c7e30fc2264a683c7e319bd34166828d0713f217e44f44d078bd217bc4f34d05942a27dc2f28a069a07089c3884d0189e613f424d4cff867e0f0267eca11146a24ac31b863502c2056c67dc50f0a162a0267cc48b091e1e8267bc08706e60b6a67ac93305ee244a679c98119e31c7c4be4cef85ee004c0f94ced829205fa675c27704f60662674c2350e1d339e27c870c99cb1f743ec899a99c71c644944ce182a6029a5c0c65f1701337e4b78cdd8762201266dc98319b32e4c4c04cd794661c7c5104cc9999228b438f8a1a99ab14043c18629807618b2312c629007a1892669c7dd0fae268a668c42b0929333e0a980a8999b1aec3628a1c999724cc178891299931c643948a18921325f44848950998f1774662c1290ab5330e3ed87dd132532e61578b0984921c3a486cbbf0e522582485c68311df06544774909834e2aba483c5af0e19241616e82db04a6071a480c2b505ca2e8a47bc4bb081d23ce0b282f1078d23be12581c491d320dc56c48dd90722d62464c6a3161123061358cb88053232401440079192001a448c8c9112100e64778038913323bc44c4869920221a242cc90110b1215e48088568cd324143344855920a215244fc905113d2216482888490ff241443f4861920a218215fc90b057d22ee48588f69173242c46e48ab921622aa44ec90b113921f6485887c90eb242443a486d921221b2454c909118121de48488a88fd724343f54875920e1faa334c8f30cd115164748544857f22ec15f486d91720afa01cc877007121a643a8038805321b4014486790ce00a242cc8690051001e42c800690af215c003485590aa001a660c837169d304632b8c10963f1d0458f46938cbe1a4a632c30b18c9316e1858c5a997f1f5c4014c618496318265ec83315b132ee17e8b1898930be46244bf9899e2fe2426c6570cc2198c00381ad109a242444d4cb984920ac265bc16505ce0f0a65ac12b0bc200bc1c34cb38036037a658c4b90e2532be28c8494995b12e43864cab82ee0fca654c50109e61e92653c79f09ea1e9a652c73f0f3d328e25c87770e19328625c8502993f006c0704c9d837e19f264dc11907d932663eb8c850eae21c601c887110cb242c43287270e4a00a264bc22504fd325638684cf0cf5324e0a7832e992314ec4e94c8f845a0cb2437c86f00713236256870c99170d945c34c8989ae1a0a5d9c4511765321e240848307ee109a642c3570fe1320e2fa880480cf019c1ab82cc990331343424c7f832a0cb263ec0fb065d21ae01488ef10d531ee2fc8c798a76158a07dc0fb001d31de32987a698eb19ec208847c98e705241f84c2998522762638c40d0e1931be32b89d898db1c644f14c6b85561bbc3cf4b23964600e2428c851000d31a614888538052214c45948cf920a233a633c8e5119b242c4664c658de216443ea4c6380ae046c0464c61832a072a62fc01b01ad31760cb832c98b7) (ReplayFast.packedGroup 6 0x2d3c6884dc19b56369c17682e5169e26da6dfc41f0a9d36ae5a78daa9b6336c40b3863683d70ad4167806b00ca35a469d8803100a17d42f98dbf1b6621bc530885d112622c4431888b02ce03bc31e83250a1a143c0c68017052a07aa6dfc25d04c6099c0f5832503da03bc364888d10c2005a6dec41f0d82152c3d78aaa9b77097413381ec9b7320142f985f5100634ec0ce82b5151a36e429b854b07fb0ff43da4db990ae2154447887301de098c1924db790de218c21085509b6b34ec40088030bea17cc1ca8db390de21cc4318417151a21526d5c59f1b5617d42f98c270ffe34ec15a87f5066e0c8418f84db151b14e454644178a6e105c2a54dab856a20141cb8395071e34ec31b8db11b56059a6d8c89310de36b657d86349b4f24cc6d382e5169e25c26d3cda7126636b43fa833717ed36b65a78cdd034e066c18b87f50b8e0dfc6d689af1aa219f26d7c747136136b63ff85ef0fea094419b81a70e7e36b46d78d770f7627c26d7c6df0f3d36b63dd89ea9b571fd419b8b669aa326bc6a886df0e8e26d26d4c9b30e8626d26d3cb4f184d36960078da384561c3a6d0c5330ac9367e19c8d9d82ba0f0a69dc2b506862bc603682cc850703a414187e31a7628fa141c0e915e20a0c4c34d9b802607c26ccc4c50e11365e477870e9b27004c2414d538d9619f2141cd3b0b820a0c4f043198eb2354a141c93b05da0c642fa85f315160a0c4d383770fe90a0e15a838f06720a0a6c6c7171469359e0d38bf695e303a44c38af11a7717044f24af18b820c642f787bb13a5136e1318af085070b3419083c1196e0f0c023810d050601c443f887286332d3c6bc89a681d32544074897a8317282c3a38a0e81d3262415a831909b634e44998d8d01d217a42fa85f313aa281469d89fb1b262984439886f1126359c3da8d7316d6152c2a683fd00da019453f8855098e062c31e8b7302cd35ce1768d69856a35ca6b3c9d505da0ad429b853910aa06745b982cf17ee01b4035834102ce29fc31e850d0a1e270450086e11ad103a64ba880101d2281439f8d6713fe1d443e089fc9a770bb43e282b5034e1afc69d8549859e1ebc2a486769b2b36146894d93872a200c39f87591ace27fa6c8c19d03462df26c7c447119136363dd89849b0b14d45b54d6b8a6e14e44274d51935e1b344d84b298a6a25d218cc97b06322542334c54310a90c664c4866909b634e44998d6b0632287c4fd85e916c235e44d743199a160c642f48d5114090c660d382ed056a1afc1658d0b100a0e2418c8b29140a26e46c282ed056a0b2c19b85790aee24b44e78cef05020fbc0ac86369b0b2eac3d785a69653069c1768b289aeb1ce401488fc9ad725f44c38d0b0f7635d25d5c67717560b3a334c97b0cd235ac2f489789ad719a46b584db1a7228f44a78a3f140e25b44ae85e70bd628cc3e08a2b0d6636126c5c6651b1315043da4d8782ce18f26c2c2b50cbe1ed42a185411af61a343aa887310aa087c0ce81909af707440e78a628cd3262426d89871a7235ec34386689b07143431a4669900a2004334838f0ea22d8c4ae89b29af734e46bc8d7a9b030aa460b4d7b9a721f046bd4d7f882219ea6becb5b0a5535ee4d88b630cd135e61c788049aef0a3c1e04d7596c226da6b9c3411ae3068c1654d6f83e607c40c381d69ad71eec26d4d4b851e23ca69ac9791a5b17a44bd495d92ba305a68bca2d0a2227224aec7f504a60934341870f0e2610cc27d8b568cd32014400838f1a95136e26d8669130e19ac6828d3912ba28544fb89e51a2e25b24aecd051a7225744e989e712b627a4074c5350a9a169c402806b01d234d24aecd391a0a35a46b5895f12ba34b45ec89650e7e359a6b5c2b51ade14ec6b587b50ac6200439f86891ace282c50686cb1726283a6b7c9d50a661ed42b188010e7e1a246b389fd13fe1b2c5c98a009ad714ec15a880510020e5c1ca838f0e7e359c6b586cb1ade27745c989de9ad714ec6b58d6f96d6344a6b3c70d0fea13446b34d6d8e0a168a6b5c9d513b6277429d8ab89ad31fd433d84d71acf04ac2ec4d658f7225fa6b1c19b0cf9358614782e50781357e18487d49abb10e4372867a9a97352c3a38b611369352e5b089b08e0f1b7c33e466989b619ac6828d390e0e2814509896b13ea253451f853b056a19a43da47079a721c1c4b6895f1a96256a696cbd90e861d444b386cb12c51c1e4c48977126634143838d2c9ab71b3c33d4d598e3a218a6abc433081d355629587a69a9b2984690c71d14fd1c1e69c866b12f220141c78d4d0cd320141c78395072e20043d785630aca100c34484eb1a4221cc0ce87070cd134b615a8d390f6a301e29d897889b7136c4be470790aa1c1c60344db8c4a0c5c69684da9aa729843908a7e9aa32d844d54d4f872e0e545404d4d96c226b2696cd0512ee25ec69689509a972d844aa8d49871e2c026a1c0eb14dd34b64998d391a5a350c6a3cb01147d350e4028d0b1a85220e42888830131351643f88669a4304f41ca880109d621a444b85a70c6e03946904d2d930e342c6968d4396c226ea696cb610761348618c816705d62fda603c04d0b59136e26d83891a5a25bc6908c069a5327ac2f289fa9a4325dc4bd8d198bca25e2603cd230f6e301c4ec8a0912c227ac68bc2b50a661ed42b18d370c69301e6908c0713e6))) (q (ReplayFast.packedGroup 6 0x2f2274dc5fd10013a4e2fc89ea9acf098c7168e9b130a3a4c4c382ed066e359c1c78ea11cda26ba750c2b505da0cdc1c787e3062e173c2dd812b158a26ac1bf8535049a094c75089b30d061c4c38784fb16af102c5ab4ea18f6a0b2c32f819b1aa626c274fc2a907dd3a7629a85a69d3725d47168e998b96261a74bc2a90f453a4e74989869d2b0a540f64e93906a1fd211fc31f031208fc1114e918d6e250a747c06510a93a2e3f18e8a9d1b1c645174e8b863e1c0c4014263977e098a744c88900993a1e07580e500e1098e13189329d0b0b9c5b34e838a6624ea740c487081210fa73fc71713dd38660358dbe90f321e4302426384c6386273dc40d09ee11b2131c2631c5a39ec4c34e7d9cea260273dc83f16b139e638b89809cef20045c987471445098e13189329cd3238c2894e658c2a184c02042639cd239941314e758e2e25f2739cb4f12f139c63f183951cdf1d3c4014e6d86ee1742735c1f303de096414a4e69930e23747164e678a26398e01488e69ad305d41f7426399ba398c73287e3056a28d44da838f067235a45b982cd06420c7c5798803033a04ec023810f04c600e44348a6110a222bc44782231b1603ba732c2ed05ca26da731c3b112e20ce46bb4e6180d6153a72fc4511cbb1a2c3d785629cb71cc472cce551caf1cbc4314e5586921fc2729cc231b06218a728c25d04ce07c2727c1f103de090414a4e4d85e205941e24e4b8cc6073c3464e0b8d9e382c3874e498816133c21f4e478e5a29fa716ce2d12a139163678a569c871ca45104e418cca1cda71fc45108f938f643088669c7705940384e398c6a04d431e4c8999121a0c33e87910dc2297421e4e378a6a152a71ac61b008138ce2248e229c63058c31b4e2f84b607c2716c0e9131138ae3948a089c5319f434186e50879389e1758b6681d32efc0744e258872156a711c53d0ac5388639489229c3b1ca44e241eb8e52285a074c93303d603a470e89869c3f14cc2b14e178026385a70ec833105e386270dc40308b538664c18971071e358266ec7e319b9385e6c98481082611726b0c3391ac138562f48cde984f1f8c6134e13849a1c3a0f5cbbf03d538463418e0d91de1c4a705c8ef0cf9381e0368b8c9c0b21ac47d873a9a5f18dc31a813102ce143c6974df9871e32da0f5c1eb12f5365607285a683d726140f5898695f7004c23f41eb83d624ca1a1c16710d2225a0f5c7e303d620140748d9515f60bb41a14dd9893e1c326cac0e91b2a0bb45ba8d730fc620141ca83971bb1369e08d8057011136563f18afb1009344e2f48cfd8b8225e2449c971106e260a0f5c89303d52bee4c188370761224e2f4897909b717044c341eb83d625ea141c2b5059a0c8418f80650276136a0f5c7e301d2224c0f58805072e0e541c78283127e365449d42838fc620141c78395072e33f43f18805071e0a0c4f189e1134e0bb441b89df068735cc3f18805072a0e5c400874d10d2225c1c782b51b4e37e41a182cc85071f8c402838f072a0e5c1418d13140507ae2f485f50be624fc50289d514062bec6b98e0503d60e541c788691356225c41b8167140233ec31e4db98e7e381a6d3c1671b0f33ec31d489381d2224c4c2893312ea383414148939266224c4ba859f130a2bee2f985f51c160e546dc489392ea167c4c28e05112607ae17687e31b4e07aa449c2ed0be617d43f18395071e0ec44c3883710de2bec4c188930a1e361a706c7e3100a0e3c1ca839719fb0bac67e89e313c2269c6b9883713be2dd46ec4cfd85d61f8c402838f072a0e5c7068a3b136e20dc6b480ab19f9383e0ce82ce9c1b1f8c6d68e0a96eb0ad41a18b749b7301ac17587e3056a36e41674e0b80d60bac15a8d73059e067420b4e09839a1a42703c21b0e1d0a0e3f18805071e0e541cb8e051b6107ae17687e3050607aa702c2ed1a75380e1cb839514c103a607489509c0320141ca83970fe218d46d6834709922a026ffc4cd0a5537f60b283c29bf71a8433e4df99b5a18dc68ac86f0226345209bc12501c1013609b804d01dd37de09e8133016937d60a085ed14c137ce32b86a90ced35166a28070813315a42b18051013137c6022853f0ac937be53f8dad14c137b615487a69bd7141c31d4de9896614aa57dc38f072a0e5c57d4de797ee35a46f2c19d14dd378e29f804d0ac92bee6b48a7f14c217cc57d4de1911e03ba57dc89514c22bec0b3863a9bbf04cc31b40e9977e03a2577c60115dd377627585629bb718045874dad8be636b2074c0e912a1376667d86349baf259c3a389629bab25943a189669ba701a405b4dd18a0a18d2031c86f14c237142a6854b08421064431806310a1105e4378a61082e37142a6441780d20184431841710a1373e45c8a609b9b197432d88509b9717bc6d040e981d225ea6e4c7511419371e5078743141903a607489869b8b14dc29c88509b6b065c11b4da79b722dca141cd691a761f8c0ce8db91b6a0e5c1ca87ff1b6103a614180e91b4e1f8c3f38a33129e371451e8b4f13760b945a789bb06720ad418b8dc71b92342c5104dc98fea1b9433e82531515371e5a78547174628843fa8c13151609341298a75087a1a0a6e2c7e3129e1eac5a789bb1a162dcc5108dc3833637065eb86829b4f369c4c44cb7867232da6d5c53313ed07a60f4868e9b4f369c6d58dc11296) (q (ReplayFast.packedGroup 6 0x36d61398db49efb06547be40a380b2028a825ca230e322892824c4110925411e24c84f1093941163948a24a0871ca44c14d339a6628c2820c7750e1d36366c68a2ea07f01e402d503d93c628fc6e589f4a077071434150399e7e1fc281bc05d05b540d66bf8b9aa06700240dd8c0ea063113c5304b7982ba2de2817c7f10c6e091c816cf330a0d40ae2f4863480bf017c1674ffb9cde3fea814c7251501409e1749025869e30645b4502391de0cb2810c5ef17252bb62f98aeca03f160424e501d8be62c3a80dc08520330bfc16e50178382405617c82d8917f06540e3435d917e0d7255acab50929114e229868aa02701741705011810a0b7a807c0090119403617f8589010a327a805c3c3078e096c14950098eba32fc1328ffe86b7132c1ad408980160222803c165162d40167658ec50935400e1218247078d4006264863c9bd717cc6f54fff8cae1a327fec219042e064c0e54ffb8e9e1e3a5dcc58717713fe629d8ff78bf22db27fac8051fe704f42b24ff186a61fc27f7c41b0a950a36143828c9fdb19ec34182030df537666ec85a29fd73b942124fe991de38a27f3cf9d07853f9604a86030ac937762768ddc964f06ec16f42f18d8e004c1788b269fc735fc2a54fe181160b7a7efc35107813f763a18bce9fb70a3c1e34e479c8e29827ecc15b0c6d3f5e12183c09fab04041994fd383ca083a380c5a30e0220027e8c1131cc7398c28a4fcf83ca084a707c2b71c1d3f3606f80e100aa02a27e5c6771f931ec41674fc789363b1424e4c7198e211d27e2c039114e07527e1c4310e1a13fc2074fc1867e25ba7dfc36b06593ef60948b550016022a7ddc2d91f730d9c1b480309f6f17bc400856309d6116a7dac2330efa1c3a7d9c233065a09f43874fb181fe0102737c25b1cdd3b4e197833502560934018453d9cba158c2b4875b0f5e14f429f8ed29f5f0c04181801c9f5b007424b4fab8e5225f2334c5410cd13ea63f085e917b2152c210841f1d3a20146d68635027209a46284fa78ba23e961b687f49f4714d43da416d82da00c2283cd830c6a18dc283811515013e864c0871913053e7e41b82ab0f4d3e764018af31e6609745304f9b85d22da41a78a8d0f5a1f6460c8f3f15e209145368f9989963e5e01488fd0e6d3e562878f6e9f27123c5aa4f918fd21ed2146c28d1501388e1fb8e229f1f04ac08f83309da33b445c64f8d8fc217e44004f8b8b1203627c4c83316c13e1e12882b09bfb0bd46fe4f85847609527c1cb871f030dec60b4f7f825217642ac855509293df612582369ef704841f74f79824a05fa7bbc11f02093dd61ba8f049d6b137c75a4f7385b60b7c18081c69ee3180c1c988069edf17bc31a4a6d884210645364f6d8ec61a7a7b5cabd08aa12a42034f658cae29bc7b18f649ed30df43fa4f678ace13a42b24f659af629840f6824314fd3d8e0e88dbb0d1929be0d2819f14dd3d860d082b7059d3d7e778824710c53d7603586c09eb71bb43ea4f598ef23b9a795c0131b263cac23f4f4b8bf22e4a360c6c11e953d5e1a581a905a53d562288b238a7617942b1439d96460e727a9c0950bf636827a8c6a908a2107c57d4f3d80263cf27a7c5ff10093d361f683e90f32210a7a5c1a71e1a1ec45554f498ea22f827a3c4150cb619da7a2c505092d3d0e290879c9e831cfc3874f3f8f56152a79ec44b08fd3cee1c98a809e731f842fc88049e6f14ec2f285649e6b14043864f33826604d44024f3185721ed2796c2651e593cbe0c7818705953cb612c83c09e57137428b4f298c7a137c28a478d8f1a0f1a793c36b05bd3c963ec8ab89e471f6c3f84f21851e3c7e288878e9ae30d2c6b8424186960b2c12083c09e3b0d340b183c29e3715e42ad4e3d9c7a005278cc4e90d153c5e13e83b49e2b08cc1d483349bcb068c6f24af1869a2bc2300c601089a158a789c74317c13c461a78b669e1f20f437587d49e1b069c1674f0b9b8a2982784c75710dd3c1e02380ec9e0b20dc3fa4f038bd21f8440285a70712038c197435b86b622fe42c88be967720dc59d43c985ba0f2416f4f018be2377a77fc859117e0d6272dc7dd1cb53bf60358eba9df70d7c1964d9f871a367a77cc7e3072e320a77bc5350a992c363a68b0c9deb0f1408a83c09de73bc41e1811317193bc608b8b8c9ddf06846e24eed8c022bb2775c1a906960b2a774c7e119bd3b9e119870e979f1f8c5e74ee58f6a19bc2a54ee3859e19d42a84ee182c218f276fc7d716d13b760bd83f0829f05540a78330835735ac44d81aa9db7196c32e884e9db300f42374ed788a22ed276ac0e101ba05140c04ed38d1e02546bd4ed1951a06a40d0806d1d9f108420c8a6e9a0f17bc6834ecd810a0b6a765c6eb09393b2622a845714c50df61bd837d00612ab63fa837b06fa2ab2595c7f50cfa04ac5954ec78a52126a762c40908e932961408ca49d870cbc19a824d070d097e197824d0669088612f818d04413b0614786c50f1d29b60d08a6c9d7f197415b87b49d7b29fc75b4ebb868a0b3275cc2fb1631028e0a580a29d6f13a475ac14114c13ace02f82b905993ac62ad812b15c13abe374801b093129ee32f8a7a9d5b1b845614eab8bfa2c3a754c53d10a13a9e1548d678b9a17240184b59977e098c7168d6716b2261a752c7a71d47093c33e4b59876220ec5ac4ea18876) (ReplayFast.packedGroup 6 0x1f5c3ef8a30a39b0f541e887a2a3970bec76651c9945e287438f8a3aa38f19dc50e51c597f6200c33b91c394321d4450b51c199ae28fa8dfc677143d46f64028cd6a3771c7c50e51b9855a211c3d150d9975e43628dbc03f007a0b7c0458eb9076946d6664904f939e413c51b51b386020b628d8ca3f13ea17bc509519ba33627aa8d7ca0b0bde27b28d6ca3913e217bc50751ab88a227ba827c9f51462413c51451a993e246a42b14ce399c6249a8d4ca2508a2272a8d3c71714452fee5fd8a190cbe285a8d2c1e30331467e8cf89f6a3471f5c3ec8a32a3430a9437d4e8d9d1a28d28cfcb9b13c946761528254a33717bc504519985b20b7c17f808aa32f196433b519593b2277438b89de9cff27ac73f89f0a327258c4ad896912ce259458f8956a3233e844c350a9a152259a699ccc91a6542b68568964a31f134c21e518d8c3e01028c5c031231312cc38651879f7242da02cc14b00b202a28c2c8412155460e3528ffe82b7070417c82e0827f056c31b813f016946060e887550d193a560e78e94a2ff0aac36b8216a2fb107c3908a7195562a342a88a710a9545ee3d1879d04d6092437182aca2f310a424b9177899a103a890c031154e44828bac1b3210945ce1158712a2e3135c5534b418a522d028b7c65f12fd45b615e87b4a2d73eac4c3516983821b4433e5167a2b2021426b8c1706fa45960de82e0a2c7027c0204e3d82c6059471e51618e2e260a843d0870789457e4c1915d8e52261a6a1c719130d03960728d42a2b71c644c04d7785e635da8acc0851e35455e38f8986a2ab0e0c24b51538e3e26028a8ccf3130d453e4cd87191339453644480eca29710cc33d4c5793c6315c4ec5149853e083a8a3ccb71249451638c89f4a28727c487e89eaa2830d3c1e1513fa27e28e26e9c84f082601ca0afc15f1ba544fe5198717144144f63bc8777008144ee38f89aea2731c7c50b51378ed620ac40f513589764332899c33f13510cf619e8cfaa2631b144a242b1842e085412782b0981f303c045802b038d02ce17b8013016544be17b801303dd44b612782aea257444c4fa512989e211b2889d11313dd449e0e18682a24b11942b9512385421e82784c7591e11159e2998566a243020416d4baf8bde1f5c3f88baf1601447e3cc8254a23b0db4647511b9226446617a8970a22f1f9c3f28992a22b3e043fa51138e3227c2726c28f1c9944460d982d8a21b1c7c4f54e598fd239c48868e59221f1d3474d4e59872e1cc43f48e58a21b39c439887e9100a2bcc2ff8e5990de3962885c771008144261188040a20f197c6a05105871e0c7a881c75915014406199814d020943fe1b18361006143f639489f4a1f7208c87cc7f506da305a5d6c2d9175a0b7a87bc71f13dd43d641a8fa6a1e7200c5798b649faf091c7eb50f1820a00c40a6836d04520cb2877c501008143b63b38769008143ae3b380409987167c66187f0928743ac4a186b3142d43ae35286bf128943a650f86bf1299439e1238efe9eef0ccc196814d1eed439629987b4a1c70b2c1678677022e132c43350e18352091c16550df8b8616fc01850dd85ba06cc0074eb384a6072a173c2e71d6514b632a84d50a59436e04082fb05b543662f7853317e21f5c642863716d636b44028f3304d20d0a86bc6351c62398a86acca30081434e1b68a8aa1a3047c8334c9382aa324a867d0cf147e1f6c50350cf8fae1f8450250cd8e261c3413b82369a47348c3fa836b12dd432e40c870c9a473da469150c984ea08da7b4c5c51ed1431e09482daa18b20cc5a750c398662caa860c5ef176d3d6e183883d1eb542fe27b840d097942f600684b7047142ee25990b98b7a00c27d4cbd90a6a1d1c7d450678296419a5f9c6bd17e542de07c8332a16b08b43875083a106259a859c75112c934de3778d36a107420c4b050b182aa41f2857c841188142968528966a15b1c5c4b050ab82f61952854c71912c9429e00d85969e0f16ac2d1813b1e0d429638b8964a147086c12a50a1853a1e8a84fc3a717f9427615483f281430284007509b82a2016a802d005040f081c00e50998616327a84bc79d212b13bc6ff50938136003a848c1750081423e7168952a11b1e7c845c2490559422632387a280a7014c076508782ba33ea842c1db0429420e394896aa10313f457f507f84a60cb283ec60d008141ee40288010b4609a42738b64a0f31bac294858b1e1e0c24183801d1d96126c2048b52a0ef1c7c4b250758e5226ba839c997034e24d2484c909126541c60a883aca0df16d408f8102a0db00ac2f0506b933a41a63948996a0cf016408150658d4e1a8c4e54a718a6e0684538506389aa1782830c4ef099a14ba82fc3830b6a047c26b85e0a0bb049c1c3505b84ea1c3a82cc47520af126424d84d3088541562088498a0a71ca44f85051a08625f27e1c01b043134de00d82169a6734cc50f4b678f5e34da5acc2c116b11e061dc8d068eff0bbc5b342638fee098a074c2c101d1176e3bf803f0f01175e2eb802d0bb537be3eb8dee96b3079c5ac4ebb856a3aea131c2c104c503a63fb80e8895712ac7e14efd856a3bf2788c7e31af135c61738f1085cb0b946b84d958fba3952695c7e91b2910162028d2a9b171f946c54ce78a02339a677c6c919dd2e1632f8b84a09f1ab476b4eab8fc23aaa826c7b71311)))) (q (q (ReplayFast.packedGroup 6 0x4a741e483aea53b48b4716899b1332268c3a88802a3f724ac8fd87bf0f7a17041d9843924fd4856553815aa3f70ecc49592130b8248b486f85c30b6e19e48fd92350f3600fc27785b50206002411d8255066e481e3f88986a3f7437c8fd83a5252648528fdd213075a09f4137880f0f4524ae1d9867909ae0e242088b551f2638a42488487091a1b3c37486e1125647ec2dd85c723fe481c5a78ac507aa4a4616c928f9c5a49664c791df0a95481e9178849155a483c92c51fb89ae0ebc90381290bc20f4c8fd9277954e0b621e9c3d307aa1952903c3af079247ee93b8988a3d3263c4f2826312b124ae26b8e2923d22a2c2dd85c7250624ac90983ad23f600fc9035283904e2d3a495d213071210440c083ad007e09d41378bf904aa16d419b837d01c6419c4a880d917fe483449587ab0641491e2a589df13ae24ec48d8e4d134d47a63df92470b7a4a0c8f450ab905a42aa941d21323f616d45fc803f075a20b432a817b07a60f3416c808ea3d3135c3df92470b7a00c4909922d0822261c94183ad105a19541e983cd05c247a43f85283a45a09d41378b9f04a9491e91684d708221784094812b130e1fc416f91e992ee2e6c4a88345131d30fe8f391e9187d47d619f89a687670ecc8fa85af250605541db8155151d47d68fa83b3251e4a442ac842b253a4a9c86f9247007a00ec0a8814d253e368c34a8782a55341ac4d04cb1845632c402052a78dd61b543e152a59c5a25ba94ec3b3251e4a442158559091a135c74092a5074e0e94541929ca54b437c950c819254137f695289a1142626e451d896b125a0ce46fe52a5a54a26544c58915133e254c1a78dfca54b1f743f892a3868a0cfc4aa52a19b46432c82d85b320e24a7e02d800ea53b3284020529b8fba25ba94cc99715ba26ba947c4d7251d47d63df83b323ea05542d79283076d47d61d984d71d0247d4247857302a2491e82d83b6a3eb135c2228e490b86154c8ed4815954e0b6a1d9d1f50bc620541d985c1248d300613e8c00a3eb20548fa9213076d4a3e724928f087d38ae7158a12a3eb00fc5fc928f23e94a5e41e8e96a3eb0ecc2db803f246a135c40a90df0b82104421f827504fa0ebc94b91f517f54a5e3508d331d2e25f41e79225223d47fe8ed857317f205448ff51db8ae6419c2da4815876617042db91db0c4248d440a51dba3b64a56005840b2519476e1d9921321be170426b843f091a476c90a83ad1a664a4e41587711d2d48e63f88a13137237f449652158082484e01e814d240f2fe42da51db876612342e0827d04de203c91c43b389ae10441c1922916a6002c94391db0b6a206c0aa85e31516481c02083b30a02484c1548bc2a40f16ec54586a10bc6055401f862d0f8209bc13a8389075e2b1412a819b242a481a91dcb9b13b1476e5a9922907060e24916923b23b64a461c18b53251f002c946d2870b694a2e679928993c62e6c4fa523b80164a1c2da881582aa205440e862124754a1e08f814d02054a167dc82de9caf21bc72b4ce782aa339c020528384fa1c32940c101001d49fe7d0904ea4fb28cc4e88a3914562c7c4fb52698e8649a293dc5e3241549e65538bb0a4c327244a38a2313de49844934e8b9e92266415a83451d1549de4a8927584c625ba939d255147d49c69388cdb147d49c64029254a4df14c42814dd59baa25b2936c4cf081610f2935ca3f14522bdc51b526990064952933c9a1147e098c4b552659322098c4ad526393a227dc5d08a2a996f32dc496526188a22bea92fc9b324bb1c644da525b856a0ce4190525993ca268c51989f7145625b415a865f21c9495e71689a2a4ab28cc929c7191471494619c877ea49f26cc7a489b0a49b18b4007850109e610ac21780310f721f1c74b91b4a497211c3d186f2a49341cc4a950b3a166258a923d22d07124762922c055001d490e03f800ea48344e4511523f881211b291eca310ea228a291dc04104de48e63d18d32a46f0bfc16d5235891a134c2955233839209528eec8050f561f7c4e491dd144529465288984a42748bc1c49212a46305541db522fa45e1f8c3ef899aa45f268c3f38a32a3f7015c8fd522d99ca26843f38a30a4573a3451d51fda38238b48fe8952a45312342698444a44f19dc4be5225833619da220c4870812110290cc6792431488e4d7834f12c148860db8254a43f0e248dec9872346178c8de521d8dde34ca90dc71f1445486613c9217845e066290acbfb0cee470c4035213900a44fa903ca21232e28ca8d3d1a71449468e8d19206a423334c3f189a0a41f201440191ad0e8e46ba495d20f13c23984495520f97fe3444166891300d625d2906c99f131e1dfc48a505b84fa416a904d209241720144c45205a40a2882904ccd3240f473c51f52058e5228e2901c8410f45471633b91c51441480601e91ff807e0eda8fec0e91342265c38f899aa3f7046c08151f98d421b9c716898d134626444cc91d3133547de71689a0a3eb1b5469951f393ba31b44ef51f181ba037c090808ca3df197c34651ed933a26d44b38a0f196e24a28f5c97523d314cc4bb51e793be14cc4f851e593ba197c4ed51e38e3228328f0c9df12ce2b7c49451df932214cc4c751dd96da27ba8edc5e323b320148e051d797f647428eaca1913d6285c4e291d388a22e128e8c6770e3e25940d38946a39f) (q (ReplayFast.packedGroup 6 0x46f48ec85b50a060cac2828255033607248e592c7232e466a963c9471392364c49351c7908e3e941da51bf8d420ea41d1849100821e6c27987bd0b6a1be45fd832b065209540cd81bd238e43ae8df8677135e409c4b04cb18792102c1d98cb1151643ac960c22d0e2543ae65883b31516135c22286d524520f24204840b0822484c660836d09221a841da827504de09540cd8bfb244d32c626b84450daa0ecc1e4840b081248a4248848f08221a84658905f0b6a16f4195803114ea43aa912d11f04aa30043ca921f8a060102875c329065643ac8c292c90f8543ae3e18bfb258225f4137922504a932c61d983c908161024914849102aa487c82d90eb14b912461d483ab008218843b8850287930ecc26b83890792170486f849119623b6496386d1255a49ae8d18fa124d54b1e1e4849109ae32c476c83b3087e1b742e090df24734ab469950d58fae261a76cc6e30dde10fa658c3c90b8216dc24883b3071232c476c839f074248e421c86fb0f8243548d19273241246b44018743243327bc2f78a0c9db332c424883c921be16dc1d984d7247210e437d87c11db248641da921382aa484a90cc03f007648643168b89001d48e61d983c921be170465886f51a663b6611686950e1d32c61e485c10b6e124486f823d0ab20ecc26b8389196219e436592851db20d841548255045a468c4c49233930e200c4028af30fe242cc1ab89811e92440c2fa8a0aa2071c948814ed98792170465886cb087216dc2488f93108e3e943e192c11db20ed27d2c03f246a3002658c3c90b82437c2ac83b309ae1044350843f0daa4b1c1cf83a106c20aa491c89871f4a08b46589232a593028c2b952c789ae10fc36a848d1d0212441e485c10b6e3e4c4238c010f864b061da815102aa15ca91cd285049606dc9614491879217042db83b309ae0ea41d58491087248e436886e30a621efc23892c524fd48e61e48491087248e43de86faa4730f241d990df256e0ecc7c983c90756124421c80210b6e0e8c2e181810ab2135c33c9285061e03843df85c121be48e451789b712d228ec1a78bbca4731b2c20886a124c2261c1d983a90d96078c33c83a307121f6491c83372582206c91a879b09de491c12a52c18746203c40c917b03324b0a248c3c90b6e0ecc1d185c3075606041d490df0b82156426b84111d0210fc248848d0f7e4b24129824b258e1bbc96082db06660c5402c8f8aa5930eac1d4928525824b1e69992c580823286310877b19414b0e9408332a5831a8436a86ef130e3e94116876525574aac38852b7845a4ad63b2870e9f4b475c4be43c99f260ecc5a98b55090e1b3c37083c91f494ab682d822d0e1e1c4c25c8782a53b01ac4894fa588223e92918cbef001d3e967d2905b257248c425c8713248f0cac2da5231a0b61f0c2b991fb82a201027d2c38923f6152c3d589891d1b200c673c981187f1d444bf481d9f4a2a2a1e4cb5316aa1b84374848d092219e47c983b309ae1efc1e4881d0b7a00c411688190e1d20761d483a30566207461f8a8b21a608b412a4c3f87560ea42f080f925590f2626b83c90c1e16ec1d18389187e203c32a8159130e3a3468790a92282497a61fc3a31f723eec16f8315101e032432a492b8452003a1e4c3a30756135c1c48411079224ac545836d101e1fd2495c30f0bc224ac0928fcc9257261c61f92468793135c8fc85e1101e2ab21d9c4d7076619e4495905b253a339c91886e71c5216dc2ac83af07924a92673cce7251948c694e892b20b64ad42db9231256d4ad67c9929d12560ecc82d8b55090e1b3c37092b925694afe5cd9265a4ca27da95cc5af0e1a14043c14f938aa63e4a95bd29d12560ecc82d867907124adc21c85590aa617041d79201076e05441e492a50da21b8c237857325724af44d089a319a6483a95ecbbf130d4aee5f88990a57325b4908920ea56f2d547c984870d9e4ad61db8151254315cc3e1529d925620743db929c903b16bc40e870ca53b24ac20887bf253a16dc2dd92a1074e4ace4c392b1a4b247fc957cadd134d4a8682d92b107594a76495928d0766416c94e84390ab2154c2e090df25421ef49578dfd2563432c25c909e9bfb0e241d690711bfa051c06c820d01b54abe495905b07121bec01087650e1a1c3c25c8249246a1e8c4158dfd061e41c406e52a192564a3494e90df0ab20ecc21c84d70f7a4abc37d921525414abe1d9892b0cf21d9438792a7849a0b7a94ec7bf12560ecc33c84d716aa1ba4370929d20b6135c95383a72506178408f92ad8b6a4aae25c8040a54f0e2420891ff131e24ec4ef89a71ac2256294ec80f23f23da42f0528d801612ec9464e27929e25b4713892ea52b26f44eb8ba513bd49f630686410c7e30040205209900a274450a8ba5147147fe5cd8976a29f47fc8a7492b925605541d9867909ae206c9048a8b075e0edc5a78ac507b209d412a52098bc60e2490452698c1647e42f0492ba52a24aa8fdc9dd23f627928ffcbbf215147ee7a489daa3f304a409582de92570ecc33c892b0b6e10e42e185590aa647ec94e92690d9a0ebc90083c908de47fc8fc52698b8216dc91685530b8610e41c492692456480423791ff241e49f2934c5c10b6e48b42ac867907121b441d783c91c5a266c4d0899d24d2268a94ed1fb125617042ac83b30b6e19e41c486e30d96) (ReplayFast.packedGroup 6 0xa6c12a4f3589723cd298bc9950bde26426d7cdaf13691e064d08a1313721e0451f5301a60226128d5ca231392345c8d5847c97a726344ca8bd313314c564ab895f17a6258a989c01f0622083a988c9951416257c50691078fce441a987cc9b13054c36121878ea6170c8c190826104454c265df8990a60f28dc5098a2913ea2f4c4e7530592b62e6c4ac5303869e262a980c973130625fc4c08b1f12ed4bee3b2881e993725cc4bd89770a224bea08ec11d19354bfe18780d6a5fb25cc5b6897ea5f725cc71f897ea5f3276c4e98b6d13794bde4f18da113e93dee0938f7aa5eb442497992e300614bce07b800ea5e30fac1f78305188d48369068952921346fc48452ef862a24128b0c97d22c22602976c2f905b94bae38682770e254ba61778912a5cf25fc3a38982a5cb484440052e3a59a0102970c5af00824b7e3be8d029213242496ed16b13054b6e884800ea5b326846138a3e9f173e2c06e830503014b5e01d8782a5ab261c969c7f10fba41aa834c98725a2243483452d1933a2efc4b352cd8efa089c387527d837a0b6293cc2db04060b7a935ca5f141141f6308907c921346fc4844cdd99ba25ba8b9c9770bde25ea484d26b04161044484917309ae3e4c5a990df1f4a3a0421f8ed905521b5493e8aa7259a49e43c883ef168e05249505279a4fa368c0079279259f092c38752cd89ae2a9c5a990df05523e94935820b259a1e441f783eb05f63de2966c4d716a6437c2ac92cd09724b2438752cd9a061c447be8aa8a5570d144a85109a2121c3a8b9c90924d6104426b8b530ab2437c7d2843f1db2123436a92ab00764b348b985b30e1649f4967800f00b6241404d8314a59f06dc8d25173a2e6003c07e85b502a6016a966c847258f2c243d152ab908e43b43d18249053a4aaa079c0f301fa4b1a965c61f0f852e0e4dd89a9135a48445c1527d9c5a49f2964c22700814b1e6d28030a58b392437c87630e1924264c3926b09ae1ef43b28b5321be3b642ac84110e1e092c12682df1212261293fc2a300812426687890924fb265c49a92491be6266203ec07d001d49ee4fa8a2916da273a5ffcbff12a149c64f78a0d23b22c02935d1bf22a1493666f8988a44b1d4438f8a2894a329444a85213932e0e3c4d7520989ae10fa3c0c78113e947864d0838f137147664cd838f136547160d3896aa37f17045a9503985461e8a7d2c5b716a538d64ec8b9b13d5124681c89dc879333cc50f89cf145228ec4fa845118210ece94c87f10e3e3032105c38909ae0ecc10583c9081643bc90984910cf21b7c36687b71c6a3e941da8cbd24d546de40191a1a3421d1c3a18a22a34328943a88a2c9f4b471c19b836d2346481a71ac389151600c48d180f90b6a49cc2f1880489230ecc1e490ef0922170469983b304160f2424890df0ab216dc8779213001a1bb43db8fa5076a0d8471a81c923270bf416d4e358922437c1d9820b079243bc909840b08121edc2db8fa5076a1eec2e085c3001a002c9268e349f4b1f1c7d2449187660f24877820b09ae11143758491151e34ca658c60d0a052a3e1b687c70fe912465458d328793082c1d984d706520f2424886790d9a38a486f87b7255912461e484d704160ca41d98e81088610fc86f848d0db2124495646959626003a248c3a907564b121e4c4d704160ca41e486790d9a1b9471485c10f7649fa1e4c4d704160ca48df844286531b7c375843e84170ecc26b838908220f24205840921de484c6588679085a10cc1058a8b0b760db43fa91c700820ca4298849110920f6412a832b0b6a178c30d92090f56152c8cf87df13b9124654788130a050ca61e483b321de484c658867904162a2c1b691c719822e1c1da420b879232c4219842d0cf20ecc87792130812102c26b8411092247142de80310416468c8c987c3001602a42de803107121a8436880210652471c02083b50c1a1a542da85050c960cac12a91b707a247c48d046958c1a1a5428151c784ea09bc12a432987120ca42da85e3100a467a8d0d19f10064b1c3a191e113e1464e30585b506560ca412a826f0f8246841da420b8b7a002c1d483a3151e01042da832b065209543de82b3041620643df91990a0602a48c9808d0c96194406c904f238e1eac3ec89dd16d6249a8e3cb6924bd47161c485e101f216d42f18a8f234649c2248ccb10cf20ecc1e490ef2426102420584d7092216f4018927d1c6b16d4195832904aa1e6c91244919962135c1d983c9081610248779213086612448d183890bc203e493d85b489230ea4248804109e614842da811f0bc132c61d983c921de32c471a91bf8b8234ca877c40b0e26416c52e832b0b6a05548774e35a45232c41e4840908160ecc20892131c6a2a2c1b691bf238a176c8ca91c7073e010430d8502a38f2a2c1b691bd8b7646f28e2c3a90082188428188130fe946fe3e09195a32a2e6c73f51bd90921fd271accb11a652a3e1d48a8e99630f2420583b31962437c96083c9196210ac86f85c10812102c1d984110d42484c8df91bd0df20a9c8e387c321be0d841cf83890b822fec8d18e350b6a0cac12a819b2389471e65890df079210ac20883b3081610242db85c1242646fc8e351bd9962170420883b30792102c20485b721be10ac90991bf234600341c486a10dae471c1cf8361055201043b687c12382))) (q (q (ReplayFast.packedGroup 6 0x28fa9e5c20b0182135c9e4c5b11da54f1e1148334a78b1c7c50653c3811624128c6c61b23194f061af82fd27794efe21686cd19b6498a9dec32d04d60faa9ddc9c9128e25944ee8f5d124d4ee633c8431276f43fc14d8030a44b0a8c1f751cf92fa473c400922513014ed636f9150a7674cd493144918e3e30342485335a66a20029d8c959034e24ea9d7c981275b1f7c61f8800a75727d44f1853324f549ce66d9272a6634cc493953a986c20a6a9d3c9df173627c214dc22505354e9602081e104fd4e8e859875114520d3c4d853a1939227745118ba113dd07ee11281fb04a94e7e4008988a73b1f7c4c0539ba3aa28829ccca23146627244f791a116394e3e3dc91a3271d4e5e3aa8a80a72b0ab43d14ba997f64e543ef8a1912ca2ea44a3539597f620049b690b30cee069c9c9c9450ea2251a5e9d1d510021c7c134873513de27245e98a0ca3a32fec9b691d1238b471433b50398ee620ac81c5391a672467a675d23519d54dfe350822927120cb40e6836126fe46844bf91ef13014dfe515896d146628fc9bf91eea71f4cbc93952c58daa1b5c962538da71a2602754ca610a7e3aa29c6c97d2717465c38f91c48d2f1a5c0079389845206629c3ca2d2182283292ec34f24b94e163a893838fbe20020fdc1fb04fd47168e2894ca7033d64020537fa4a61d0c76f89b4a6fb4bf44bb537b80ba153a7edca2d13663f6c4a35379846a0cd29aac0c104164d5426b855921be31667dc8c5925094dde1af91caa6eb26bc38f89b2a6e71c5c4d953558182082c26b8b5316aa3ee4197810126a94dc616f80d105b14dbe51f8a2913ea28c48e989cea6db470c4004ceb8082485c675826d0f454dae8048a80a42f485c0204fe186be3ae47f053698eca462a9b3c719266d4d9638692eb0f054d5633c84371f724a14196832f12562902060c0c11c5646fa060c0c126ca4d52314c03f0c514d9626b8328a6ab38ac96e52d98f9e4b6412982da9ac3260c4998d6112e14af64b791a1184d498e93189e49c57030433c8e2b257a156496c86df0b6e1b9c4a8927524ad4b663e782dca57b03043728b549f2714cc8894e2b8f6e0302676ca17128a26c4685896283d707ac51249099c56283a3c0c2df05b20c0c04540c1921219e406085c116aa1ba437087810b764a942dd85c109ae1044556935510911e0606084110f7e07a62e0934e818307a448480c10d961b3c5aa85b70ab21b4426b86790f022aa47169257131a26544ce8ba50bde1f044c847818d961b449b285b70da21f043c08cd3173e2eb20f4c7bd018307a426b89090cf2030437086e316aa15642db8ced15524a92676cced1e0338b49b189a099db0b7c617c3371e9a261a5e9cf010a0d21163f18d48818307a47c984d7121219e410584110d4203045aa86fb0b86156486f85b703ce08f4421884517a60ee41528ced066e3d344d08a3f145228dc50989cf0e8e2e9428885f30bea1e3c7388c2e9e9b334c3f84ced9e9a0fac182817f19da00f45a3846f0ae52f4e5e99363134228fc5148a37137249a63a38bce97a7262490882df049a46443878b9f0e7e4b62422c845242a4c1c66987f125a22f4c4c892bd12b521169839303102f0b7c9b140c19f26135c33c8411090e10e4374881701824d9c9348aa7108a15cc094805505b202f40455367a4ce25bc5df931ba63625b2422c4d71551030624684871f26135c422936524d203042b9812900aa178404580b90ca94d96933936399a61fc495189a312a64d5e76f898a818312342438f9309ae49a42b991f905ba178418a80c10ca9205e944881724b22b7495f9355955201742a88974a57f269c5cd89a8902f4afc8f441e9930a082c484935526ae10e43df90df0ab2135c33c84110d42205c37181e926be1cfc3b29363260628a44fa89cf176628c29b1c2a910560fbc1f58aa926ba4d860b88312a6bf20ac74b881f09e648d29aec773221507a64c3930305be4d6c3d487dd131a24d44cc895313162644228902703d211fa9adc7f12546254c5b4898a902f082c484935526ae10e43df855909ae19e420886a10df6205c90a930725a24d6c5e9931593222efc4ad4bd3a62a0d145e9535ba6b21fc43c487dd131a266471f8990a6070cdc12693590fe21cfc3878ce4902f212c86f935d26b64c1c9818817120d4c0e40f873f05be4d64951930312a54d6e19b824d0e2616bc9ad535da45a4d44827535b903e1cfc4c393598fe21ea43ee898d13322c744c8535789ae19e420885e10f7e49649448bbf23f24c129aac7bf0b6e4d4e208934ea6a31fc46068719133a2b744da534fa3fe25d29a6d29b0fe14d2e37192a4a6934cb44b7826312aa24c41c78d76a68f309c4b753458fc63c446d78800a68735ec347534184c62f3c4aa4c5398a6260299fcb8513014cf63cd83f0a67726341c789a4a673200499b875113da2e6c4ed533793de2e6c4ee4491892228c299ac80523b21d44991533385ba0f7416f53318bc6336a990c97b26422002997d1a110014cb64ce826312cd4cae1398254a65326241d8896ea64f339c40053258ea22602991c999071e26c28b9d17319b54c862f78976a2b7456c4c34dab9b56279298fd2e710014aee42392baa63b191c1f752bba2f61c3a5c1cb83179e268495d89948ef31de4020531b84c625427a6cf4d04120fba98cc2270537) (ReplayFast.packedGroup 6 0x29d497592c10ece1e54126824b0082050c8fe82df1e01124632b8b1c8793170426b820b200e0f24379842b018224ac69943c98922401c3df85c10b6e437c2ac85c303d2082c76c800b001a102c21585b50df20f24081803b02864754916823b21d606f497683b3130d43ae5fd86f9054e104435092350702472412a819b21d548d637c82a70d4220ac9af83ef0e7e0cdc5fd935913ea273c58e8a28a3ab1d9452e43c9841607a424884d7200e3a0476c840b2356437c21586f9054e1efc2da85c1258203fc0208773044a09fc0e683c8a3571dc440f87970a053b6610584d7200e170486f84110d4203049aa8ed91da616cc960938ca00f12442db85c121be135c10584110d4210e421987bf0182401c495930704be04040078229065a0cdc5de91ab12f524ae86f892b2581401e2e08433087216dc10584910aa61efc060867921be15642e184d708221a843718ed30042016408085b301fe4b04803818101b2003c1148199065a073419b9261177a27d44e78a2908a2471632f868ea00f4d7c9db910a892317041058491200e1bcc21580c117a72f4c69950078922170486f820b0cf210cc060935519d64dfc940825e99d7463496044918b82437c2e1855303d2135c2488ceb1d024714205900723b54746112921ea38b135c67585c121be082c0608ed30b66401e960915099d716dc2e090df03d2135c10586790dc610cc060892b0b6a040407f800f0452066489f81e3108e00fc675492b8b663b4a248c5c1200e16dc86f855909ae1044350892b238a10ac2488bfb2382468c9b783b323aa1c7c33b8a0d13de26cc0cd8bf116d24a14859449188162974960873f092147162e090070b6e135c10584110d4203049aa8ed917a62fec8e091a323a2466c8eb91c497a7437c11692349257170480385b721be07a410586a11256102c21585b50df249cc8e091a326de475438f8a0d13de17bc5e98b00a4e70aa453a8be7049a4bc2495d0df09ae082c06090ff065e0cb4080892aa00f170410586a1087210cc0609007246a468c9b79259973e0cb291ad0df0e2646362d9825ea27f0aa487f8254a00f10cc86f84d704524a047694d798dbe1bac2224ba9849a1c4a1f3c973174a25ea0f4c3e70f7607a25c1d0ff066107a61f387b703d11b6e38b89d88db326345d289948d9b4b0469941e9882207a45d483e70bc6135c3668d790c521b6c22286d925724e3a36dc6cd175234cc6bc90df227e10ac1f3918d0db600842ac85531752178c1058a5d14ea3cd439f822d049a09243168153029203648fe8b83147228544e889bb200e24ba8fec3ef0fa20fa28c6cd7921be44fc21586cd17521a8466a918d17f6413c9cc871f273544fe2d8820b227d46362d78a5d0e2208b40604d798d9a2ea42d7907d25d634ca366cba907ce16bc2f186cd1af23354386938ea27f097c0604d7987ce1b943668ba90b5e178c26b85b70c1a10f49b293be97530f9c3db87bb07ce1b7c26b86eb088a16dc2e090df0ab21bb42d8820b1752097c96c91fc97530f9c36f84d70dd611142db85c121be0ca42d7820b14ba29d479a8be70e7e1e54116824d0c5a05245a7c3ef09232e0c4c443e7a4b20f9c30e820b0b62124454593cb231a2a845d485bb0bc62d3c2f18cdb227d29e65048a79141d2d3e917842d0f822d3c9978a15174a27425a7d32f14710f9e9728ba924b210448ca8ba9092216ec97292592796178c208842d07ce1ef45a78a11146a2e944e64b4f969e2e6c4f889e9174a26fa5a7c9df13ba26f44e98b1f13b50f9e9e5842d092216ec9728ba924b2178c26b820b08224f2491783e710922ab494786d127650f9e92c84910b7618a4208820b09ae4f2c00692e5279208ec33c8a8b158a2d3c12a82a507ce4a425d4d259246a082c2d88491151649cc8c68aa10f0e4b9426b86a1260a111436a86ef245e178c4c4841117522ab44498d7912dd4c1691a86cb0922496410585b1151649cc8c68aa1245e178c993923513112a861b68aa0a4e748d42488a8b25ca49649e585b109ae082c9395235892216ec54586210c46208c91a80410ee64282939c5e308224c1422286d524e648bc6609335233d4c162f1842d0d963304939922f276549ce1b6832e89234b9492c85e308221244667861d24e5333e9449367274d124692c915109224964365861d2346178c99389888c8304cc283449189ae4b9432085e1025604940949259279616c42f1820b08224cc43108623246a010481c8ccf251238d41978490999f002c20886a10cf210b437186cb0b2600849449305245a4d6c1708ccf2673036418a5305a51200842c99285199e0c3c06e92610fb24afc5b49304a66310448d1919f2662111436a9338a663468c20886cb2721190632092590c1e4cc2320c4d70b7a00c483e829d0c8218fc3d1873f24b2183c8d185e3273d4b969e585c1086649648a84bd3a34647049b78bd30fe149669e585af0bc6104452e8a751e6a4bac39f918d0082188c97293cf0822467c92c87e310014f465f387f4a79f188c2f1822d1516467c94493cd8fae2002972d3cb0b5e4bac79a80410c46052483e8a750bc6082c86f85c1045a093412492e510860fbc4c4921119bd4b969e585af25d63cd402086230b8229d486f8249049a08b40a48a5d0e7e178c1058be707de4b946698cdf13462b744dd52e5a5ca)) (q (ReplayFast.packedGroup 6 0x104494493a70e5238d20e4c20b0566437c8c682b30476437c36682b303d216d407f80d109ae08ec74085b70416437c2ac8c5908221a8496286d50dae482400681c9065243fc154829b00821db428185050f2e0fbc0ac863d14124e2c506432992fa4e2c4958a30856708ec26b80d103d20e0c22286d507e908ee105823b21be10cc060918d0476034421980c121be19e40f485b502021a5a11dc0d103f710443e0934e81a3034419487bb26a5034619480d109ae110c1598a8b082207ec3df823b232a297453a824d152508ee222844308221a848ea88230dde2ab432641fb865203441c184d7088607a415985b50b8e002c222848f1d0210440fd91db020600f411d9365232908ee19480d10706135c22181e9056616d400585c703f6040c01d85bb1d02111424791db151608ec53a824d27a108ee22286ef0886003420886a117f608ec9478aad06fa447c0cd86771c6907ee19480d10706135c0f482b30b6a2a2c9148e8104160db496080ff091a1bd42ed850300820a640fd448d865203441c184d703d20acc2da80ff15160db49148e81041612343fa464d97f625dc91d8b9b276219da246c791199d0fd682f85bd0d9a00c2159c32901a2135c221800b088a123c914838303d2104482f85b50b7a0fd43df82b30206050c32a882d25650fd626b832901a2110c0f4905f0b7a0e0c2da800b088a123c9148e8108220acc08191db007a050c32a83f517ce4d921facd3310824aca159c32909ae0344159838303d2417c2de80312582104494542b389ae0ca40688383088607a482f85bd00624b04222848f1d02082c20885731a6616d4051800d0d421bbc0f0897d0f361e445a080b918b2475c4c340d187ea1edc24685bb0652034471581e907ea171c20585b509ae35e486286e70016040c01d82b3001a00f4545867926ca08ec12a837d257a495a246c3f50f6e135c0f4832901a238ac205842d07ea35e4005820b0b6a047c08180310bc200f40a19365091a20fc29687d307da09441f8448da45e4d444c344878f9a1f1c29643f581a238ac216832903d2082c20886a107ea16ec24687bf090e326c9d34487885a104435091d51046121a246c7c309ae19e40688e2b001a102c21683f51516002c2e381e90b6a040c01e803b151e050c83380e30b76102419491db0b3a1234046864c951f330456286fb26ca0a947c2464d97fe1934371936510921fd419b922f12de0c8440bc3b11311193601092fe891b0df49b843f581a238ac216840b00160ca40f484d7041616d408f8103006217840a183f50f7e12349808a75049a0924326882d07dd193620892b2891b0344715840b03d20fd43df85b5023e0ca426b85e1085a082c20886a123aa20a4243c81f0e7e25dc5cd89dd13b62ecc4de43f581a238ac20581e90b6a002c08f8103007a0fd49b2919087eb0344715840b03d216d4005811f0206050c19484d70bc200c421684090cf2082c20883f51912297453a87930f2a093432a83ef2566135c08f85e10afe3ef440b898687eb16d408f8103007600f43c287c309ae047c2f0803120ce15cc326864b0afe3a5c3d18fbd130e094440b40d184162a3c545911d04162a3c545825f0b6603441fa8a8f091a121c545836d03d2135c1058a93065a140c1128cb087eb2a3c54580d10b760fd419481e909ae082c936843d0a6210242da80ff06da2a4c667d1d106592a3e06883f50652135c10584110f7e333c54785e101f23b4a547c5bd19d600c2068c3f5065207a426b80d10dca49b42da811f00624b045479190992f3ee43c040d187ea19e419481e909ae082c0688a8b0b8e16ec1b687f510924edc64b8487091a33ac2ed8ed9196310b45c48cb0992f49b421e8531258210242ed85b50a063ec2068c4d70416034401880f9153503461fa81e904160344243848d19d6176c64b8ed9a31a140a64bc20b01a233ac0f484d71712325a658c04101fe4f1c0074c97a34610b4007898704524962068c20b03d20ca426b802b0bc249b421e83f50df64b042ed825f01fe32c4005840901a2325a658c4090056135c87f93b9054a0104281864f0ca20fba64bc98723461fc4854925d12550fd619481e909ae082c36f86e30dc20fd4936843d001a102476991ab03c2047c07f804100621dcc14e8c9687eb19e419481e909ae1b84936843d001610242da811f01fe00c406883f506da1fd43cb879123a2447a068c679250a3eec04580d1017a4a821fac32909ae1b8493681e9087a16d408f85e100624b048d180ff081200343718679041610442cf81e107921e6c39f8795130e1fc419b825507ea26c45158edf12c50fd611e83f50436089465884d9008132c63f8892b0cbe366438484a511b625d42a8811710c524ae51989651dbe26ca3cdc5b501fe1e6c4958c9700812f4e4f989d312b63e6c4d4492b8a4232c23cdc79b053a487a1e4c841055243fc1f783eb02f60c4a194c3c90f6e0f240f4892b0f760ca42e085c317a60304005840b085616d4081803d26ca46d25e9c92b065217041058bd292570f242db83290b82437c0f484d704161b942198531018233ac8d1825f0b6603fc3dd904f1256089492c492b8bb611c490f432987921b7c3dd85b70b820ca48e0897d12ee261c8e785ef27890ca61e486df0dd639240f485b509ae1bb419485b70b82437c2ac820b14ba) (ReplayFast.packedGroup 6 0x3c239840e9f6320ac41486e311de3ec486f8cb5101e0cb27d8c6e304a6203c8114d578ee21e8a247c0c10d061b8c0af8d57038606ec7d88fb906be13542478fe107520eac156910b0f453f8619a85b101fe4d7440f4fb18b3203e42d8803109aa3ec41d483a310324e527d8c32d103e1dcc11c4d578dc6057c4778fb11aae437c7f0812b196a00c41d184d5066a40e42d880ff2216207a7f0c333065a03e41d483a3153e00c415687711f7b146c3d14d578dc623bc0af824f04a606e434b8fd520460ea41d5800f00821dc425a87a309e2355a7d8c6e311de0e1c1278253065a3e3e1d483ab0a072b9c020415f8182057c28186831d0220746cb8ceb95164ab46754d978dc61e446cb4ed997c22602281c15f01821a0c2818a8f837e2a2a281c15f01821a0c28186fb1db21a0c74085db038a094c3fa85bb109223bc0e282531faa0cc45478f8587420e7c0204f01807a0ed2281c9890182057c34185031db306e45454e8da3ba46bc7a492188a071b8c0af80c10d063a0447781c504a63f5428185e3275d3a060e18a8a8a0703040af868321ea1b8c35081c504a61fd43cb8791001e140c54783891af34e747464a8f838a093c477820b01fe4e92281c4b50a06111c234933f144646bc9d6415f9af2057c5478f350b5e4d92547c0c102be35e43418e35151e48c474084b3097208d40dc870f00621e0c82d8f8e951f040466785b5255a416c25984b900622a3c0204e818182003c71ac4bb081e1c3427f93649c572fbc11a819909721c3c13d87829bbf11842074d7982be4642667c10104be0cbc2da90df070e04ac532c4d10bc10cc6532800e82bf057c4c4420b91de082c0e2415f8662057c9658cce99370bec8904a8f82a2326a198c15f0dc20304198868303862a3a667cb1319631e6c0204a8f951e261a64dc12900b532262998bca86630cc40af4b138ed23b9a547c3870f361f5c3f883371f66010407f85b5065e0ccc25983a10e1614ac95d43878b7242e2198c6e301820e1c19846418afe46121c3c79b0d0623bc387873f0ed20e1c1c48cbf130d0e1e4778fb1070d0cc637180c10c821a0c4c3879b11de1c3c389873f0ed212cc65f8389008203fc1988b831969231683f81c48c8319044c3479b89721d9c38646418d0623bc38787130e7e13ec3b48cbf0712010407f820b2175057e0af898883f7437c3f88637047a19020afc1fb0dc21b8c3508a8f1912057c64d423b873e48920afc5e32346057c11d8b131451057e16085e3062e1e6c3068611047628a44a289c71446276c4f680410a66095c5778fef100220146d0813d1e1221ec0af80ab171a1fc408b804500dd057e4f68da1027a21a44628873114a249417b8013073235bc0af82891501322654781fb0dc21b8c6444c9b944e273451791d313e5322635091a30bc632249b7823b1627271c2db8b12847720044028b0f0ea227244f789471c661144612823b16d932266448801100a4e8451489c713b6258c4f682690eae14cc6d08fef027a2e343f8806d06aa2a02644c8010ea24e82547c6e1234607ec2f1860b151e0b0418b879b900220143cd82690eae1d4451489c71416308c6c187f10c6e1c9c540815d21cd2c4e5898a0a969f0d543f84b13900a200413490df0fe218dc11e902c951f2004402826921661e6c3a88a291416377c64c479b900a20041348a31139240bc50641fb83f6262211dc13d0f5e14fc9a141fb83f603042b5823a8d9b070c942456ba24e437a11dc23b23461b8c060856a888721bc4588294870f0cc412990de847716dc0fdc1fb01821a8411d898912fe0e1c1c48442870f29a408080f90b663f840dd800f081e111c99f423b93121a8411d86e30182468c1c34697805e41b21c3c9870fe2091c9198389066e0cbc08f85e109860e243f88337065a23bc19780ff0b66040434b8c5d242e13644bf897b13020e243f88337065a086c3a8865f170a2e04400870904ca17d41ff83868d2f003c2078447267e25fa2b5c68311de261c3f88337048e0cb41c4923283f707ec3e1448f983645ea0fdc23b0dc21b8c06081fa870f167c196821b0e12373c25241fba34600840fd8683070e06ec34b856b091d1a5e2da84d11f721666197833304ea08e22b5c101023e16cc07f81810b3215ac326c40f001d1666007840f0ae2036416a80de891f0c544c387f1066e0b6c09480310116134458943878d0632d41c388ef216d123674b803088873d244c043c995de2a021c3d1a30d0623bc159832d071226244c3838714a23f5c927438793122944401924f15e642cc7f8914113023ccc88142b384a60e1a11dc5b90b7a00c48d186e10dc60acc11d83c903863eec75c8fe10b3204045c4825f07eb14841e943c990820f241c4839f07422624401873f1d2e0ca6290804084771b8c06085b921fe16f401886830372070c47783c906660e7c08085b3001e08ec20742b381821b8c2dc85bd03f600c214dcb8512fd08ee23481e88417094c19841fb8d06070c4778253065a0e240fd8a2914623d2451f41fb8712468c3f8892b03f625b45b489ba83f74e8c5f040c181a21ee406887bd018107a602080ff0b69030606880c10b8207ea0e4c51112e5030606881e909ae082c11d81c90182002c20585b5023e040c01881430f82454452e8a75258a1cfc1268249053616dc4218b4e8537))))) (q (q (q (ReplayFast.packedGroup 6 0x48ec54052258e6629fa252c933094a3a3c02892250df148ee4718115246b145431e52258f0e261c39a87330fae1a848ca8477244a275c919c5f30bea29844378a7f11c614543f881150c79489639a91dd8d4211dc4bd91950cae17bc2f985f5231a4774439486d8fae17cc2fa8a611fe229fa252c0510df23a3c15f84a5058221b44c3519583a21d747ff4a41871247847dc832d189e0cbc11681c714820b7a436c9750e661a8480487350fae18c42cf920910062bcc39f919523fa3ccc897886d05e625c2436c86d21d5442e1168030a1d744bc4b8486d8e6a1a8432b84771fe20f0c53f8863067e23548758d6b0f6a21b4024854c894b1a8432b86fd0f0e442c4b589e3094a438c39f912f1371442e350910b12e93cc632b87330e6a069c642867714fe218c433841911aa43ac6b58f3110a9442e80487d70cae442c90fc97124333b7c4a852098cae1ccc80487ff02821a2c27491fd8fae465443c4fdf951608b41b68a751faa003c627879b16260ccc0a6804085130a247ef51dd91ae43aa8edc02914fe239c53085151e6618ea8e8ca7f0a2a058c31c51cf94fe0d746ce8a60a393092c45f51c19b424394299813d009e158c01c8ec9118e0aec1cc51b59846380487387f0a3573fc479d42bf857e2602479c2f30bea17cc3ff83911c96463443981a50486091c43081f311e6005a8cac60314c2440c53f510b8e6a442a8c6c5f500c5440e77887f0a1d700140e784590d1d0afe15f897e8633058c31e42bf8632014437c86a11d1e0afc499455f8ea21f7c8c18b851e9213a41c88141007221cc45388d703aa10040c787b4857f4e141608bfb08ee167c5c08b851e92050427481cf03a21d443ef8eb710e6157c46b8bcf08020afc3da455f828213a40e8803910e6231c46b8399080243ac3da42bf8e420afa200c4e90abe100422c50eb857a0c746bd83ff15450afe45c88ab057d3a3e028897c9c1f210453bc17b16810c660288bfb0f0e1a8487587ed063228644b28947034e19dc2e084cb13ba106453b823d151529de176873911ea23ec435806d1c1e29dc16744a5834e0bb433b84191ec6392c25287ad21c23a3a871c1a705da19dc20c84cb1ec6438c3ad918d07263f5c88187390f5a23ec578886aa31b0bb443788f50e72008c87082b91ec9440e7eb873911ea23ec437886b1e660d341e150e3834e0bb433b84191ec6392c25287ad05ca3a3e8718e8f059d1296725868b0d1a200440184e902823adc6bd8dc51e610c6602890eb094a285c39187210b82276c6608963128a0bb450b81a713621f7c8ca8757220620141c9831900da0d3416951038eae1d6488185f5231946564d887df10022f840a08391220617cc8c6c5bb1415440e5408063056e2bc2252d0eb198212925accb8509d22e0439187211e9205041328ebd007234ec4638398894b43ac02886a10b822e047a482650ea21f7c4008b8509d234445fd859f12fa2d64498895512b23adc725838f0e4222ac45c8dc50f6a0afe15f8003094a1c24391822096b309940a084e90e462d6449d886f00721c8443188a700da3d840ea4b598e46099427487df16b2069c881514190021a2c65f8eb707ee2334211510ba25e1cfc885512f908214a474b8386a21720043458e4b197e13a40a08062a2073adc33b8721115622e41fb8221094a2a8a875c05122a141b6176906ca09f1184007504ba09628a2543c2f305ea243a0afc9990ea2266a028c98900a20344543815f0d06413c5138a350e8e2a3c4cf90eb11ba3a0471650eb933e2f3c4db504f81a201443418a8f01a201448278683150e057c8758e8111ba4a92875d1bd066e4d2412981bb06fa41fe25990cca09f413c02880d120fd35de4c189331aee25c2827c051150e057c82790b981a22a2c85bc1bf0d05413e8d0922f209e25ba543c05101a22a1c83fce810d052a1e02885bb02be4d2a028c05113112956398872f0d0629fc0da81bf02162a1c86643b18b122952028c3b102be014406886a120fe1ba44b792112322261c9738803100224cc4c1897f072a1cc4725897f13061cbc71a8683038606ec866800f0966010c018810b10ce3af442a90a98cc21a2a83fc3b100a203445f186fa9d171cbc53f43b18762261c20bcbbf12a10ec60af896e80a326244c280d11d16014434181c302be06ec37086e30d421f0c499897f219a12cc25d819b12de0ec44b990cd096600c425d819b2422261c4018af30eba4bcc00790df00f60e1c02d8f4d013a0d1c489897512f644bc77c81cf082d0ec60189211130e0ec41ca8397154e25cc00780f700f60b6c02d82fb0ada244c6628975070e44bc7a6897b039e0d1c6d684168167216c47380b2a0db296c5574db9863e36e44014e8b82be014437180d11d15419e17682f7122138be0e88e2e9d1748444b78e8b209f200c4998b5912a13a2e39f890b0e1d02ce23f8481098e145a028c989130e3a2c0af86e10dc60344350898512de24cc4bf89810ea22e145c08f4912e62ecc227844b072e25dc6bd82bd1e4a14e4025805112ea02cc8ac89129d17057c3718e8b134628fc5df896c9d17261c4b7895113023a2c5ac8932a05f435498f502d8e8e25fa803cb6d1fc314cc4ba4fb1953e0cb2247c6e102be0304341848f1f62070c0dd8fe1066e26045de89869fc3166408085b30f7e203c1968239007e) (q (ReplayFast.packedGroup 6 0xcdc34a92e51faa48c42f052a189662fba89fc02f227d48ce50f85b9070e1f5c962913f845a2da43f8913f135d2b6e50f87d70bc64b14910923323361fc419b92bb046a08cc00781010b6a2b6c84d84b324b304a4018523b8bc64b1401186ef24b216dc86f822d24424a8451489630fae00bc5b487f1136244fe19b923b227d4a8686f822d2542178c86f9221054e08b401792c5001e04046678fd50b6a0d8412984b9108e14ac600909b00f20794989525d990a4daa92cd2590bc64b1492e8695846a08cc97685e109661a52976c12901f216d425c800f2137333c84d8040a4bb4b9492e85e0a5cb03e40958332a59749748c352c589761e6c58981e8a57b431c01852bba30e3f54918c4b324614ace39f8cbea4bb12cc3895187a30e00c292cc97f00461bbc3509233070e195c2dc822d054e29d492c925ca54306c46d181990e7e07348c152899626010292ec22d14ea497292cd0ff24b1497692e823d03ce273c4f189b912d62e3c20f925905d206842a583370f6635ac578877f10ba218c939c0150992120a92ec7d7173e496612a923b9faa06c400752338b7248cc10082091f7548861b382a7244148ce7dc8387244308b40de82548c7318d453f84dd11ca18e28fbc8d708b1476e5f5800ea3a304046678adb066a187c1198040a39f2fbc62784b321fd46ae1c891aa971700a453f88e7171546e63ad84570d152e2e53085151715450628a86348047008c4c2463994c214540ae8638a1ab2fbc940402380463a3a3fdc22b2441009e25d8dde8047008c2e0897f21aa1a8402887870df2008c01385b70ff625344a0847718461ccc8048b0f23b608f486f47fb80a21e1c37c8023004e16dc3fd4d23a1fe4a2a3fdc4770d4246544c3897b0e6a1ccc5878c2323b50afe86f87f1045a0cdc1964027804616fc4bf90d50182014437c82bf004616dc3508027129a250469185ef127a15dc2fa85f30e6640245308039118e1fec49a8d9514fe331411e80308ff70ee418b87fb0e7e0e644014d23926e1ccc39a900910d9009e32b80510df2008c2db87870d42465401383b91a461ffc34589870e6a1ccc27481410072231c79883989a47465486f823d130e2bcc23b87330fe225ec2fa923a8ff743fc3fd40278d42465402886f9004616dc23b8787004e26e44d687350e6648ca013c0c100a21be415f80230b6e1e1c3508d23004e0e3c4b7402785e63f5c0138e2d23ee3b7c4a940278dfa0ec48ca9141142624b40d28026a2831ccc56e886d13293f467dc83892515348e35091950cae014437c82bf004616dc2a384771a460e243ff928b1f72261c39a8733228221b46f981a712bd348e15f802310061cfc85a90de8ff7473c86f434d80f2003a011c97f0046014415f86f90ff60d344be48f39c5a265a1a6c5c508ee1e1c2dd834d1276250447987ab0f5a1f8c68689351a4624c47e88cc1126d3f463f686fd0f0e38c417490e11ae923ce4a08801161e1d748e0434d8b7617143f686fd08ee1e1c35091b90f5a1f8c7e8898f1a4625649d888f305e60b2c1728df3069a132c6ba4d2386fa348c5458791239f08b48e787109fa325ec3d586570f0e34347e886350eb613743454fd19516153431b8635047a3f428dcd1b912e9473e2d98332a37311dc8dc88010eba473a8dcc8010eba46e28e7cb0f0f0e49748e0c6370c6a3ccc43788e3099214528dcc805161e11dc1c9925910de21741798a8b0c6e2e7411e83bd002e018c0cf81f28ff701443fd897ca1d701ac0b447fb926643ac01180510df211dc3c386a10ff6278c4eb87d70e66308c39a9195161e476a871cb0f1a9e2012798cd951a9d1fee86a87fa98a30d246a74a41a1fe08cc19647978f2e12523fdc02310021cfc15f91890d42014437c8477004643ac3fd8a410cae20043ae875b100a470415f8987100a0e2439987351e6246d44af9289132a39546a74a418cae20043ae875b100a47044dc89ad0e663cc48da47fba1d6008c02882bf0df211dc3c386a1232a1fec4f189d70fae1cd43998b0f100a0e4c530886f11c647423fdd1950cae0bcc37e84770f0e29043d587d712f6438c7188d0d23720e4c3fd868b0c6a137462851b99e22201c7eb875b239d29061dc88470f0e2004520873f005e12cc29291b90f4609ac38850eb8046014437c927305e643aa948c2a9070d43ae4c387d710021cfc8755289954e4a2453452618ed20a8c1cf908907dd29061dc86570dfa20149308735148149ce02882bf0df2008c939929113c6269c3eb8ba7225d4a4686a86a1232a195c4008b0f100a1cfc89789b9252247044d45291900a0e2458786a10b7211dc2ae8f3119be2554947cfb925170cbc944c32d01f2442a939c97507721a8432b85b90dfa1e1c939873514823f5a939c6a10b721e1c86a92618772465432b86fd161e20142528a419482438c4b544a58e6646aa011c051057e1be474784a512fe008c49951dd90061d74530886f14fe22c41498ef48047008c1798cc112e1008e011897491e733044d341a582ca4002013c5f5232a17cc53088bb0e71008e35091950b7611dc8ee8023004e06941218df303e61064479925d0be617d47b2886f0a72217400b80610a9923ce7eb88f324b147762dd91dca4bb33044d6525987120e3c4ca8dbba23a2a2a252c4a512fd096e6dd8cbf04b609940f6523b90de) (ReplayFast.packedGroup 6 0x4db48d184e12436468c62944e1a47a2002252c7d7161e201415fc7331e6107ee028897d11fe0afc0d584e1094a4844400880504d2424451481fb141542469088801100a09a4587898721be08f439981fb25c93f464a88bf3977e25ba1e7c9531e22255215fc4a50356008c37786a1057e28a432b80d1172a2fcc3d5927b079e4744007937901fe44221e7c8ff057e06ac3508023094a28a432b80d1172a0e24403873f14261bbc02890df0c6a0a9c1168da30a0a003c3d1924b079e3f525f9c801100a1cfc1c48ce9001e040412f90de857f12940d587d7100a0e2415f48ff8b6e1292270c0230dde25ca252c9850dfa06ac02880230dde079c3c386a11fa21384252897d0dfa138432b9091242223fc5f9898f177e25625f9c65724222c3c20f8b8f0e66201439a930525fe254a47fc98d12ae1ccc39a8c8521c513864e38a1713b628a44b187d70e6a3214400880504d21ccc43188ff0ebe13ac2708bf2894b1bbc25289c5143e27643eb8801100a1cfc1c48ce9174227ac8e891da894b1bf437781e70f0e1a8432b84a52123273c4f1896b171e06a447c44a58dde1e1c35087d721224024587915312ea1f5c4028b0f0e66195c20f8b8f048a129498291b512bd42463eb86ef0d4216e48048b0f100220144b9873f12ea0e2439987d70cae107c5c78245094a4c144aa82ab21fe2104901832d07de14841199090a60b32140d088631ad61ed48e0c2c50a9d3f4637e81ab00a2008c37787871fa248448e08a29143e273c4f189a10cae2c3c5c78245100a0e248f08e0324ba22ec5098d830e7147067e892110356014401186ef260a47044e389990e6a2004402838904d24c8c1cb925d1416141c7a6530585821bbc4e28997100a3c441c4921324ba28246c191b4a4bb16e492e51c19fa2484416081ab0d422c3c8e0900926093cc639a8f30a60b20143998735094a46d4972d2ff132947067e892110356008c2dc91c10062042c5878801100a1d741c4925d0e661cd46a792e4a38308f49088b0f100220143ae838923824b9439992ff9a9e4bc61a48f4ca5cb12944c551c1854e470292ec2ab05f2210455383eaa3830be41b8884107d53f4602880230dde470450f89cf13c62a6402880230dde47044e789e3143e28a432b8b8f048a1bf40d58787161e20047e8875d1426360c39c88f510de47f67998636a383008c91081ab0fae2004402873f07124a3c016918a9fa320142dc8fd0a02b0d7c80a5153a382270a0d5c1ab130943567ff8265100529c620f8a7096fb15442a5806d16f937867ea91fc8d2b43542da41ab80a2008c37781e70d42167c0d58bfb23461a5450b91c3138a063450c46958356468c0288bfb00461bbc0f386a10b3e1a545148a31139e48f40c6cb81170a3d2413284e91d6e112c0a08873117222945bb818d03a91a560d5915288df0d9c93e41ab88de437c34a80510356265c50f92e503561a5423785e31bc148ce884800e9bc3008c0288a1f25320be490887f1066e4c1489a800f03660b8409492f0835711bc34a92110dfa008c37781e70f0e1a8486f925d1452273c4f18657171e09140d582c111f106ae4f189cf1452195c5c78245083e26842cf9233142617cc2fa854b03131ecc29c81ab030e06247ff87ff0eba0c9418f886902223782919c9e3139e28a432b8b8f048a167c3189232a4bb1a5423792110d424bfc1c387f1048e4972983c65712fd44263cd9108a5ff008c34a921108de44d42f192ff0fe20cdc982d305096600c4101c129040647e2982c5b500ae49e2101c20305b5404e0cd9012a26b003489a52ff8d2a48443f88023066e003c0d991f925e306cc8cc52ed9ad6152a95fcadd257e44fc20f89a6a21301043b49108a4e72104567446f81821a54908805100461bbc153846f143e265c939919b0d2e4b948ac801f037a2e7c94c81b126320be47e95273932e49cc972cbbf12c149ce1538b9f253221049578ace88df11bc4c34b9589762e54207525da4ba1fc2237c5e30d2a11bc2db823d2422008c35092731e9a4976399928d0be617d492e8bbf06924dac4b1528d932a2efc4af525d92a649744cc5273837a2e7c5d885b7054e03043508b9f24e612ec946840f17ce16d4386844725e21cfc583923088df11bc34b5273973e47f600781b1836208ac12a446f847a1a5490886fd00461bbc0f387870d4247f423788f99452273c4f1896b0cae107c5c7854b034214e429b88551ad623e442e85510e7201ac93952bb802a120a237c2a70bc6167c9b18f4d10820cdc23784bb251a1e6c975909107dd11be9b182a7255e0a9c9b188411e9a0cdc91d86310bc61bbc35083ef07e60e241018cbf15e64c645ff83b724021cfc0968b4708de480c3258573257627b44ed896316de249295dc65720121ed48ef8879177e14cc4ac52af82ea19448769202a4770c140bd83f2a3fb167c350802303ce1bbc34a9211047a18c41609233037a0a9c5cf8255044e1e6c8fe52339452273c4f189a10cae107c5c78b9b0a961ecc0d5818703123ffc3ff84ed0eba0c9409d8878a3fb0104096920923fa48c64cc8add136148264208175159d47f68fe92af131d47f6804873323fa4824579513f931a2b6e56e89a48d2b178c0288023258a48ec50f87d70d2a437c910913f12c11a56028923b143e1f5c01185e3258a2b6c4b092330fe2))) (q (ReplayFast.packedGroup 6 0x20020fdc55f119207ec46689a723ba2772466c2ef00d62dac7b087ab1b8a39dc46a840083f7245c8ee892680332ad49048e8f00a2008c37984770dea079c0fd8963124a0bbc2e08a8b0b76276c11e8a0b00d62dac7b085511b8a35ac210885f10c600640b080b683f7195c55a92091d1e014401186f308ee1bd40f386a10b82171454585bb047a23347f38ac5054a46f43a38b03119225d40fd88ff10021eac3f1895316d6245247fc4e911fe42444f4891d132217d403582ef1ce234ec6db509196de17bc49041fb845a29d40fd4fe78cae16ec2e08849103a3f9c8488747160623248c688ff079d46368c689d7134e37e44c7518d96de25ec4d48df913213636830852f09ea1c32466ce8f151608f42dd85c50b82195c0608ab52412014401186f30dea1a842ae80271b1a2b1415291bd0e8e07ec46688010f561f8c4a9891516d6263a466cb030e8e232432b847703ce13a447f88cd034225d44b78e71231a25ea466c8c909d21d1c581865708ee19dc39583f708b2235446c88cd14fe108c0368a8d0a9a21443d581d31006050442d48ff89d2257c4a985f50fc639c447f91da83f70a940fd51bd92ce277c54691bca41b08b47ea51bd92ce24a44ef82ef00d62dac3d587b3035615440cd8a6d04aa2dd4116899c9b1b1a8401192091d1e17042dd8849103a3f9c3a38ab50fea2ffc19b8c2724192d36139819703c92ad64bf8ab51cf246f255ad1bd00a2008c37a86f31d1e36342dd801b24122ad42c48581169a2c0c0e68657060a0ee40558a8b047a0a940d8820f18c229d44bb897524ba17bc6e58b8d0c6e044c697525d801e27a44af8fd50a6644144ca4ab5a37a014401186f50de63a3c6c685bb060a006c90485c515160a945818ab5039a4184297820f09ea318438851bd8046260a882c7e31a81434e04e800e9b1b008c8698d8d004646f435080510dea079c379847721a62fec2af8e8f26e6079c8d086a108ee157c5e785c515121c5c4cd50d39d1e008c8828a27146a26dc8de90d30e8e2f3c4cf4fe7936a259c7f3833913392ad635086570e8e034455a5105a4123a3c01186a10b822a2c8de833706da44149a3521b93620ba44b15105a20a3f9e51289b512ce277c4ce865705d21f8c1c782b503561ed40d08dc51fce15128dec023237a3a3a14cc8c105321c3c38984fb0f05441639f8daf0e8e375c387899904361f8c19c82b522094826747805100461bd490d9208a4974cac0f2521b85f20dd493e8a8aa4133a3c01192090b763a3a904c8491ed1157e8d08a25136a28b43ef855f100147762af9384a3a306f40185171a2b245c48e54e8fa3a23a3a8a4c1d9229147468e88986a3b7200c3da8265031e3f128e8c023208545b611a81988247048409182daa123245448b9269125137fe3d18dff0e21422629c806e9fbf35ac8b6884e9e63071c0ca92ca9ddf0ae442a402380462622538c26b0f4522ee13a832e8a930a8c3b490888a1b0894196444b855616e492e927324122bfc0bc8189006110563b48d02844343fc1cf83ee835715243da418d8012022a0c4c2f9037a083a011c98503561a8402880230dde10545fd81e70b3e171454585bb0b8208f4110922f12fa1fb40f387870b3e25fc0c49385100a2c3c4e48a0d13ba266c45d8e0283133cc47ef841f171e152c0c687b3141a266c28685f30bea0b040c4422197f60c5c5388a172386271450c8a0917c247bc34587df270a17cc132844b1d6e22ac45c822116ed29c68e88eef270a272450689dd1b06107c5c78a710aa2066c8488964a3a3271c51189db0e42107c5c78a710aa2066c4b1909180ba4a12777cf311dde1f7c54c89dc9ddf3cc47778fdf831a2772777c41f171e15442a5819b00ba1ecc793850d031b1d440c6450d883e1544506896514e201ac777850d10be4aea798c9c9138626f47a48b85170217bc2f985f504ca216c46c84590802138620c854a882b261420a81ab004601442708f3123a22a2c2d792c09e631bbc3508a8b0b8216bc9609091100a3304798932289c310540d5802300a213847ef91d1932e3c448e844e18b821bbc35084e09e7733a400744e192fe13848488f318b762a2c11e86fd0fda1e1c4008805161e1d74660933b1e763c4470189ad134e22ee43e88bb1e613cee4ca898b1b0638c479d4415882a2612777c7b51dde19da20ac0510356008c20a897ca3a333044d7454586720ba41e044158b821a8437780c10a8a10542dd91ae882b1a8437785bb22a610543d587f909222a5c4e951b5932a0ad44af5153937e17bc4e144158b76030437786a1082a25cc2f789d721c7107c5cd50a3828601022a2c5c112fe178c270854521231f8c6f0c98d1532263a2a2c55d0b7610564b985e30cae13845ca841510061a2c7ff814104ca13a44ba841f171e152c0c38f0a882b2a2c15386570dfa167c39f87ff09da1d746d18de10bea2a2c11e86570fda1e1c2cf886910b6298444088fd1e62263c00780432122256415a87b50a8a1054225847d0a1a1ce2848ca8b047a17140f3878706fa06f466082d9134e0b8c17f91dd034a246a798c657083e2e3c2a585510e7214e46e280250a1a40040d08483016201ba6f0c99513ae21e420f8b8f0276152c0cd87b306420c9419b90a291ff216c46c840089c34b14545836d054e07ee1168de0835707ec8d181ab00a2) (q (ReplayFast.packedGroup 6 0x92c0ca84bb26d2003c97990df00f6016c4c380911c723a3c9188c8912e90f5e4c38019040621f45af83d68a070e1c154850296bf2d7c0688de0981b30346f4cadd12dd3786893838696bf1b8c06887bf17a625dc5ff8b5f128a258c836899896bf26044ba85331e490f5e43e801922121efc10186e101a2164c1eb8bd316be0ee49168c0d858230326e9c4d10b6930364bb897f0fe2091c4c087250cbe25d45cd8ef1171a439443388631dfe0aec15e887f1ba625ca5afc0d117a648b435087bf0dc238e474787f125622d649188247181a132c5d987550ea625c48038ff10be22a021ebc7bf0dc21b8c0688bd3245a008434b935b074e0e945ff897700821dc434181c500124a1c2da84ef0f4647341eb8fcd130225d48728b8d0cbe4a744b1487d8032442410180d10a8e16dc86f8bd3245a261c00c820301a21efc37191270fe20cdc5e9823d251a4d6c1dc82a9074e0e945ff897700824a4c28284ef0d0646f431e85b5033617c40ac8115250e0fcc02183130156059c44a887d14fe01c43928b5f12c92f4e3b2848c91f30064415935a891b416c225c70f1efa1a0a101c985040625f21c0c7e71a81080e1c08cc1130e1c7c1014381840612341c08f6917a5080e101898087030e0422582030f0e378447c8cb49bc30064678ca8b06da2e1a1c0c5c107012e565ca89c4996b28c44b289b31f3627725e9ccf1130d23e64c3871f0fb226bc5b4896088970e042dd844b0dde006424683810b82080c5fd8a8b16421efc5ff8977130225bc3f390e513b2256449d8d0b134d112e00c848d07021be447c86210c462b1c2254b95942e27645d089ea96e326644c8898d23be2db247cc019091a1efc37c83810b821a841018bfb151623e411e8b2117fe0eb4225873f16e2285c4e28b1d13d52dc657390e513de256c8be89be95cf276c4e9849113790eb601e803f0ee20eb440f48f991f21f9c50c89dd1532272247ccde1132d1e6615a82e90672367c3da8f2f1d51123600c88230703080c8a8432b860a0fc2101c203065600644158bd30eca3dac2db85c321be1234573851f25c23dac5fe881e840723e400c838117a61d9419582030b821c3c2db90df04921e8c65a8ae68703006441189870d42006410180c1065623e46f486f90b7e1d9486f8da3070232c43cc923125324d6c3ee86570f5a2dc44a9898b172a066c1a782e9001e03cc166805d00b6079404d931296e31f7481343818656437c47c82030032208c1c08dfd0336294489f89b913422dc44b54dfd844e447a6f4c0191046080c47c8cb58dde46344c348f986563f9c86f432b80321d947bd86ef065620ac15587a317a623e4573cae70c4214aa5e9c02d21492b9e3b2881f21961e6c6f448f98eca20ac3078ae7213e207a195c01921920caa225ca8b0b8a0a9c29587a2865700643b2912f196a3dec37782030656112c310862300820a843d18dff0a56089c016936888971d943df86ef0b26207c82d844b025237f2195c6a11ef61bbc10180190eca44bc3df8cb503ce1bf43c3860f0b72207c865870f20b612ec1959071217608f46d1800f00b601745e988f9143d2f4e5e99299171a44ca897ccb51ef61bbc1018019104620a471c9109225e16bc5f35133a57e263a897c7650f7e1c3474784bb096616cc2f08129024a44bc048805b02ae48ca897d12f145232244f1512fa4624d6c3d58bcaa213203c00c4cb59ef61bbc00c8765196a20ac15583a30f46207c310860f1bd21c3265ac019196a43268978a8a996b080c00c8765196a432440f86210c464a22864c3a9075632c265ac829101e32d4196823315221d9467492c52123333c0074f7b8406006437c9091226633048d3882b26d244d43b28f6b22121efc38790c9046e4bcc40f90390546003c2f1860f0a0a3dec02d809125ee46f631a928ca34f1d944158f6b1d2e147c971513380321d941d18fe70e1a4da42598363251542468488a8b226546369ad87dd2492409e4a99027131544ce1019133130e44fe94d935aa26742445458203212200641c38cb50eca1e6c3868a9f09a24a2a848c019212244be3b2870f049a2e1a848c0190df21a5c3b288290a524b1a7f3d2b70031080e1018fe7212200ac86f509180324244852c02f26d1424601892210eca0c7c8488337269a261a848c1bd1b461c3416f84bb24853f9e060820300321d9437c85bf0b6e0ec486f802b1fce20ac7b58aa705523a5c0bf851f17fa0fba7f3c01904061d94709870f04962eb27b5c3a70c46207a747c9f5117f26a456e899084070064101831f90463da2101c31f003222fc10186f89c7344fc4e74203889604ac1014db78b2e125245fc6ef063e22fc00c4b59935a2b744ca48bf8d2e1d94225812902561c3c45f82de956b01dc007444b8d2e4da218fc0190eca183c41485b9103e1e6c82d870f063e0e8c553912f1efa1be416c820d08950c7e41487650c1e1efc40f870f063e25d2195c0f306560eb218fc21b071216ec1c3824d045a092c16f805d0a9a1eac3d9853323be0c7c89989f491ff3dac42748cd9a5e36822afc74b0f1238e453041fb80ca29b2028c72b16f900664c4805112fa00644c240238a66441200cc023003201445fd8ab524123a3c37984770dea1a842e091a72342079c85281fb077225d42af88c9119a1c5c493455f925228b417787df16b2) (ReplayFast.packedGroup 6 0x4b5a3e7c9e513ee2dbc497444ba3421d04519412383761a0a068c0d101ef1edc0b640d1930e03442528fa081a305b460484a50f7605b437386e5004203443e787cd1c6a449c34181bb219a12e4259844b006200ec007812300f603dc7e680a700b5112e3c1844a9fdb107c4e84dff849e094416f4c09930e4144252c97f02da1edc4c484a5130d21164b7897712e221144bd44a582da1b7c4be816d0f7625bc60485b712ee25ec2f784a4981305b4604816d0dd63fb43dd87b7242243446ff9091131e477c54b898ca1231bb4951890117fe432a480c93d135224044ad4dff82da1bb46ff8fed0dd61eec3db921121a21a844b989770cae25d458e873f21223d464998f511225424618190910b7a0e12868c16d0dd61eec2dc86a121722ffc4bb90cb8cae43944ba50bb90761bac3768021061205ec2c780df0caa3f340a8933ca1730bf4553909112e542960bd858f01be3f340a883eca123195c4ba82d903362aaa838c193001d401e56e89a71ef626a27f6c16d0dd63fb4813900720db26444c7898d1ef62652803c6eb12e61bb44bd8d950e6a1a8439990069d073a0c49e50079df224cc32b9195200e40c62278a80a04f1eec0b650078d161d6c5404fed981205b27f3c165016d3dee2f78ba09ecf107c8eb4ed1a16625b2754c9c90ea227426ffd3b502d937f6511913914513786127825307dd36de9e28a129ad31c7c5044cb5a1a216d2656c1bf04a905b60b68984991328948f38a2d220e259a638c96516e626ca606c945128e197c49d893d128e24c45b8c5330701123627d84be841b28340b2892682db05b410680d11516449c00c816d041a0344941896f0d06066c2464b479e5a1e62106c203041a45822b5ce75130512d687289a8820700f400584b5020616d2106c16d0406083437a801925060344341819b1d0225bc246c56b12e108360b690b902da16ec0b6801925060064106816d091a202c7b4448d82da170400c86fd0fda1fdc2cf87bf17fe12345b8895112e21eac5b989750a9625f47688976891b12345a34bfd92ea2544326cb6b122508360b68019250600640b685c104061bcc106801902da19342e08bff0f7e2dc64ba897f12fa29544bb4b47932e26644c7899114ab195c872464d803205b42e082030de61934106c7bf1ed2006454585c50fe606f40608da314aa00f42978c7111ee003c16f82d900ee08346db4a55a59a241e65680408c9b00640b685c10dfa1fb43fb859f091a1c3425d8a511516368c007804312a21eb43d5897116e625d4578854b14da25f22b5cb7312a112363d687ab132e263c4a9898b0fd60ba468690e115e221620b6c16d130d08c627f84fb0c9905b61018fa1130e0064483877d02da15ac11888f901a2202c40c929b070e1a0c12781c30919241e0b6856b01a21a0c387824b070d08c60b6856b01a242dc1c3416d82da080c8c8416d930e15ac0b686e9046200643be877b01a2080c4058819253601043418f7d225a29d438984b3091a06ec0e1800f006203f403d805b0256026c5a3831505b51236644935a82db15ac118898701a200643bd877d04061bec5b886a10e7e1234020868303824d6c00c83a701a2080c37d90b70d424d6419b8fed0d0606d410090cd07d212cc0b6448d891a04b4020448d8f521f744bd8999133a2634288878f0d161a3412c8a55206108c64c382031f4200642b589070dd22dc465680d1091a4a6c3f883370e1a1c3c2258683096612ec1138231007623bc97a8031001e01ec16d805b05f6029a246c2030ad60064068848c920f241c10186fb0ad6034434181c1229d241e2b580d10032080c656848d213e00642b580d10406241c2468bfd0076112a5fec203195a010437d829f01a246242f0812502563fb41f4448d9096123440f4b718f7e0062483c56b04060344532890721bd299686f92cf0d05241e34181c3229d23e63bd8cac8c0f3d9c303487d960e25f21c2c70f049a0e1240ac14702a2037a2b5c56b130d1e4617c88148ad7080c828448f854a0fa21ebc773074a207a101c985040600641eb8cf10ad618843119289091d15ae00c820307ae123c3b28fb5258a1c3c3cd82350082140e1d5909087af080c370801907ae1884311860f0a06208c5c38a8b0b8a0944483450380320f5c30782030dc2187431186210bc603442b5850327562dc43ee879111f22ff402082a30fe20cdc1f783eb20720bec295802d02fd140e4c3887d245a183c31186210a06437c2df82a9120f14ac9ae87a291f346f40208505207121f63b289068ad700641eb82030dc218742f1882b130e15ac3c8ce391d1e401c918456b8406006406883d710561e44483922d0a0715ac9ad43d78406034400c83d7170e2a2c129868287af080c37086e301a2006435083d70f7e21f440f87730f2a1d943b8868311f2261c40f87710eca1dcc39f87bf14ca0e1c606850304a635a2606c78712ee25cc6f08cb5176648c2532d22d181a32245cf83ef07d60bec62385b5024a2992644c7f1066e3222606cc0d245a4d6a47cd22d130e1a0c5af88f921be4c0c644c04107de4d841f548f996be4d6a43ec0190f7e080c370887d1912261c47c8c0da45a30326cbcb8d12e923e64c3887d245a23e2644c87d245a261c10180d10d0623e45afc1c321bd21f610180d100321a0c3c8882b0f7e1b84387870d1b2e)))) (q (q (ReplayFast.packedGroup 6 0x19461384530cfa27aa229c6ab21c206843958db310c61d24229884e968f0ba419c89db13ba47943f38bb514f6115c5a34f2d8be236be0ae863683a71d2c0e9868c984f1d2c796868c91ff1d2453041fb80ca14cc68690e1034207ec014886311c223fa5a8c3910eba201a3e7c5ef270915f62be85bb0f761f3a36ccb510db227648cd89610a662edc4cb87a922091b6683286d8981325bc604897e951f19ec20890c5151e475c6138daf1bae1d1c1c791471415475e4c78991122a2b7c4a94c27a18a309a3e7d04d0f6e15f486287cf23ad008e5e780231351475e4b787e3102e483a547d17d13392306740867c85330a64547867c85330c2c2c8801b18ca43142e28a8b0fe60a640d88d8d118212741c18712a37f2fec3da4f45888e3d128d3c1c30cf92d464f68b510db227aa8bec9b5071e47b26dcc92f12da3a144dd47cf8f6e15f4068882f22fa4484062c82f0fea2a2c1268a750b7646f43dd8251194e11d43cf876904a646fc3e78c650b22078c3ea8499018a033438981990b664a7a3e7c82f0fea03dc5ff87bb066e33044b7881712a21f3c3f18db8a2fb15f42dd857d01ee20bc3db80d122fa46f48d3896ea37b171454587f504a246328d3cc651c5945f63dd917ca31b1e9c653852aa2fb15f43db922f198203444b7881701ee20bc7168a8b054e1e7c39f895110061f3a890c5c5165515f63dd857c994b329435a86ad129132964e586af12712fd659681c10432085414f81e48afb15f4652912105fa2fd48be91898b722a9a8bec2d9229f070c1c34b7f8a7e2dfa5fac0d10afa329489082fd17ea178489cc4d70cf544867e88986a23f25ec9738bf0a133164484c506d8cf64014952848b907a3d6c155848b0f4d32966528986a00b40147064d5f8b1e447a652c96f12e215f46af906d0f6e44843db80d1107644d44b7897115a226246698ccb071e0cfc1e08ca5100544d62c783030fa944ce4b78971224325fc4c492691305383633d867d24da383288fc30b0fa944267d285b4a18f48644c44ea5907614a475283869d0b0ce415a8e849abf357c4c350b98cf619f493681c303764332802c67b0cfa49b40df81b521993e96936867a9ebb19f433d926d1bf34bac7be87129abf1edc66990a3132a268c4c885ef19bd341e68389d7134e27944ac8df9123515f62be8986968320ec2c587d516823d7263bc83f0b1e357a37bc3d30a3a01022bec97d0afa410a34bc4470a0a124a2bec6970afa0b8c4ba8c7720f20bf418383090f7625f45ff8f510dee254c49a891505d6263237bcfa512b61bdc49e4fa58fba29527a8c963128a249417589c698ef1eec4b7897f12fa1a5c2be8f5112ee195c3ee89750a6631dc1818bff0f692d0641d85291682034c765849b08123e9263bc7dd01a231dc7aec83b0a521954092817d007a40143d34f518d2e15f44ba89770b161f742c78c7794aa2ffc1808f5112e515f62be896e85d70bac7ae457da1461f742be4b498556085c10c81931d6631dc1f9457d92fe25f4068869710761f542c7858b003e194c2be8b4912ea25dc52a8bff0b7242e2329c2ab042e08640c981e504f609e43d2865307e1428e56e8970a0db1edc4a89007931238fe76f89708d2f1edc34b4e27947e008c4fa4697930e1a5c8284d71a46228a26a0c389160133b602b811b01151a5e4bd87bb0d2d2a763d98a9d05b51a5e34b883d19da25ba683cd07147e26ec497896d056a35c2683d2111a824d6c6834d4192d62b744aa4adba00e2b6a65bca3f1372478465b4d0793ea2dbc49646978d2e1eec4b7897b19db26246838976996b26244b98f7b12ed1a5e8a880d10d2e0aac1838cb5025604941f94cb58bc22e8e26a87a68def0d145d14697a54a034434b82fd0f761f5482f86f70b2200745fa85e10f3644d42928475092d2fd61b990c68def1eec17e86970042165489084d10f364bac2da8cb52146035c0b6c05d12ea2e344bb40d181a217040b644a588a214445fa416d82da1edc252448d801612342da44a581a216ec068816d094a1eec296c6df0dce1b94350852d221244bc92b87471c5a26444c6899508a217bc72e452d8f8e3da2252c0d10b7605b43dd852d01a205b435084a50de21bb44bf8bff0dee25f48628e268def267451c8a2513be286c3f18657223d129629680d102da1bdc3758ced225e43142524ced9a82289237bc52d01a21bdc8368cc119da2662573c9af132e25845108a091bf2248a36cc6570e8e1b645739139229e44cc20f85111c7e2f3c4c8514f92b63dec4ab5139938612444f45133931a008c4df512f9c5a266288fd0e513e13506296816d20da1bac4ce8a391436259c8f387e30cae3502836c0d10b7614b492b8e2d20d914b6296897ea04f1f8c5db4e2793121d1c604899109222632604c747184d1b663a389a5092226a2296c16d01a203dc8628983094b25bc4b89269131103de4178f6881a325fc07b902702da302437380d1094a16dc95244a582da302437380d1094a499c068816d18121b9c3728021094a1b64713852d1312442493a911e9c4f2ffc897896f1c4e47a2897d31b12a514b641f858f02f60c24296803d1f99447e4a9911f12d9389e1a282631c4d1b6692b8e2d221249944ca85ef0db1447e3a39340a2134cb451c50d184f20792865ca370e8e28fa460cc61044e23047e95091807a) (q (ReplayFast.packedGroup 6 0x254485c829918e63ebc17286af8d5e24ca172c7ed0cd624cc4c4828f0bde1f3c7b8880116a23e543c787ad0a1600e447d82e50e750a664a889751ef60a6285cc98917e2261a14cc7b712ea0a645b78912853331cc4c48bf10f9e261c9338973053226027bdc7b71ef5428e28890a29ef73dec4c450a3851a1e3a836c4552151068e42e8863002e068c0f950278dbe19ea802c0f906693ebe93389829e77351c47c8db898e725f463989709c8f058431b43bd877a18ea639c97718e625fa683c3910e5a33ea1dec807077a1e3a639cc7312f50c6618c8a7e98e725d46398e47131217bc3a38e311a0d31ce639898285331bc414c4e479c8e1f140628f1590422072723cc7325b936e602083ab1b71389e54f8db90082351e6a381011e29140e01d86231a92140a6dcc03b0c4603fc6679379001e352625d81e89a8f1df41198f3b09761c52683c5330ac6115c7ca8b511ee2391a639c7c5018a31cc417881c98e725444c387b7200d316e400873f19d123062c586e50fa919162be860d05fa20fc30786df18b61f5485c86450c86230415183f104fa1e92460c785118115262a490c525b91526862857d0c22183417e883f18e601042a48dfc98e725d42be860d218a0bf441f861118e627d44f5804121ee1526151854923120fca639c57d0c1a316c2f18ba112e5205e40b896e98b71bac41d858b0a521f547d78fc6985f1b9c56848178b7615f430788170fba1f8c51f48178afa183c2f1881724151b660e08b2d04db086410a826d03c914b62d792df15150316062898482930b640e18c9a818b0314296897f0db243144c389770f6e052488f898891831b7c460414992ea1edc0a486eb196a25ea0a4c1490afa1edc316850109e6230641e879c829320f43db90c505fa15f40aa8149185e0fb236cc57d0bc6254c36c89670f6e409c4b646d98f6e38b437686d88c53137486b452d92de03142be87b71a0e316c314852d118118a6062857d18e61edc314897d13064ae473c4d078bc60f3a54ec7b5173e2a72639c57d0bc61edc62d80f7079f0f3c4b64c5ba146261a062c985004748640118c5b12de183c30686110bc603144bf86570cbe25d48268c731a0e351c13186e713023e949b24d478cae1ea45db8a1a9a0f0b0468386df200a2602683c9eb17422712639c83f0b1631cc1318ca9860e1bc43ea4adb82f6163c7e640c58f52183c2f180c514564c8c40240c58bc6183c3d4860d0582195c32f8adb195203141318d070dce19ec9369365176e28b2062c0c522fa27da654cca91a0e1b7c80291d91009341e90988049953288451986df20092b6e2f1860f0c1a184456d934513112b6e56d804098b7359490c80230c1e183430885e318b62644654804099ab2ffc8724ca99346263c2dd8ca917422632654d1d715b62edc4ce4c5b804616ec62d430d861a1f5262dcc5b130d31ce59c86eb1729316e3ee8975056a43944bb4b958b1614a47ad8b49803a3f1a59ccc7702f60c242c78cb70dda00847e64ae7860e2d247ad4adb90761bac2948b38951f0a8492e40c5934e3c444f24023a432008c4bf87a90bc60b0432b865f0f6e03148628a8f1346265c4cd88010e8e267436f906c951f1ea43db80c50cae2a3c2f18bbf147e432c4004a8f85822b6c3758a8e95b7178c1608b950dbe2a3e71686d9907a0c1c1558ca90c5a055463940c592de1edc314865f0cae0b040628cd51c5a1b644f589ef0dce23ce33e8f7d0e1d1b663db82c1018a38b43d48d490cbe195c4798a8f18b61b643738f5d270e28ca36cca210db2286a547c2c11c5a36e457386e7151d23ce3d485e3102e23cc5078bb7142923ce3d48e271a8d03163db865f0cae0b0456d926717f623cc37680c495b70b0471686ed1a0e316c56d9005177e28c256dca1f14422b6c5044d078582341a6a4c98f134e274c4eb8d4913c946f632b897c9c4f1ea4160935a804725fc011896f12ea1edc8628bbf1c4d32de18485911e1d008e4b79219196e25d42f182c10f6e38b40118c5b237a4d144fb51bda68a45f65d089d098b7164400d86f11a0218b40a9814918b5008e1608db922fa1d1c0114cb792de486493285e305821edc71686ed196e49344178c65237949364dc8f11147d32de1608cb724ce38b437680c5245e493265bccb71425240619c8900a4cf20bc36f9120a4cb0b043db9362a4bb1bb43cf5233854a06fc7e15231886e00c290cc57d13094846686872d14fe483e036854c99331d6464c4ce580363392904c7f7241d43c600490f0a3db18c407450c38dc2430a86dc37321b512463538490a2cf0bfc8b351dd8a6a4772225c787089525762e0895ca35720d4590cb210ba13d963548f64850713b4141507b8fc241ea84dc7d723552d264208b489f17040484d4ce58b123e2a1d9cce5076543c68788108a3d307046fd51bd8b7646f285dd0bb18ed479e1cf93bca0131a948044f3d8d6a3cf20e9c66303a515263248548a3bf0e7c9e051958d52465262cc02f18b1460632f918095ab1f8456a51dd8fb616aa8edc2e91e393cee3be8f3a83130a940c4444b8d0e112a1ebc82b07ad42f601f90bca3af1fdc908514794fe218c53081d3109d3f0e1828fc2a0cb132c21240638e5a00046f885f10abe018c1c582870c671e3c31983c49b3b0e346ce445396e6066c1748d9f056a1aac19c82cd00da) (ReplayFast.packedGroup 6 0x20ec376848b0dce010252ad21f130d122e07b823109160e2441d86ed061243d41c382a70f3e1cfc8268977130e25d44bf897d0fae307c52a448b81fe20ec3768d5f21ea05be66780a502ae05bc761430981ee08c441d86df06121834308848b1e62010465c8e771ed203e46768c590062149c59b8b5c9ed30cbc19a8fb904d62d7265cc6110dbe20ec186864319723c5c79ac26f0f493cc624580f70612184430682310dbe20ec89a8041197239de78b8c02997343d465c80f90cfa0acc8114cb98b7a3b0a245c23101ee0c24308860d10760104245857d9e2e2a3a245c23101ee0c2441d86df1abe007c308860d00820a845ae857d01f220ec547827706690c2611886df01ee20ec184848b007e0ed41c38ca718c70924128832c8dcf0e1c1538ca6891703dc118830909161b9c63185b90b7a0e1c5c48f3098c7318c36f90f510760104186910901f219f415988ef065a192c6004c6380421b7c87a883b0b1e44d488480f900b2318c33e80d9056623bc1968f17076a09bc32887a48dcf03dc36f883b1abe007c02082a116ba16f42bec2a10dbe00c454781bf14fa084a245d027258a2d52184c6df01fe4422118c0f70f8a08c4011881712a2152407b87c50046205c4a882fd107e15f4308860d0bc64314184801f2066122c4ba86e7245e261c88992630a6639dc8d446e78dce32e482d83eb04e309c4135870e99730edc3c18cb907d51b9e553837120fd0c2663b830902f6163c7e686e700412b6e1848ada9c5320fc18490a4846303dc2dd8387046216bc9609190890f03dc70e92dc846303dc79a848701ee38a42dc838721fe4ab41c3920d189e08c2710ce21125138a607b84870d2a0e1c11692ad258216cc5c1448781ee38742438d330b720e1c11692ad1da616cc389448781ee38742438e2923213cc60e18c969c533cc434a80f7199e4a2c9478f69001e4de407c82b31c513da625d92c1070d08c600784bb0b72111438688f7046211ca79ace1d23213cc682d83b49e3f3ccc1e1448781ee387401e80ff0b6a16e41c38ed324da051c243867b247138ae6a480ff199e4de40074d49807600f46a44e1d906220726dbc2a30f3d354670e89ca9a83079410b48bb91760cca66bc7a70f3a09c41564cb1805223442124ca5a346200c7a4892b2479226e24d849909a614ba36cc89b0359122e37383010db110066528a25128a1b1c4e3408f824e023a07bc7bb01ee25da193c4010d250a668e4832c81ef1edc14c80f7064e33042458dfd091603dc1938cc1053236dc4c38cd7264a2fc2245c97f12ea25ec19380f719821f140628987107a32d437589890fae2fc439f879f0552462c0168d411a450c9e07b90c525ba0a6607b87c5018a43142458cbb06be0bf40dd81c319621b7c41e91df053216646fa81010cf610c40074299838606ec3cd90270532003c193804099631edc07b848b05fa1f14062835f05b632ec0e190c5196247cc07b87c5018a122c17e835f1c560b6a658c69524b1122e3db80f719621f14062848b12f635444c4448b8dbe1e6c8138b130cfa122c70688ef186610b487f8fd50082003c1d091ce891720f436f82ab091635f43d34cb181ee43148c887b7131203dc658920907121f1406286951a4532c665887d71311365e2da80f90bc132c607b90c5130d1e2e0e091b281ef03dc4bb4299886243bc94740f78f160a646cb80f7196245426dbcdb714113c564d9820d1fb5365e658878b1a66365c3e280c505320dac00485c7151606dc3c04d9799621e2c69987c5018a0a641b5878b1b2e25d43fa87cb120a38ae02e8b8c9b2f1f14062836b1e2a46ca658c7c5018a0a647158cb119c308d4589870f0ece010407f833325423ee2658c7c5018a0a647158b1301ee3c7c0808cb1007a3cc4670805d1b2d0c9e080803d1e62338416b8fd519260c9a670c10100b633847c54f3180ee026c02d4f1f8f8a03147158b13001e3f8425d82991c561f140628cb1007a07a42f18c931f72135c47b84470ac538ae3db8e2a9c6b48340074e2b8f161f140628e351c561f1406282990f1638d40d981b71e6138d63e280c505323c7c7b48f3505b20b7c1818ced06660cbc1168233076a38d401e800f0f0601ec8c54f359f7212cc71a800f020216d479a93649ed31f140628f69038e472412992ad06593da63e280c5060206f471a800f25960c9c79a862d26ca324c2598fb8864f040466785b5064e12cc95e4e35897638d497592b920bd3c7e1b58f691e3e1f2c16c4f1f9e2a071c956911c9e2b06f4545478b8f6e1e2a5a8c1bb22d91e2e3e280c505321e2c5a886df165a469c89c8df59f7200c407c85989aa326043e7897e8f171f1406282990f162d4436f879b204e2c4c33e81bb0386135c9478fb9006243bc1da8c93001e01ec7c54b5185321e2c5a84ceb860631ca34ac4b325d64d9495c84ab0d2931ce7dc8fbb05b6070c040803096a325ec4c485ef205d1e2e740873b8d06030433e4299853225da172c6ad1e3d0a664bf8c73053225d417287b70cd626ec6a8903485cb1edc172444b869e1d2c3c587890e621cbc1e0863514fe37d2172d0c70f8a03146398299130e499c78a844b14720b948d0444b9e2a499c172844a853331cc3e280c5053226b439d89b917e21edc4dd473b935a499c78a89b5137640844d982e59e2a33aa14cc97b0f6e))) (q (q (ReplayFast.packedGroup 6 0x41cc60c46f78d86271235cc6b9143907de15283e903ee0952373cd1105991a5634a897c8dcb0a9c3d0469b82e22f7a34ac6bd0d7e24e2329c4630925192e942836704960cca02dc55500b51926762889a8a07140c6a388f90081140e01e85028c8b26d483a89b88b1f303c4824549897641ba245c67b1a65040e2da811f0205121e15687a0888b135c222447392ee47ac2b143d3872600e219ac9cb0e862722185c10106150cc634d87a0865308a4199430d807e3c02185cdd317110c2602082a30ede1e7a183cdc7142908c64d98ccb0ca508863dc808f8f6e023a0b7cea9138d030641d86ed1abd023e3dd802381ee1f14060808f0046205c4a8883f05fa23042a4408f81ee03042c5808f04423c3c65b86eb0a520bf45ca860d20f20f4c0b7422181ee023c41f80c10b1632a41108cbb06be0bf48ef912d11820fcc16d91c902f633b4199422181ee023c2dd80c1044208c41cf883f0b162304858839f07421bda13ac83f0b1632a463b8b488443023c65e822104ea34ca14cce21125909d607b808f0b72348a110c0f7011e03040b7c58b107e1b9465485b921fe19ec196842d1fd1023e07b80c10b16023c41d86eb0a5205bc1108611028e19520b7c0f70182023c375827502de2d0213ac6eb1d49088678b8f35076905be2dc93c8811f03dc04785bb25b9023e047822102de0304372830682df05bc07b42218442023c07b8275053211ca13ac08f01821b9413a83078cfa19ec0dd81c3086e37d213ac695251d088604780f70182162c37883010faa30bc4188221046305bc6994221811e03dc060858b185e1bc418087d5106234cc07b85b9251d023e04780f71c3a261c7d0816fa55a0e1a047c487011e03dc70e80c10dca08c2047c22101821b940b7803b014e09d4080805b011e22ea13ac03b007e312c00781d9036a485a0b7c0c101ee088470e86e502de01043068ccf166a2b04198416f9c3a184407f816e844303dc06082210dca3874118c231204619f2118c67d11de401415942218dca03dc2c5801b1abe0c2c418822100763f343248ccf015247c2110c2b103ca06d462e8f870431030607b87c504620304011881712a219142a440c181ee08c4060822119760d7c17e82db060e0c2400f8ced066647243768274861331dc71486ed00410c1e8a78cba8443030411880f721ea08841d0839f060e0c244c3804112ea0ca43b38334860f03dc41d86df0b1e0102110c23101ee43d4060830d00762ce41838309151e25d4110876906530ca43d28972844308c4060830d01ee20ec15192030a4e19441104307854603dc41d86df060e2d7413b90ff06590c3611880f721ea0304186864b130e41f424580410ece33ca329d3bb1431192e07b883b0dbe31dc00f82751c1a1e142c7d291194d0c3611880f721ea0304183830900420c3483e8ccf014a311402083358a424a5c1c3430da176184456d430990761bb45738d5f003d0c1e07b883b0dbe31dc00f82750f3a149c87f90230e0d09d641d83070ca63d6a060c0f701820c3413a827704fa0cb414cc5b91f7109d607b823110760c2419a830d01820a6413782750f3e1a84589858f0a4e3ee48c391c703362fec4be8973155625d22c7c23101ee03041868309066a20ec600829981ee11cc7dc8527053111ce197832d01f204048e4878086532d2c4be430d846203dc87a8a5513110a6641d90a1070d030619a8309046203dc87a907d061a0ca42c780c1076a333c2dc85bd1f720a6464b40c1818200f4239878519c216e447b8fb9001e48341c3458f81ee08c41848335065241f4186858f0a4e14840208fb901fe0ccc2de8387239208b45c487808b1f20ec325858f076a1b9a2c7c83b007a1b9c0a386550b7216f41c3858f0fa62e2464b81b727851b9e37387a28c9733842dc8fb90f464b1471a82ac865303dc118907d061a20ec194864b0f260ed40a387cd0ca9192e19480f704620ed407f864b166e0e1c12882490665192e19a8309046203dc87a907d13120ca41da814702a200f41c480210a4e16f41c3864b216a2e244ba897d011a03646528f50865303dc11890f506120cd483e830d0d420ca4245898700821d9c4b989750f4b3d9c4be432984620cd43d286e701ee0ca459bc0f710761e8a3d2c0f70afb03fc12f8386861b0cd411880f710760c342be83b5007a03fc3d287851a92338400785b9070e3ee490647a58f3a149c7dc908d066515f607b823110760cd487a857c861b0cd411880f721ea20ec3d2830d0afa0ed401e80ff0b6a0e1c325879d0f4e1e14385825106652a3e4f18a1f139e25ac4a682eb12591e9619a8021046203dc87a883b0b1e261c2be8389076a00f40b9815101b216e42de8387011a2e2490682510f3e1cfc65f904c8afb15f4373cc63055915f63cf848b194e0102245c03d1c561e1219ac23101ee20ec3768d5f003e0cd4306861100820a8424583010faa085c321827b0f49122e11880f710761bb46af83350c1a1844020801f0afa43d441d86e6866b03dc118883b0dda357c00f848b05420cd41808b3704310cd6118848b007603dc41d857d0462122c07b90f5054203dc41d86ed1abe007c19a46e785421bb419aca8f007600fc13b8a7d066a0cb410980f90565122e07b823110761bb424583010dce1f5259bc1bd070d1b9e1c3864b054e1e9a245c0f70462) (ReplayFast.packedGroup 6 0x14be4c084db8e32261c406881c88e31c6c6ac41fb80b625d204bca43012e07ec644899c83f742b45fd847113ba27bc4d98a191446266c6388e0705d20ce415a81fb059911c65fd86db0e2e27ac5b88996812f095c4c190ad062e1fdc73a89dd13de286451187291c0e14cc70f8da10e5a115c686845510c62a0443a80971d7e213a213c30b0763271c3618a2486232a2c2d88aa083d7274c4ef89bd1dae276a080ca0b13ae270c5d089e881e71e244c1405b80b607ac3b281010f6e07f486f80f310560ec2079d0df00b607ac3b285c31b462fac21385c101e60c4400783850e1e3df45d8431188e207aa079d0df00b607ac3b28da317d6109c3db810103fa16fc2e0847109b6003c07987bd130a295c38781e5148a3df4124852f062208443b789868a5f026c81f44db83d61edc080805b03fa109c3b290df0082147c25c87d2884f2e240f543b185521e7a064c3ef01920faa0fec6d5040507ae02d810117a21fba081c6a512f9016e2db805a80f31afc4a4405b80b6040421c85c125b9016e48681010f6e2d2c86f85bf0b821ef402d83b100f2002c03f855b0aee07ac068867b03fa109c3bd8102884f14bc23a84da83fb06f45d8833725a907ae6a388f91f1501e6080805b076224345a587bd0b8216fc86f87b70a92034403c867b0a5e109c39f81eb092615540fe41eb9486111c0f541fd8cf623dc24b84db001e06f411582dd03fa06620f5cb5f10fa07aa5afca1f160e28a22a4c5c11e76243202dcb4b0f7a016c068867b00b617048344427a1be2fac6d2405b921a2d2c02d842680f300f425c906e80b724343de85bf020200fc01d8d470efa14bc06880790a92002c3df870d014e11d42d9805b09251526486803f0076351c3be854925b501e606881010b12156c24980790a921efc23a4b4b8b5e437c48692df152119fe374867e96834ba44a84aaf837e0842541c305196529961d4850c921b17048c847cd8e8225fa117cfb9045d1e6e26386348deb28c432c8a1e8a63118c20745038f7a2fea26dc6f51f5912364bd89131fce25c2200c3a50efa207a080c7b7130a16dc08041039b4600fc25c8103001e1c4403f8f7d254d040608084010eca1ef43db8203091a00f486f85bf0a561f34387448d820210043cd90df00824b3408044719a8e109e47c85c11b7110063df87bd084e1edc238840123d2290a238c427091a11c43de80d109b641449878411168103f607e85b488e3109c5ca81010f6e437c01783670b824a2c1d18c0e884f1efc213444b8a224c34172865723061cac34582592061109e22583b90a0617043de848d01a22e543fb84710a621cfc0208b39061624345af830b025a1cfc06885470b3e109c532460993d21244504442786164a349688d950a221cc472d87290e5e23ac53f8895084e144463a867d08a2113c0cd895b0c122abc31d82ef02cd109e4f5845120da109a532c73f132a26444ce84510922144423e8d7f132d243650989cf13ea28dc22884910a2231d450f45318a0617043de810112fe261c5af830b0a622efc4b3895b12be1444228847d082229944864531861626544c8899d08a2144423e841114ca41aa238c48d02021ef425c81030b7e11c42988ca088971efc28185c11c721ef4281844b12fe0c2c541812d0e7e136c5a587dd26b52d2e4ca8991133a254c4c58b4b163a1cbc2f687a9190a428a541cb9502022a0c225c5030b821edc425848d0f7a207c3df8a45071238e44bf830b130e25ec9ad92d10f521f744c8895313162c748ed844a8a07040486f85c1183e0e8c1b08c4f0a05307e2e08b950f6e303e42581010b82303c3bd8db8981f0404246881f0756241a5efc86f1cb52e560808b89a59a437a40bc203102d109e23e873110ce1ca4467842696f7209c5b0448d8c46188402081010efa12325afc957177e26325a5c99516932e944ce4b398f7a25fa3e9c7110f9b09243d0448da1be16bc681430b8d561ac44e541018b6e04043db898482031efc24685bf0fa6170408087bd0f9a034486f830b234e34ca3e9c48d0f7a1f3408080d10fa6136a59bc2a7037a0862560cac112fd1f4e86f91a707651e662828b7a891b170408087bd0f9a03442df90df0fa60894185c82b05524632112d22d26b648b45148a1313ea273c51889b912d6268432f86b108a22ecc34787550f3104063db87bd0f9a437c2df810126020e8c101882b0552207c3b88d54820316fc86f85c30f6e08942a9855902023ee462c864b250a0b6c1d58059037a06040109338820308943db85c10b7e437c3e687bd0fa6080c57384330372003c080830b091a16d427787a1049209447ea42258f6e17042df90df0f7a1f4c101822507520eac59b8b3916832d7c3424b39847a261c9208ac113021c7c4d78bbd0e3e0d4c4f589c5141201043928f2d176613649cb4b378f7a1edc1018b36844b1ef43db8203166e3ee462c832d010a089412582490452007c7e78bac966f19ec573c98726ea2b9c3ec898095cf1fc45b4907724452b6e01080d695831a9435889c494ab0f5c69947d38f6e1f4a460c15d05191f363e687bd0f6e080c3f7867b0876188c31080410c1e18842958773101a1e723ccc7530f31205e3b9882b1b6d1fbe2e09150845f01041178fb08fa71ef498041b9837219f23e6c7b70f4b1ef430e93008edf4d6c4a887dd0fde)) (q (ReplayFast.packedGroup 6 0x1ef43e6452f808214b607f83ab0b8a3b4a283c5ed1c3d12d636186c512710d7638d871d06b9100e02e8f2680f3100c51a80791435100e6668e91129508961128a3514361af44e54225844a1ae44e6438193ae299c50440c58f6e0312118c38320c20a848538492844b1adc37b41038f7e25da062c7bf12ee261402d80710f7a040c4ba80c501a240d2062c0710206031411283d7020108be6f48970844b031496e41038f7a016c062803f00e2351c0fd82250406040c33d8bf909ae365a081cd47045e040c6fe422f9a8e2fec03883d70f0e14cc2ae825700b637f455e822f141a4cdc5188a191366107c2108f2d0e6a216c54088e702c648d2117c07107ae08bc89d89b8845f14cc6a38bfb1bfa2af403883d704ae261c3ec822f1fe235a42f88bbd06a240a2112c0c50f7a351c0fd82250462351c4c04231a09614cc18b8d43146e3c945de8b8d1de20b0c39290e6844b03146a3807107520ee4425881f04ee0cb419b89811a862ef451b40d58cfa06fc01840c58f7a01c406a80c5250625c206ac77304060892062c0d5018a260a06ad2cd1515031602d855d0f7a07ec11880c501aa25ec335825712fe25bc4c0830f8a661aac32f8741163e441c5da8abd20da0c8c2b28e31080503564c1825700b615743de81fb046201c406880c522c21df44bd809712fe00fc4be84a512e6033e02d870d20c20e0c25d84b308ea0df415084930b2e033c06a82da812f25fc4bd80970bda0c3a04bc5330772158c04b896e864717c442d88d120ca2e6a188c71b214508c6118881c861f17c42998a6112fa48444a842318fe608c2112c82318060892150d06122a908c65328a8a844b1dcc411881e815b14cc6868ef3051a29fc19d83c080e32a4430e897703f601c46a380ad2506178c4bd83b904ae261c4b787dd0303308c5c68e1f1b4218d431b84dd044902b605680711a8e04064b8896f15ba261a04bc457012d02b62968070812f36845ff8a4512a20ce43bf82cd1b3e37c4443407180b601c43de808e80e301c430e805b0f7a025c0628101102e48aa04bc7bd00e2205c30e809713de01c44f892832289025e3de8071102e1ef403883b904ae178c04b8181015a283c5168a37144a1f6432f823114861acc4a485331e4a2e345de805d066e0b0c0ad8a52846314cc6118b8d157a36841128636815b0ee46a18a0d14462e346d08e1f0c6e02b422b81311a290606941807082030e94188409780b627744ef928318d901c63db861d12ee1ef430e805b00e2178c04b8975245a08c46b88da1020226cc4cd8add1461040622b82570202261c5cd8637177a1e6c0c08c23171a089609880ad068506067188f2d044904065ac8a12812f260402d85e3012e1dcc3de820300e2208c18f81810a660a8432f810112be0e044ca42a192c6266415a87e7224246fa0c0c9d7020337443ce407182021ef404b8203061e01c451789b714761f645b48969030246ea038c097061e04043de82030c3a01c44f789a913ea1f645b4895b03024432038c05b012e0c3c08084770f7a080c3c385e300e2060462b82571c3e261c9208457045e28344d98a191c621ccc39a8638845f1f6438f89af14123fc45cd8bbd1e5a1e6c112c3511501060631186211866469c1178df480e3016c2f180970f0e1ef41878071020211dc12b8e1f1b4225ec5cd86350c6e1e6c26e8515026229aa038c9d713ba47944d389db12b2278c1a782e90fb21c9c3928c2310b221ac4318881116e01c43da856305720adc22a884e80e31ecc29f8b7f05960b340ce807102ca402a080c61d012e060418f81011d1e167c02d85e30c3a1ef404b8181063e040406282250a6638e45b68d70844b48b44eb89d313ba269c4ed898f137a278c19f86b1184a114472e8c2325f21c0c39387b306463a247294101812e060418f861d04ae178c08089e913de26a44df89f50fb21fc431b835102ba141a080c1fb03020c5c02d8097063e0b0430e87bd0f0e178c29993a10202387c93d8b9b0fb2308c5de86350f36302c393862921cd060630e87bd00b612d40628225096a025c3de82030ee6208c3cf82a12242060225ac7bd0c3a178c02d8975096a27cc5138ba1139912d602d8097061e18744ba87870a5e025c25a805b0f7a25d410190348a5f256c4d48f9b13e912d6573830f87520c42118ce1f1d1d060602d852f0b6218745ff830f030208c425a8a1d12c226bc9288922896b1f9c32c84b521ca24044ad41818042187402d85930c463f3409281808b63267c4cd8997131a492432c8b8e8a5f269c4c789d912b2342c49d44db92661aec4be40978f6e187404b897688a715244c140979302260c3de916f0c3a1ef40fd85330bc6159470f91610cd6025c1608257260211dc4bd897f12e238c420184db12dd100e22a85330fce1ed415e82bb109e3b2443d88cb012a01bc832854e812f26144c1859f00b6178c30e87a50f7a025c29785b1080627b44f489ef1322256c4d4865f05d20ce488385390a6e38c422986350dd2143c6f38c0c880714bc3de805b0c3a16c429993110bc6387c4a885e31b42095c20189b31446266c174833908ae0ad47428d9d059a019444344038bc6368429984030cbe0e044b744038a6626c490d89990672367415a83811d0a0b34201866700ca220a2d8c9d713a6269c4ac8a49168e263a2a4c6ab12fd) (ReplayFast.packedGroup 6 0xea403b87c10151026e36e8305003645d405f809b02a205c40078c9f08c6020424d849909a61876553848f0061183e0ee829f042d17b628c84968187485421b8680817f030c36e80bf03e916c65008a0f1e6e27c2296c9fb14123cdc4f540c3860a02fc06182da867f179419f40c38a5a013400d83050c0e030c2c0858d01220cdc1ba835f0bda16c4155882b168a34dc58d83a715fd17b602686ef0b634b4c4fa8a131e6e2812296c01b060a02fc30385810b12163404885b10a5a0b8419b837506be17b2303c6e917e917b64848f4d207916c615586ef0a5a3f0a2bec305167d14b60e085810b1202fc2c68091060a2cfc29686ef03e914b68a18c2b121214cc2b2903d1b96390c8d644f59a820f3601f803b053e085c57f83e887530c1400d8c9f093612640bb84d307072a9c8b2803083eb006c18282db03ea085c1ef8b3f07c231948068c9f070616342c087c3009a175a1c1c30505b6006c0fa821707be035c14f82ab05ba06cc3c88b3f15a20e0c020809b0752003a1c1c46709521a7a0fac30505ba06cc16d835f0f222cfc568801b03ea0e0c84c8c9f0b1a0f343de81dd0d321a748bc800f09220edc02083f10a32210c67c8496879b0c1416e81b309ea00ec0f24383860a0b740fa81b305b60dcc1b8835f0f222cfc568801b02f605c41e683e318ca14b406e8ce50b0216c41c1803f04f61f0c0268627103d0e0e6da80410a320e0c24b84ff0af90e0e1c190cd0f4e34ca2d8c30505ba07d416d83e3167e2b441b8835f1b6a1a642bec70f0f3e34ca296c01b018614b40ee869d0082146424d452d83ca00fc13d879f113615c423a800b015113d618282db06e20d7c6da8b3f0036426406b8c9f0ada16343e181e5009a00fc13d86270e1e2952254c7771a65124604d817118bd0ea6231917880bf0bbc15c805e867f2e6c591863508223d12195c4f50a021952158c375159508c6536854e843b2044409815684071a0c0e181bb219a07ee268803081cf17042e589930bd2265205dc0bb0ae5018e4f28fed144101363db8985040623e4101821d009a018c30787bd065603444c18765070e016e584879e809b080c10e805b0462018c30787bd0f7e0cac068859f0562039c2dc84010752124440c81fb008212a44bf897717fe1e1c37e80630c621fdc2cf8533067e4aac02644a980c6183c1c3817508021ef402d8aa707de0fb4152824f04924ccc17d91a514ea491467681568923018c307859f00b61ef419580d104621efc07384011ed601021d4c32b12dd0cfe778854b1afe4b4a195c2311c4d087610188f90439013639887dd0a66013472d421d80c620a410187bd1306018c41688251c4e183c068805b0b3e1efc073c6fd0c621fdc4c3897712e225bc4bf91eb0fba0cfc35587311cb61cbc7f8872911b625f402687b1057a0aec55e884f0952115433d8411080d0136475887711121ed43308663109e4c2c0268de301ce181a101c7bf130225dc10187bd0562018c30780d10fda48b40fd897f0cbe018c8728bff0e3e25f48d383868407260419582b1043a1c643de83a90082260c03182030921129649b82f7122d124629087710f390ea603183ab0af90cae031860f043a0ac419587bd01a21fb48c887731806207a195c21d00c6183c1d4881f0ee63e84158c987046316ec031421d80c620944149190832f05c419540fd8dc214aa031c7b700c5033e8fc8780815b1a14038c4110aa1018e3df8985043a23e4031852d12ee1ef402d807101a202b2031c0630a5a040484f806300e208742968101018a41440318986818b20ac97d4097832e077a031c21d11f225dc10e80710a5a016c04b877501a2018c056c67b08222e6c4ba4063a506087403890c9012e1dd452180c50a5a07ec068873f12e225ec4bf898312de01044be830f09223ffc096865712e607343458447019e0e2c0e8893300c60b8c158911a80c71cb42998d0d0cae41b418780ad1de6451c0318b8c819f01c410e8533019e25ec4be8d0d025a260c530887310de22947af80fd05e6129207ec05b12660754118818501fa003a252c28f078e1cb40b18a7e819f2f5c47b4097843a01c494190c90a5a016c06287bd0e1a034425d847512ea23cc4bf897112f6260c4b7897d094a25cc0678231012e25441c58d608a5b0874038852d103216c425c92470e2916c654f852d843a23e42968071043a38ac06280408a5b0874296877b153e36ea296c0c50a5a241a2c9cfc303260792297c6590f6908764bb87bd043a14bc4c1820303f640d48a8452fa2b60876941821c8a0f209c56c435d9dea421a158c01b05610c8e1258238843b08744c2431f83820bfc16c421d930225dc10e87bd03f60c8c4bf898312de197c18f87e719a90c8e10e8cf11305087610e8980861f115c283421d8f7a016c2cf832312ee25d42a4853312f625fc3a0865f20da2af44b8896f0fce1ed415e82bb10aa237c38b8b77043a0c3a191c9770f7a152429787bd1cfa25c41b58a4f00b625d44bd85330cd60b0418b87ed0fee25fc3a0865f176641b455e85ed1de60c8c1ae8c2686473bcc191863702ba16c2297c9710f7a15243de8a451cfa07ec4bd866b062e03143fb852f09b2164c2f689511de613644bf865f20da3cb438d871d151a451a2f6c97f163e41b453d82650646368409e839c8b63298438d8d208b27)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a61ef82da81371104065803101920c1400d86dd22ea026c0f48463001d07a6064830500361b748ba800f0032006c06486dd0b12163434082a10a61073622080cb00620324182801b0dba45d426a857d00ee003c2318429092d032e06486dd03d1032600c85810b12164406480cb060a2cfc068805d0c5225d2065c0c906ea110400c85810b121644182801b039a0a9414f80310afa01dc06583a9001e07d43e18827074e0fb20e6c0c9060a2cfc7e181b3060a006c10b80c906ea006406583cd03c9032602c83050192017462f81590036181c00c85910b0216340e686ef01a2242413689f5165e2812136c6371a5225e42f2905283eb10a4020845f0bd90736064805d03e90326572805900360c14064815901ae01dc00c85890b020734223827908820c1415586ef1a6e02fc7e1800d20e1073600c85810b12164418281cc819300642c085890b220c1400d80c9088e181c0e6c279055634dc0e6826d13e627b460889ea84db09b45c689e084db2e344ec8c1113b5032622082d7019200fc00c85810b1216342c883050036181c136444180b20c14040817718bd0b5e182801b0c0e00ec00c85810b1216342c8826d84da0624155827998562e348a14189860a006c2c98216819300642c085890b1a1644182801b019201dc020860707060a7c0c4826d8dde034413641898082085c53e8273186e0a843889190819300642c8818901920344020805900360c1406b829f079a0b5c7e140c9803216042c4858d01921ba4377826c8193006c18280c9003216042c4858d017e2fd413640bf860a006c59b80bf0061062600d8305019200642c085890b1a032c3038383031209b437780be84db242431b86291a3506262c8801b01a245e400740bf8036149424b809b8852003a00cc059060a006c06e8b430b622a0c02e808500ee05640b8809b003202fc064827904da134c0c480f701a21102269c0bf00b22a0c0b8801b060a1b74307804083130624220cfc70932226c2698b37006109b602c801b060a037403b8019150605c405f80c904f2026c0ac808500ba16c45a1800f08c611040c480591506006c18280dd00ee16c404d8019017e05c40648279001e118c7e3826d17ea06f4018852525b9110607b80d120c63f1a13cd04f0ae502fe00c8059224a09e400d830500b2037404285b1168602fc07b80d108820a94018851909ae1272220c27900b2006c5a1830501ba021407b80d100ee16c410b8fc30326003c0de845f22f200c213cc5b100361b74233849b0a3200c40f4c1bd054a3f0a05fc09b00b22a0c0ac801b060a037403b808500ba2d0c0c481e915a202fa0f4c30500360aac28f82171f86126c0c9845f001d062637486ef017f07a448486370c52274c4ea85611645006604d805900360c1406e808500ba006468084fd09e61ba437786dd0de2034424a84111856153c29a8a0513f61ca4500401980b22a0c0b8801b060a037403b8b43013a0324827801b060a0164541817101922d0c2d88019017d03260d99149008102fe00d830500b22ad406e4019813a00343e087bf0f7618ac00c826d22f2474204ec627009a18b204dc09d013502a60de826c813b01645418375013a0f6c3fa409d80b22a0c00d830501ba01dc04285b10752003c0b8845f00820a7c230846306ea032441388330f85026e00d830500b2037403b80850b620ea400783750d7600c40de8189054a3f0c36e924a80b30c1400d80bf013602a437486f101a201648b8809d0b6211041ba83a9001e118459f82d9017206f4100803107d210a413c84f509291106220861d04f3016404f809d013602a437880d1017e16c4082830500361efc311829f04f2083c0c481b30062003c21484b11bbd188e02083b708ca0d7c199822d046a00c40078429195d187605486e9243916c618280810a5b05dc64f44f5a452103c26684ef0981110602c809f013a02fc182801b088213d4230849522ee02fc182852d193e05dc1c1452d860a020405c861c89eb003c0d991490082119424a851924ed110602c809f013a026c182801b088202e40bb84f500820e0c214800f0366452227ac03f21ba003421481e5031200c2220c05922e202a4374844108221bc404d80d10dde02fc182801b193e0174040861d085249140c287bf1856433c27a884307da0d7c2a792a90f5e14d429b8a0514023f7c72d4059817e0164042855b09ae1e4202cc09b01521bc406886ef0dd202fc0488305003601647e6815902f602e459f81e9921218e4484852d0b6243f42b384471736310c31e40d1809a006202cc0a90dd20164377809b017e0244182801b007a00ec0a8817102a6327c02e80810c3a00bc311844708ea103406885d11856159c8a140d192ea03440f48ae90bad034606886288c47054430e8623248a1aee21486b88c47054430e86e90c461ae626a84948c73274c79b89d48c5318842a64623801a2d4a310c5350a66279a27ac52316a612521d4c1b306ea4662054c09b017e0c1400d80a9007a027c0b88bf5201a0ea40069058875302fc18280a902e2327c040809f0136006c01e8fc704da06f426a8030815307d404d80bf060a006c0428077010202e427a92450752126423080a889eb00340d98b2d16660104054846520ad0ea69228429154e00c415284f4813702fc182801b0dba183c04d804108ce) (q (ReplayFast.packedGroup 6 0x165603b86d30b82023a222c82f21f10bae175895a856300f401d878484430e9c1f740f7a22e266c3f489fe80ef23cc41787f502561edc3dc87bb00ee135c0188ac51512093412893290f4e1e7c653873f01ee17042e58d0516ae1c4c826922f101103de26b8445004614a42ec40778f6e20bc3fa80f7005e2e8c2e785c50ba613543ce822113121edc3dd80770b8a34242e78d0505624ca439f8808844320bc3dd83a90f6e341411083dd05560f7c3ea87bb12ea153402e89770f76387c2b284470122165465b8fac8b2b2b6c2ca42218256335c110837e81ef1eec3dc87b7105e1fd409588f300620df45628a8904a24ca45ff879f0e7e03dc2e585bb07524134684880911ee34944f685f913f923de74989fa81ef20bc3cf873f0f6e4ca43dd80f71a0a4134684880881ef1ee42e080f691e71b7c41780ce82370dac793833300ae046c3c048eb82f621041f9473b8dc230ca323c64720710e3615183a507e10e2e2e8837721390cf633187b5031e1a3a19dc38b071a0cec19e417d8d061cec0be48e792b6347c2f7804d12d904de040813684072b4c3fa8aad0256080a03dc07b001d237e5ad8cd6890b12148c740b58c2e02d2465cced05b51b1e3638f20855f0fb41f9826f055d220e26884d71c2102d630c804080e702d405b804500e521f638784fb0e2521de68c8562904304541a145d78f824c7a0a6c333065a05341da42218442175c43b8821105e25ec4c189790f72146243bc97b12ea08842eb807710ee25d43dd8c650f6e32d46b2487792f225446c2891290eb43fc197484b8bea2f7a41fc23506650e563ae8395100520ce3308d888cff10e433f483188c6124e2158492903b173440cc67d0cf6070c570481787420cb2100c20107e5204e36b82ab042109e617c8cf7154e09e2031c063233d13363b187a1099a1c32408c5270f39203636b8c408fdf43fc1d083ee8fcf20e456283ec85d7247449e89bf13a60bac4f547d984920aba378c58d00361bc23e9c19303bd1f4636a8b3c800306840008f610596045c6a247cb8fc61fa43e4c9bb009a26aa3e3c80104d220123d2c30515d51e6e3748a568f1726247c689768d470bf441f87d48c9344d404292d91acd033e33d84d71655022e4c1897d0d4625fa03bc08b0fa20e245698303104220cc41880770f761e943e9408b819e1a1c045800b15a620bc4108833106201dc1b5878b0f9600743dd879b11760cbc3e387c9076a19ec01e864916a91e6e569836b0116015c3cd40cf8f76033c69347d39a0a0cc2067c7d3019e1f2e045836b1762070c60b40cf86d601dc5698821060626243e582db19da0cbc1c480ce8f971f2c56947d395a6208418187d107121e923e8c08b00120dac574805718b23dca3e6c53b0b4d1e964c480cf9e7225e2045cad3105e20c403b836b06063ddc0458c17045a092c16c817d0fa21a148b0408b819e0654125808b02521e6e3e582da8117022c01882db1ee6135c3e8867a86071704110407786d61fd41b5830305b60204766822100ee1e0416c8195049620cc410879b007608e40078031007a20bc258870d0f721e0a3cdc10511760ed4197478186d644047df477d8bd23c421adc7a90f5a306433b82cf022e091c1ad477b8f36152a059c01301651dd63d882b7057221546bd88730eba1a323b7c82516411c563f28ab88e0b20947d34703898a16aa37bc53b0bf2168c2b183ff094d1bc629486ef09351b6e15586ef18711aee155884115f118e636b8f6c8c5b1f84314c5f9176d189e0178cd68c47162c3758ec68c43129c2d2461d88a22322303c12b0bbd17b62208e37140916c6034854c82fb135c16f91f90ab21762092cfc7007a340432a812502f911be095868309ae102c5d4803083970be423740cb8fb614d4791854b048e045c265886310b200a444088d111fa16c42f6806f0586032c0e587b48bdb000c0248fea8b6314d42a584cb0fb6107c2098737019601bc02480470f6a1c148ee40cb8a96132c54680cb109d164e3ed8003008e477474e84e589ca129a2c8c7db0af9163e2f785e50afb26242b0c04d12f114664bf898909fb1d1c5ec44f58fae43021c0c5350701083610689b280ab241402a858e8703275c1c0854a89e727a429989d689a736ac02683a8895325c47e0898689230ccc196814d1e2d117e1c4832d26510ea61d4862113a511064e7841f143d0ea63108c3a866324744f48b9d13510b5e01f82ac8543097c82e832e84f349f4018426d932a2d244c641f7a16a359a0fac72b152907a61fb8458839b184c89241cb9db63902065cebf056e1cdc33387b48193111c82a40c390b623642998da10ac6221c001845a817f48cc918409b88c610b424b405980360c143078019055645fc7e181db008205c402c809b0056092c12981f707e6205441b88410b12178204dc01b00320aac182917f1f86076c02c80310396026c838842d1ab5026e1828075092101660178525039610dc198849680330c1400d80590882032436e860f22ea032c0188019055645fc7e1809b008205c406b8077017e118c838409b8a4a1db43d04019803216240e680cb00b2032400d83050dba183c2c6809b00ee124402080c318be119c15081e9042e07d41af8db504da1c44699426d8036032436e83050c1e026c03b84910082030c0e684a883eb0c1404d807705b5) (ReplayFast.packedGroup 6 0x239e473895e94871a8433d8a4281e308d411680fb01e212c40184dab82e2424c5414da7842e08640ed8eb29b4b2dbc4ba4d9fa12e1c32239c90d08e536762bb84391989365e5529123008134de1558d369b13070416c4d37860a34da6bfc00f006135c64208ca69ad31f7c4024d61977632fa6afc6e316b9356680d81bd1acd355e2f4932e8c4f19f474091a70cf637e43138c1724d9355612685d09a9339bc1484d479c96073c58284eb08b1351679486369a830bec4754d33845a0cca694c2a50061349e33d867d087606fc2e680308ee7035c06d858d00410e361c680b48c0f1dcc05a86068f2b20a440f909f1d4e30423c9cbf50611181e3b880410d0619f4414817509ae01343ca8793044219542a986069a471b8c6204d2189f22d5c3414d1f8a22321a1fec43b23190fee1fd83fc9a3720e45b04d19854621040bd8c0107e13456017802b0bbd3446546854b241e3b3a681c6c51471340664e90de99f30df416f805d0aa133de1618be899e3142c2f386348d7315dc8ac855b198a0074921803108c21ae2672d0d3253d338664287ab241d335636780d099a717ac6d744e388b2138c27485a2999f1974666c2bb0f69332e3fa80cf0d0611bc3748b54997b2164433888f10aa0fe478340b7822a045c05b4cbb801a034a619c7251865301e129812700611f5650085e9141d1e16291843709391e0e7be803f16ad1a5e2088d5a8c5f25dc5cd84110c6a1a5c70f46278cfa37e433d8b57086e10b401f8f7d01a5188e20886828b17021463a44fb9f661e0a092c1750fdd034e387871309f612f2066c6eb107614a431380cd0dd620ec29480770f72023c2ef802b19ad0336092858b0dd620ec3ea852901a6156c0668eca81a720ec37587bb0f7204942c587d50a521edc2158435180e188c06985b71ace19543c2803f007618ba3c2c79d065612f43d3878504921c4a603cc071d890496294883b0dd6162c00e87b90f760492531c0950126298a65cc09101c64a7a65ac113150132ce3a08980995f271c3a089c89953260c4c08bb512fd32963b1870e9943106433b4c9780f64a7a644c375190709bc16c4c77969221bc7848e9a8543369c1504c7585ba070c75882da8f9317942f787c898e3129c2d14c6d8fc2443a356c6ad1cbd0dee60b837b182e070c16f8c170386156434148ff805e40ea3a5c74b11fd319e13e91fa83d7276c4ee89bd0d5a07aa632c9db1dfa2492631c83b0b0a1f5262ec9330d523592103c6eb0a52162c3d387d5040e049262bc53b0bf602542b24c4588ca126a4c9c2ff1325310e1c98c82892711842494c3b89fe1e12133c68f04ce1a2a61cc3931e3d30de37c879c97cb402480e8be50bea21bc471923497cb308c731863a809f17943f882470a7615945f286370f6a169c098804f10c60c6c8a64c338e4e4e147a48ebd1709308674b8d669823148460843c585260f125fac61917e9307e6e784a698332a9457f869e982320ac6ab4c0f8f3e329c3c24c0789fe1e72184c841154a3d0c1844bf5874e44da409c1b310252fae26a852a87972a9c1e58fbc977b180c7fa4bb190822a9c1f683eb02f22ea61548030972b02d440f422182ea08825c4d185207202d25b8c6350c6e13245bc43198e921e2418c855e825f04bc076404b809638ea5afcb0f0eb63c625adc41f0d7a1ebc33b81a7035206846b5885d10c613242a8848300d600520b5cf3302d52d663ad8abe96971b5c1558c410f42210484a4b498bfe0e4c4024b4782f621043d24b3d869e3c8a599cded1acd2cae0d081ab1d7d2a56370879c81ef2a5407b4b218eca174470987f4963f1f8c4b74b1b9a1217048eb44ed89da09744374b09884a319c28a40358a6a1f6c2d385a30b2603b401a84a695f306fc2e84aeb89962e6a574cff10e4a218c84d8f0910052b2e3ae8aca95cf1ccc8048a8095c30e4c6104adb8e9e2b2e1c8880282cf3ccc0b34aad8bea47f2550c5f51fb1032e0658ef6952b013491741ab8f561ebc3d981aa952321bc0fa4a6b92fa1adc4c1447988f2152a225c6a50895289e3eb8e00850734ec14147018fae289a373ccd319bd0e563ef870081eb0b04373408d8fc60e52011c04d0045003e07a800e80eb01d4007405780ae003a021c043001d002e005808c8213002c084410580160412052c00b0149002600481048cf319e424a4a678a6a3fba532c535098e152a502ca05142617944fa4a5580ba3bda23ac00d08e9293e2fc897694933ce44bb4a458bd227f2137c3f304de0fb2517c38907d9009e2168026944f2edc425c5f31ce2212a50fc09115052876596807b05b51e062998aee8ca710b432941cd8af6073203fc129182e170403f824b0f0127862ae86310bca27848d649ff838630d2137c26f225906063e3818093c3013450049d5832607824d5c03b029900ce01980350ebd267e1d183ec9327021476a49619416372450a46ed8dda20f4620490f954a1a7a486c97b0b1f163c4bb490787e60fac0a38f78920b26cc6658f14920326cc3ef89ba91f325943ef896c905f1f944c046d38bd226222cac5e9270911165b1897480ef01dc41791150b2a25d203bc59500ee11144ba40778b2a25d436980770dda24cc4b789511a162d8c4b848f79c32243a2cac0770dd625cc47b859512f123de60286d291e7301c4bb46d391e625f22e7cd0b12dd))) (q (ReplayFast.packedGroup 6 0x1ee23e4cbe3087609e23ddcac523391ee641b8ea10d96172c6c047b78daa14a43ce435d82aa4202188cfd706b9053e0a7862a82bb058c0ae83108e0f1ba46d746ed84aa305a375d093253d14ae4f089f08a1b471c28642dd810a0bfc0e082dc85af335c8c682d70a551b9e0df8ac28dbf3a8c3d046b5810e449c01846a783821ba456146a39bf21a0a324c86f1cd118b621c879b1c2116165048b9d124513d60d99014882f08b45c143a981424a7a181c7270e4a218a180cd0f13090bf60dd8eb884eb08ac018420798de276a066cfb302990306876870c811f26b43e489a880ef3d544b940238046261c03b89831aca1edc4c487bb060625dc316897880471eec3db89890fae008c486808f12f223cc1038023018233cc3dd890d0f6e2624386873f2799023e3db8989004625ec3dd8977011e1cfc5f8408f8182023c066898319e61edc4c480230f762434387870d096612ec13a80311b46092c126822d12de0bf416f8e2d0dda1b9a17ec96f2486105a13ac5c3011d081e24f85a2818303344c1808f1aba25cc3dd89771aca1edc4c484f50182170c17e40c1811e03344c1902708661c1c36f87b70046340486f8e2d11de06e412992c312dd008e06689831076023c3dd87b90b0a008c6ae85290182081c679879d0ece09d2011c5850602023c3dd89771aca1edc4c48973075219ec33e8d27087610cc47789330d6a008c8e9898080471eec3dc802301a50ea64b98585019a260c41d808f19e617341d4881100b600c21d4cd6512fa1a9c3dd897708a20ea22c2c0cd1306023c3dd89771aca1edc4c486eb0b6e25cc4bc88f31fed0c060668983011e1edc4c487bb12ee359418086eb0b6e25cc27acff912f10c060668983011e16142e682fd19e625f441d86490f7625dc6b287b918c61a8c18082070b9231744b9803108a2016c1d4c73f160d0bf636f8818819b1edc4c487bb12ee359427a897b0f7203340118978819b1edc4c487bb12ee18b46b2408f8f6e26243dd89771aca1ee40478979019a18b44c140cd8f761edc4c487b9011e25dc4bc85f912ea0ea43eb8d6505fa2544517897d1bb62efc40287c7107a0322060c0c1196e0332517c9750f7625dc813841117350bf653b89730f761edc4c487b9011e25dc4bc85f905fa25c456e896f145e25f439d8c2f19d603344898a8b973a25ea517cd6505fa25c43dd87b713121ee4047897512f20ea44bb883d8fae376c2fc93850f8e2d2442d88e11c3e17e43eb84550e6631c217eca7712e61eec3db89890f72023c4bb89790bf225d41d487d71aca0bf441e897d0cae2a7241ec83d0dd60bf43db89890fae1cec8d38aa7006220148c98121145d29de3dd89770f6e26243dc808f12f217e44ba8ba11ac9008e2db802294eb0d7c40b49ff8fc64c7a0bfc02b02fd267e6848d35100120862c08d188fbb1acc512477982e2027c06d411d9056013417d835f15ae0e8c3bc811d02e2041400487d9956a0b6a3e2c26b0fb11de61af899e8b23236422d451591ca3512214c7c7184636c21c6c93d0d8a27c21c3c00d219907f649d86c513bd03265de8b24818f3bc487340c38fae1642013c0190772030c4bd80270b1216044ba838712ee24340638979009a26240c08987019233044c141818fae0602013cdc70186006417d83b9070e472c01380c712f20e3466087c512f601344c481fd12ea02ac4c387d70fe236b416d805d0a9a15448f58411099619ec12387d70f0e11dc4be87c112fe46545f28f3310410e3602682fb0f8a260c06488431905032617d8b3f05b23a044be91c90e2e260453a8a8b036e2ad2063d1cb12ea0bec2144027870e472c4ba82fb004e261c59f805d018e260c66080c8818f0bec0138987167e01741c391cb12ea031c064cef712f1031e6e3838705f6009c4c382d903362cfc063817102ee01344c48515071a25fc740897d119203246f9438d8a2a00644ff838c8a2b00643e280d119aa0e364be91c90e2e26043bc870e804f05c40ac80c312f60e1c8e5897505f602ac3e28637121a0e344c1842912f2009c3e080d0885340dc77b40278e32260417d872912fa2cb4013438d8c6e18f426f850508ee1f143c380cb12f201340fe89890fae17d43f89001048e145447188e510de29fc12b8117008215442329048870f0dd44c3835f12de1f745cf40c386e229dc42089831912261c17d80c312f216e455383870e5236ec4be40c3818629dc4208c89071a26242fc897725ba32244c3838d13121f5c5cf82fb05b20b6c0e181bb156a326c214846109a2103a061ca771082260c6448987071a26243eb80ab08ee3744061402785b6009c55a4dd193064f346e7c7471a2b1f044bf40c392ea25dc8f58bb70f021f1c5de80c294ef32244c3838d13121f5c17d817b14ee178c68a83ed0712201268ac7d7173d0dc68e583711acd29de2c6817b00320bec32a8a770a462a9c641438d8b1a32244c3817b00320bec026882d071a373c8558523154e472c68a4dcf809a25e43ed882d05f605ec05a83a51b932e7c1f6438d905a05ec1c68a769b8f00644994d159a2a0aba0a4caa7029136ee0e182d89a3314a48c28d191cc932260bd801905f620e41c58c889b0336048c64ca3a34e326a3bccca30ef12a562948a949b73091c7cb4db78aee38926d7cac3037e305a549c3ab065a0cbc0788a930e19) (q (ReplayFast.packedGroup 6 0x2f2c04a833d156e0a2c4be83c116d225421e0c023130a25c488c858312e607bc4998ac91306070456886830822155c23e847f24f202bc19b878c80cf25cc3de897f009a23cc4bb891312f24bf462b8ab71796178c049882d08022dec4c387bd12fe114401189850d62030c499833d00ce1f244be828b8cae2c141338fc480cf008c4c286b108a2030c19e882d122601344bc895116822efc4b783a30c12207c4c1873f0e622c7483687b1109a215442782cf00ce22344318047078107be01189850b9e25f40f787650e1e2f444b986c90f7a25fc3df897708a20a2c489859b002620a424086ed0a0a178c3ca917a85171efc4bb85cf12fa07bc3de897f17a225cc02689790b0e3d544bd41ef809a25e42e7897d130607bc4b98023130a1b140f3828b0b0e15d448989770f7a25fc37d84510cf6104457d428b809a25e42e7897d130607bc3df8285921a1bb20f7c023130a1b140f385890872160c2bb891319ea25ec4bb890d18ae3cdc5918e4701263914341897f03362adc22a8d7b03da07bc142828b015e361a2e7c6ad16f625c42e785890b0615dc489870392f624345ce45cf8b9e260c3568b7b12e201344bc89730f7a25fc2e5897b1eaa25dc5ed857912251ab68af85cf8f7e01344bc897711e61ab423b85890b06244c4bd890d1e6e21dc049840516c63e0c41190f912e2173c4a8440592f6261c06185a30e66101402746ad809a23cc38189130b0e2434356470392e625dc3c38023130a1afc02689790156166c3188c570dda17dc3de897f0cae114413380b28ddb013447986ad8f7a4df234dc7d7184618d43f88a270992439a34bc4a10b451a0629a8714894b2a1c252462b927e01344a74003800632c230ec7f11fe2091c7cc43c18fb61c0a099c3c102660f1a309c2f71b3518261d18b950ee201040ba85c19ace172415487ee816b14a42c19039016a359c32a82a902ea3044020452b95f219f227ec3051955106e3d791e50a9615341fd841b14e6199c3318a2285430a842ad84d70bba047c54d44fb96923aac437444b92ca01ac49344238bf2195c29e919523723f942d18455183d1076387908b0f45102e02085210c2619021d3c00b21a5078e44580ec83c307840f1827b19d109ce34b854a832f387c5b38b96821f17a440287c7203a169c09c8b24808f011c08780ec831736243408437154d0486090818282e723dc49c415596921f1c530414f884619da08dc84f03e9025e1398096820f102c33d40e78a56283a06ec97b009a25e42f2897681b70e9c0cb40d19386182450540bb81762dec06885c101b6346c5b180e713124c7c0c580dd0fa9039e4cf898881a32d842e08c17045a447408d83d500fe2cfa05dcf891a362d8c0a785c10176284451a89cd17aa280a05dcd1b12f62d8c7c48d1b16f6041c068814f01ce0d942e08c17047a02ec1168155138227f448f81730a221d1c550878f08960a044fd86ed17ca06fc37d415597aa055205dc9cb141e24a451287d5140202ec6c18aa11d56391c3ae8a8081cf2d8c68d80d1029e170468480e71396283c4948a250faa26745008ad5203a391c6c18d4f047a305a073c14f0b82342407341738b8227e44e0891f0a223b820aac9c309fa271a0a7c0d116f62d8c51c896d125e1704503814f1f122dec51e8a2b13a22d8c51c8d1b142a14440838c170ba62e94678863d047a08b42f5816102aa1bec4a78be51b26288420e844b14fe157a0aac23d147a28ac51c87bb033606fc02f8a210cae3d1c395914681a32dec68d8b630172260c0688a1513a228ac4fb8f550b82281a068cb630172346c7c4817309f61d1c0aa89c3138a2f645f280d1138105560aa8b7b1a363e24682919b01a22f920aac747176e1ab43f0815489f7346c27d41739a3605cc27dca0b138e46bc5d24173820e346c1dc87470cae05cc8a989bf069b2edc5e087ab0fc62af4581880704ca04f459241738e8e19ac68d86090e8e18745ec81558b82279a0a7cb7b01b6039a083cf8916c61a845f2822481cf2dec4c48d1b16c64c7c4cf818b01bb1d1c52240db9a7234244d140bb941e28045ec8a3881732d845bd8d1b0af202ec60b85d30b821fcc06d80b924ae4cb4716898d132a039c5d240db845a4b0485a80d3096e1f0427d40bb96c215e45bd8d1b01ba0d9460b85d30b822a7411680bb069a434c19683db07aa036a05dc579085611843bc8f1b1b1a053c05d849481bb15e406e896e81730c142e08b7b1a362d847c485d5182e174c54e87f3054a041c2ac834d0ef20554020862b20b64bac24790bf017215ca0aac09f0d3605542b987c102e51de62348c3c820f0a941828f1b0ef2041c672843308161c4c6fc87c10de62d3410840dd8b82346c62e83050036174c54e8d8d18c63c6c06e842b21a5318e1a684611efd31765bd8d1b1c5930be041852c97cb19f433d843b08661704069824b182d2f8e2e98c170b822a248788328953b174c60b85c1045632ea53bc2ed1e19264e3778525093914b6182852c8ed307945a687690e1d04de00d82ff026e264a442c88510e5119e233851f0935052e0a1814b01bd28be10a824f042d27867738b948e971d2c7604125a406148429381250081248e3a68a60918b1cb4767483d8e5a451a0b9c40d02e520ee47788c482e711a49b2409d807e00ec04e40d982e6424c06c47b997a2) (ReplayFast.packedGroup 6 0x167601188428b37008c42344f9804628ea277c0230b35133e01189f28797008c2ce43c5804625a21d6c0230f850a8601186fa84cf008c379413b80461be2080cc430f8e21ba029c5a30b5604ec02940d388f6099a062c53b1bc6169a05acfd7078901360268765170e02d44fc8ac4816b02d44fd87650256384c1bf40b590461d943fa89f906f9013605a80d30f7e1ef4026897912fe25f40618657130e25dc399804e816b25ec05a89710202261c3b280c513c237a2080c8291641031641480b5018a2a7c59081008417008c88d8984818b1d9438685210c2e20a405a83ad21ea1d9485a8d67018a047c095883f02521efc01f803d01a601344bc8787096e4a7c3ce841d014e1bbc0558975019617b2062c765009a27e42ef40b59052082c05a8829018a1d943de897f213e14841d180d311ba030c3df87f709a60a841e589750a9a017415091cd05b50a865ff8d2512f9082e011820b018a1ef484f85210eca20a40698c368417031484f82ab182103164148765172a031431f903881a71d9402692b50e1a034c414820b1a460a840628b9509f2186481c8b5707ae242a150c76501a620a4105861d0e1a2a545e9881b0f2a49b2105c0d310521d9438692b5009a45ec2908b570416416c02083ab17a5082e06988290eca4ad48bd85210e1a013429384bd0f7e127c40f8b951642178c321822715a21fdc26980c3009a168c4bc40d38f06187495a82330eca1c3406983ab008213bc407917a81a71e0c95a876519d21c3407880d30cf61a0c371820b065e13447dc40d38f06187415089fb01864ad43b28ce90e1a03c43df804d12f2475426780d3065e01d419b929f01221fc457c8a128c3b4ad43b28ce90e1a03c402683a31056348c56b80c504163482150c78313f6030c3df87650e1a127c335804d12f21fdc37e87870542134c2d18a051a3a023c30e854a8543008c95a87650f0633a438680f113f61efc0268bd11422166c4078aa1065e0a842678fb88f071d94386804d256a1e0c37086cb0f7e25e44b9897b12fe3d544bb47838cfa1e0c33d4b1d80462612463c8c70e1d2c1603a929e95f33cdc4fa49e190522782061c0c3130d2bc62a5854d00d23b3a460c7e90fc615f210ec21d15090c8e0b188c0832b06541914201840209ba575ce4519e52b463868a5d096233140184aa193f2331a54dca851e2d1b1e49e89bf0d8e27c2543cc8d006129167558154947b4ca451acad513111d2e1748eea82670a3c3558c27078e04cc0b18cfb0e9518865c386210dc60cdc64043198e5e0c62513c6350ac613745b84a118e1e2f44386909522f514fe76482b90a7d281e352865705d243847eb81a905721ffc33b885107ee2c1a47fcc950dc623fa501d00110c519c63d786710a9d0efe767854a83e7119402040179b7a351400b83bf03e528060429236867705947268d4b067618f24fec32d045a305a4fdc765170e2a244fcc4d10e19279e0d3825a939b326440049c187da0fa441b87c4933f1a34348866108b124fe35286571556069c20f893f002a0bbc7308b7516b524fe3528657155606840d4841f090613245be4051883e195c5c781a90342014248fc71b10c50a46986829091eb099459248f3868618f245ec70d0e9342543d0455f8e92157a1acc247117a238c47a8359004a045c08a88f30e6d23de1af82df05b60be40e348f38aa2107c6a248c781e21c3244cc5d517c521de39a8ae690ab0ba4426caf100da2fa23f5c22d0ba11f9e208854e8faf04f40a08da08e431c8c39088628dcf1ba437347d18a5220a43e847d599da3c9a29fc53f0f69034e88580d28f1b0aac6af47618d66460432f8b5f1e924e140a08b2481e308cc11680f1008212b485e8d7e8eab20e456287e707d605e469443d7908214842938041154e0f5c1d282a32639110e15582f907d5090e121844283170be40c547459ce22f7a356c65716be2b9a00cc019026f162409b4621970e135c5444609822e3bfa122c78f048a132453f45cf8cc621522abc6210fd512863eb8aef15d62a0206bc30500ea035a23fc9e316d2269a214c1b50da24212202caad1b5a2c920b3c399164a231c6f5889902cd1006556842887830aac2668278812b0aac1f58acf1882051c552406780ce02542c485830aee0a16486897b13020a144c1804d11e626046a189130782209c5ce8970878301344bc89810fca0f043da916121f20dec5ff43c19302196432f897d1c8a25fa142c04d11e625e43f283c1130e208c14287b50cb2430c4be43c192f625dc0268979121a23cc0f7c7e50b4612840f74095809a25e403389810fca1fdc011898512e6024c31885870aea244c4bb88f3012a1e1c1e08c57080a11fc6ee803912061d84358845108021a3a23fc7551671101632f8b3888031ed40c780b31f890f06011898500ce26044b980930aea25dc59c86b1176502560338981130602546a1428b8e8a298204ac5cb0127008c0498094827f04fc43842859f06208c87c8bfe83df1f946b6804e80cf019c2c38589012715e414240678046019c04980958f7e166a049c06703de24cc2bb804d11e625dc4bd891312f23cdc049809516f625c40b28b2e812b25ec4bb8b23121a11dc202879b12f9019e01189850b0625cc03386b11671019e59c8e990aea25dc2c1897308a2244c0f7806712e2013447989790186)))) (q (q (ReplayFast.packedGroup 6 0x27c020829f06b9020e0a98b1d058e0c0401182e30402002c29187550b1a006c0bd80e11686020c96e86e90f2208540da924481070c0400d858d05c6008c0bd8977163a002c2918b43012203842238489145e00c4041856712e9054e180802305c62c7416382010016148c3aa851d003616345a1817b02a6010404f81d9092a11d40f241d98602006c011858d16862c74005851d05c605ec16382010a461d540a98041013e038402e81d90dba076c24c8dab082210ac4ba91eb0a9d0766180801b004616345a18b1d00161474171817b058e0804291875502a6010404f80e100ba079496e867f1d5e25d48f587e682a7006c01d81d91f9a4b740a990d280172d0416382010602006c011858d168605ec1718459001600ec14f81d91f9a0fc4869883925ba054e23087908017006c2c68b4302f6002c0a98e651f99002e2c6801b02f603840058655025220e424a81e525ba19fc80744958b1a05ec00d87c103b6118c6d58fcc88b3163400d817b01c20d7415285d125ba1ba43c2849b042a127401881b5081201d21aec21707e21ba441c92dc8403163417183010036008c0bd80e1168605441ae800b0602008c17185230a3a010414f8aff042e083c3748c0725ba20e4100400b8b1a006c24d849502521564374800b16a50d76180801b0b1a0b8c011817b168605447e6846108ca15bc869804115fe0a7c8a48217036a122496e88390ca90b1e5a083010046290c70786f106ba34da09ac657168225dc2c08301003611dc4a882e30e5a2a342be81350c7a141426f850f119201b416380290cee1e2446c841908b22c1a464c54d0aa214d42088561092a363c4c4413596820b8c0ac813501c201742a687ab0a6e14d42b089891b5a2914464457d8c6e0564070805d0a9a1eac29a8bb70af92f7e2828b970ac23dbc4c44bdb8dd219ea55dc53b0fc23e343e38bbd1f6e377455d42ed85820bb430b4bd39f0a0cba5e5cef70b752f161c88878978333347ef4bb39052207a5d6c5b90b7a00c25c2c17515491e36420878c86131b2c1844277854609dc3d1466781fe0cba332c6650ccd0926124829d02992df62948bc496bb1b8c42082ab02ea2d743f74b758a5216345c446678cce29ca5b4c41117911f4e3e9869e8f271b2c3c943fd97a21b8c15583fd0cf52d868ac843322b2135c2cf91f9023e06ec37c4b5785b60b7c0e083148dff1f7c3da86ff10012d3e2168c3501af05dc06b4b498dc6303c3cf827d04ee0cb2590ced30cfa1a0c07f89790b661ba4204926f00812c263fa85c51511243e7228ea10d96452c87f8d5316120e841cf8aa50fa6243c8948c1d07b21e72584c6cb1aa631fc8a5883b065e003c40c4b058da23272551c4c315463662535c5c714d52be616d82d915a333b45294abf8aee10e40918cc506f61ae4017859e9547086c544832c82032bbc0804aa194b2490a54fc5e90d3529ae2e2803094a70ccc45d819494a3310c5798a608d5300ec0ca88168d27298445c87df0cb22a8c5bb800507fe2e1434986a91f89292e30f861b008112d641b8e72851712d44a486c91395057638e871b02c6057453f828a948b116446a88d910a2074c42d47538cbe1d4c55f447d8a6a3762191c67b0d061ba447742878a223b043c7828708fa113c52285eb10e6218431e832302ca132c95d447d8a224c34760848108fa132c71e863c948b144431d8d830645290e5a08b47060128ee56c8bfe946f0b8c76e8b4083df14ec0f74a0594962c724fdc4c90f1d27e60268cf2832f17940cb42979a920a5a4a5c6a91295000615b800080a71ecc02940958dae02520c0c5ef030127ce3f1932093c303dc93848c799d2231a2eecd590031167e2cf85dc8bbf167c2ef45d98b3e1762084c59f021100262cf8008820b167c08244c18b3e130225ec59f097918962cf862492f34a044bc49b7a5e625e22d7c5af12f116fe2df89788b87170c4bc45c78b8e25e22d9c5b312f103e607c897881ff03fc4bc44af895e25e22e2c5c512f1187e30f89788c2318444bc460d8c1a25e2305c60b12f116f62de89788b7716ec4bc45b98b7225e22dbc5b712f112e625c89788c37186c4bc44bb897625e2259c4b312f126163f680c319091fc63f680c30fe125a63f680c316d11bde3f086f68fb713546b0404f8fb6013a4a5c0051a8d014e3d6805282ab1f840aa409585f20252303c8dd0c0d242e3ef8c76891b082c24648858fc229121e0c6ef078121261a38c5089f71f8427d447f818611fa0f5c1eb13bd211e3ed8b4e908735dc58e40d58dc60352263c4c71611184e36486128f7700bc3dd4817902e26aa40dc7e116910e2e41c838a817f1ba405f40598dba0162325c02f0c95203e2c48c2e88cf1b542334221905a0882249c5770925194e3678652899f1ba4919438385f20e0a04dc6cf01350f4e1c883d281e308d4078438d871a133a3e1ca6b16391e56026898889f343a427c43c594a60f12242c4090909185e68786168f2310b475745b58b6a25e204cc6b108a2397404c875b0eba22123c1c6ab0d191d963f188048df7030c51b8bb714511be68698b048de700c403d8aa90f22071a011c02314a10c06011830080f3008c03c464380464bba30ec0231485089601182248c33008c5d6431580460c5230bc023129517b601189b68b57008c42445978046165a189c0230625) (q (ReplayFast.packedGroup 6 0x261c39a898519e62b9c8768b3112fd054e01183010556002c4b9838907b6054c67e8bc312ea1cfc54c880282a7030c5dd8802823725f458e8b4105c601640118301055623ac4bd895107d20fcc1c488370186261c5808af3155a1cd44c2897715ce345202cc97d0602008c19b80590236260c36b815312f639b4061920682a7008c06b836512de002c4b9802302a626242b08b63180a25d20a9cb1d001625cc460897f12a2008c80e8ef9011a21bc42e893f0889046e02c800b12e62c744be86bd12a20bbc18081e700461e1c1338687023625ec288915d06ca2ffc4b788c102a615743de898915da3be4738886f10e6217446b8015090612041fd845c82a7002c4b9897b121a2e9208dc0231cda45aa02cc97d00b2046c4c192dd12fe002c4b98951163a008c56285d300a225d208dc0230602035c7cf84d51589035e4c380c3173d02fe876871080b325f458e8b410602008c02c80bf02f605c41f1897b02362a9440640bf80b225f458e8b410602008c05f897b01ae046c3d283890602008c155800b231a0c0401182ab099a1e7c4c0873f0ed62f844c4411b801625cc58e80110d7a008c4c1851122ba120c562841f02a5035e06b89830fe6457206bc02307c2254441b8987177e1c7c4b78981099a43fa05fc97d00162c74180802305c602fc14f81dd04223acc006811b148628dc06b8982823700fc13e869f0f8211b206bc0231072457205fc97d004602fc41c884122bd02fe58e830100460b8c05f8a430556329c1c4804117ea26241c5898725661e7a05fc98312fa457403ac8dd0045016619b897d0602008c171860f1b4e0a0415582a5130645741b28bff00b206140ed82150336318403a897b001625cc58e86bd12a2008c68d8f4705a225d40368065023501d658e8983001625cc35e85110e2e01d44c04059804625f458e898322ba0d9400589730d7a08dc02c897b0a22458403acf410f1d0166011897d130639b48ae400b963a2d04180802305c6006c03a80bf12fe1b7400580d707be369a005cb1d1682002c18080bf12fe1f0448689770dba01d402c898312f608044c4895105de008c1dc84cf1c8a25d40c480c3130e4f3431b8e070e9e1d34799834283130de461a40bf80ea2c7402c89831682002c4bd820113120c044a880230e8e06244be86e914ae25d45ec80bf12ee27cc86c896f06ca261a05fcb410602006c01182e30b02052c05f81270a59052e04f8171102a052c30f8156831325ec23b8b1d0cd6195c96e8ac506ca2ffc4b787e3026a054e2e98974826b1d1c355868b0f6a2edc29b85330a7213a42fa8a4480eb01641008b1d1682054c3e08983004601d40b8817712fe26243a380bf25ba06240118b1d168201d40bb800b12f608044c481530f8225fc02c898302e21d1c05f897d0d56157409a8974817f1aac5a085810602006c01182e30dd202fc7579047088e010414f8e09042d054e58e8b410016243403a81590c6e25ea03acb1d00b2260c5a0800b0402262401183b901ae25fc355874702a625f432b807512ee24341a6407580b2054c96e8075163a2d04180801b00460b8c2c08a8301c207cc10cd00f074d07ce58e80591682008c0c4c0b922c1054e03a8b1d16820c0400d802305c61ba405f83cd02a61604541904722c5054e18086e9163a2d04005897b003625dc4868a5723d62f7c5c8856281af2c745a0800b06021f0448689770046035c22384730ad2162450f40d7963a2d0418087c10dba0164005801b05c6035c2c48fcd007a226a06bc201163a2d0400583010f8225ec4c489770dba006c171897523d62f7c0a98dca80eb2c745a0800b12f608044c483010036008c171880f12ea01d406b86dd0f8225dc8f5847317be372c2238153892e0244208937b18bd035e1008b1d1682002c4bd805913064b7428c85c680eb2c745a08023060201644c182011312006c17186e9079a01d44bf81890d561d1c140878f0a0a035c4bb85811506126c04f81f281af2c745a0800b12f6008c180880f12ea01644c18951040226243a38bd921b2171c4c34075963a2d04011830100b2260c005897b0402262400d82e30f8210a44bb8bdf013601d406b8153212640840208981227a064e25c870c80b32c745a0830112a2008c17182c7099e09ec3778d3700360aac10c81931a461e8441b851f0a4a261c02c803121a205dc1f4836317e50b1e0118301163a2d0413d82e30dde34dc00d82ab0432064c4a88ffd1d663184163427b9a6e1bbc155827b03121db402c42c7858e34dc00d82ab0dde08640c986e50a3e01648688987065a2fca163cd3700360aac377821903261e1c1dc889316760fcc63590d102e22a92100cb1d16820c04011820105561bbc69b882b01b62d1453e8c4084032c745a08561058e261c0618023040205dc4c1830108ee2544394897d099e1e6c0188975098614d43948731190a152c014800311a22efc212854d000a32f2163c023163a2d0410081591306002c4bd8301058e25f43e1835d08b32dec4ba435d8ac22c74597813516710b1e0bb84cf0dd230d2100c56102a601740da820116f6008a100c56102a6260c180898704021e6c7d542018ac2076602e81b59dee25d20a9c00b12f60c041718c9f18be160404880839e6e25da005cb1d0016147416382010602006c011858d168605ec17181530106) (ReplayFast.packedGroup 6 0x11d61bd820d182d10fe1d5810481a30dec2e985d5182e33f42e580d1010a13bc8ac843f08ea28f44bd4475a50a11d432544ef8a46192c62c80e30712122450a8a3313ee14b43f287cc81a30dec60b80d10ab20832068c37b182e0344106c2df036e13ba068c5cb19fa034410684818f821202106c5cb19fa0dec2a9801f0a3a25ec3698637041a1f94993856793762e7449745539312336c2f48a7881a30dec2e98c1701a2156421f800d09df0b7c0de864281a3172c67e837b01a21424277801f0ab6147429140d181a214b419885318a764bf2296c5e50bd227da068c96101a1148e99484891311147660b85cb1132092403f92430c321b5c109869d0d321d242074509891e262227ec9c513d63d5450b44f1932a0c1c5e744979e2236a440044959fba2642247c9770bf2336a244cad51e7227a2240c98926522b544b0934688fb2b544bd4479953a44543f98c172442186403f864285e726ec179894e88eb1aa4082445d88ea082c22e91670b9624342ee86ed131111d6105845d22ce172c171884506d63b3222eca05149a17b222cc1411fe511165828c16885317ac53043e395aa33f21efc42b0a610f6e6b48980876f16e45d68aa705524abc1f943a7a222490a1d2c4b30e250e6e4638a6887170d7c0c98f591f0a199c0204379869a33a44bc435d96961c321a6c4bb0e190c0641b9201076e2fac60040718dde133c5e8803102ee01c206bc17101ad0bbe259936485a321f411692c11f0a16cc5c142c7854a0d841168cac853f05ec14f8f85175a0d84247429f89724b045d64297806e1812148cf5919d21c3425c84bb09663e1402090ff18f909ee3a7892283271ddc0c9421982ce1c3210ac85b11fa21bc12383590e6e36541a1900084231c3485a8167896600c2093c27b18d5046e288829105c9036e40087990c6901c62c0801b00e2035c07080410432049c1e640d7813e01c62c08a8280b3006c374901e8017008c1808b1d16820164038898305561b8c00589891056036c03ac82b055631046538ac680170c0402c807113061b8c01182ab0016046c31880750e7e1e840b3897f01ae35f20b3c11b0c62002c180805900e2260c3718023055601d439f87a1212a1d44386898081af0c0402c807113061b8c01182ab00ea1cfc3d084f10a3600f458e8b4105c61f0434f89771792354c06a841103f205dc5cd8fcd0aa625d203ac075130e0c04038898300460b8c0b380d7071232fa0b3c075130e32fc58e8b41004605c40058973023601d44c380c312a20bbc1dc82110082095c5df898502ce17d44004211823601d44c3821112fe1f045f889768423002c4b98b1d023601d44c380c300e2260c4a882ef00460ee43588bd9177e2614400814102ce09945c089810ece064a06bc2ab01ae0fa208dcb1d00ea261c180805900e2260c01182ab12a22d04171897b11d61e3487f8bf280eb0c0402c807113061b8c01182ab00162c745a083b905c6224c7cf8ca700ea25ec73688ea80eb18c46be4071801625cc03a897b174a016401183b912a22c74177800b12e6046c03a897b0f0e08444c48215130e3c4c4c08ad50a2219ac5a08301121a02e44ba85c70b8a18f414b8031022601c485b42978bea2c3478985110d8618f41a1874f10064c3470284cb1e7d08565868511174a261465f85f50e9e23ca108c00b12e601d44bd8ba50f7e243203acb1d1682008c0bd895105c601d44c488dd0186261c4168bbf12de0e8c6e440758236254403a80c3130e3c4c65f880513021cfc3a3897f177e25bc3e089770bf2080685a8bac8237008c08d88dd001625cc58e86c30602079c011897b0a222e944bd83b9121a07740c2c7bf1311046e0058973163a1b0c4a8830103ce008c1dc8987023625ec2888bbf130a1cc45d2814103ba0e6c74588c282372c744c380c3071225445a0802306020b8c0bd811b177e25bc0c283ed091e20b44c487191002260439f8bad08fa07ce6b38974830b261c061878700460cdc87f8fa11e4615842598989174e1c320acc3611acd046e0a08b1d1682008c0bd898701860e244a883b905c62efc398896f023626241cd882d118632141f68a7f098643fa08dc0c3130e25443988bbf02820c040f380230772046c7378297073222a4458411b8ffe1fdc4c38951177e050458e8b41004605ec0618389001625cc361878707720b8c3c78fa10a122c9412b826502362e7c1f4411b930e25445df896f163a008c061800b12e61b0c18082a5173e046c4bf87830d221ebc6b3847912e9046e08d80410eee231c197411b8f821e2c3334059963a2d04011815900b20c0408d88390309046e08d92dc82b32c7408d898302b22624005897312fa0c040f3802312f607cc8ae8b1d001625cc08d898312a225ec2888159131225f435e82ef16820c040f380231e262c344c08ba5121a17d405c8975083e2a642418803002a1d3c61841f38a221af41dc8ba503bb17d42f987fd0ffe1e3c9868e6f185a0a5a0acc00b12e625f4011856102b2261c6028458830b48ec15285d082b3414408dc059163a25f45a0830100460b8c155811b1312013441580db130213f41f583a500821dc48ab856111d62d8c5e184d50bb1054e2f48400823725f458e800b12e62d04171805900460c0415588eb12f6254408d815902e237ac31b863d0bd217d428281531676))) (q (q (ReplayFast.packedGroup 6 0x305c40590b481d303a42e589bb01d6262c3e589ad1c2a33f2075c0e90b96012c87c85ab026626c44d689bb003233f45ec8ad50b2a1cfc1c489b319d227f4544843b11fd03a61b7821d009603ac00c85cb19fa0f7c00c85cb00960e3c01191b5132a0ce407486e31ac60b2a1efc9a324ae2dcc3718d6286df262400c804b01d633f408a87e10bd2201440083df07121cfc1748c5b216a2a241b784c087bf0f7c08a8cfd0b2a26021efc3df12fd13065858c950dc620ea24cc2b71ddd0f7e2e5804b01d6354c0cd821d026633f45b989a3132a0e3e3f08e148267012c365914b1aa63a8472280191512305c44c8b05049e092c3e0883b102e30741868c1881d7172c02589890b56257487c80eb071e0f7c27840eb932a266c4ce874317b233f2025c04b16390376428884f02661b62025c97d12e2037400c8bff0932172c01180eb12a215842a3804b0dfa1d2c4bd930709ee1eac2a18541098113de2b082850f69012e06e801917fe12642e5802301d625444bd84f70e9615842a085430a8e25bc19c8b731a160b340d0866910ae22d4440804b1cf2402a025c163009513de5fd80f70f6913064b7833916e60b340d08669109e22b443d930b0b422e74743445d89ee12f206ec0eb0f7e0372143ccb3050d0f3e72381f481bb25dc4be80eb21f6126404585cb08ba0f3c06e897b12fe25c400c802301d6158429d856308aa2adc3d687e50f520c5c4a887f70fda0c8439680671756068439581f510b2236c4278de30aad117607580dd0982158429d845d0ac1130607590fb22c112663de80ea879f03ac1e1d0fb130503762e580dd01d50c860b18b2e836f2e944b940eb931200642e5832101d633f477487e10bd21f048da89ad141226544af81b71416195c3da85a124b503ae00c85cb064203ac23b8cfd0fc20f3c24480d1242606dc13483c3131626a415a8397164614ec6ee87b510e6195c46b8e1a878709a43ff87e11e22206c4c88b230a763afc24083c315750c86190898885d30ba4402445da1f2305c3f985a7045a038c199432199fa04542f483210ba62a243f08ad5071227f422e432199fa172c190897a892709a43ff87e10a7631ec22c8aef10e6235c2408fb70d0e1a248e18ebf0a7d12061ff85a28643172c00c84890fc2034413487ff01d611dc4a8897d12ee14ec63d84591d7e2bbc01c890306421bf487c85ab0f0e0f0c3af43218fc2314c4c087e10a760c8455d43c38cae14fa190c4a30b4504562e5897a81d7262458e8cfd022a00642e58ee900461f842f491b5135a28244ca895f036e0ce41908545078603ac2d08f9d1b9a441208ac989022a172c67e87e11a5a1202246ca090d7a270a240d0f9100a0e243f989fc822b33f43f0847908ba045223cc5cb1a5a33f222ec7c1264d04564c48cfd022a172c9948488836f06dc4d6444d9c663afc5314115822a26241b6ccfd182e0db42e5833189120ba61c489fc822b262458e8cfd182e08f42e5801905d202ac24487e101a21ffc134898112e625ec08a8757155a360c65a863685d312243f080d10ffe09a418b83310a76377422c85a714c2222c023844c822b008c24487e101a21ffc4b982e912f62ab46c1863707760454698437986f203fc876444d804612243f080d10ffe09a44a8897d12e225ec4c08f570eae2dc2174c2e91302201440087c70eae254416687b3057225c44bb8393110e15921e7c95b0bf20f3a174c7ad120223e417482cc8857029479c87e115ee27b2206c95b12da25947a58966850b1fa44b7421d80322542106c87d097900667c08018836f28541c78994830728e41c7899c8213247479c892e817f31b44e889f7089a17dc63c40a594723ce44f840918e7e1e2a00cc0bf00320294042858906f60b7c500819b02123e0c2e58c17036e156c208842b0f7e01e42b0833b12f625dc79b8091253e038c58a87a90fd219dc4cb4109890202961bd8c17041a006488a8a9d0b9617540c185d3182e33f405f805d0aaa490c1428f831b1a0cec08487bf014a0874386840d091a334219dca93150a42d2142c019222a2a7492185550ab201741bd8cfd0b9602fc22e85ab0a3a11e4230828500221e5c24c4285a65225ec56a89bb1fce24ba03fc9b1144a282c4cc89450676249200cc0bf00fe3e0c1bd85cb050a02142c480192022066c281855b082201e4913428580fe1efc03f85cb050a02fa03fc07f0903172c500901106f6472467e8475146a25ea23ac3891f7e4ca203fc07f08e903467c688010bd227a203fc0bf0b96034467e85530902156467e85d3113201fc30c92430dde1184249851f0982103a2a9c9890a5b1f04291d1a10a132f644bd433193d214b419840d18b9633f4068897b265214b4244856681a3172c67e85090aaa174c60b805d017e226403f82490a1a490c30c86ef01a20794109848d802212321efc3e31311034641883df0a3e130205fc0bf1f06172c3df8cfd12e6260c4bb8b9912f502fe60b80d1222a0dec2e985d519fa172c2d58553010a02fc29191591c9237e480840bfa23a08b43258817061a041425e80be8aa703442e591150b560dec67e8479265225ec3698ad50acd14762e58cfd0c4a305c2ea91150b5614740c1837b08f202941d7810902ad1476876870d0e1e12dc96440d181a21efc1bd80d11f06172c67e8a79130613be4bb8b9912e5) (ReplayFast.packedGroup 6 0x55440383bd1c620e4c68341558d6e1cac011828d0ffa05544a8428d8bea17cc40187ab12a2483c146863285cf260c4be89890e9e1d340f1872d0e561e245bc863c80db00944c4806d234216ac0f182d316124d1a169c7e11aad078e012897a80db01b40f189891b524d1a0f1c7c100da00940f1423f8fea17141be41e3931213c44f081e3204212520f1c0f701ce125c4ce406d8f8201b20aac6b70e5a2b6c6218aed165629846d98dc5241d01b618b80250b56262411f82e70fc214d4569854d01a2103424482d3060e1ffc546806d072636b40aa81e31d390b9e01285ab161104062f787df0e46040443142d3931236a4480808f10010a1e47c8dd511ce200211fc025131200644ee89d713be40844e94231845a033210ec2b5067208fc5b9418380d60b9c11882d281bb1d4c32f853508a203745d091c50bf635ea083c2b91d9e0f0a07ac535241d01fe28b8e16804b009403f85bb020e03d44c44107a35620d487a87f50306304c08385d081eb009407a85bb0fc246ac00c90f517fe25f44ba897f0cae3e8a0c1c8351aaa1fd203fc98901ea01fc9948d7882df1cfc54a816e81eb1f0407a410784a621f4389846f097903d603f8989265229242dd40e98dae107203fd0f5004b2c74012807f0f8244ca03fc07f01ea0e748488a9b076101fe4c480e9020e01fc23b8631130625c48d0897f0d564ebc4c08933195246047898ec1051e13a41c989fb0c9103a64c489711306041c0f380e9004a1574318801912ea25fc35593af130232a43ef8a7b1e2613a456d839310f23f1429a80050305041e3e0802481d301fc012855d08ee0dac2dd87c1131225c43f091a1130625fc3558af718da260422f83930722197c5da821b10e61c241ff91f6807f3e344f8402593120874994802501d201fc9a3873f0e1a1c3c2dd842b0d9e19f464a81071efa00fc25e421d931203a407a85bb0fc20a1c10e89b4850f16ec03f8477003225d44c1828712ed03d601280f500fe1b3c6ad867d086e2a2429588ef01990a1e29a87e10bf22edc70f878115c22b6c1a5418395b626044a8887309322ae2012c025163903260a088f4804b25c44c485bb00fe260c23b8631019225f400c87e115b631b440d886f11c621cc452902d12fe25d432b8b030a6a0092064c7c10191057626e84df1c3d03264c480c903064d1a012c7b515220754012815c830725f44b880c912ee0a1c8b086fd003216ec2fc8f391e22060c4c7874d04f622e4190424593f60dba064c24513520c4400c89a7136a14cc18b874d0e9e16ec3f080c91e710f0e8e0867683ab063c0ea4245848a45842dd87e110060e241d8d11d0ba109164c1916100fe11dc3a3874d0e9e03ac12289eb0a6616ec3f085f91c3e206c1a5c85b09021642122c74d0dfa16ec40d827b11720c844bb421d935218a44d840f586d61fac06640c58f6a4704555407f963a26244b8821d265201fc07a821d130616ec6e787e107220e4c318801912ea25cc40085fd10d229844378897018a1b0c533800b12a22154431828d048a0d2c1e1407f80fe087499485bb07621e2a1e1c3c721d60b4a1d8c73f073b42d42e840f581d625f407a8972871f1844020432186161bda10ec07f00320874190873f0e1e1c3493686830496174210ec21d06410dbe733878e8643200c3f085ba86233e342dd421d9306373c10e430b8a6a343210ec01912ea08744be428792de1f8c570421d92e6438c4bb41a3846a31f203fc981131201fc4c18743268d01fe58e86310032260c03f8a33136627244ee81a3143216ec29a8a6710361f8456d80c512ca008c42a8c6d10d221cc1468a81112e0d2c1e381691cc21dfc20984988347006403f89dd139203d660285ba80ff26244c180f5003201fc4ba415d8a263b0203fc5bb172617f438d87df00fd04ce150867a81eb15ac06280eb803225d2074c989091e16ea03fc95112e22e4c789814100fd037620984a30892101a062c5d11796070c201407f95b621546a6404b93ba277c7a589d280332c744b8801901d225443fb85cb0046012c06280eb08723914099807f0d061e6c191861d03361c3c39f8a85025a2dcc4cc8995133a24d41478ec103da142c0e8839d062101fe02580190b96008c074856112a20314075813301ea05743cd80f71c8a10e4335896f056a0ce45b982cd00ba156c2c489051b1601fc3558a7b0cbe2ae438e8f2f0a86037207ac79b1c8a28b44ce8a25056a0ce407a805d0e2a36dc10e415d8f3603dc72291b5132a2834505833901ea2ae402e853b1b6e27a2099cb87182e094c7564115809a260a075c0e90f7e03a42e5813312f615844bb85e50a61031607480eb022a012c07490fb02ba1e6c7228477062e00644a88561004619ac3f68c17047a1efc0d189770bca14ec1908ab70c6a0a1c2878e050bca18d428786ab1646115455b8f2d06421f9432f80c5228d0a1e5168e630fca1a5a0d1ca25144625144f687e5051e1b142f28f3706422cbc58a8635173a34f428788890345087629d89f082bb03a407580e9022a04cc87d856102ba271c4e589c9061632bc3f2865f0e3a08743df89be843b17941908ab720da3cb431a80c50a1e451a0aec13301d243ec0ae86b1076105760748133022a43ec2b0815d050e0f0a0aec561144a288c2888ba519e218f42f5815c82671ef407440eba1f2)) (q (ReplayFast.packedGroup 6 0x25440118dc3059503b607685ac81cf039c58e400799e214d42a585e51e6e2db4711877b110e074c00340e7808a058c01280190fda089c02686fd12a21584073815512f9057641985cf0f6905564ba8971061603d429a808b049a1ea43d6897b0e96334c0148a8d0a9623f420c873919e2451c4bf40e78ac22ca4011804d12a215844ba80f504a61fa4546854b01ce26bc4da8a6d0d6e0d6a073c56112a201344be897b0a961eb407a868706162a6420c874b10c629fc47287c111a60c2c0738cf108b611ca073c0e713e205540ae863484a725f4126cebf13061cb4688423d94e619c41674227804a158400c804512a2058c0fd87bf12ea20bc011897d12e225ec4c0897f121a1a9471881e2832f065c504416383f6011401285610fee00643828bff050a1efc26987b5260e25f2098c2071f22263a097c36b107e06cc3ea41218bce10a2080c31515f1011601287bf004a15840758535020204843de876f009a19ac097862712f63bdc2a584110d461a0c24f81c1054225dc23b8b231e6e2e5c2f28b2f07ee04c40228a650b46169408984250fd203b444888d0825f00942b080eb0a6a0404090876f05820c5c1b58fb506762a4c0be8a85008206ec2a6870d096e12b4021805d093e00c45ab810b015601bc43d888912f6243431b812f0b49048609087bf004904864b8812102c607ec012856101d614d4080876f0cd6152c113878712ee17945918b971816388c0ae84c6844f14d42a580f71302260c4b7890d12ee25fc32f8e311c462f04238412182c603ac012856106d63bdc02e8f2714a6038c4c087e5162a25da080c97d12e200943df80eb02020094090804d0ac214d40b1830b0a961534669841903f6022c4c1890d12ee25fc6788e311be2195c41e41fb8f7a00920b1c10112f504864be802522c2208c5698981020203ac4b880250ac214d454b87e50cb21e1c4b787b5199e0c2c2a582bd0e4610644bd83bf10a2058c28a41018ede0092036c5e90a6a1f84556907b0ef6152c2d187c71d560fe460f4025931225c4080812100da1bf43c38025003225d440d853512f617a483d877d03f5080e3f0897512fa25ec29a8fa9155a41ea090c01900da04040908227040600944b78e2d0dc619f410ec1bf14d5080e10186270dc22f9c259926d224e0872090c1211639089e2e2810100da0de45448226843b171c01841219312040437e806d0f0e009400c87ed0242093411e932912ea25c4011897b043a1eac3f1899704a6254a10ed34718862bcc4bf875d14c225bc455821d12a108f611e8970858b195c352901d16563c2c3da423d80320094090802302021bf403687870fda08f43d587ad12f60b143fe895112ea25f442690e10ef635d2162c23d0f560404036812100461bf43c387ed01d625f44a882539a1a3f5c4268d74847b04041268019004a0484011897b188625d411e897f0722254480e887314c225f442686a50cae2cac6e28db30f6a06a46508498847b200c39f823c849b0094090806d02021bf43c386870ec61c3c10d824d26522c7c4b88bff268e094c62190f304ba25bc2a2895084a72654566895e849b04040368763047b171c108412192e201b4080824d163e01b4080824d19be009400c806d0f0e0484080824d12ea4ca44bd897f12de46f42f78acb14a2094c2f985f510b6236443788b10f6a17141be85c7006225f46e282bb126606f4523823c8577252c0cf8b8e847b08f40f381bd016a33e42108b7884a71ecc15e82bb12fa1384428424d86f20dac113c3330b8e1714885412180da0404012876303261c341a6870f09660df42e385af0b660864108822b0496089c1d782df00822ad4922812102ad087e3f285350b46011c2518499111907ee2f487e1110a206c44580478a6a011a080c981131207ec3f28025003225d4080897b0bd24c9a080c53500da093408041fb9302087c0fd865f1a29087e4c481fb01d601b40808025043e1ebc126cbd7179107ee4c4897103f61f7c993802503f625ec2f981010fbe01b433587870fda25fc3a88f49268e0e241e98aa311f6171c2e28031047a1cf210fc7df121a4c9a0fdc0eb020201b45e484110f8247fa080c1011639078e39087230cb22cac6b587b505723b3c2a782c5232d068629c853710c629bc4698d6b1556252a080c1011311011e2a680471d3905566029140820304040aa93ae820325c44be80eb03c605543e08019130238c44bb91eb1a1a04020aac1550bd2078a0aac01903c617cc2fa815517f606844d38901136626bc4d887510d4a1a2c8f7924f04ca3adc5928693063a087c6e287b4834305540f180190342008c4ba897d03f63b644bf87fd12a21a9418841fb9da230fc51186a505cd06860aa81e30bea17cc6738ed913020e444bf847512fa086c34941558f820094486406d963a01b401285ab131200640aa82030fea04ac0d0873f03f626b44aa8bd91612262c1bf91ed04a6332a0fdc0250b5601b40d0873f131225ec5ec8bcf161225ba0d0c7f502561c3c386824d03f50146028872d1606195c19087ab0fc60d6c0d08d10864317d42f98803026a099415a8b248623195c3458b2b10062b2c75b8dc5140e483c6868ebc85cf1d743ad85f50ff21ffc5958f1d1fae36ca146c70f0e1a23bc936868282ab25c44be82e703c603ac4c180250b5626245ec823f0d6e) (ReplayFast.packedGroup 6 0x2b1425e8c17138200f40bf40898072001c3e080bb087236dc2e9862d19fa175419180890419011e077804701cd03be01280470072022c077812f03f608944b7412f8fc217a45db897e81df020c5828a6b0fc217a406880230e7e3762041c0070f36111405d40478f821524023808b0f820b4c01c821d004a011c04580ef19b6178c3e082d30bb6079c01c80070772020c07b91b703ba144457189728107001c58480830dd229ac2e28b35054a4ea40f28b2102270f54557408387961714341843d24da102404140ef808e1f0404581e70072001c1dc8707084e0f8c4c08b93017f07240ee40a98bd23362023c08b00721f0402381bf0147146453540478072011c01286830cfa1ba41e5926d26ca1c3439f850109fe2f64041c0a30ae5011e0038707017500e64c1897d0116001c01c808305f6009c1ba8047015202fc576896f12ea25cc7388ef9083e144443785510c7a044c0fa40bf8f521eac3f1898f131a2e3c8098dbe8153001c1ba91ca811700944bd40838d6e011c012800b12f6020c07b8cdb0bd233f44ba8951130225bc69d81e281070094023800b0d6e25ec041896f118225444ba8d3b1ce23be45768b2b1b660d040d48bf681070094023803912f6001c1dc80ab163602e467e8aed17fe17a43e38bb712de25dc77c853b18f621cc3da8d2b11ae386c1a18b16808f260c023897c80bf14440ee40479cf200940fd87e1000e0c5c1dc8c6d12f614642f48ad50f8e2c9409e87c1010500e64c1897d004a00e4023896f12f6244c4608e711df22bb4437805f12ea022c4608aed1df239c443988d714c2244c499855d0f8225fc32b8af705761cac3968dc50b62353a02fc02512f6011c4b788c115da3be4738886f1226017c045c90d079d017e6898b1b0bad011e4c18e7d004a011c02f808b1a5a02a2045c03900be25f44ba8951122624cc0358be914ed017e23c80478116011c054805f130502a60038365047e171c2e28031045a447419983d51195017e012808b007201e44bd8cf512fa25d44a88913126601ac0d38e471ec2017c4628fca808f009404586fd062e011c4ba408b800e0d9467e87e105d1014662b8b248073260c73e89830072009448680250152014401c80bf08ee079c3e0897b0be617d4045897512de1f8c7388873114a25f44bf87470cae3ffc0ea81348073009405f80a900720144077818d00a2058a077c9750fc225ec2eb931f0b2e1b743174051800e00e417c8025017e03ac59f8ced14d20e2423e81fa8073009405f803919b625ec4be895112ea260c02887c11219014635b8cdb0016468438b800707721fb450c8051144500e605f8025015211dc097897b0072260c4b78e710fc627cc77c8aed0e8e21cc46b890d12ea2544489897723d62b7c7118fb68073009405f800b025e02a40b0897b0dfa08642fa85f312ea1f0410f89831ce2254401c88691a76223c54680ee807300940058bff12f6087c04585f30bea001c1dc87ed1ce2254401c88af044625f4028897e84471f8c3ff874705060c9450b83411656088a10fc08b000e0ee43f68997133a254c4cc874700a108660978163963e175a0b0cbff08ee1f844bd85e90bae058c4c1412f8dfa02fc012831712ea07ec023c7e112f617a4556806d008e2004445827a81d7001c1ba8b1915a22cfa054d161004a03ac0978161015206364b789f30e7e001c17c83750b8e49f410c40a982c2001c07582f9017e007c3e082670b8e17141c18031031a02a20b0c6fd004a02fc0b085e912ea0f9c03641618702275a097c00701d60be401280bf003e04bc59f8ced156229a41c483d902c21f04244838a82c3099c868821681d7009405f80eb03f6087c4c1896f0fc627cc738897b15da2ab43c4886f1ede18f44f5891d02c207d2112c7e313e627fc3ff9208843f1f040038025017e03ac0fd800b044a0ee43f6821f044e25ec3f187f9132e26744a9898f00a22662113cbff001625ec2fa896f130625f44ba895112fe39c416240a3814616d210fc9ff04d907ee00385c70b8a00c40aac22d05a103ae4ba80eb1b0a24a44908bd5123103ae4af896717aa255a05fc0bf19f9039e0129172817f05540738b1b017e11dc0128bff130603ac0b141cb9a5a336a0b1c0d109121d1c3ff897b12fa25dc29d8abb0cb61ed2075c02501ce2c6c3e08d2d263d039e00380e7017e03ac67e802508ee1f840b180d109120a1c18384931cfd058e012852c81d733f4012800706ca0cc43f0800706ca009460b82e90f8217a488e8a0b141e0e2457b40bf800e03ac05d81550f8200941b68b1b130633f40688489017e09a43ff897b12fa2544489897312ee14ec2268f3682ab001c1ba82f924fa305a075c983044a079c01280070772336c4be897b07c6077438b8d1681cf072c60b4065a0ce185a022c2650c2500fe4f885f913be00fc79c8e1f1b4209a4275813d16c9009646e8006804714d46484019808e2a3469f400792e2001c0738025170e04ac19b804d03f601144a880230ac21fdc00c81550c6217642618c13062e1efc2698975109a334c546897f00ca1c54165862113de251c59184551bc901964c0890d043d001e4b88045004a25440aa856101d614d42a584111dee01946698d8503f6039c335861d130625fc003810282ab25ec07580250ac214d407388250fea0cdc7d3804517fe))))) (q (q (q (ReplayFast.packedGroup 6 0x254400580c30ec6262471f8841101a004464287350d2a039c5958d0d0146038449e89bf034e1b047a38a7281c300445de84a08147279c499406581522544061806501561e1c06580e1200d01963de87c100ca2c72044c363011101964ba897d13122544061800b0152244c0358065002232144b891eb0145019642087631dee0384406806481c321043b186d500b62eb2067c7630521030e67980a9800e261a051c34f0305022e07f808384be2eb2032c00700222a3c34a8c8500ca039c0b987351a1a0bac0d38863177a2bbc12d886e804b1d8c42087b68023030c003c00711ba2c7400380251eea0042012c025163900e65468ece804b009401c80e10152001c41b8083019e2dec3dc897b0116423c0518988819f254401c80e10152001c41b808301ee2ffc045800b004a033c3df8b870f7a008c19b8ac50986135c075867b0dc21ed46068d73059a479420d8665139103ae4cd87151331033e4c4897b000e00e40458025077247b406740e1800e00e45b1803901c2022a073ce83034e06aa070c039000e039c01180e1191601345ff80f7021903864c480e112f5039e3df898912f61efc070c0251c5a001c1dc80cf8bd21f843e3840515a902a60038837004a1fd44418ac4814747b40af8bd881072b640034025800e23740038083004a1b8c7cf8837055602a406740258106009407091ab01450386041802501c2028e051897681c3001c5e380e68147020c07080a30f2a001c0758c8b01ee2ffc29d810d8f7a46fa075c98901c3020c07590f5010603ac8d5802501c225da075c025000e0ee405180eb062e25ec4bb85f90fc23ce43e3840481d700944bb80830fee039c070c0a312fa2ffc3f080e10a7614bc4c040e7800e20dc1ba82f9159e110c474814701ce0c02070c00711ba001c0418b6301c1039e00382ab106e1bbc62a8127158a241a05cc73f1019009604180b90049033e003883709aa463205cc007106e1b8c0674025800e020c5b187bf1312009404187c10172001c41b8ce70a1239ca05cc0830f7e02e404580e71442274460289e481cf020c01280e181161bf43c3897500da25ea05dc6a512fd02e600382ab0dde20dc054cc55158a3c12051c007096a020a045c4b5000d02267c283ee81072c74008c00700222acc01c404b89fa282201cc011015200444a8804b05da020c01c8007104e1fd406780a30541012e0088039000e02a45bd87f70096134c04185610112022a054c007104e28ea045c9810e2a25fa044c00b000e2dec4a888270fea141c665833717fe3132025c7bf002100e64c1804b01060094008897b000e25442b087f707721efc269850717fe04c401c89eb132e065c7c840399b0a25dc01c897e81071ef4008404b80222dec003404785f605dc04080e080731adc187872d0cae34347038a8d0a96233420c85f1228d00464c48039008e00440128007004e012c04181cb19b625ec2f789770f820a8433e81c314d5020e003801106ea405c01c404b808e001c008802705f60dd40558039004a0ee437e837b009636ec535404b8fc225ec2f48aad252a1f1c31b8e9d021a01b467883428023260c0458025009638b400880070772260481080830d8a1aac1c687c11289020e3ef8f13172624cc486840523023452025c04b008e00e400380890116079c008804b0072001c1dc808301522c1453540a999b603dc213897300be46da041c025000e0044025803914d6171c2e28b05037e4edc2ed87bb045226045c98f130bc60e245904011930600e402581fb0106011c01280112549028e0038337158a0b2c21b8a5a8023001c18280110113133c535401183f6001c7398f5d0da225cc4bd85110022022453581bf054a06c498c8fd280231a8400882050c46120a041ccfd0097260c0548083009600e404580a3025e1b3c7058d5b0cfa1ddc21b842d11de12f438940a3851a1cfc5ec404b8146020c023803901160b4c3f085e90172006c37487c100960cfc5c989ee817302ec40040a38072001c02383050106022c05184cf0dd2006c59a867b031230d45a7842d02ee424c86983cd0046010443e8f03046d028e04585e90072020c3f088010e7e1c3493690b7179a028a041c9830106022c01c80b91c8a0b4a05cc5e901762f62041c0830fc2011c01c8025000e02e406884890e7e1ffc1c4870f11de1a0c21d8439158a27f44bd8e2d174a2632041c039010600940e540bb974a0cd2044c007158a0ddc1f083a5096636d46fc820e808f260c0128047011202ec07381cb12f603ac07b8cdb12ea2bb42fa91730f8246844b791b71ce224cc701886f0d8a244c4bf89811c961c746e285b1123d03ae003837515a603ac1ea832f19da316453540e7800e02ec1ba80250072039c53581c302f9039e01c800701761f8404585e915aa20045db8ba507121cfc1cd862712fe1b3c4b940bb804a02ec66c890d0116022402380bb19b217cc2fa87c1234225d44a88a8d17fa25fc4c089330a6e1aac6bd91ee81530094054897a8177011c0128e2d000e02ec53585c502aa25ba05dc0390112011c3f080bb0bd2200439f828d1c16146205dc0251242257c6c289d6811300e41bd80bb0112039a05dccfd0f82022401285228113011c04480ba81df1f8406840bb807200944bd83e3071233f418980070fc2034439f870f0e1a23bc3418a590876) (q (ReplayFast.packedGroup 6 0xade00383848567001c15942ad80222dda152c007205d0a4e00391b08523001c91e428d80222ae2143c0111e0d0a160088aec85070044872427180223fc2136c0111f4509ae0088aee84cf0044737425f80223cca12ec0111dc9096e0088af284a700446d6424d80221ed2122c011184509060088b00847f0044587423d80222bf211bc01115ed089e0088800844b004440142238022168a10fc00714610876008880884330044402420f800e1672106c0070b350816003896a83f7001c49641f5800e278a0f6c0071451078e0038a1283af001c51f41ab800e27d20bec0070bc104e6003894c824b001c4d0410f83ae0de47c2861b0249043639a922481d717a406d403992fa02a482180eb029e00044bf8039021a262400380110d4a043c4b5895f12aa1cd462181aa821f02a44c2810f1dbe26b2087c0110d4a1cd40628c4312e100e6054817d12a2262400886a5177e195c39a810d00721ccc5af897b130a031401485f511c220149c28139021e25bc0f681e319e507b60088541094e16a20f1c011100a0e240eb410f8022043435286570e6a2efc4bd8985018a17d41dc87b5021e004401c880507122ffc67981d786f216fc43a410f8022043a0eac379065e22ec7c28a4b024b12e42da410d8152410c075814f015200e4086817d131204942db40b580221a9408387330e6a075479983931fe2214c05a41d580221a940d5cff10189049635281070e661cd40d58970821b26240be80c3021a02a401c85b700221a9432b873516be0aac42081c912a23214573812d0bfe43b4402838912de480c0928527148107260088e55034f004439a86a50cae2d7c3998ae71a9e3d3a0bec00112fd04364c480a901862544086814f800e4b72086c0010e6a250c01c814f12fe05f449b8985069e0434062417d834e40944b8414f8022250c0a7865716be0724876817d039704ec0d841c980221cd40968c8515cd06c642090ed0f3a1e7c290927e829f0ee43c389430a8e053c4a241ab802213ec7f8886280a3014479c417d908205f20cbcd670b920aa40be92af0fde43b20bec529184100064be817d015200044fc8982832700447fd417d8e5202a2000c00100673eac0544001800e00cc0008982819f064c9c04001819e00044a88039015205f40cb41a9977e4d5a0cbc7c1177e063467987630b8608420c6c011262e337a0c4c007137226848f082b506722f3c7888545021a097427688b104820a4a0c1ccf30ec61c3c386817f0daa4254538841c82ff1c3c02d879f04d60ab20bec5b7007105ce3b1870f0daa14a43d082712115033e00089510152260c5df80ce82d700445de83c8819f33cc067896e81a3004c05b400192fa001c0008033947e28e43ca8cf28003001c054800112a203444c186d70066166c67987630f3a14140afd02b12f500ce3e08bbf0d0e00e438f803301db25cc09389768067004436b8735190a14a42c188310d0e33cc399886b10b2240c4478a4f002220043e38cdf12ee316c019875f0a76010c27380ec81a302a4000898305561b5c0af86870f82004406884890ffe036c38f816113d1036e00880da82bf057c4c1416393e20586008853b0bf23e345778bbd0f8e2d920afc6d719e61d8c8574001800225f2098c53b0262116479c4001800226220aec81b12163c241c88cbe828f21049308e648003254401c8547028e02a400086bf126500063438edf00221cd43998c8510ce233c43588b7114e000449b414792a21a1c01c85470772051c0548933029f004439a8c850e6621ac45b8867119e229c0004147800e13e403c86bf0d2a19b439987c1028e24f402789408003069c12d829503da075c00280010cba33bc0a7414790821b542948b32811305e404440a38026028a098c1271e123e32051ca7f10ce225443f80a300e5049e008853b1e723e345de860104d22d92086c011187103d6008853502b90196172899e8073001c01c80651855039e0088cbf1cde09943c7878316ce1a4201bc011006e39bc12240c580221ab2051c01102d50196005897d00ca00e405487c301cd0196003908300732c744ba800b12fa028c4a880390ac2013429a8cf3000e273c22086f50d7a031201cc007002201940518951021a03d401c8ac1083e039c51f8a291426195c08380c50f662ab4162410d821a039c35e8969134904360038011139e11044dc86bd109a2cac5ad8dbf1a1a03143d8865b0e9629ca07ac065014625443c380a9177e039c24686bd0e3e27444c68cf300da033a051c00b12ea25f400380a3009a4542051c0a312a2401c05440a380ca254423b810d00731e1c0518561009a33cc00380110a6a28c475f872301ea00e42a540a380220ee40548735190a04c409380a30d4a282c5158733155a36b47718e6300d604d6698863c8147004405141318022321439a87b3056e0ae41df410d92a204340548bbf0e6a049c3e08130824f1ebc32e81268263004487287b5132214d4097c0cf19e5049e32d8d0d0479043600889510f660adc15c80a90e6a32141df406580ca2c72083c0110eba435207bc0110c06201409e8c2480cb01944ba40eb809a030a032c06512f9031600880c481472cac051406592a2019400580bb0152039e0088b2b01461ebc3d88ee48147004439a8c850e66218c6b581070f69019658e87bd12ea1f044be80650152) (ReplayFast.packedGroup 6 0x94430880ff04923e942da424981fe184401e86cb0a52163432985b9175a09245f684bf0b6909463658aa504a201045d6829d0f3e193c3d042518d961484130424984a20922130c6df1759022e13083a10115098642086cb154a16f43ce879f0a4e2ea20aac31307d503ae58e898912a203ac71f80a881d725fc00c806b03520554075825f862e0ee41b1424d92760d3c4ee41558b7205545d6423f8c1621040bd86410a4e14845d690ff1f0a3a7a0f1d38317c202341cb8878835325445f980a8833b21045be818985522eb209ec6b30d6224e2075c2ab0f1a210487f8b4880d701ac4bd4071830226a2036c76302fd01ae036807100d601b405487c11c7e25545d7895a80db25ec054801900d601b403e80eb0f8204f44f2896d1466134c2a687f10e4a0b0c1238665049904f61dc8189027a25620c4c3b9033a0db40c4419d93ba06044f741898b1e0dba075c06d003201ac07581138f82243a07bc5e9044e0bb41b6825316ca0dbc34d40eb80da2fcc847407d994a23bc6a9406d80d601b44c483b912ea06043e0897680db0aac00c806b1d4203544c480190d9603ac2e1406b963a01ac036807183ae25b44b489ba80db25ec03e807100d6062471680a900da25ba035c07100fa00643358787077201ac51589e503ae28544b6894f24ae1acc4c287f1048e0cdc67b80f714661c947929181060629fc6b58d9111663a52035c06b12f5043e29a8b6b019501ae054807d00e238b44ba83b9003219ac3c387f1066e01ac087896312621a6c1a785e30bd203244b2410f8fe20cdc123866b130a03dc4bf87f119ee0ee40878681130101ae3f8824704a60db47168935225e254c359834f130a3e5c26590010a9615443d7806b05923d8c1a14071963a01c44c440f78f0e1bf47cb84c9099618d42a585e30a6a0322038c97b0f0e01f40388113031202a4036c0190cd61e1c1b687f104a6091c036896312aa09c4191830b10de3e5c43d84cb2002152c2a88165211101b63f88337048e094c1b683171dbe338467b89b1030226a4036892b249e197c3a8859501ed01b63c386fd00da3e5c1bc84c9099620fc31a85510bc6017403585b5122e12ec672418986962562089c1e7022644fc0c4416b83ea2efc4c7412596de032a06dc5e3019101c6038807d12ea25ec00c86e301520c5c15583b901d61fc406d83370bc603244a8810f8fe2094c1b68cf712fe260432f87511e9203de79280f7164a14dc46d8261055903261bc85b509722f4a038c3b900fa0324038810f024a2564102813d8302256a092c2b5177e07b40d5829303ea387c11386890505043e4c7812503022642064c95f03c62efc4ca4071877201f403880c9040a258c4a989650d361c9c39285f31b2a353c7a440c98772043c4c781251332266c1b6865f06de17cc07b8f4d1e920324469886f19ee1ac41328327049901c603e895100e2043e5df80a880e3006437e86e30f0e263c33d867d166a01b420881bf0aa24334035926d097212cc48a830500e101f603e8b1c81ef2614181407d80fa262204cc20d01ed01f64bd807d1c5a02644b78019041a03dc5e880a9275e26044b9897f0e4a197c3a88f490d621a2c4a891ef130a1c9c1328ebc81ef284439f8227044a17a41c485bf06f23b4a04cc989021e0ee403e8e2d003208fc04c81e3057a06a204cc07d1c5a043c1d4897b00320ee411f8787057a3a3404c895b21662fc204cc099130a46bc4e389ed144625141768d830e4e0dbc364886314fe05ac12f813d16fe22cc31d8569033a11ec735409987861acc1a789c913de114407b85ef0a7a02621e1c9470f9e24f215ec2bd0b7e05541d8c5c300610ebe5058a0d069e25021d4cbd1003108fe98b899913220864176823f17a2263407b8b24821f262403e8e2d077225bc087897f06c726041a78932821f043c4bd8019057b17a456a8227057a0e2439f90b5118e07145858363065d01f603e83ac873b1cfc50841ff921a4eba0d4c1ed05264e1410f407d80fa2542089d13f040901f605489890032044c10681a9073a25ec0ff843b086601f4371918d054e00c42e185e9275d01f63718d9f01aa2cd4876800f00fa0ea21cec6e30cf507fe37184390aee36743738ac30062264c0ff8ba28227254405483ad073a00645f983af07622624219843b17e643fc15586e3166a46341e18979066622ec1978b4d022608e21d8c0190dc60ec21e1c0eb12f50efe2e183bd8b7e00c21d8c67b00310ebe15586e30cf60ff459a914b08761da487f80d5001e1be4197801f07aa085a1cec0190dc6295a064cf49270a03245c04385a16a2a1a074c7631eb21c346cf909501d1006601c8b1c8023004400c438180222f020a9c01102a50dfe0088b14800f001c5b0437d800e167a1bdc0070bbd0dde003912a86eb001c37d436f802227321b6c01115590dae008842286cb0044200435b80223bb21a7c0110ec10d2e003847e868300441fd433f8022138a19ec01119790cee0089102867300445af433580224072198c01117790c960088c4286470044565432180222b8218ec01115b50c4600887808533001c14c430b80222ba2183c0070c890c06008833c85db00443e342eb80222eda174c00709510b9e003904a85a7001c95442d1800e450a166c00709150b2e0038c2a858b001c48442bd8022316a15dc0111fbd))) (q (ReplayFast.packedGroup 6 0x2fc4ba879b12e61444172811b1a3e18f412c81d3002a1a340d680b11f91017e4a8897b1312079c1dc81a9062e2614044873112fe017c11b40d786fe3cdc69e8b2e80cb1d1c5f886af0e8e08dc11385f50be61cc44c2872f00ca2c9202fc2850d561d1c175872f17e217d402f8a7f164a2354132899e80b302a44bd83b900b202ac06e8951011215843f8873106ae03b406b897681db01643df80dd931225ec4a8808912fe1d1c5f886af0e8e08dc11385f50be62614398872f1bde0196014826704ca23640324059815201644bd40b9951a03d202ccfd1062e01644a88561001600e40f380ab002202244c288470fe21c64678872f0052216443388d111c2223c4308015017e02e44ba40d78bca34bc79b40bf8a6a3bdc67b854b050e0d0425340b98cd6151c3cd84271a3e25ca02cc0a9077206a418b80111312002c01c81e70172375c1e2895f12c6259c5f88227046e256c39781dd00be14144ab80590fe21e6c20890e7022e15444ac40b992f60ee44c480b9017e03564ba818112ed02fe00889890772002c01c81e70f36109c05f89828173079c1dc80110172109c04480bf92fe08dc05f82ea8173002c4c2803901560ee4374801b0b02035c3f8836d06aa02243978def1a62095c31e80410a0a3112044c9830023002c00840759b2a3be406240118152004406a895080331b842bb8db7087204a424e852506f9004658e80a9027e004400c8793027e02e400889510ac2022403a80dd004619344ba40dd92fe158401180ed16ea04f438a82b912ee25d44b980dd126503b6026898080eb022409f80b900222544026856100321b8c03a8bff025603b40b58c65026104ae1558b471ae2427a044c13f0c6202e4008804d0ac200643c38bd102ea2604095897f0cbe04f44bb853b157a4bf42fd891312e624cc2288088825704fc00c80110b0e2e242e48ea7182205ec415909f07de04ac0188de10c0e18fc5d94175827e006405c801112a201342b0898100ea05ac4bf40758dc62d7403a416b97fe1c5429d9308827f02a400887bd0f0e006433580110ac201344a880b9027e05ac0b7c9ed00d6282a0b5c97b0cbe1c940278976827f28344f785e50a7609144238223098a3e5a098c9990cbe09b44c740ed933627742258eba81731efc008409b802604fa035c5e503dd00464c48011062e01ac0b7809b015201f405c80eb92d2254205cc023017217e413583311e7202ce1768b2480fb02ac0ba401180d605bc008868701361e1c059807d17fe008c05c85f90dfe0582059c09b00d602ac3c380b3019602a205cc02312b624745b589d2816705ac4ac407d83ae03ac4b6406b82de006400886cb0d0e026c03587871d42391405c807d016603b4085867d00620acc098824b135504c65528e451d421b2c33e8031229606e412786df183a148460c883a81db2624054897301da0c0c0ae8131135101f605c8019002205bc04d80b300fa4ca40bc8988816700640088ea1016601aa0bcc1c50bf24c540d540b98032026c008816f02f202e40fac091007600f472286cb2296354c23687d2817305bc03580111082026c05c878a838b0f6c4c44179802201ac184801882df1f040084157866e3c8a008c0111639049626583511f2d03564b489708167173406a401192a2026c00880a9167a25c2044c0b3002607447288690802326240d4809b00d60064008820512c602244ad8ff912ae05e40b74089840a0ee418b806b003202244ab8125074207b40ab81f4824b081400c806b0112255c1dc8317024a07140fac959122214d47918a670b62439a0bac7870273032c4ba401180220eb2087c1310605004600881a9013601ac09c83a103da055c08781fb1b0a07d2087c01916ba0ee418b866b0f0e261408789db049a1bf44de893b12361ac43f883551f2e132c2648d9282af18540ba809f0c82055c293811f06f507b60ba88410b8104e605480110352026c0928138838b21040bd840b0476055619b87f082731e1c0878974824b01ac42080190aea05640928d67055204e4124865124061cfc65f838902a904e6420817b11d608ec1f780411cca0fd2092c8410dc6084a008c06b108206a418b809b00321b845e8812503da07d404481ab0bf207140d886bb152a04b409c873f0d66392c8368010838b006404481ab0bf22f440fa853503da0a4410f86bb02721acc38a8c7b08ae11543ba87d7043902261288088824b01ac00c81a9013604940bcc06b074200645ae81750dc22104791833707de2a5415482b1189e31f40e2842d0d0904965e88787011205bc4ed812513d905be04486e1036211dc42083b9062e1aec0b78f8d13de0d3c49e40898dc221040bc8089003a208413090ff07ba2e8a044c57b17a21b84294884109361e14232837b00820a8c04442619082383c0bd823b1cc905e62bd8bd110821e3415586db06f605e4195808884a305d442085290c2a15ec32a42138aea359c15481b10f4e1e7c6538c0f04a2194453e827d003e0fc46f08213062509466b3867b0372452c3d38ca721a618fc588857284930c4c1f941bf8fe20d240468c3281d7268c4978efd13c9026e00c80eb0d9601ac0d4824904a2184407f809b0b6a16dc7d2409b81fe184401e8019011614a42dc8bad0b6a06fc00e8173013612fa0dfc6cb054e06fc5f68bf90d09092604586cb0b6e) (q (ReplayFast.packedGroup 6 0x4f63ee894880eb0004006807515920282075c34710c63e5c4248f09197d028649986b312fd01fe09e89c70d922512006c96f001a06dc000800d01d615744b780750cd61e1c56481930c6201f400e89751b2a3c8c29a8347014204fc2a580cb09963e5c53f81bf072a235447289c7128a17f403f413f90821b842bd852916fa2a5424d82a3187502863c3866b0dfa3e642a54043815604e2006c00112de028400682a512fe260c04687470e3208dc398872f1cb636544c08a7f1a9e3ad426c83390f1e19843318281109e4d9425d84b300862a9c3fd8bac801b00044b7855d014218c40758075159206744bf893312e6023409f891302ee26042de800c82ef1d443a981e2801b00042ae800d0062449c208843d14ba2bec39f90ed089e089c0968878827f04fc0df898081430004075896f00ea02840bb819b032200b40158373039e405c00e81c903a204ca0e7c001037647e20e4c001005a363401590cd097612e403d89b715524a7c2b685710cf2226a0c8c191039d066e4bd82e70e02260a0c8c00102fa10dc091819082ef000410782fb004e3e840cd802b06e602040bb815b055d066e00681c4832300bc25990cc814325fc00080a101d601d44b78ac90f0e0ee404689730392244c0c881cf001a00ac0e88683033624cc4bd8cef06da094c12141d1a4da0e1c21e41cf801a05f20e4c001014203ac03a896f05f606440a4c00d02910646046897b1b2a0642006c001005e12cc866800d16aa048a0e2c001154e36ec01840a192fe03ac03a896f0dc2023439d81b9021602844bd81919df20cd453088651301028600086e1159219ec33e8df9082210b40cd81bb13aa12e4021807b136e4a7c0508933008243b44bd897520b60a8c13f836d04a6152c10d8a610f5e1ecc29b8dc51af606420dcc001234e00c2075c07501d606ac0c941b79cb2260a0d6c00108721ad46db41ab8002359c01781c31552156435a41a9957e00020c9c3b902eb25ec098c089153d03ae2db897f00ea03ac076896f077219ac0ba8179122625cc098870112f504c60988a0e82f31f240004175800203b407583b90cd61e1c564891312e625ec098c08d1df20cd4530886f113a22c449980131c9e073c09883470fe104c604481af1cd503b600082fb0af2162a075c001087236dc2df86b480eb01d41d640a593d2275c27980ec80eb02a4117897d131225fc03a80a50e5225bc4ba89830c621ccc0e48cf30e5203ac09f891302d61a9432b8973083e2e3c499819f1e7a04c4795416b8002210467982f9076d05660448f230c123bda09fc00110820bec1db40eb8002182c67988410af614a4128865502560f941db4075877225f44c4897f014a1a9439a807501d504ae0958cf282630aec471412ba1da1e8a075c08905a626644c78995132e1e1c80483350fe21c7c1ac836d10dd02960548989014a16dc075896e817702ec4be40eb92fe07244be40a5815202944b78989128603aa058c73500e902960f380a515ba02c2052c96f014a046c4be8989039225fa08dc0010b7e09e2075c0eb12f901d603a897a81d71cd44bd807512fd02fe4368636816702245108a9f141102c616989991346265c3c380b4814b26c44d7898b137626b4352873500e90226160800080bf0c7401c4001800225c407580a8808b0c744b8401586c2323a000cb1d002a1ef400080a880171cc4009800b016e1fc2008c9f11252029429d85f918ae09ac059400b86b6004c397800b14fe09ec5308cbf04ce0112005c603001500064a88989000202c408d8088800325444c4805f016202240088263002a00044bb896f0b6e47ac19880bf04f632fc7d08389019e2eb407f802f082d017e4a8898900be02c4008812b0236260a095c00112ee244c2db8da480bf25444c480b10112017c08dc72f12ee14ec39889850f160cc453f827a820739644b7405f800200445df896f00be3e82076c33b01c1039e2728034801737dc10c4001815200043de80148003002c00040dd8e6202e2000c0b1002a0ee44bd800101ba3914044890d036d037606a898881730a1472b40b18f82005201ccc6d1cad0056054800b12a200544bf4037845a2eb200ac0b11fa2022400a86ab0e620374397898510ce00dc4bb853b20da1264146878b130200e405c897480730e8c0ac832d045a359a01bc0dd002a3f441dc8631011200e43358317006e1cfc3a08989105a0e8c5ca8ee7130100de4c286ab0e5e1cc438c8747046e31b4113814114fe218c43588671186298444488db1142074c13280370cd21e0c0d687b10cc20b3c253828681bb0194058c97f002a3f443df80b1062e022431883b901ba26244c287310e5e24cc53f88c3006d03763df803913121aac18b866b07721c643a3823718da089c2ff8981164a039c16381f2816325fc00a8fd10ac202244c4855d062e18c41dc82370e8e089c05880bf8e621cbc4c28a7e8163050446188ed052e0e6201bc6ab0e8e08dc11385ff0732064c0e880371c5e11ec34840658ac20eb202fc305053d016630183970ec90056054897b12a20ee400a80590ac2022439787f10e620d5c1a28859111e035c081405981122624716806512fd00564bd897f0112017c2b0895103ce01645a080390cd60ee4355872f0fe21cc438c8357068a33c453f886310d600a442f88b30abe222446d88a111a2) (ReplayFast.packedGroup 6 0x3b439f870d21b612cc01882a9117903b64be810304490306000802101da15e48ac814b1c920302099c00112de2b2409940c1818233ca099c98912f6365477c897f12fa0cd443b41038be60afa027c6e1189500f628f87670f4100363ac8224800702a400187bd0002013c0019169001a00f4081400d8006013c0ef800d007a04ca006c001009e003400186cb031a00f48b481e9975a078e10688df05ad077e00081df007a013c001916902074ca40814039903600e20efc0010006013c75086cb031a003401e91691ace083416b403d80061ef401e41bd92ee038629980e0807b00f400189830f8225bc4c4897700b206f2050c0a10001029e00082fb0b0e162a048c9bd0d9224ea01ec0010006003402786cb165a1ef40538025033219ec184803d00761f0491f81df01221a7a0eec94f0d922742053c0a700061ef40d4c3b90351029e001804f0f7a029a0e7c389043226220d4c7c100cd066636580d8814f00040c58ea1154e1b2c0c68031010e2c9c8b48c9b00021b2c8a587c1031a3a840188087023e4a7c0fa80a683173a84365818d0761013e0278cf2824f26344c78c05132d013e0279050811f26f44f2812713a5013e001804f0f7a1e1c04786fd1312000c343818382c225da07bc9e501ee275a0b6c0f712f5023e047905082c733b41c1408f8002000c0b1808f02da1d8c387834d239247e45d682b704560b6416f8ab5062905b62b0820d0305023e0b180030ac2003436b87c1011e016e3b186d70e1a1c3c73d86391b6a0a9c02d864f17d9058e000804f001a000c0ad81630ec61c3438784b323922a9c0b682de82c700340a2800282b71d8c0a280010b7e1c3c1a691c91552021c13a9242828b1d8c1ae400d80061ef400640af80020b3433e8437085a070c0dd89b7006100968b48000801b00340129329015e040e1748842815f00040019169035101ee0b18a38804b000c3de800d0006040c057807b004a14d41398cf2804b2794012898e815f02bc081c00d00061a1c37e807b02b6013c011803f028a356c20881030a9627920a2c00d03323964902407b8002000c035800d03521b3c0c58d5b0cfa469c21b842d037600c455387c1136e01ec94f80a702a2051401d85bd225a083c1f741bd86b61d120d4c00d20a1066e0de86f283330034835415b800600347229050807f00fc51c40259cb2277a006c003001a1f440124133979210443e0815a81b306345d640258006003401280d902e61b540998cf3031b469c0004133801a000c3e0802501b205cc0998cf3179210445d6815b8046152c7a691f5131d0366000800322d2056c679401b800214a436a858d05fe006c378917508ce118c6cb8ab501b1056e012800d0a52000c36a87870d0e1bf43e0879517da0a9c5d68161117d04ce001800d004a04cc0b98aea8267000c0068e4519e603d600085290daa160c41880f50002076c0d981990456359a07ad2431ace37fc5f6402580061ef4001800d0f82009400086d5234e210454a873f0f162eb2012c003001a009467940d580021b6c5c29272801b000c3de800c815f2bac001400d80061b5400680d5009e023c5e48411108a467a047c0af2652083400183b30ec61e7c3ca828119ba33fc04740d580063914679800d009e4ca43ca897b048225da057c18d134500361dc800d009e019e4c480d512f5013e3e08002801b00040018e450f82009c4b7897712260ee43c384770d0e26244bd897d121a1cd44f987331b2a0bb45c58a7f0eae08f427588a3116626042b48295078202bc49986bf1add000e054819b0002078c0278067001a15843fb80030f7e134c4ba8ef71e46152c02e83370822056c09940038002078c335804f00ce00342b087f708ee07740f487bf09a606a439889750a9a1cbc7918d950a96017419b886700060b7c6fc897f093e03d418d91dc83530ee439881ce809f08bc0f1804f00ce06a40008179054220720d4c04f0352078a0f4c0671f4106a600084390143449c6b3404f815200342b080a112f6013c006856103ba1efc277404f83c6019c006804f12f611dc33583b90ac2330c12381cf1b2a260c38c8e5b19e21cbc46988db14fe219c467897f0d56157c0d4906d0a7617942538222835333c42af89750a6a152c0f490a90849013e027897a81cb1e6c0d4404f83c60004006856100ce330c12386a7157e25bc4c1872f12ee14ec2f28b2306fe013c111897f07fe198c07241e39f560776033898283af000404285891c49074e29a8fe283a3032c4ef41cf933a263c0e4c72f02b106fe8a587d8835b35440258a5f1eaa0b42033c067015101de4bd807712ed019e033819b801a1584050c2e91985019e000819b15920284033406b804e0002033c97f035a00340358067033601342b081ab12de244c4ba898112e614d42a5854d0cbe104c0348381060506b6000800d00ce066c564804d0ac22f443df80231226260432f8977157a315c4ba8933171a46040348870833b032c48d406b801a01340ce897b001a15844c0806b12ed026e3a99181013506763df800c80cf000417d80ab033600340ce80670b1506760068787027215820cdc9f9001b02a46f4800d12e1064e5648000801b003405441918002173440c8177035a0a82006c00d131105de0178d66827f10dc5ed400d801a0eb203ac81900010036006807508a5)))) (q (q (ReplayFast.packedGroup 6 0xc106802b002e03a40658cf300d62792074c02b004e083400180ed01d233ca076c00101b600ac09d8027041a000c3f8833720224724196814d0922300a00bc0db00561a54013878701da029c01380ab1442253c4dd82f3002d03b60008003010a00042e185bf19e600c41bc864a805700ac4c44017942a1ccc4f287350fe209c4086886310be239400b8675033e4bb2015c0db0f0e03b40158042823b0d4c062402b8156000c015848901de09a43ff897b12ee25f40a9853b0e6a289a015c001010a456421a8cf31f720df4942802b023e20fc0e340ed804e029a060c0c1127901c603889ac81b702a407680db0002356403e40ed8002036c17f8787015603b43f880cb066e3b344f240ed81da036c0818027041a1e1c055800319e6032c035c0e900d5040e00082ff02aa3b32076c0db13120004013813712f633cc3c386fd0bd2080a06dc0a90187009c4c480a799e602360018063005b00041bc802c80c7000c1bc815511760cbc1c48af5076a32fc2da81510e7e018a035cac1134e27644de89d7040e276c39a873316b20c940838ae710da38c2031c4bb02d60842016c235107e0e947dc40278002000c1af82fb00c631cc17e831f05b600b455a80270ac2047456b83a3020a3bec0b887c507d1009e054800105f6000c1af82db00ba4ddc03581b500020bec001806318e616e400082fb00060d7c03182db05fa2ad463984af063e00bc16c8431081e262410782af23ce009c0b8912d00820fac23584ab08d20e24746406b8002018c17d800318e60d7c16d82fd156a10c49bb83b901561e1c0358bc9014e02340bd884104760fb41d0840b02662622053c00100c6000c1af831f00d60bec63982db05fa2ad42188bc905b24ddc05584af081e111c1d6801b08d21aa40208257047e000c1d6801b00fe1e1c33583b9014e1fc44c4808900060c5c1d7836d04a60a6c10a40a78772000c18b893b13ca276c1a789dd0127006c1d6406380c6053a047c38b0001018e0548001000604743c3937706be02ac03580631a8225d4065818880c71e1c1dc8cf300c60236065810313c9018e000800306be0de400d8a6900c60e2406d8218803700041af81d48007000c046801b041500865508000803702340018a4d0152000401082dd038225d4000801b0ac2000c17187f1066e2954170408d8006023467a80a90042023400d856100060b8c04789750a6a029c416817b0126152c3f88411066e09bc3414093811e25d400d80ab0125029e000808f12ea009c4b9801b0ac225bc05583b912f6024c4c18ba50a221fc453385eb0e620d2409a40938ac21e1c065408f8002008400d800305c6075c2c580a701250236000801b0ac202344ba8535004207046e0408d82f20086010814e8097012c0d69044804302a44fc801b8006008400d8a4c80b70c1c17a82988037000404780211312006c60489828043000c046802119e901663559130808f24ec17b891a8043000402d80c3011a006c00182e3015625bc4c480a9004e260c0768975024e00844bb831100b1008600080210afe011c2dc81c4824f06dc05440ed815226241dc897b10960d9202cc0590e8903764c482c505a20b2c2f7818106e9030e046800319ea02a400182e3011a006c0358021018626244b7897b1df2260c6ca8e7101b9030e000817b17710236000808d011f006c8b4814e811b079c1dc801b00b6023c21380a9131225fc152896f1b2a02344c187470e621cbc1128a7f18d23ad43c7409f800212e42de85b902c616d2047c001202e04fc553405b829e006e0008003013e023c52691690006023c04f80c30f82293410580a90036016c67940c3811e262404f87c11089023e04f800305c6030c67a8127011e1b2c0c680ed0eda44e4000817b176200c463380810ee503b63658841102200043658ca2811f00040a48003018633d4013812706e205ec4208989015202ac171808f01d9049e00080c3000633d401389890152027c0a483b912f6049c03380a8824f000400182e3024e1b2c5968ea1154e06fa093c3b90262056c67940c3813e009406180a9028a33ca061c09f004a000c17180c30ec6000415586d7099a2a9c0bf812708c61a7c0fc82d8824f0aac36b84cd024e00940008aa703360b620bfc0010dae45fc59b8db5194905ae64b800082971db428d87a082931f0404f41278002076c409410f88622f22047c09f0d0e1e1c09392f10196274c4de810f011d040e06580fd8262275a04fc09f045e02a2060c937175e2502058c70d0e1e05fc25984b901fa45ea04fc0a900021e1c00180b1013e03040818cf5131202ac01383710267032c4ed89d31ff226f2081c001018202c4420800305c633d44c4817b01db062407688ea81bf18341c7409f800202c4420800305c6030467a8989004e15fc0bd802101be027c20582a307e603b61f88aa707121f6a075c94f05ee24ba060c00101622b24060898901d61aec09392f112fe069c4be40eb8002172413c40c180022b240b580b1875a0ee4001813319ea02ac4c4897b02a60004099800319ea009c17180c112de3654058866b01560ee43c38ef906ca17cc07680eb0e4a2602075c0eb1e9903b6000800319ea0b8c0a440b1800204cc0018cf5004e01fc4b780ed141628240588a1481db0004099800319ea009c09d80ab12de0ee44c4836519e6) (q (ReplayFast.packedGroup 6 0x9c1d68007003e082a013c027075901164f681611455010e0038003062e26ec48b89af135226c4755810700a100e66238172804f33cc013801f12fe000c67981b50a8e079c00389710072288449787350e66195c3f88353021a219c43f80431ace2852021c8e502ca2e740398d450c7a034c0904039816a25f200fc003036a001c09f80ed055607ec0df820104222c4c21784b1081e07943bc84611f0a007c1028be7042d009e67981e7000e005c5128a1b240a046c02d80b51369005e00181b5077d001e0548043000e000c05c801700ee00e43de80450096010c013853b0e621cbc38c89e500de3c8a01cc0851ace00bc09981a6804f1ef44fb401781721cc40228017004e02c42fc82270e9e09c401c4017808a012c00380170006123c4bb8f8d0e7e07da013c0b90e5e012c0138003062e01f64d489a7018e1fc2022c0b9000e005c013807d149a000c2b080430c6202ac3978731008a26ec315925504e20a3c2dc80cf10b2062409680ff112e0cbc0b48bdc808b009c00385b7017225d439880b10676011407040b1809625da03ec043004a01da021c04b00fa02c401180430e321cbc39887f100de01f44ba40b180fa158405c87311312012c0138017054a25d44bb833b0c0614cc02284a080fb02c403e8007002e075c150818d1acd02e600b8982816301f402580170006036c0fc811f040607a40d7868300ba1044218926d03822fbc0f58f930a9d028e213820300b3016409e404b8156000c0138017000e01dc02580e903a21cbc38c87f1048e25d429a806e80bf206c02f404b8afe158430585b9175a06240f481330a1a069c0a680bd045215cc34184090381001e003804b0162008c00b80ab0171012e2b080a31311001e00b8101019a001c02587bd131203bc079815e8203000c01380170096040c8b08f590fe20cdc10391c920820532066c085000603342df85c3034e04cc01840cd802e000c042804b019a03fc03240cd83760efa032c0cf22c1012e00b80ab0162012c0328023017307443f8872f0e321cc44ba806f8156153408b802910ce238443f859300dd01962b080b10759012e058804b00ca02e44bd801703ae0a8404287f1066e452c0f980cd1e6e32e41bf40cd804e005c3f8824713e226a44f683190d8d02e600b80b100ca49ac00b8003062e0b441bf80d70fe2179429d8111111e091c11184c510b1012e04280b1002e009c00181f9035a04dc0c4804b0b7d02c60c280a3804e005c4b8897b13060db4398831d010709c405c407d802e053a03bd051002f02a400b800300ee02c403e856080ef005c2b08787015604e400b87bd002e01340668561130205bc04181d7002e033403b856081130224051400182020002091c1230001084e1cd800084230e9c000420f96ae0002003c0070001081e8088000840b110c000420395ca0002100c8f70001025604a800083ff0f5c00041fb89ea00020fcc2dd000107d677d800083e72c9c0004137826e0002063c089018d07be35c800083d331cc00041df943a00020eaca750001071e63a8000838b2b5c00041c3a48600020e0cab5000101ce0448072837f09e4000405580aa00020ddc64b000106de5a88000836b488400041b398b200020d7d019000106b691b8000834f4a14000419f8c3200020cdc08921cd06267dc800083033eec000417f965a00020bdcc49000105e658c800082e723c40004087810e0002042c085000105c6534800082c702240d7415b85be00020a9c2db000101be044806e82930d9c000414186d2000209fc35f000104d616a80008267070c00041278376000208fc1c1000104760d9800081db0be400040db85fe0002066c7bf002d02c60008829010a359c62c8dff1f1d020e05489f9002f02a400b898880d708341bc8b1301620334525870b0b69005e035801703261e1c05580830d4201fc0c680db023e04e45d640db802e064c03580830d4206340764083802e1e1c055808301b6047409c811f80021b2c40e411d8002005c06d86cb234e01ac0c980ed804e078a06dc0830006005c3c380db00860eb4074c001010a45646b3843b0d99036e0008083002e009c3c3820d0086001c0ff839d01dd020e000806b002e064c01380830d96469c0f44083875a000c035802701b6020c112873f040235e2041c6310aba000c1c4897f010626049d7897112e61d4c0a08bc481070de404140db804e005c0c98a4d041a036c12d82250e7e02c4927896127260c94144830b1301036e4b88391072609c44bd82530fe221bc12383bb14050366393830a8187000458991a7090d020649d86b313b501ae0358081002d01ae00b806b0dc20362035c003004e005c035808183ae01f2035c001041a2b94035802d06f2013c0588ab50dd643b2035c0010dc21cec8d38fb9006203e40408b270b31005e054898901da036c0358695002e1e1c055800301861fc46798337048e03a43b188c7065e0e2479c87c10196274a074c0ab01d2032c4ec40e9804e02ac06589a7018b276c40d811c8187000c07487f080d7005c06d80c31312009c035894312fa009c3f8824712e2206c1a980c512fd03b601380c3002e00040018d670b9a17246798367045a0cb40a6881706660c3420a8105097903a6679833700570de4015406b82e633ca01bc93b0d7e2762015c0370665005e01387870156) (ReplayFast.packedGroup 6 0x15438c800b928e002c4e440558032001c671403f9e4600b40cd40199312001400a87c10dfa1a1c001805f00c2006402a803f194a1b2c0c98763012e19ec06184850d3d015600183170e5e006c03e4019800a005402f8061000e000c0128971062a09c401780550032260a02acd6700a901863e08007000601840318025062a00bc5d6898300ca0c7439880a5064a020a032c071134d018e0018007004a0c5401783bd0282021c10740618d96064c015820d00d9017e002801500060c5c1dc802900a2260c397805f002a014400287c100060ee4003813112f600a44c18c6d0e5e009433585471c8a01841c48109197e086479c874f0bfe24f44df885b002623443c48c8680c304fc196817101e2313c050870d086603ec89e4029804a32943658763012e19ec047870d0d3e325452e845c802b00547d0898900520eb202fc9751e46091c0ac40339e46049471b4029806600540148983003625c2014c03300060c5c1dc802912ea3c8c12381c900a500a6002800302f60ee40198015000e151c0c880e5054204c403a8029141e24844e1810b0e621cbc0444033802a001400182a50bc6260c02f8033071208dc4bf405f89660bbc5f785b5095625e2019c189065e0cb407c910a803709c400cc73100bd00561d680150036001400c898912e209c44c0800d186625fa00cc00700060064791833714aa083a00ccb1303260de4015806b149616d42688188802b0eb4019801b000a001c00189750326018c00e8315005e359c00c801500c100be01781330301018e00d85b7131200564b8897b12fe001c489832302ca400c00a4061945624bc4a78a33142a26ec4e88271013500ce1d68975000a064c00d800700060c540f081b7006601544c440338aea00cc0e34055800602644bd4033804204cc6b3401b8066006c00183b90f0e024c029c003062e010e29a8f23019638dc2d880358996066a00dc01b006726244bf8003000a05ec12f401b92ea00141d681ab00060ee400d8175131100b629a85b0801b0e44006402b975a05240154005800a02a200fc02d0005001600f87bd0009007e679801f00661bf401a804300a6001c00f8315000a000c0328f5901fe1fc419b814d192608b40a985b50252059a029c003011e0012021c01f1992007c01986fd006a000c00280530086007c01980651eb203fc3f88337029a324c197822d0b6a05445d684b3097605ac0be4053823a076c8b64051811e000a021ccf3000600cc00283b912ea0144047403399e600cc00287c10dfa007c00286871f5601ea019c003000a023c2df85c3031208c4018401f99e600cc37e804300a6007c4ba4053811a1e52024c76303ed011e36a806c8067010c00b80050f821bf43c3868703061e5200bc003002e00ca021c04319e501160b884671f09010e37e804312ea007c0374043808633ca01cc003027e001c36b81bf0556052c04a8f85108200e41974043800600143b190b5042633a47c28201010e0e12002d05113f200146794035803e0b2a002c005029d005680080be800b1bf40028007002a00d40218023008a007c48d89d913b624ec4e9873306d50116003800513ca253c5108a2b125e03ac4fb8b9b171a195c210841900d201845378f631ea62adc0868a608087000c1bc80450086001400384a5002a00d405389e5129e2884515892f142a26ec4fb919f171a09c432b830f1e5a0694141841900923d92021c003002a00d41dc813f00b6032406f8066806b005437e803500861fc4123801f134e279406289d88087000c1bc8043008b2eb40a48d32808700d400280070aba00543c380a713ca253c5108a2b125e28544dd87350cae2e740b281a504e2068431e8a9709be398a01ac003027e001437e80150772006c01a81471082016c00387f1048e010c12885290af643b4020812b0caa33a40e683e500a9010e00286fd002a0ee401a8787000e04ec00f819d0362011c4f289d913b624ec4de812d1d56004c05b8ae6806b007c07e89e4806716fc1bc818900660cca00ac015000a000c3f883371f660534019d1c9033d00b62df837903120ccc11683b0802b00541d64027827e07541d081a2802b001400183b9062e006c3f8801501661ccc0cd810b004e001c67a802900060c5c0598733033600b40988988805b248406889c28053253c0988940802b07b400a81ca804f0df401784d109ae2fbc0f740159082065a002ccf3000a158437e8015003f14d4001831700a21fc42a5835306a23bdc265802910b22384447828707f2039a00ac01f000a0134614400599e6053c00a801f00661bf40f380030f0e009c016800700060c5c02180231dee3c8c022819d04e20d442a5806109960cf47cb802910b20014180825d11c2223c01a84e900a500ce0a7855d0dfa005400f81e70f0e00cc01385351e46091c06580511dee38dc138806109963e5c5788867152e09743378419031e235c19f868f12fd009e003891b134e27944ec802713b5014e25380528067000c00a802d805a018c4c4401599e6000c02d8007003e00cc4ba83b900a201bc06e80df175a027c7c2801480df000c09f8379019205c42f181ce806700cc679405b873e08cc0fa4033803e25d41dc803300a314d400183170fe2152c123804b89960562019c0030036053a00fc03319e6045400f8982804f0bd405a401f99e6))) (q (q (ReplayFast.packedGroup 5 0x5ec03f8059027e1a8402d818d03c21cec0db804f0062077c013800f008205c41e8803c802b00240028015084e1e6c02c4015801200140c98bd100fd004e04380748017001400186fd0056032c71b8f23005a132c3398db8801302ec002c00b0f7a02a40048013001615840028007002a076410740158016055c2b04009802a000c005801b0026001c2b08005007e083c0178087023e00ec1d5802100120ca400c403b8036004c0018005000e005401f802f023e083c043832d169a00849c48019806210ec09140158016006c009803b002a15844b8898304e21cc4397897710b2223c00c8a8b0bca478a01dc00503260554017c003000a002c0038315005e1584107819f010e049c01d8a53087e015a01dc561065a0cbc11c80570076041200dc013000a001c001801b007e083c043817700ea00c4099822d005e0954104819e807f05dc0c4401b8026002c02687bf0ac2260c4b887310e5e09c442c888f0e0600660038003062e247406b89208027006400585610772004c033872f00060c5c398815912e90066002800302f6002c1d181f500261f140e2813f0ac20064416822107de04640048105038606cc6b34019802a000c00581c501c615844bb837f12f500563df800a8027000c00583a303ea071409f8005000e01343df882b002633b40f9815b0366306c0ca881f0476191c04e4013801620ac0268003074607d40e28561000a001c00981190286311c004810503fe09dc11c81c30365004e09f83ef04760aa40ca815b010e2c2a005c00b0151004604580028017002c0028011000e082a008c003000e05ec67a400b80320154009800b24aa006c01f400b8026002c02a8019000a0054335878700a609c400889e500672da471b4011802200cc4ee405380a6269a009c00b00aa00640038005002a19ac722805f004a497c138801b125e253c51c89d1051e0bc43978731002607c40c38867113e058a00dc271003628b4008c15d0605002e02a80190772002c008803f80ce1c6401f406780a6277a01fc00700060c5c516892713ba1cbc01f401180160ee402a878700a625d2005c015000a00640058a3300c6494a005c005002a391400180250772015400c8007062e018c3e080110e32001c493800b13dd018e0018025022501564c48055002a001400c80630f8225c44c0800d12ee0c844ba8271062221c2031c7c100be16dc8b9405f800e000c36581931d42063418a81890062021c0a94055802a001400c80551466017c92989e50f8227dc365903480bf00540028055003228cc0c5925280ab00647d08015000a066400a81a9002a00143e08025003239140c5898306ee) (ReplayFast.packedGroup 4 0x4407c85970089006600a800f0012000c014801880370014350818d03c5004e00a800f001200143508007000639141458ea1002606240a9806306290056007800500f227e4679800f000a262426d80790012001c3e0801f006e005400580c100ca1afc8cd8584802b003c002801f006e01e44c484db0772002c00d8014803f003c00280790d2a00244c484db0006007c024801b07720834023400f8012009400787c30009005e71b81170069003e004802513f233cc01080170012003c3ca87c10dfa1e1c0048687000e05844b88975123a3054005897a804333cc00b80a70f29005e00b8cf3028a002200bc003001204fc1dc80d5002e33cc3c3879500370024343816c802f000c0978008802b0144004400f802a003c67980090f82006a007c01519e6003c0038795002e25c460a891280371e1c0048687000a1bf43ca816112fa1af44df4017801203d44bd4015801e005c679400f807200260548009000a028c0078009000a005403f8019800a1a840038003031a1cec027818900620c540ef40158012047c6fd8004801f002400a800f000a000c0bd808100fe01641dc83170fe2091c0278019009638da00cc003027e00640f9815b12f204cc2cc4019800604fc0038ced0032294c0bc4019800a1a8402e81350159003e00280090006)) (q (ReplayFast.packedGroup 3 0x3c000828b002a1a840578a530cf9001e0008013001e07f4002400180121ef40008005001e077400c8009000e1e1c008800b0f8225c44c08271001a1c9c0de4011801e005400380010035001e00080190f0e002400a8003062e0ee4003804300210066009800f01220012003c003002a002401487bd027e0ee400286a102fe063400f859901f225e408781b88003007400c80150e76000c0c48013001e001c000401d800a1a8400a8009031a1cec018810b077200743e080130046000c18b89750a9600d4791401f8f0e004c00480150d0e00cc07b401d800a1a8400a8009031a1cec0188013000e003c00e80030f82) (ReplayFast.packedGroup 2 0x163a02a400286a1002a001c0e98561001e000c00480150002001c00287c1001a0e3418880610a660cc44b880d91301000e1dc800700060c5c0058f23002e3bda005c009000604fc047800a801b000400780051a0618aa005c003000a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h64 h91 h110 h122 h123 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z990,Z4136,Z990,Z990⟩,(R u1 Z1655 1),Z2399⟩,⟨⟨Z459,Z3417,Z459,Z459⟩,Z1163,(R (R Z1824 u44 44) u164 164),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z625,Z3823,Z625,Z625⟩,Z1416,(R u71 Z2004 71),(R u54 Z2703 54)⟩,⟨⟨(R Z789 u72 72),(R (R Z4072 u27 27) u91 91),(R Z789 u72 72),(R Z789 u72 72)⟩,Z1529,Z2258,Z2854⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3291,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1025 u5 5),Z4152,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1710,Z2422⟩,⟨⟨Z513,Z3495,Z513,Z513⟩,Z1196,Z1860,Z2647⟩,⟨⟨(R u70 Z670 70),Z4024,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1451 u157 157),Z2045,(R u54 Z2759 54)⟩,⟨⟨Z854,Z4088,Z854,Z854⟩,Z1563,Z2289,(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3310,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1069 6),(R Z1743 u66 66),(R u110 Z2464 110)⟩,⟨⟨Z559,Z3606,Z559,Z559⟩,Z1269,(R Z1902 u69 69),Z2663⟩,⟨⟨(R u7 Z706 7),Z4040,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,(R u57 Z2081 57),Z2807⟩,⟨⟨Z886,Z4104,Z886,Z886⟩,(R (R Z1609 u64 64) u160 160),(R u110 Z2361 110),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨Z425,Z3353,Z425,Z425⟩,(R u7 Z1124 7),Z1774,(R u57 Z2502 57)⟩,⟨⟨Z579,Z3670,Z579,Z579⟩,(R Z1321 u122 122),(R u7 Z1968 7),Z2685⟩,⟨⟨Z752,Z4056,Z752,Z752⟩,Z1509,Z2188,Z2831⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4120,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1628,(R u110 Z2381 110),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3237 u59 59) u191 191),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,Z4140,Z995,Z995⟩,(R u65 Z1670 65),Z2408⟩,⟨⟨(R Z468 u66 66),Z3441,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1174,Z1831,Z2606⟩,⟨⟨(R Z631 u69 69),Z3866,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1420,Z2017,(R Z2726 u181 181)⟩,⟨⟨(R u1 Z798 1),(R (R Z4076 u27 27) u91 91),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,Z2264,(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3298,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1035,Z4156,Z1035,Z1035⟩,Z1720,Z2431⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3517,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1204,(R Z1876 u5 5),Z2651⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4028,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1457,Z2054,(R u54 Z2764 54)⟩,⟨⟨Z863,Z4092,Z863,Z863⟩,Z1575,(R (R Z2300 u46 46) u173 173),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3315,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1086 70),Z1748,Z2471⟩,⟨⟨Z565,Z3613,Z565,Z565⟩,Z1286,(R u54 (R u6 Z1921 6) 54),Z2667⟩,⟨⟨(R u71 Z721 71),Z4044,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,Z2126,Z2812⟩,⟨⟨(R Z895 u66 66),Z4108,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1614,(R u110 Z2366 110),(R u123 Z3084 123)⟩⟩,⟨⟨⟨Z434,Z3376,Z434,Z434⟩,(R u7 Z1130 7),Z1783,Z2511⟩,⟨⟨Z596,Z3703,Z596,Z596⟩,Z1388,(R u7 Z1976 7),Z2689⟩,⟨⟨(R Z761 u8 8),Z4060,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1513,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2836⟩,⟨⟨Z954,Z4124,Z954,Z954⟩,Z1634,Z2385,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3245,Z141,Z141⟩,⟨Z999,Z4144,Z999,Z999⟩,Z1693,Z2412⟩,⟨⟨Z474,Z3449,Z474,Z474⟩,(R Z1184 u8 8),Z1841,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u6 Z641 6),Z4016,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1424 u91 91),Z2028,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R Z814 u145 145),Z4080,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1543,Z2269,Z2890⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3302,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1043,Z4160,Z1043,Z1043⟩,Z1725,Z2435⟩,⟨⟨Z538,Z3545,Z538,Z538⟩,(R Z1213 u72 72),Z1884,Z2655⟩,⟨⟨(R u7 Z691 7),Z4032,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),(R Z2063 u72 72),(R u54 Z2768 54)⟩,⟨⟨Z872,Z4096,Z872,Z872⟩,(R Z1583 u91 91),(R u110 Z2306 110),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3319,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1097 70),Z1754,(R u110 Z2476 110)⟩,⟨⟨Z569,Z3641,Z569,Z569⟩,(R (R Z1294 u58 58) u154 154),(R u110 (R u70 Z1940 70) 110),Z2677⟩,⟨⟨(R u71 Z729 71),(R (R Z4048 u27 27) u91 91),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1496,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2817⟩,⟨⟨Z905,Z4112,Z905,Z905⟩,Z1618,(R u110 Z2371 110),Z3096⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3384,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1146 71),(R Z1796 u67 67),Z2551⟩,⟨⟨Z609,Z3757,Z609,Z609⟩,Z1392,(R u71 Z1991 71),Z2693⟩,⟨⟨Z771,(R (R Z4064 u27 27) u91 91),Z771,Z771⟩,Z1518,(R u123 Z2216 123),Z2840⟩,⟨⟨(R Z976 u148 148),Z4128,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1638,Z2389,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u123 Z3255 123),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1003,Z4148,Z1003,Z1003⟩,Z1701,Z2418⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3473,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1190,Z1849,(R u123 Z2638 123)⟩,⟨⟨(R u70 Z661 70),Z4020,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1431,Z2038,(R u54 Z2755 54)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4084,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1555 u27 27),Z2273,Z2903⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3306,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1053 u69 69),Z4164,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1733,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨Z554,Z3553,Z554,Z554⟩,(R u57 Z1226 57),Z1892,Z2659⟩,⟨⟨(R u7 Z700 7),Z4036,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1482,(R u57 Z2074 57),(R u54 Z2777 54)⟩,⟨⟨Z878,Z4100,Z878,Z878⟩,Z1587,(R u110 Z2357 110),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3327,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1116 7),(R Z1768 u3 3),(R u57 Z2493 57)⟩,⟨⟨Z575,Z3651,Z575,Z575⟩,(R (R Z1317 u89 89) u122 122),Z1958,Z2681⟩,⟨⟨Z739,Z4052,Z739,Z739⟩,Z1502,(R u110 Z2161 110),Z2821⟩,⟨⟨Z925,Z4116,Z925,Z925⟩,Z1622,(R u110 Z2377 110),(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z451,Z3390,Z451,Z451⟩,(R u71 Z1153 71),Z1800,Z2583⟩,⟨⟨Z616,Z3813,Z616,Z616⟩,Z1412,(R u71 Z1999 71),Z2697⟩,⟨⟨Z781,(R (R Z4068 u27 27) u91 91),Z781,Z781⟩,Z1523,Z2253,Z2845⟩,⟨⟨Z980,Z4132,Z980,Z980⟩,(R u1 Z1647 1),Z2394,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z992,Z4137,Z992,Z992⟩,(R u1 Z1656 1),Z2401⟩,⟨⟨Z460,Z3424,Z460,Z460⟩,Z1168,(R (R Z1825 u44 44) u164 164),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3824,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1417,Z2005,(R u54 Z2704 54)⟩,⟨⟨(R Z791 u72 72),(R (R Z4073 u27 27) u91 91),(R Z791 u72 72),(R Z791 u72 72)⟩,Z1530,Z2260,Z2857⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3292,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),Z4153,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1715 u2 2),Z2424⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3500,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1198,Z1869,Z2648⟩,⟨⟨(R u70 Z673 70),Z4025,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1453 u157 157),Z2048,(R u54 Z2760 54)⟩,⟨⟨Z856,Z4089,Z856,Z856⟩,Z1564,(R (R Z2297 u46 46) u173 173),(R Z2909 u118 118)⟩⟩,⟨⟨⟨Z368,Z3311,Z368,Z368⟩,(R u54 (R u6 Z1073 6) 54),(R Z1744 u66 66),Z2466⟩,⟨⟨Z560,Z3608,Z560,Z560⟩,Z1275,Z1905,Z2664⟩,⟨⟨(R u71 Z714 71),Z4041,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,(R u57 Z2083 57),Z2808⟩,⟨⟨Z889,Z4105,Z889,Z889⟩,(R (R Z1610 u64 64) u160 160),(R u110 Z2362 110),(R u123 (R Z3050 u91 91) 123)⟩⟩,⟨⟨⟨Z428,Z3372,Z428,Z428⟩,(R u7 Z1126 7),Z1775,(R u57 Z2503 57)⟩,⟨⟨Z580,Z3689,Z580,Z580⟩,Z1375,(R u7 Z1971 7),Z2686⟩,⟨⟨Z755,Z4057,Z755,Z755⟩,Z1510,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2833⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4121,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1629,Z2382,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 Z3242 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z996,Z4141,Z996,Z996⟩,(R u65 Z1673 65),Z2409⟩,⟨⟨(R Z469 u66 66),Z3443,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1176,Z1836,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z633,Z3868,Z633,Z633⟩,Z1421,Z2019,Z2742⟩,⟨⟨(R u1 Z802 1),Z4077,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1536,Z2266,(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3299,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4157,Z1037,Z1037⟩,Z1721,Z2432⟩,⟨⟨Z527,Z3519,Z527,Z527⟩,Z1207,Z1879,Z2652⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4029,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1468,(R Z2059 u72 72),(R u54 Z2765 54)⟩,⟨⟨(R Z866 u2 2),Z4093,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1576,(R (R Z2301 u46 46) u173 173),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3316,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1089 70),Z1749,(R u110 Z2472 110)⟩,⟨⟨Z566,Z3632,Z566,Z566⟩,(R (R Z1291 u58 58) u154 154),(R u54 (R u6 Z1924 6) 54),Z2674⟩,⟨⟨(R u71 Z723 71),Z4045,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2813⟩,⟨⟨(R Z896 u66 66),Z4109,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1615,(R u110 Z2367 110),(R u123 Z3085 123)⟩⟩,⟨⟨⟨Z437,Z3378,Z437,Z437⟩,(R u71 Z1139 71),Z1784,Z2541⟩,⟨⟨Z599,Z3750,Z599,Z599⟩,Z1389,(R u7 Z1977 7),Z2690⟩,⟨⟨(R Z763 u8 8),Z4061,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1514,(R u123 Z2204 123),Z2837⟩,⟨⟨(R Z972 u148 148),Z4125,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1635,Z2386,Z3129⟩⟩⟩,⟨⟨⟨⟨Z161,Z3246,Z161,Z161⟩,⟨Z1000,Z4145,Z1000,Z1000⟩,Z1695,Z2413⟩,⟨⟨Z478,Z3469,Z478,Z478⟩,(R Z1186 u8 8),Z1846,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),(R (R Z4017 u27 27) u91 91),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1425 u91 91),(R Z2033 u8 8),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4081,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1544,Z2270,Z2891⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3303,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1045,Z4161,Z1045,Z1045⟩,Z1727,Z2444⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3546,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R Z1214 u72 72),Z1886,Z2656⟩,⟨⟨(R u7 Z694 7),(R (R Z4033 u27 27) u91 91),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2067 57),(R u54 Z2770 54)⟩,⟨⟨Z873,Z4097,Z873,Z873⟩,Z1584,(R u110 Z2311 110),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3320,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1100 70),Z1758,Z2479⟩,⟨⟨Z570,Z3642,Z570,Z570⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1944 70),Z2678⟩,⟨⟨(R u71 Z730 71),Z4049,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1497,(R u110 Z2154 110),Z2818⟩,⟨⟨Z911,Z4113,Z911,Z911⟩,Z1619,(R u110 Z2372 110),Z3098⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3385,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u71 Z1148 71),(R Z1797 u67 67),(R u54 Z2553 54)⟩,⟨⟨Z610,Z3769,Z610,Z610⟩,Z1393,(R u71 Z1993 71),Z2694⟩,⟨⟨Z772,(R (R Z4065 u27 27) u91 91),Z772,Z772⟩,Z1519,(R Z2218 u105 105),Z2841⟩,⟨⟨(R Z977 u148 148),Z4129,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1639,Z2390,(R u110 Z3200 110)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u123 Z3256 123),Z187,Z187⟩,⟨Z1004,Z4149,Z1004,Z1004⟩,Z1704,Z2419⟩,⟨⟨Z501,Z3488,Z501,Z501⟩,Z1191,Z1850,Z2639⟩,⟨⟨(R u70 Z664 70),Z4021,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1434,Z2040,(R u54 Z2756 54)⟩,⟨⟨Z845,Z4085,Z845,Z845⟩,(R Z1557 u27 27),Z2274,Z2904⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3307,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1056 u69 69),Z4165,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1736,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z555,Z3555,Z555,Z555⟩,(R u57 Z1234 57),Z1895,Z2660⟩,⟨⟨(R u7 Z701 7),Z4037,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1483,(R u57 Z2076 57),(R u54 Z2778 54)⟩,⟨⟨Z880,Z4101,Z880,Z880⟩,Z1590,(R u110 Z2358 110),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3328,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1118 7),(R Z1769 u3 3),(R u57 Z2496 57)⟩,⟨⟨Z576,Z3661,Z576,Z576⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1962 7),Z2682⟩,⟨⟨Z746,Z4053,Z746,Z746⟩,Z1505,(R (R Z2167 u105 105) u122 122),Z2823⟩,⟨⟨Z928,Z4117,Z928,Z928⟩,Z1623,(R u110 Z2378 110),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z453,Z3412,Z453,Z453⟩,(R u71 Z1155 71),Z1806,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z618,Z3816,Z618,Z618⟩,Z1413,(R u71 Z2000 71),Z2698⟩,⟨⟨Z784,(R (R Z4069 u27 27) u91 91),Z784,Z784⟩,Z1525,Z2254,Z2846⟩,⟨⟨Z981,Z4133,Z981,Z981⟩,(R u1 Z1649 1),Z2395,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z993,Z4138,Z993,Z993⟩,(R u1 Z1659 1),Z2404⟩,⟨⟨Z463,Z3425,Z463,Z463⟩,Z1170,Z1826,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3854,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1418,Z2011,(R u54 Z2706 54)⟩,⟨⟨Z792,(R (R Z4074 u27 27) u91 91),Z792,Z792⟩,Z1531,Z2261,Z2858⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3293,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1032,Z4154,Z1032,Z1032⟩,(R Z1716 u2 2),Z2429⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3501,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1200,(R Z1874 u5 5),Z2649⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4026,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1454 u157 157),Z2049,(R u54 Z2761 54)⟩,⟨⟨Z858,Z4090,Z858,Z858⟩,Z1569,(R (R Z2298 u46 46) u173 173),Z2910⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3312,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u54 (R u6 Z1076 6) 54),(R Z1745 u66 66),Z2468⟩,⟨⟨Z561,Z3610,Z561,Z561⟩,Z1277,(R u54 (R u6 Z1915 6) 54),Z2665⟩,⟨⟨(R u71 Z717 71),Z4042,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,Z2086,Z2810⟩,⟨⟨(R Z892 u66 66),Z4106,(R Z892 u66 66),(R Z892 u66 66)⟩,(R (R Z1612 u64 64) u160 160),(R u110 Z2363 110),Z3052⟩⟩,⟨⟨⟨Z431,Z3373,Z431,Z431⟩,(R u7 Z1127 7),Z1777,(R u57 Z2505 57)⟩,⟨⟨Z590,Z3690,Z590,Z590⟩,Z1386,(R u7 Z1973 7),Z2687⟩,⟨⟨Z758,Z4058,Z758,Z758⟩,Z1511,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2834⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4122,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1630,Z2383,(R u57 Z3122 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u123 Z3243 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z997,Z4142,Z997,Z997⟩,(R u65 Z1679 65),Z2410⟩,⟨⟨(R Z472 u66 66),Z3445,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1178,Z1837,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u6 Z635 6),Z3870,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1422 u91 91),Z2022,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u1 Z804 1),Z4078,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1537,Z2267,(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3300,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4158,Z1039,Z1039⟩,Z1722,Z2433⟩,⟨⟨Z528,Z3521,Z528,Z528⟩,(R Z1210 u72 72),Z1881,Z2653⟩,⟨⟨Z686,Z4030,Z686,Z686⟩,(R (R Z1476 u89 89) u125 125),(R Z2060 u72 72),(R u54 Z2766 54)⟩,⟨⟨(R Z868 u2 2),Z4094,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1581 u91 91),(R Z2302 u173 173),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3317,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1091 70),Z1751,(R u110 Z2473 110)⟩,⟨⟨Z567,Z3633,Z567,Z567⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1935 70),Z2675⟩,⟨⟨(R u71 Z726 71),Z4046,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2814⟩,⟨⟨Z898,Z4110,Z898,Z898⟩,Z1616,(R u110 Z2368 110),(R u123 Z3086 123)⟩⟩,⟨⟨⟨Z440,Z3380,Z440,Z440⟩,(R u71 Z1142 71),(R Z1794 u67 67),(R u54 Z2542 54)⟩,⟨⟨(R Z601 u5 5),Z3752,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1390,(R u7 Z1978 7),Z2691⟩,⟨⟨Z768,Z4062,Z768,Z768⟩,Z1516,(R u123 Z2206 123),Z2838⟩,⟨⟨(R Z973 u148 148),Z4126,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1636,Z2387,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3247,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1001,Z4146,Z1001,Z1001⟩,Z1696,Z2415⟩,⟨⟨Z481,Z3470,Z481,Z481⟩,(R Z1187 u8 8),Z1847,(R u123 Z2625 123)⟩,⟨⟨(R u6 Z647 6),Z4018,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1426 u91 91),(R Z2034 u8 8),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4082,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1549,Z2271,Z2892⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3304,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1048,Z4162,Z1048,Z1048⟩,Z1730,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3547,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1223 57),Z1889,Z2657⟩,⟨⟨(R u7 Z695 7),Z4034,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2070 57),(R u54 Z2771 54)⟩,⟨⟨Z875,Z4098,Z875,Z875⟩,(R Z1585 u91 91),(R (R Z2328 u105 105) u125 125),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3321,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1105 u118 118),Z1760,Z2486⟩,⟨⟨Z573,Z3644,Z573,Z573⟩,Z1309,(R u110 (R u70 Z1946 70) 110),Z2679⟩,⟨⟨(R u71 Z732 71),Z4050,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,(R u110 Z2156 110),Z2819⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4114,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1620,(R u110 Z2374 110),(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z448,Z3386,Z448,Z448⟩,(R u71 Z1150 71),(R Z1798 u67 67),(R u54 Z2560 54)⟩,⟨⟨Z612,Z3810,Z612,Z612⟩,Z1394,(R u71 Z1994 71),Z2695⟩,⟨⟨Z775,(R (R Z4066 u27 27) u91 91),Z775,Z775⟩,Z1520,Z2250,Z2843⟩,⟨⟨Z978,Z4130,Z978,Z978⟩,Z1640,Z2392,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3257,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1019,Z4150,Z1019,Z1019⟩,Z1705,Z2420⟩,⟨⟨Z504,Z3489,Z504,Z504⟩,Z1193,Z1851,(R u123 Z2640 123)⟩,⟨⟨(R u70 Z667 70),Z4022,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1439,Z2042,(R u54 Z2757 54)⟩,⟨⟨Z847,Z4086,Z847,Z847⟩,(R Z1560 u27 27),Z2275,(R Z2906 u118 118)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3308,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4166,Z1057,Z1057⟩,(R Z1741 u66 66),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z556,Z3598,Z556,Z556⟩,(R u57 Z1235 57),(R Z1900 u69 69),Z2661⟩,⟨⟨(R u7 Z703 7),Z4038,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1484,(R u57 Z2078 57),(R u54 Z2779 54)⟩,⟨⟨Z882,Z4102,Z882,Z882⟩,Z1595,(R u110 Z2359 110),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨Z421,Z3351,Z421,Z421⟩,(R u7 Z1120 7),(R Z1772 u3 3),(R u57 Z2497 57)⟩,⟨⟨Z577,Z3663,Z577,Z577⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1965 7),Z2683⟩,⟨⟨Z749,Z4054,Z749,Z749⟩,Z1506,Z2170,Z2824⟩,⟨⟨Z931,Z4118,Z931,Z931⟩,Z1624,(R u110 Z2379 110),(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z454,Z3413,Z454,Z454⟩,(R u71 Z1156 71),(R (R Z1820 u44 44) u164 164),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z619,Z3817,Z619,Z619⟩,Z1414,(R u71 Z2002 71),Z2700⟩,⟨⟨(R Z786 u72 72),(R (R Z4070 u27 27) u91 91),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1526,Z2255,Z2847⟩,⟨⟨Z985,Z4134,Z985,Z985⟩,(R u1 Z1650 1),Z2396,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z994,Z4139,Z994,Z994⟩,(R Z1661 u161 161),Z2406⟩,⟨⟨Z466,Z3427,Z466,Z466⟩,Z1172,Z1828,Z2594⟩,⟨⟨(R Z630 u69 69),Z3865,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1419,Z2016,Z2712⟩,⟨⟨(R u1 Z795 1),(R (R Z4075 u27 27) u91 91),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1533,Z2262,Z2859⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3294,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1034,Z4155,Z1034,Z1034⟩,(R Z1718 u2 2),Z2430⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3505,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1202,(R Z1875 u5 5),Z2650⟩,⟨⟨(R u70 Z676 70),Z4027,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,Z2051,(R u54 Z2762 54)⟩,⟨⟨Z860,Z4091,Z860,Z860⟩,Z1570,(R (R Z2299 u46 46) u173 173),(R Z2911 u118 118)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3313,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u54 (R u6 Z1077 6) 54),Z1746,Z2470⟩,⟨⟨Z564,Z3611,Z564,Z564⟩,Z1283,(R u6 Z1918 6),Z2666⟩,⟨⟨(R u71 Z720 71),Z4043,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,Z2117,Z2811⟩,⟨⟨(R Z894 u66 66),Z4107,(R Z894 u66 66),(R Z894 u66 66)⟩,(R (R Z1613 u64 64) u160 160),(R u110 Z2365 110),(R u123 Z3083 123)⟩⟩,⟨⟨⟨Z433,Z3375,Z433,Z433⟩,(R u7 Z1129 7),Z1778,(R u57 Z2506 57)⟩,⟨⟨Z592,Z3696,Z592,Z592⟩,Z1387,(R u7 Z1974 7),Z2688⟩,⟨⟨(R Z760 u8 8),Z4059,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1512,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2835⟩,⟨⟨Z951,Z4123,Z951,Z951⟩,Z1631,Z2384,(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u123 Z3244 123),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z998,Z4143,Z998,Z998⟩,(R (R Z1687 u105 105) u113 113),Z2411⟩,⟨⟨(R Z473 u66 66),Z3446,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1181,Z1839,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z4015,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1423 u91 91),Z2025,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u1 Z806 1),Z4079,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1538,Z2268,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3301,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4159,Z1041,Z1041⟩,Z1724,Z2434⟩,⟨⟨Z532,Z3524,Z532,Z532⟩,(R Z1212 u72 72),Z1883,Z2654⟩,⟨⟨(R u7 Z688 7),Z4031,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1477 u89 89) u125 125),(R Z2061 u72 72),(R u54 Z2767 54)⟩,⟨⟨(R Z870 u2 2),Z4095,(R Z870 u2 2),(R Z870 u2 2)⟩,(R Z1582 u91 91),(R u110 Z2304 110),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3318,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1095 70),Z1752,(R u110 Z2475 110)⟩,⟨⟨Z568,Z3635,Z568,Z568⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1938 70),Z2676⟩,⟨⟨(R u71 Z727 71),Z4047,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1494,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2815⟩,⟨⟨Z902,Z4111,Z902,Z902⟩,Z1617,(R u110 Z2369 110),(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3382,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1144 71),(R Z1795 u67 67),(R u54 Z2547 54)⟩,⟨⟨(R Z602 u5 5),Z3756,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1391,(R u71 Z1988 71),Z2692⟩,⟨⟨Z769,(R (R Z4063 u27 27) u91 91),Z769,Z769⟩,Z1517,Z2214,Z2839⟩,⟨⟨(R Z975 u148 148),Z4127,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1637,Z2388,(R u54 Z3167 54)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u123 Z3254 123),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1002,Z4147,Z1002,Z1002⟩,Z1698,Z2416⟩,⟨⟨Z487,Z3472,Z487,Z487⟩,(R Z1189 u8 8),Z1848,(R u123 Z2629 123)⟩,⟨⟨(R u6 Z650 6),Z4019,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,(R Z2035 u8 8),(R u54 Z2754 54)⟩,⟨⟨(R u65 Z830 65),Z4083,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,Z2272,Z2902⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3305,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z4163,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1731,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3550,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1225 57),Z1890,Z2658⟩,⟨⟨(R u7 Z697 7),Z4035,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,(R u57 Z2072 57),(R u54 Z2776 54)⟩,⟨⟨Z876,Z4099,Z876,Z876⟩,(R Z1586 u91 91),(R u110 Z2356 110),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3323,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,Z1763,(R u57 Z2490 57)⟩,⟨⟨Z574,Z3645,Z574,Z574⟩,Z1312,(R u110 (R u70 Z1949 70) 110),Z2680⟩,⟨⟨Z735,Z4051,Z735,Z735⟩,Z1500,Z2158,Z2820⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4115,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1621,(R u110 Z2376 110),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z450,Z3388,Z450,Z450⟩,(R u71 Z1152 71),Z1799,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z613,Z3811,Z613,Z613⟩,Z1395,(R u71 Z1997 71),Z2696⟩,⟨⟨Z777,(R (R Z4067 u27 27) u91 91),Z777,Z777⟩,Z1522,Z2251,Z2844⟩,⟨⟨Z979,Z4131,Z979,Z979⟩,(R u1 Z1644 1),Z2393,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z3261 u125 125),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1022,Z4151,Z1022,Z1022⟩,Z1707,Z2421⟩,⟨⟨Z507,Z3491,Z507,Z507⟩,Z1194,Z1852,(R Z2643 u113 113)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4023,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R Z1450 u157 157),Z2043,(R u54 Z2758 54)⟩,⟨⟨Z849,Z4087,Z849,Z849⟩,Z1562,Z2276,(R Z2907 u118 118)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3309,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z4167,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1742 u66 66),(R u110 Z2463 110)⟩,⟨⟨Z557,Z3602,Z557,Z557⟩,(R Z1237 u27 27),(R Z1901 u69 69),Z2662⟩,⟨⟨(R u7 Z704 7),Z4039,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1485,(R u57 Z2080 57),Z2806⟩,⟨⟨Z884,Z4103,Z884,Z884⟩,Z1601,(R u110 Z2360 110),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨Z424,Z3352,Z424,Z424⟩,(R u7 Z1122 7),Z1773,(R u57 Z2499 57)⟩,⟨⟨Z578,Z3665,Z578,Z578⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1967 7),Z2684⟩,⟨⟨Z751,Z4055,Z751,Z751⟩,Z1508,Z2181,Z2829⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4119,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1627,(R u110 Z2380 110),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z457,Z3415,Z457,Z457⟩,Z1158,(R (R Z1823 u44 44) u164 164),(R (R Z2590 u113 113) u118 118)⟩,⟨⟨Z622,Z3818,Z622,Z622⟩,Z1415,(R u71 Z2003 71),(R u54 Z2701 54)⟩,⟨⟨(R Z787 u72 72),(R (R Z4071 u27 27) u91 91),(R Z787 u72 72),(R Z787 u72 72)⟩,Z1528,Z2256,Z2853⟩,⟨⟨Z989,Z4135,Z989,Z989⟩,(R u1 Z1653 1),Z2398,Z3231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
