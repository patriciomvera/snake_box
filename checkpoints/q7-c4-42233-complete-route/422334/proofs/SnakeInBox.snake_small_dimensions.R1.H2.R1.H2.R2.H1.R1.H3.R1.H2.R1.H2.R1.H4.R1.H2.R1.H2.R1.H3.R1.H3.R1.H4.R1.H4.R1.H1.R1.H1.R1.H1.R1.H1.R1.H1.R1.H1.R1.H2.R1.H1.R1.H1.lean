import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1825502 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 125355600674856) (lf 286739) (lf 286739)) (lf 16040452263) (lf 14966989007) (lf 139104396091597)) (node (node (lf 117657945956498) (lf 126458467762266) (lf 117657945956498) (lf 117657945956498)) (lf 3825639465) (lf 14564384981) (lf 15571026104)) (node (lf 12819095703) (lf 139100906021037) (lf 1004422578034032798) (lf 3408169)) (node (lf 126455112851618) (lf 117111747289283) (lf 1044962122311188646) (lf 3375461))) (node (node (node (lf 647199) (lf 138550545711156) (lf 647199) (lf 647199)) (lf 132504104607917) (lf 123159329751244) (lf 7449960551)) (node (node (lf 7969822190145161576596) (lf 131957099724906) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416524441) (lf 12765570287405265141786) (lf 7382745150)) (node (lf 123708011454621) (lf 4362592303) (lf 6913040483) (lf 3473719)) (node (lf 58827831894059) (lf 127008023109831) (lf 16175145129) (lf 3342701))) (node (node (node (lf 801725406134829203) (lf 123158187999296) (lf 801725406134829203) (lf 801725406134829203)) (lf 12148170915) (lf 12544200349672429731908) (lf 1080995317645164718)) (node (lf 1286173) (lf 105015911211163) (lf 68725987057741) (lf 3383707)) (node (lf 1351717) (lf 11806208975238779568160) (lf 8634112179769926238370) (lf 3342661)) (node (lf 4094042157) (lf 129206509461699) (lf 129207851638955) (lf 3187075))) (node (node (node (lf 117110136316053) (lf 119860995244116) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447589) (lf 12617969311018801217558) (lf 1085498367919587504)) (node (lf 846764701413228692) (lf 68723570860061) (lf 6376087631) (lf 3277077)) (node (lf 125906229502117) (lf 4765294659) (lf 1062977070778040484) (lf 3424599)) (node (lf 4228259887) (lf 13758980293) (lf 68727060930605) (lf 117657945423896)))) (node (node (node (node (lf 1597603) (lf 138549740404776) (lf 1597603) (lf 1597603)) (lf 35737416622121) (lf 16040714443) (lf 9298240007368016167116)) (node (node (lf 18143619768341) (lf 125359358771296) (lf 18143619768341) (lf 18143619768341)) (lf 3825541145) (lf 15101272277) (lf 208915598770236)) (node (lf 1318945) (lf 139101174472885) (lf 12986944728738600517664) (lf 3260715)) (node (lf 26940786663461) (lf 116561924366530) (lf 62129454243941) (lf 3506533))) (node (node (node (lf 1695903) (lf 117660227125306) (lf 1695903) (lf 1695903)) (lf 1080969475564880044) (lf 6107603027) (lf 7449927727)) (node (lf 10404224882845128286226) (lf 34638710399003) (lf 122060489179290) (lf 3195139)) (node (lf 1008911880453062808) (lf 4228341791) (lf 7181492323) (lf 3391803)) (node (lf 129204361732267) (lf 126458200178887) (lf 59930565173291) (lf 3408241))) (node (node (node (lf 46732801122323) (lf 131954281152576) (lf 46732801122323) (lf 46732801122323)) (lf 837768498751226002) (lf 12544200349672429617172) (lf 13577312605488510992432)) (node (lf 6241361947) (lf 855787295844155546) (lf 105180088500219139439820828) (lf 3195149)) (node (lf 29140078370853) (lf 106115691389105) (lf 13134568226422340206660) (lf 3195211)) (node (lf 7315365933) (lf 1053955576194228418) (lf 1062978719843958954) (lf 3416479))) (node (node (node (lf 954862087250813074) (lf 128657088397396) (lf 954862087250813074) (lf 954862087250813074)) (lf 828761849185206420) (lf 122610110881943) (lf 1085497268139327664)) (node (lf 2080595991) (lf 68723839311901) (lf 105784551419033653416149022) (lf 3490073)) (node (lf 1026919682631049378) (lf 13356277955) (lf 1892455) (lf 3391835)) (node (lf 7449468971) (lf 15906480325) (lf 132507057873125) (lf 126454038577176)))) (node (node (node (node (lf 1376393) (lf 116560312827956) (lf 1376393) (lf 1376393)) (lf 11216124835161333678124) (lf 8781650092566125297862) (lf 9298226494919463764140)) (node (node (lf 84628054252196339615170568) (lf 138553498501216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953443865) (lf 1008925627905638552) (lf 16980476092)) (node (lf 53330676293657) (lf 139100905971869) (lf 123709622460577) (lf 3391797)) (node (lf 101716705222821) (lf 125358554316997) (lf 132506789404901) (lf 3424615))) (node (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (lf 3557187619) (lf 5839151171) (lf 132507192090799)) (node (lf 120407060603027) (lf 11584825526706189451290) (lf 68725987057755) (lf 3293443)) (node (lf 11476967587) (lf 106115691405471) (lf 15772459235) (lf 3277117)) (node (lf 102816082649251) (lf 58829979607107) (lf 13355938164705535475754) (lf 3359091))) (node (node (node (lf 10182981046451145187346) (lf 1785946) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11363464596172608782356) (lf 118761551593620) (lf 132507192107185)) (node (lf 6241361941) (lf 35738222026805) (lf 53332690034767) (lf 3326221)) (node (lf 10773132750418941878306) (lf 106115557171361) (lf 128108474425541) (lf 3211601)) (node (lf 15906218155) (lf 7315497035) (lf 68727060930667) (lf 3539325))) (node (node (node (lf 2080579607) (lf 123159664394326) (lf 2080579607) (lf 2080579607)) (lf 4228276247) (lf 118761685827734) (lf 203416228479026)) (node (lf 6375596055) (lf 95509714830349899919622172) (lf 123710025162959) (lf 3244315)) (node (lf 6912548903) (lf 15235342531) (lf 13208364209916567371846) (lf 3342685)) (node (lf 11879702699) (lf 6376005711) (lf 139104127639781) (lf 98967321215016)))) (node (node (node (node (lf 1679517) (lf 125356405981236) (lf 1679517) (lf 1679517)) (lf 106114751783081) (lf 1513271052884099148) (lf 7584211051)) (node (node (lf 101715631349909) (lf 138553766936676) (lf 101715631349909) (lf 101715631349909)) (lf 12416622761) (lf 51133398278171) (lf 7449862207)) (node (lf 106113677910173) (lf 1564735) (lf 123709957996704) (lf 3522869)) (node (lf 8560118009301034123400) (lf 1468229558850871362) (lf 132506789404841) (lf 3391851))) (node (node (node (lf 12013707411) (lf 1572928) (lf 12013707411) (lf 12013707411)) (lf 417811) (lf 1744981) (lf 131407411994799)) (node (lf 120409073901723) (lf 103916399648923) (lf 68725718605853) (lf 3449251)) (node (lf 12013854883) (lf 105015844126878) (lf 15504007363) (lf 3440961)) (node (lf 837765199746654370) (lf 120410282221763) (lf 130307900334251) (lf 3506547))) (node (node (node (lf 117108525670547) (lf 1917034) (lf 117108525670547) (lf 117108525670547)) (lf 103916265447603) (lf 52232641470487) (lf 132507057856689)) (node (lf 12684861595) (lf 33539064504365) (lf 53332690001951) (lf 3260687)) (node (lf 125906229436579) (lf 869299194305052832) (lf 130307766132901) (lf 3473749)) (node (lf 12684992677) (lf 6241755205) (lf 68726792478765) (lf 102264782405656))) (node (node (node (lf 118207768879251) (lf 131955757547606) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973103722518) (lf 48934106603545) (lf 1900760)) (node (lf 14966595743) (lf 139101174472891) (lf 1008928926708973774) (lf 3309861)) (node (lf 96218610196643) (lf 46734412128323) (lf 128108608643271) (lf 3408225)) (node (lf 11745452199) (lf 7449731143) (lf 139104127639725) (lf 116559507521576))))) (node (node (node (node (node (lf 141841429446674) (lf 126455112319016) (lf 141841429446674) (lf 141841429446674)) (lf 16040583343) (lf 16040730831) (lf 139104396091565)) (node (node (lf 117658348617879) (lf 128657491050586) (lf 117658348617879) (lf 117658348617879)) (lf 3825639449) (lf 119311441764505) (lf 15571026104)) (node (lf 14966579351) (lf 139100906021021) (lf 1843297) (lf 3522857)) (node (lf 126455515512999) (lf 125907840311491) (lf 1071984270166769830) (lf 3391845))) (node (node (node (lf 647215) (lf 105565599039546) (lf 647215) (lf 647215)) (lf 132504104607913) (lf 131955422773452) (lf 7449960527)) (node (node (lf 7969822190145161576584) (lf 138554169589866) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 864792845361676440) (lf 122610245001371) (lf 7382745150)) (node (lf 123708011454617) (lf 4362592287) (lf 7181475939) (lf 3506487)) (node (lf 58827831861283) (lf 117661570228418) (lf 1080992019110461608) (lf 3285391))) (node (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 12544200349672429731860) (lf 1076488969238724782)) (node (lf 2214830107) (lf 102816351084699) (lf 68725987057693) (lf 3178761)) (node (lf 29139809902627) (lf 11806208975238511067168) (lf 1876069) (lf 3162439)) (node (lf 7315267629) (lf 129207314800843) (lf 1071986469458690250) (lf 3219847))) (node (node (node (lf 117110136348821) (lf 123159530176596) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447573) (lf 12617996333166656798742) (lf 8892402629997261095088)) (node (lf 1302559) (lf 35738221977645) (lf 6376087583) (lf 3227927)) (node (lf 810742502202319010) (lf 5033730115) (lf 1044961022799544484) (lf 3490135)) (node (lf 7449485359) (lf 15906480331) (lf 68726792429645) (lf 119856968712216)))) (node (node (node (node (lf 13020446866) (lf 102266661453876) (lf 13020446866) (lf 13020446866)) (lf 35737416605737) (lf 14966972615) (lf 9298240007368016167084)) (node (node (lf 48929945346069) (lf 126458870415456) (lf 48929945346069) (lf 48929945346069)) (lf 35737953542185) (lf 123709622493337) (lf 208915598639164)) (node (lf 53330676293663) (lf 139101174472877) (lf 123710025179345) (lf 3309867)) (node (lf 89464347826477860678582308) (lf 125358017388738) (lf 57731273498665) (lf 3539301))) (node (node (node (lf 1695919) (lf 119859250413626) (lf 1695919) (lf 1695919)) (lf 1466419) (lf 5704933443) (lf 110620845065368920025317422)) (node (lf 10404368998033204142098) (lf 34638576115755) (lf 14698496154) (lf 3219847)) (node (lf 2885984291) (lf 516143) (lf 6913024067) (lf 3440955)) (node (lf 102815948431523) (lf 1663051) (lf 61030076801099) (lf 3441009))) (node (node (node (lf 46731190542357) (lf 138551351017536) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 119311307415701) (lf 13577312604388730732592)) (node (lf 4093911069) (lf 846779546229620890) (lf 105181121531399715726917660) (lf 3244301)) (node (lf 55528357437477) (lf 106115691389089) (lf 13134568226422340206628) (lf 3260747)) (node (lf 11879686315) (lf 1053962173398221003) (lf 1071985919098699946) (lf 3441021))) (node (node (node (lf 954862087519273109) (lf 131955623329876) (lf 954862087519273109) (lf 954862087519273109)) (lf 846776247694688404) (lf 122609976533143) (lf 811091)) (node (lf 4228112411) (lf 68723570810925) (lf 123710025195735) (lf 3522841)) (node (lf 1368103) (lf 13624713411) (lf 61029942616135) (lf 3440987)) (node (lf 4228243495) (lf 1062963875027697860) (lf 139104396091627) (lf 128653061865496)))) (node (node (node (node (lf 630829) (lf 117659824472116) (lf 630829) (lf 630829)) (lf 97318524526761) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 84628054252200188107194376) (lf 126459138850916) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288703145) (lf 1794139) (lf 2072764)) (node (lf 10625612834976808796184) (lf 7084401006900703232156) (lf 123709958062288) (lf 3424565)) (node (lf 128104984289417) (lf 1630279) (lf 15638257893) (lf 3457383))) (node (node (node (lf 1812127763) (lf 128655343566906) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 5839151123) (lf 132507192058063)) (node (lf 120409073885339) (lf 105016045559979) (lf 68725718605909) (lf 3326211)) (node (lf 12013838499) (lf 105565935583406) (lf 15369789635) (lf 3350935)) (node (lf 129204361715875) (lf 12175328513094859710530) (lf 131407546245347) (lf 3391859))) (node (node (node (lf 99516071190675) (lf 1835104) (lf 99516071190675) (lf 99516071190675)) (lf 11363446580124630417428) (lf 14295793812) (lf 132507192074449)) (node (lf 6241624093) (lf 35738222026797) (lf 6510338139) (lf 3162383)) (node (lf 10773348923201055662114) (lf 106115288670369) (lf 128108474425509) (lf 3375445)) (node (lf 11879686309) (lf 5436448837) (lf 68726792478821) (lf 3383707))) (node (node (node (lf 5838675991) (lf 125358687682646) (lf 5838675991) (lf 5838675991)) (lf 1396149973103820838) (lf 122060220711062) (lf 1859763)) (node (lf 6375858207) (lf 106115557187765) (lf 123710025162911) (lf 3277083)) (node (lf 6912532515) (lf 15235375299) (lf 13208364209916567371814) (lf 3318163)) (node (lf 11879702695) (lf 7449747535) (lf 130307900350669) (lf 102265856147496)))) (node (node (node (node (lf 1679533) (lf 126455917625396) (lf 1679533) (lf 1679533)) (lf 132503030849705) (lf 132505178595533) (lf 7584211047)) (node (node (lf 119307817394325) (lf 128658296356966) (lf 119307817394325) (lf 119307817394325)) (lf 12416622745) (lf 52232909905995) (lf 901214)) (node (lf 123708011454623) (lf 4362592315) (lf 1013431976446263456) (lf 3359031)) (node (lf 8560118009301034107016) (lf 118211393151171) (lf 15638257833) (lf 3441003))) (node (node (node (lf 10403111059) (lf 116561118134336) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 48933972369429) (lf 1080995317913796814)) (node (lf 120409073868947) (lf 103916399583387) (lf 53332555767885) (lf 3482023)) (node (lf 15235080355) (lf 1581121) (lf 15504007331) (lf 3522881)) (node (lf 1053937981860438178) (lf 129206375243971) (lf 130307900137643) (lf 3539315))) (node (node (node (lf 117110136283283) (lf 1966192) (lf 117110136283283) (lf 117110136283283)) (lf 101716973740197) (lf 47834326425623) (lf 132507057660081)) (node (lf 10805813397) (lf 33539064504349) (lf 6510338127) (lf 3293455)) (node (lf 99517413531813) (lf 869299194036617376) (lf 128108474179749) (lf 3490133)) (node (lf 15906218149) (lf 7315497029) (lf 68727060930661) (lf 105563317338136))) (node (node (node (lf 118208171548823) (lf 138552827412566) (lf 118208171548823) (lf 118208171548823)) (lf 1396149972701069334) (lf 53332287348761) (lf 1900728)) (node (lf 10671579287) (lf 103916399665325) (lf 1008928926708973726) (lf 3211559)) (node (lf 127005338443943) (lf 55531042021443) (lf 131407143297191) (lf 3440993)) (node (lf 12819226795) (lf 7449862223) (lf 139104396091621) (lf 117659019165736))))) (node (node (node (node (node (lf 1335443) (lf 128654135607336) (lf 1335443) (lf 1335443)) (lf 8781505959783715651750) (lf 13893198023) (lf 139104127590605)) (node (node (lf 117658348609682) (lf 131956025983066) (lf 117658348609682) (lf 117658348609682)) (lf 4362543145) (lf 15101272279) (lf 2072701)) (node (lf 14966841503) (lf 106115557138605) (lf 53332690051153) (lf 3162411)) (node (lf 126455515504802) (lf 125908377182403) (lf 1071983720075411622) (lf 3424613))) (node (node (node (lf 148439304618014) (lf 1523770) (lf 148439304618014) (lf 148439304618014)) (lf 864788446912544936) (lf 131956429430988) (lf 7449960495)) (node (node (lf 7969822190145161560200) (lf 138554572243056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1531963) (lf 14899962058) (lf 3162371)) (node (lf 864779649745649816) (lf 516155) (lf 6778806339) (lf 3522871)) (node (lf 10994736874783114616866) (lf 126457663250626) (lf 1925227) (lf 3309935))) (node (node (node (lf 29138736029715) (lf 126456722931776) (lf 29138736029715) (lf 29138736029715)) (lf 12550824099) (lf 12544182333624451366932) (lf 1974385)) (node (lf 1946378261) (lf 855787295844221098) (lf 68725718556749) (lf 3211529)) (node (lf 55528088969251) (lf 11806208974138999439392) (lf 59930162520133) (lf 3227975)) (node (lf 4094009381) (lf 129207314768067) (lf 1071986469458690218) (lf 3375485))) (node (node (node (lf 810733705035423890) (lf 125358553464916) (lf 810733705035423890) (lf 810733705035423890)) (lf 846777897163571364) (lf 12617996332616565440534) (lf 1085498367919390896)) (node (lf 4228128799) (lf 68723839311925) (lf 6376054863) (lf 3293463)) (node (lf 1026915284316102818) (lf 5033746499) (lf 1062975421309026468) (lf 3539287)) (node (lf 3154468903) (lf 14027432133) (lf 68726792429613) (lf 123155503644696)))) (node (node (node (node (lf 17717067785) (lf 105565196386356) (lf 17717067785) (lf 17717067785)) (lf 62126769446957) (lf 16040714439) (lf 8855504637150434525356)) (node (node (lf 48930482233365) (lf 128657893703776) (lf 48930482233365) (lf 48930482233365)) (lf 35737953542169) (lf 14564368537) (lf 1711436585126035516)) (node (lf 35736342732825) (lf 139101174472861) (lf 123710025179297) (lf 3178801)) (node (lf 101716168335525) (lf 125358554259650) (lf 62129454243881) (lf 3359079))) (node (node (node (lf 13825851550) (lf 123157785346106) (lf 13825851550) (lf 13825851550)) (lf 434227) (lf 5704933395) (lf 132507192090855)) (node (lf 120407194837147) (lf 11584834534455804051498) (lf 122060489179290) (lf 3227907)) (node (lf 2886000675) (lf 516127) (lf 6913024035) (lf 3522875)) (node (lf 129204227498147) (lf 58829979623499) (lf 61030076801067) (lf 3457393))) (node (node (node (lf 46732801155093) (lf 1736788) (lf 46732801155093) (lf 46732801155093)) (lf 33538661834789) (lf 14497259716) (lf 132507192107241)) (node (lf 6241394717) (lf 855786745484361882) (lf 1826911) (lf 3260685)) (node (lf 55528894308389) (lf 106115691323553) (lf 13134550210374361710628) (lf 3342667)) (node (lf 11611234469) (lf 1679437) (lf 1941613) (lf 3473789))) (node (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 122060287959238) (lf 811059)) (node (lf 6375596059) (lf 68723570810909) (lf 123710025195727) (lf 3162395)) (node (lf 2751782947) (lf 15235326147) (lf 61029942616103) (lf 3490139)) (node (lf 7449468967) (lf 5436465227) (lf 132507057873101) (lf 131951596797976)))) (node (node (node (node (lf 147339658756124) (lf 119858847760436) (lf 147339658756124) (lf 147339658756124)) (lf 106114751783085) (lf 62128917192783) (lf 1957999)) (node (node (lf 101715094462613) (lf 128658162139236) (lf 101715094462613) (lf 101715094462613)) (lf 12953526453) (lf 52233044189259) (lf 16980476092)) (node (lf 10625756950164884652056) (lf 9298010295745849426076) (lf 1013431976446263456) (lf 3473717)) (node (lf 8560081976655523119240) (lf 56630687883331) (lf 128108608659625) (lf 3539303))) (node (node (node (lf 10134659219) (lf 131953878499386) (lf 10134659219) (lf 10134659219)) (lf 483379) (lf 6107586627) (lf 132507192058031)) (node (lf 102815008776339) (lf 105016045559963) (lf 51133398294557) (lf 3350935)) (node (lf 15235063971) (lf 105565935583390) (lf 15369789603) (lf 3375425)) (node (lf 129205167055019) (lf 120410416455883) (lf 131407546245323) (lf 3424627))) (node (node (node (lf 117108257235091) (lf 1867876) (lf 117108257235091) (lf 117108257235091)) (lf 11363464594523139899412) (lf 118761551593620) (lf 132507191877809)) (node (lf 10805813403) (lf 35738222026781) (lf 53332690034719) (lf 3211535)) (node (lf 99517145063587) (lf 869299194305118384) (lf 130307497681093) (lf 3391829)) (node (lf 12685025453) (lf 6241787981) (lf 59930565189677) (lf 92369177608216))) (node (node (node (lf 5838659603) (lf 126458199326806) (lf 5838659603) (lf 5838659603)) (lf 1396149973103820822) (lf 1777753) (lf 1851570)) (node (lf 10805829787) (lf 106115557187757) (lf 122610245099727) (lf 3178785)) (node (lf 6912598055) (lf 1017924579749298371) (lf 13208337187768711561254) (lf 3342687)) (node (lf 12819243183) (lf 7449731147) (lf 130307900350637) (lf 105564391079976)))) (node (node (node (node (lf 13691617436) (lf 128654940913716) (lf 13691617436) (lf 13691617436)) (lf 132504104607919) (lf 132506252353743) (lf 7584211023)) (node (node (lf 119307280490633) (lf 131956831289446) (lf 119307280490633) (lf 119307280490633)) (lf 12953526441) (lf 12765570287955625001034) (lf 901182)) (node (lf 106113677893785) (lf 4362592315) (lf 123709555343520) (lf 3408183)) (node (lf 1400875) (lf 127007486173379) (lf 16175145189) (lf 3457387))) (node (node (node (lf 12013723795) (lf 117660629778496) (lf 12013723795) (lf 12013723795)) (lf 3959840787) (lf 46734814781461) (lf 1080995317913796782)) (node (lf 837756402579759250) (lf 105015911276715) (lf 68725987057749) (lf 3514795)) (node (lf 15235113123) (lf 35738356260913) (lf 15772442819) (lf 3547567)) (node (lf 3020251173) (lf 129207314784459) (lf 131407411962027) (lf 3252619))) (node (node (node (lf 99516339658901) (lf 2064508) (lf 99516339658901) (lf 99516339658901)) (lf 103915996995733) (lf 12617996333166656897094) (lf 132506789224625)) (node (lf 12684894365) (lf 68723570860085) (lf 6510338079) (lf 3326223)) (node (lf 125905692598437) (lf 869298094524989600) (lf 130307497435301) (lf 3359063)) (node (lf 15906349229) (lf 7315628109) (lf 62129722662957) (lf 1245208))) (node (node (node (lf 118208171532435) (lf 123159932829786) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 53332287332377) (lf 1769656)) (node (lf 12819095707) (lf 103916399665309) (lf 1008928926708908190) (lf 3227943)) (node (lf 127005338427555) (lf 55531042086981) (lf 1071984270166999238) (lf 3490145)) (node (lf 16040452267) (lf 14027448523) (lf 132507057823949) (lf 119858042454056))))) (node (node (node (node (node (lf 1597587) (lf 131952670539816) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 14966972619) (lf 139104127590573)) (node (node (lf 1253401) (lf 138553095848026) (lf 1253401) (lf 1253401)) (lf 4362543129) (lf 14564384921) (lf 208915598770268)) (node (lf 8191210140627843104918) (lf 106115557138589) (lf 12986944728738600517712) (lf 3195179)) (node (lf 1384489) (lf 125908377247941) (lf 1908841) (lf 3457381))) (node (node (node (lf 1433759) (lf 116560715481146) (lf 1433759) (lf 1433759)) (lf 1080961229026328744) (lf 5839167571) (lf 7449927759)) (node (lf 1269787) (lf 34638710399019) (lf 14899962010) (lf 3187075)) (node (lf 1008894837821505688) (lf 4228341807) (lf 6778806307) (lf 3359035)) (node (lf 102816082665643) (lf 126458200121538) (lf 61030211084331) (lf 3375473))) (node (node (node (lf 46730922074131) (lf 128655746220096) (lf 46730922074131) (lf 46730922074131)) (lf 12550824083) (lf 12544200348022960848916) (lf 13577312605488510992464)) (node (lf 4093878299) (lf 855787295844221082) (lf 68725718556701) (lf 3178765)) (node (lf 55528894275619) (lf 106115691421881) (lf 55531981545509) (lf 3342663)) (node (lf 7315234853) (lf 981897982156300482) (lf 1071986469458493610) (lf 3391869))) (node (node (node (lf 954848893111279762) (lf 126458065109076) (lf 954848893111279762) (lf 954848893111279762)) (lf 846777897163571348) (lf 122610110881991) (lf 1085498367650955440)) (node (lf 6375612447) (lf 68723839311917) (lf 6376054815) (lf 3408153)) (node (lf 1026919682362613922) (lf 6644359235) (lf 1062977070777794724) (lf 3359067)) (node (lf 4228243499) (lf 15906513101) (lf 110016382146554406048989228) (lf 125354526933016)))) (node (node (node (node (lf 1245321) (lf 1474612) (lf 1245321) (lf 1245321)) (lf 62126769446953) (lf 16040845519) (lf 9298240007368015970476)) (node (node (lf 84628054252200188107210772) (lf 131956428636256) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339638497305) (lf 15101272217) (lf 2072812)) (node (lf 53330676293661) (lf 139100905971885) (lf 123710025113761) (lf 3375413)) (node (lf 101716705222823) (lf 1026937276964839618) (lf 62129454227497) (lf 3408231))) (node (node (node (lf 1543675923) (lf 125356808634426) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 6107619411) (lf 132507192090831)) (node (lf 102814874558611) (lf 11584834534455804051482) (lf 53332555817045) (lf 3260675)) (node (lf 11208532131) (lf 106115691405487) (lf 15504023779) (lf 3178813)) (node (lf 129205167038635) (lf 58829979639883) (lf 13355938164705535475786) (lf 3482023))) (node (node (node (lf 46732801187861) (lf 1753174) (lf 46732801187861) (lf 46732801187861)) (lf 11363464596172608782372) (lf 14497259668) (lf 132507192107217)) (node (lf 4093878293) (lf 1548349) (lf 53332690034775) (lf 3293453)) (node (lf 55528894341157) (lf 106115557171377) (lf 13134568226422339960868) (lf 3178833)) (node (lf 12684992683) (lf 5167996997) (lf 62129722712165) (lf 3506557))) (node (node (node (lf 1677910035) (lf 119861129461846) (lf 1677910035) (lf 1677910035)) (lf 4228325399) (lf 122060287959190) (lf 679987)) (node (lf 4228112407) (lf 95507501207548606221221916) (lf 123710025195679) (lf 3195163)) (node (lf 56628003282983) (lf 13624729795) (lf 61029808365607) (lf 3277149)) (node (lf 7449600047) (lf 5436465223) (lf 132507057873069) (lf 138548666662936)))) (node (node (node (node (lf 1417373) (lf 123157382692916) (lf 1417373) (lf 1417373)) (lf 132503030849709) (lf 1513262256791076940) (lf 62129856929895)) (node (node (lf 101715631349911) (lf 131956697071716) (lf 101715631349911) (lf 101715631349911)) (lf 101716973658265) (lf 52233044189211) (lf 16980476092)) (node (lf 88521357631641) (lf 9298023808193998979228) (lf 123709958062240) (lf 3506485)) (node (lf 8560118005452542083208) (lf 1468220762757849154) (lf 16175145191) (lf 3359083))) (node (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (lf 417827) (lf 6107586579) (lf 131407411994831)) (node (lf 120407194820755) (lf 103916399648939) (lf 68725718605901) (lf 3416479)) (node (lf 11476983971) (lf 105565935485086) (lf 15772475619) (lf 3408193)) (node (lf 129205167022243) (lf 129206509478091) (lf 131407546245291) (lf 3473779))) (node (node (node (lf 99516339626131) (lf 1884262) (lf 99516339626131) (lf 99516339626131)) (lf 11363464596172608667668) (lf 1761367) (lf 132507057856721)) (node (lf 10537361557) (lf 68723839311931) (lf 6510338135) (lf 3244303)) (node (lf 125905424130211) (lf 869299194305118368) (lf 130307766132933) (lf 3424597)) (node (lf 15906250925) (lf 7315529805) (lf 68726792478797) (lf 98966247473176))) (node (node (node (lf 10256777031044749778962) (lf 128657222615126) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1396146674166186006) (lf 53332287348821) (lf 15638143161)) (node (lf 10805829783) (lf 106115557187741) (lf 122610245099679) (lf 3195173)) (node (lf 10847144907794660253730) (lf 1613893) (lf 13208364209916567142438) (lf 3375457)) (node (lf 16040468655) (lf 6375989319) (lf 139104127639757) (lf 1376296)))) (node (node (node (node (lf 385055) (lf 131953475846196) (lf 385055) (lf 385055)) (lf 132503030833321) (lf 132506252353741) (lf 7584210991)) (node (node (lf 119309428007061) (lf 138553901154406) (lf 119309428007061) (lf 119309428007061)) (lf 12953526425) (lf 12765570287955625000986) (lf 770110)) (node (lf 123705863938201) (lf 532543) (lf 1859683) (lf 3424567)) (node (lf 58827831877675) (lf 127008023044291) (lf 15638241449) (lf 3309933))) (node (node (node (lf 12013756563) (lf 119859653066816) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 51132995510293) (lf 1080995317913600174)) (node (lf 981871590655615122) (lf 105015911276699) (lf 53332555767837) (lf 3547567)) (node (lf 8338730055520019054755) (lf 11806208975238779568176) (lf 15772442787) (lf 3178821)) (node (lf 7315234859) (lf 120410416439491) (lf 131407411765419) (lf 3449251))) (node (node (node (lf 117108525703317) (lf 117661971955796) (lf 117108525703317) (lf 117108525703317)) (lf 99517816152213) (lf 12617996333166656897046) (lf 1085498367919587536)) (node (lf 12684861589) (lf 68723570860077) (lf 6376087639) (lf 3227925)) (node (lf 125906229469349) (lf 1597507) (lf 1062977070778040516) (lf 3408215)) (node (lf 8707709976289488486564) (lf 14027432139) (lf 68727060930637) (lf 116558433779736))) (node (node (node (lf 86871620378770) (lf 125358956118106) (lf 86871620378770) (lf 86871620378770)) (lf 4362543157) (lf 123709622509781) (lf 15571026104)) (node (lf 14966579355) (lf 139100906021045) (lf 1008928926440472734) (lf 3309863)) (node (lf 95668787273890) (lf 1459221259950268482) (lf 1071984270166999206) (lf 3514795)) (node (lf 12819226791) (lf 14027448519) (lf 132507057823917) (lf 123156577386536))))))
set_option maxRecDepth 524288 in
private def p1825502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46e08d80b9020d290e007819a93bf167c33d478d93be1e32520c42f10c128fe3248689129b1f1c3d448c5859a0b1406c88c48c1717fc4a646098c12006c30547438f821d0a51ec5210c3615ca51dc58f137528e611a8325055d183600c80170c1928de3498a35894e12940ee80d911be007219ac101020a23da199c335004e0cca065c7cb0ef6130c34580cb0a1128ce1968a3189ce1a7a517c3a307fe10343314a2d8032006c1894a2b84d2099406f8066945320cc16b8846944f0f9c2104a25850a08d418d8272944716844d847b38f6619c2510c59d0acd242e0a6890b12d1287e08084729403001c0048a00943b1484291889a937b036425549a1934226f43ae46d38f821b4a485c90b049d286e1b583c892c315c44b085489433037c4994a178ce226f422e4a158902113a509c22f049d021605180a5006a0212508c22d11a9283e2e986868c97083c32547578f7e1d5a3c2c7bf0f0928362e084ac928b176c4a289e30d0d282e3e58a098e3e09d2503c05b04cd1c9639e8724940b00fc05e4a03800e0e7c03f84729403092433a49ff8c2a1a724fec5930afd27ee172868a8f5b1ebc3d649f9848619d24fbc31d0d3927d62e789f093e701cc143875d063e270c13a49f18a46152a36bc6d700491df63bf877c93df174434349ed8e6e0d024f5c3c5117a0b0c256477782221d743bb850893d317342b049e785ba1a2a4f2c5c30ce60b1a3bbc9630eed278e47e87c493c31f4438c824e93bf1f4c3d349dd8c82170a4edc23f058d27663e3877893af185c294857093ab08b412749d1808627424e9c05b04d527461bb8450939f26fc33a4969829a23ea38dc9690e3527362de82cc9397121c4b749c9822214224e3c04d04a527160b885728d6f05c433885730d6e1eca38fc7bf0e3d1e463df879093871d8c3bf8722938301ac02049bf800a001c2a049bd8ebe1f243d948d191a226ba3aec07308bd1b063a980730d821d7422f49b5936a09424ddc20f0c9126e6167824e936f109c22049b592c61c3a4d9c6190d3526c614c867a935f109c221473b86821afe35f873a935b18842b849ab89ae1a6a35cc6b90f0926a63108572934f0c6c13a49a58ba61a224d1c5970cf5268611a8670933f0b3c13246a98f861aa2460c8c10049267611682749253013449446c78d8e00524cdc4cd0a311e9621386a7809a110a352c6a70d491b6e02682508c57009431586db0ee61e92350c31d0d410e3e1b583e1071d252e20f894a933300f403f430b861a0c2a4cbc3e707ca157a4cac63502fa15fa4c8c99113271814347499192421a3a4c7c1210a2d25d61d08974931b00241cf898b8afa26262c0863502fd261e444848510e526164298485109d260e42d87f70b1e21524bfc6350ccd181e34786050c0e25fa4c0c52f0ac5180e34786030c0225fe00e897d861a1a4a4bdc8570b161fda476c63511d925e610d866692ef07dc32f49758c6615f24b9c325128125c618f869c92df0a6c33e496d853619ea4b5c4d712cd25a63e9878092cf0c7c34f49658f7e1d82468c8d108b9258e3e9875c92c323f43c0495b86220c3c4ad495f8a6219d24aec0bb00810fce1f883f292b7180400e4959847e0bcc13246dd8eea1ad601286b50db9255e16e82ae92ab19cc2e247558eaa1f243bc495386d20e924a8c6270d35253e05d82cc929b17f400e430986121a4a381c6bf0e05252e2fe86689267180449949498d721c4a4a3c6b90ead251630d89438a4215c24a0c4d70d3d24fe2068666927b07fc016493b8962142249cc5970cf11cbe388873687e70fcc34d42f18e5e0bc249bc2950cf91c463e48710926b13ac23747838f921e0a499c60300391ba63bf86e88e6b1c6c3e987348ddb1f0437649318d3e0fec34e492f804a02ac36a86ef8f861bba496c3c5095524ae1c3801c9253109c222492785ae1a2a492c6710e1e1f4c3d8492389ea0f0c25649218c0e007248fc59b123b0a7433d47c78f921f1a48dc4850cf12466240867e922f120433e491591721c3a35bc6b70f1d244e269869e8eb7133423747198d7e1c62185c30b00391af635e875a92231d6c3bf8716921f1f243aa490d853219fa485c6bb0e292426258868a8dfb1ef437e4907855a1c9e3608726920b164c33c4903852a19ea3a2c7bd0e891c263d18708920308bc16e824e91ff08b4140817104a615d438788fd8fa61e3247dc5210a9523e6247867c860b0c1400e48f7890211ba47ac5630ac20fa41c448f3881a2392478c1b70b9523be29185cf0b6123b6319802c91d718b42e548e98a46174c2d748e78a46174c45885af0f8a1e5e3e9879691cb080c01648e38c2e222a470c3e30955237e1f1868e91bb0ae425348db8a6a19d246cc7210f271ebc3c948d782e605d4456c8ad00051e1e05d84a68d771aec3c348d580e609d2469c17104e523463ae86c10ea5233e2b2855f0b3e058a466c3030bed232e18183010039232612288c7848e002a462c5c50b9607741f1801c91870ef400e48c18daa1aae00a86ab0d9122fe30b85728d4b1a9400148bd8a7a0f142e448bb8006005435287c10d8d22e63e9871a8bf31b4c3e0874e8bef17e42fb801c916f08fc17982c6916b0c9434e48b38bb622c61728688915f0efc1ba48ad804a1aa43e186d491571b5401246b98d721f2a454c36d06d6170a453c0d70039) (q (ReplayFast.packedGroup 6 0x111259bc88f0c32223234cc69910b912ee25d86a7166b10ac21686a896670ddc2b143798da622ac36b86ad0d8e12ec1bc4b09826e06e23adc71d04ea1a7c036875a8d331a645844b1d85a22c72592c6d10f02152a1d0c3a1005907b60f181ed03150de6215837908812c8e3718033055d1b8e13a8a6d0dc601da58cc3f30a0d1a663fb82810d3125f62e6897d1632152c29185f710b128de43b8ac30fd51a663fb8b25146e2c8c54984cd0d3208bc34982cf14261c3c39382af014e12a446f830a96471fdc5928a37045e2cac266869916461cac34982cf16630abc597c0a7094d2ca629b85c4946f05345948a3716552cb630d884496570a9454b4b298d1e25f430386030bee225c30c8894964f0c7441c4b238daa2c8a592ca370d352c8e50982cf0d252c86303885482930b640a48a129633150c58c4b1f8b3a19ea58ec04d14f21cbc12841ad8a7e06b42e24b1b884e117a58cc60313052c5e21386d8962b08bc16d804f04a12c4e12880c5055d2c463778707034a0ac401880aa961f14bc2c8856087b7053429089690c520f6a2a7c14d0a9d28de2668a34925f07a44974a358d2628d434749bd8d261a3c0ee8a37137a17c4302801d01b2037c2558453161b101c50d49bd8d261a3c0ee8a37137a037c00e88df095600dc54d49bd83ba114c1f4838b003a0dac4de4b0b8c5a15f2584cafd10a51a9630c88b4897f121c33c867d0b26167414f888b111e1a9442044bb897e12ec3554b0784a610f6335843d0a992bc624386790b2616745784b0595de2212561c48715852c0e214884c95e72bcc3fe46a788fa1a9a580c04d0fa92bfe266806d11ed10de21b86ac87b7153445583db0d552bf654984d310a12bee240867893a31e0c388854d13a2094a57cc5630abe076c0b14af7932e108257ac20f067d2bce2698a9295e322144408aef8c3622d2576c17113512bae1928ab295d3293442c4ae78be21a3a572c009025e23d2571c85308ee2132570c85b15bf186c34d4add8b3a158256dc20f05160cfa341c29f0d052b66192827495af10341d14ad58c2a1a6a569c52f0b2615f2568c38506e92b3e297855e959b213c4b9885295970c744a04ac9891a2b0a563c74310b11e8e38787b88d4b0b441f7c20f0f450d9e1b383ef0886110402483d30d492b161178768956f2adc05447438d1e1a4c18685f68d4b0dfc39f87430d4a14b41cc46e38dc61b5a561c29f0cf92b0646f837507d21a3a55fc5270a4a14844d780490732000c3a34abd89760df42204abb8a421da255cc31d0d3d2ade37788aa8f730b443dc4ab5956a21f426f8870956b134c26b886e956708d41394ab18352171a557c00b06e211c2556c31b05ae0cfa555c1b71189118e039846295532a4c4124aa781f2049a552c17d0b092a8e53985c283a300ac20385cb03a206e2550c103010526a629489a8953f22342588882952f2a4c54b4a9d8c2e16ba54dc0ff01792a6650e85d30a912a5e4b38822952b148c2a44a83950622842e9889695270c9434f4a91881e1904547c02709fd2a3629f84fb848219d227cc4fb005213e2545c53d0ce92a2629c857c91c7238c4464a8784ce09b41208164950b0a1414387d4950717442ed889495032224258887e94f701cc3f1498d83961712485c36b07021f223dfc00504861efa3e9c0190179116e22d82768f93170c0e886128f6704c43d947c3829a24023e0c58910051efe02d87bd84d2099c0ec81648f770f141de838b08991ee6117828b029a093a3dbc31b050a0cfa3dac3c506e907462e181d10b951ece0e681628f4708d418d828502e209cc39a833e8297052c47d477f8b16242a3b9c53913191cce0f88a7a802b1ccc00a40038e66000a358c7730d611b963b986e4804b1e8c01246b38f461aca357c7a30d5d1d2e3d1874a8d5b1ef435646e38f7a1b8a36fc7bd0dbd1d263e187488e0f1f0c38346f78f861bda382c7c10e091b663df86d88ed31f243d947678f921da2394c7c90e511b463e986d08e7b1f4c3b3472d8e7a1cb2375c73d0dd51db63bf876c8ec71dfc3b146718f7619c23d8c7b90ce11b663da86708da31ec433846cd8f6e19c2012c6d90049005636880148d971b2c00a46b38d9a0052001c6b300051ac635880028d5f1abc00146ad8d5a000a478c53f11e125162c4894492c314844b049cf807e273a51ec589147929fe2cf891c92d3162c4b449958a762652475c53711d5296e0e68a5a92b30a544ac4a498526292250dc3e1143529f62cf867e82ab05540ad81ba94f7072c1144a7982220a341a04a7780360c5a537c3c309491ebe1d085848f3b198420186688f331ebc3ce4713849e1b563df87128d931f243cc45d981aa0d5a2ebca710c46009436a87c30d9229bc2ec85d7002929d607f82c694e717b42f7801c8da71b4c0124a7189860bb43454a6f8d121a1c17682eb09820052536c1ef03da09ca535c32d09ba1a7a367c0150ee61b3a534c4df085e1172533c5d10d112996258886094c714443344a618cc20f9c3334a5f8f8e1d7a4e0c2f71381297609083588d531aa4001495592aa0b123b0c7bf0ec2117a52dc13102d1296609c81370589295e258868694ab01cc3ef4a538c36219a528c1730a5a15ca527c3e30c1d2936310869a8bf310642fc8024949706dc1624a4982be2562523c2f306ad291607a80d5024d) (ReplayFast.packedGroup 6 0x176c0f581e1147a1e34324491184a2244422140fb81f601fa45fc5390a76002a383c3f70b5b03cc45545a784ea07ac13b4045808a08cc12844b98a5222fa193c5590ab60faa052c12301490b7e316857e829311c420589528287137c43940d18852127a03ac2210cc9008601087f6804704ac0de81a4804301d42108a9310b60c9414080d105ba08bc010814301a2279c16e84b3045e263c07680f1055e282439540218042008c27085ac81a30b741178503126203440a1c7cb0f8a1b54393890102920ab415783270d3a050c076870681a30b7c06844b78e56169a16fc4e309c2279c16f84b709721aac19388aa931f0c9c2d645a7855a169c34e48ef8f8a1cf424e472d8e5a1f4203ac0750fed1cbe35e87b08db70a3436d471588aa147428b840107ca108a061c4270ff101d61178421165601d406188a510960c74168828b16a9030e266822f054a030c38a848f091212144c888ef107a217c3f082d10516263c3978b4e93231a3c3498a2d03ba0c4c06c80dd095214641fe8422931f0c7457a498784a225f6021844e91df08bc27384e509be20fc18e82d105162bd439c87370daa1ca4509825102920abc193869d0286031458840c3845e140c42482d10e2a123c24484850fda21ac43c8b4f09be030a38ac4cd054a145c347869301ba1b760ee831280eb01d442e42a786d20e2a03ac22f0a06216c03a848f091212143038983054e261c3f0885f029a0a3c026874304a621dc38a86bb13e90a9e30380750912123c11782a7051e1f9c3ef814d0e86109c34787eb12fa148c49042a7958e0a9c38a86bb16e50a9e30c869d10aa05344fa8a130f020a9c3cb88ee80eb0a0403a44e98b1e27d203ac22f131e0c9403a84cd116a1864274870f117209d4036874308de21da274c743146d116636e84e880eb0c9427284e7045e0c9c45a86191322053434982cf14261c3c45c82751156116403a85270da126463a18894931f13344c7899096572dd45954b778a2e1474200842296eb216c42e874316e12dce4fa8854946f225451b814d0502094c021804d089e21a24fac14d13e92dc64d9885896df1a6c4d9861b11352db6244867c96ab2d5457a49218d761b32193c3270c3e1a72302c60512412dae294876896ab1ce439b86d50e52052450982af16aa0ab257ac2d115e92da63dc887e96cf013422244c185be2d9c36384c10bbe1a1a5b3c4c305c21a2a16fc2df0bc317843444b65852204441a14b6382e22aca5b0c36b16bf0f841c54b5d95b2114a5adc0a705612d66241844e96af1b541284b5592621a740a180ed03d21c1e45586190e0d2d4e3e3871c96a30e242b24b4f851e1b6a4a4c94904a1044e0898508969b10c422e4b4b93ce27642834b498b2619fa489c28d12252d1e213845c9623186458888aa95b70c741688ada968b2a6c2554b43942a2b642534af395e6129259ac5e90abd2c763d985c894f30b4453c4b138a7e19d2579c0ff09552bc61e2800a95b3035c01b806494cb035c2294a318e521cda497c22f04a20abc156804901da24ba4f4c3dd0d551c1e38381a4922708bc58e476f833a17120dfc2df0d1206fc156432986520c9c45544218842203a384c23515b11bc618e869985ae04441a0442188421bc414086988deb12f4532469988421a64378caf30ffd1a6642984210d320c9458986f10e321f444f4869e8de3244c58987c310fe1bc43f18a310d3d1bc6489894115e221ba089c1130da61bd236fc0e9006602aa210c42110a5034611782dd13ce1a241ee87090876032406882af04a21b54395443b89921acc3b7442188761a6419287f7109a1b7c13e828f0d3e135c210867c8dbf124c11782dd16262cd43e587c50daa1c9c12882af0d3e00c426e80ab0de21b7c5188050966b1a7c4f48b13845e0b7453887cb0f8a1b543938b129463136c26e822f05ba27a43e587c50daa1c9c12882af055a1a74022892e93d3136c26e82dd13ce1a2426087090d561b3c455879f0d3a08bc16e862503d2187c15685e70e561b543e14709845e1c22219c48d0fb900be017843308bd241e0218a148843120424687e087bf0f7c21044bf870a113221dc699064a10ec3ff8907097e0a2c14788410fca2b0c5188870897f1a7c11782dd01da139c15788710e561b5412887c3009a222425f87e4920f1ffc48382810d3a08bc16e861f0c4a18a40f4888f111a222c15685370b2e1cac39686d50fa2284c3e18689028227a444449078ffe124c14085ad926208bc16e80250da61bcc2d689e70d12131426386c70e1305240df89070e1d16b611787cb0f8a1b543938b43055d10ee11782dd097a279c3e28727055e0ab434e869f09ba2cd43fb87cb09260b7414081e90daa08bc509814904a22d0c0a1843b0de61b6438485ad03492cd625e89e70f8a1a7c26d84dd0d3a0b741178727055a07a415787cb0daa1d5c2498b41004a22ac37980ab009e0954221812b16692d0e1178b1504a201240554b41885a01242214b3f8f261b3259ec4e512a12c6626d8b188d331a644074b3b8a46207259cc81f0c36206a3bac81d0c32207a38bc79d0841149e29385250d51045626b8b1a81870a2c168831d045e1c3c38b87110e4e1af439b82af055a1a7434f8341067e03b40f483fb0186082c36988ab0d6a1bd436386ef0eea045405584e9009a11e421989af07b2))) (q (ReplayFast.packedGroup 6 0x166c2bf4c4d89661a1a625c0b305950b9e310881c841b0b9c106833e80fb01f40054c4986de0e8a4ecc6670cc2104c2e689d90a0d311e1fe83de84f70c9411a827a988b034c40f4c4383960892620c48508d930fe276802c987b18844b84c3b8e7a1a7c34d849d03de0fd43154c3987860f141d14c37846a202a4d3c27f134d30d62138c3395ea1a1a5fcc8350bb620ba5f3c80d0fae202c59fc2870de11bd637a8863096621f23aacb3f13ad1c8e23e81110eaa1a9a374c0df062d023e116842700e6013423c828311aa1c8c3748763011d23e647c88d48cd7080401643678cd60d9a5c1c58d17052eee125842095330a1c5f349b5845a26d2508c5a5153127c61418a108c7b16245dd45d58baa27c231dc63b005618f22b8c28b0ae1008612580208e0f09fc38349b5850626d2485c36d121519be291866e83a3103c0e849ad8a5226b25ecc6210d39166631a8598954b14ec5524bcd8a7e2f32568c53315a12c260fc8b08977310145fc45558aaa2f62098c131177103ee01d80fa9863165c42d42f985f21a4a4eac27f13a930be1228674985b134c25885069857135c4d94c29800a0192613c007017930962ce890298470b745c54c21809a0a0c1284c1f85ae2caa60ec4db12a10a5e14b826898370b743444c19827205fa22dc45b0eb9305e5d48b2a982b04c40b24c1385fe1a52608c22d04ed303e00483a2981b2b2449b80649817001c0324c09958601fa603c4270da1301625e868693b327643434c0389ae109c25e845d1803297c3434bff8a4215ca08ac47702292ff6097816497f7134c4b34bf986de0e925fbc5eb0d1d242e1c2890a97eb001405e4bf385d22fc6263868a97df164c33d4bed850e0134172822d11f22f9a5f5c2d70d112fa6173833e87e30fc41fd864697cf0c7c46a4be5878a12921b8c37107492f8e05d82ca813f174c2a5406b813e01aa5f0c5db17ba15225efc0bb09552f7635d87cd0d0d2f6e1b6838a97b30db45e14bd7846a2cfa5eac76917a71c7446a4bd194b205fa01ec03d0ce90186030844e8cdf173c2d7445b8cde116a5afc8a916bd2f3e003806694630c6c11a87b714620ab25e6c1b70b912f2e11f8265156f0bec17e801c8f4b090429a826904ca15842b180df07d2077400e44378b36243221ac4790f4908ee240844c81a310d421b40258ece1274068869f07ea03ac01880c503de009436b88ab0de61ab429380a904761da2250c4a1093a03ac0648ab697931a4c347830312650c462fb83110d2516662cc8bc782f615fa5e2c5330a6a002a5dac241170f090c00541e38d3a24c407281e311551e8600a87a10bcd2b1e56384a68e970ecc3a586f296c708b45c34b4d845a09fc13946c581be019225dc36104e609d40b880730fd10d8643a8b631051095e1b08b4c812701340888bb504ae024c25d86c500192f0e1f4838a9783137c34d4bbf87c20f1a5dec0d901792eee2ed88fa977307340dc4bb781b60d622d6c3f10b59266e133826b05320592346c2e50d1911860928518829711841fb845e828b23ec0a5814483db05bc0f68572811f117c4cd808e828b051445d4bb5828e08c41294bb38b421a02327c5370c722df2171c64f0a31095e171814f04ad2ec619188c0975f10bc267845e975b12f44db40e7894a103c2e140e581ca039c34f4bab867e1a245d4c7c70e6d2e9e4e18460974b08e42168768933704244cd4ba388f21d725d0c4b30d152e7e21484b308852e7625e89e69737080c19b41898daa1c7c35f824f04e606245cb4b9989be1a7a5cbc2e5067d2e5630c869c9727166c33f4b9186f61ab25c7c5a105452e3633e86790b3e0a8a360c42908f21e9426f86c0971725243444b8982fe16122f0c32d04ea03c434f42eb85d61782038c32d00e209d25c3c521142d2e16262868691f3245412840a5891e0292398c29f11f10bbe359873105dd0d162c783449707185c5c0c5290d6d2dfe0fb822696fb06d42e24b7b863e09ca5bcc7c70d0e243c3b4854508812dd608280ff05912dce242893696cf065c0cd81f304512d562438b4f854219f251fc61b147d2cae10787b6936b109c23c804d136a1d724f9c47913e515c60a6858f041e15c439c833e8eab1d542844b1187461612585c37d06f622ea57ac6d10f892b1e20384aa88ff11fc22749f1829e27c251ec5f50be6007251bc019002e1842187c30f06220072505c7250ce128264de83018d261a3c180830313eb0fa400e4991884e11e45b3498f816612aa4a2c6150cc1073e16381cf0599248616b83ee8f77057c2b0474785ca0a2c0a685708e2b09140054707863e08b450588b08c9328ec3c187a8868b148c49089f4821b0ba408683448ae31e1436a854b0cda093a282c44f15b21eec25543978d1e1a4c0ee8397003a0f9c289851d06a20f5607c8124872f037406f871483d724842a441e181be00720e2c537161503ce17585e50d11034e2ed85210b12186c34e869b01e607840f5857112c225143c7879107b21e0c3e387ab11f61a2432380d3038a1b1c1f986d283d7186c34e81e10d36162429085db072e1eac3d487850f8e23ec2a486870d120f6406981c503d50e5e30d869b07ee1a740f080f30b1214842ed86470da61ad43a78747072e152435d87cd0d0e0f542828416872f0fdc1b083d3072e135c20b41eb8d561c1a0f0c61b0b12) (q (ReplayFast.packedGroup 6 0x69615882af03ce06926a2c2e51045176606c85d89a8701cc3f24bb781be2eda6a0cd3b005934fe18d8848999333244004aa5805a2a940054d3d863620ea697c4bd1115349e4328d2f10d906a669d83bd035a17140d48d269a77170c0fe85c89a7334dc30d8a93106934de54988309a6b171c01581b8925321ec436882112521fba05bc0270c8202da699c5db183534c606988489a5f21ac06988669a4333646428d21089d30fe2778c3e9a5b0c7c4114d2b88e200d601a800a835b14fc0d985c4816f02b405b81ad003934a641e89ab1081349e00e8d2580b2002a691c4a51a4212aa0d6c1ad001530de1168c369a3321dc4468d191281348607f8cbc9a3f0c9441b4d1d906e227c45186211169346e41b831d10953466419831d108d345e18d88429a2b2d7c3458a0f1451344e5f388169a23344430d86191135344644e86211141343e14a82669a1b13b42084d03847e340a685c59d071534260d785c89a0f21dc26b888c9a0b232433a4d03848a059a67dc23f19f534064d588288e5b32fc39689e699ff19d45468b8699fb21b4213887a99f3209c010881099ef20a403987d8827f04fc0054ccd90da330e16b883a8e5b1cb41564cbf85ba0b5c4064c698082002a5afc82f124e210a46dc20318d10ce628d834b0cf9074646d833903a233e42a88cc316be0e146668c53197e002a5afccf703a20ce46718b5e99f72adc1354cf983a233dc19c8b6116bd33de0e8833911b633d65f28c538f0e002a5afc8e50b8e0b0425541d196be236c66683390aa2330c0e88cc318a507460e8802c98a729bc0164b5f99ea0ce46668cd918a6001c016840f16bd314e46d8339199a2d8425580bd0032005c5ed8c5496bf2d7c629838a99eb0ce41018b5f19e9314e00d8c5299eb080c5588c5299e72f7c0054cf1998232121c7c787071e129265fc02d080e2f7a658c489197d274e12189d286730ce42a888db196200fa677c68b097a21a4533886a98eb08bc63a4ced88e611b424380fa99d710942084ce9906e00844104ce387c20dac1c4436186c21fea670c8290042204a66fc85b0ba2216266bc80f0042209201fc675094e129401f838e86730ce446d8cd719090e3e1b5800a86730e3c666833919be33846714ce7853a168a671cccd067200ac67142e785ce206a672c8a3113e18843514ce1891233842274ce389fe2854670ccbd1909337e0158a1b094933761b483a299b7188444f4cd996c212925c4c59b1711330605d800a897305c425c438f99820e3c46d84ab19af02ec15f800b06da19d2660c38f19821f4c1c784aa997b00dc65e4cd5884e2e0a669c67d069614723e9c38d0722001c3e94ccb87ca0e42659c3e50cc9236e46d8ccd005a332c46d8a1b1965334642182e51031333e23383a2999b041407e84a69993083c4214a839506332444c4ccb8a7e330a664c8a30b9e2292663c89317b22252662c69f0d3a328c30d8ca49987080c0fd85c49983041407e84a8997b035c05e48db91b632f265fc59f196d32f6014802b0671255e11789568ae714a42b94cbb90d6109c43c4cb990d214a443343f987f21ffa65bc421104932d64148427104d325664a886491b7091446d800907160f84659c4a519631334657c3190d3d32b63c28855143a32ae2a68a11103a05344024b6f912a1884449480996de216a067c899113e2024410822d019d32a643d84d71121329e65280d3192f325c4394ca59116135c43a4ca390f2135c4474ca18a7619d264fc535185d3276615889a9937259464cc45f00e61f720c1c183027d287650e88950a52224a64bc4d71111325625e8888992708fc2e285ed14e6312e55b8c4a992307fc19b4c8f913e12cc4404c8d8032006c18a4c8b848e0b32644c52f08e211bc2058370990f0f9428e47558a521d5222dc75f0e3a116a642cac7143612aa641cac70956286c2294c81976a19d263fc5d10b5d31f6339826898f714bc2ca8c7982ae23d263bc52f0b2a15fa324c4e90b9e192263ac2dd183631ce39682ae98e312bc3534c6f809a2e2a636c39f001531ae211851c98d307d433248e5881e04144724c678c7218dc0164c658cce197c0eb82248d870f1462a400d8d86003234cc2d70d321cdc3e3890898c700741c3844c98a314e400549f583a6089a4f4c3ff0745230e245844e864f09a413387bd064e0c122b6c4ef18a107a60f4812d0ada05da182c307060915be50a823b01be27d20f1c4a7094a02cc46141c3863e15bc34e40cd85ca1ce43e58b97068222c44fd81c303c603344f44c61890211b21eac51d07aa144a62fc6050aae037c22a4c5d841e2d924adc69312b61a3a56bc57f15ae16020d9c1b300590bde17b82f50039316e349868f06061812550c4df10a105b6142823702da2dea0d5c1ab058929d6317863100590bbe0e482ee929b0b1416381af11fb02cc00e44838906114204fc523013d1e2e0ec81688e070fa42294647863e21222bac46b15410fe60b8888a867b2ea45f542f1897a283a0f6c94d0c8d070601a807e81df041453a40cf850205c42c58521029a15343c0878b11fa22e4381871917fe15d4139827703da062c127825307f203bc0e0833d019e1b4c1784c598ce616045448c57840205fa62ac5c90b8607f40dc4c538b86171c29f81fb03710c46188868e97670a745d94c51877a007405684a6989f) (ReplayFast.packedGroup 6 0x34820d5c5970b4216741bb81ab19960e4400c8a050aa219dc23a801b02ca006450e84cd0b0e347417383271ac228ac02182cf090e1764658884d0d7209c443b45d990661ae441742e78032133464682e706ae121c5534551926e32da0d5cd790cee12ac2ec8a9a819f1a3c09f85970b421674266803f06da0dac0e88377054a12ac07381ab0aa219d411f82b9019e19dc2c382e7090e29141ab87891a8d15462ce81ab007e0dac1b680e7027e165c2d084cd06ee15441528d471aea1e262c38cc7143a1a7c0678c131956231c35d84bd0f9a283c0c14551827e165c2ce803f06d60db407381ab15e616840048391003605941b4800706ee161c4ac8551181211c22a8c2a5099a033c173cae3143a32b43e5869b16de213465587890d7a355431082f1111506ae01f836b15e612ac059836d01ce04fc1bb8381003a154424084ff035608841734551807e0dac25580b306da039c0038377089e3034173c5970b3a13342c38d75198e1a6c0c182e70aa104fe347803f06d60db427784ed005a34ec09f836b09de16744b187d30955258e2ce84891a41111642784790fb904fe01f84ef09da00b41b584ab016604fc0e8836d1a76165c2ce84eb0b4213341bb85871b16143c6c88391003630f4603823f058a0b3c66388590d722172138c427088a1d4c4b186d10d3e09c458d4c07862e301c1624c3d843a363a603c2a5143a08ac0678cc71956351c61e8c070f0136461c0801d042e363e56a86649b170dac255859709de13341b686750572362c6c6c69f18261a6c31081829a2f345c4174d8b89da0d6410e802c9b0f20440a687f89a832adc1624cdb85ea06ca659c69f030626cc32341b3834e06ca47ec96710850b9e1738621113e0b9442245518d72336a09fc1f1027d06ae200840f0cc9060e4b38846827f069c0fe8cb30039039e57980e71a8104d600582f5149500fe01f813f035604d425284a7071e23f446e8a1b057632840ec802b19b215442cf8182826b1a3c01f81ab027e2c3425582b91b0e32842668809027e00fc09a81ab059e133415283770b0e16742d08597019e32b43e586890d362dbc6c2c5d310b106ae09f803f03a236141c788fd048a06aa6c3cb0d19e536165868cf3048a0b1409ec13d0ce9231e526888c827f00fc6c388c70f0e129425381e311ba02e40ec83c3001614fc09f48c783a200fc6c28cf316c2074401f8d85118e257a6c3c03f03a2292c6c38c529b130b0c2e44d8783a200fc5258d871b12074401f8a4b0aa2164c1fe84a3118e0b1a6c4c1d1007e292c2ce803f1b0f2d846794d85979a128c1344a4b848a292a134c24504d1360e4018621100923f625284a707c223f26c0c31f108d35fe205840f0b0935ee1168b829ac70bac4604c13863e21124e7cd6310d50e361728a6684d306dc1664135871a00fc11f89cf1826112c33b8b6104d219d45ef81350015304e01f838d047e113c02d8d0b071a113c02d800b06ee00fc60989cf03a233642668b61179a08fc2c38d75027a04d41628959059e331c42c86b9149a227a663c843063e331a6bac23f0ce9342e650800a871b342c1c64d5190a612f443446b994221ae44d24c3d90ea20f461e88769a8f219c41d8c3d10d134d605c84ef0951342e01f89cf847e35b22b8c5c31a76190201fc68f007e07446a38d75139e165c2cd8b610716006400d8d0b191a35e424686770ae20d541ab8227004e049a2b8c4211aa220bc3f9883717f2202c41182e5063e15c2685cb6107160064502859b1af2112c33b8ca10f79273e6ba8d47007e34d46858b610032006c6bc8481094a12ac5798a9b09fe00144e7802b0c5e35ea547c02b151d35f66808d19152e18846524d359aea351c01f8b610716006400d8d34994f217442d8ca7101134d66bc8481094a12ac5798a91153613fc0028d35139d35ee0dc85c69af3348c2274d778c3625c26bacd470912113c01f8d7396c2348a6b8c0d310b5351e01f838c99630c946634b5193c627ba05bc021103e2bbc40d403f96a20e1c2cf85930b3a154401f80b71962277422740b7816e122465b41a98042203a05bc44f196e039c05b84a7099a351c0168ad5035127766918c85143600a465e403f96a20e1c2ad803f052a0c145da8264807f2d442c9859d0aa200fc1fe89dc9adf211c44d83ef100927762ad8c8515e6348c6b68d49089e19dc13643fd9a76039c4ee403f8aa2156c2ce859316a22ee467f8a1b0052101c1fe803f18c235bc225867704d135be227806100c6049428a8d111a0135b62a886749ad32a340054b518ab615445a88ce30aa235a26b5c48f126d35a600c8d67940a19d26b2c893100621143dc881a95c72b8c4274d2f9a5e219a6b1c8a5097a223a697cd2f113d358613582650536019a502c4ab15e628126afc61b13ed28960b88a249abb1a2c65f880b13f6208a6adccbf1a8a202a6acc68b0d0e28a42e88835124e21226abc4eb09492c9e59388249aab228c43b888d175a21a26a9c40b074900fe120803e9a972a4c6a588329aa320d4010881e807700ec0054d4f906e20b425e88269a9b20c418e88449a7334e434d4d4b936620d2680cd2913ee340441640e78786039a0d9c21503bd04fe0d9813e965b2cb442440b7816e32f26a4c0d91409351e15884ef016e129a158c3c309da129209fc5c50cd604fa0f3cb830fa9)))) (q (q (ReplayFast.packedGroup 6 0x32ee2988565197605644fc4d7183a6075413541ed83da1a1a44ac85d04f61d8e6b888548d93225c44a8889185621ca13dc85704f6217235ccdd9104909ee13d854d0d722b322a6c4811bb509ee2ce8855104a16843648d191bba09ec290884d109e1d1c2138db90e3910fe3b187b084f720942908ddd0f6a16842c3827b0fee21346cd880f0f021f14387822f05ba05344f38255087e153213dc52100220a5418280a30fba1fdc426884f00e6109c11a8171141609ea051c123091e028c042810106ad3796097800a9bb320e46c98ab89a3332f4566cacd1049030e06187fa997b376467684a692c334643108d008d93215c42e85870b3a32f4364885512c2378e6c98ae892c331841c988590ba618844b08a1186ee08ea364c85710ba167442a85870b3a168436487f714222162364c86910ca1fe46e886c90f1e2bb26f0c7cb0d11375e003807e997b16842ce85871bba375c35cc4a709121ae465e844e9bbf0c944134dd79bae213a6eec4851bb711b46eccbb90949375e42b8a1d17af1fdc42c884d104a109c5eb8aec9bab188443b4dd38c4221626e8c62110d1373e11a8824986b12f461a4c73846a0b5c5f5831b18e5185e41888351066185c41a87f31376208a6e6c83b101a271c3ed4dcb913a37264248a25100d371e43b88d50fd5371643a861710f102f60148007077e02f42564dc38636235260ac3d9182928a640c8521103522f65148d6e839b073445e45538ce6154c1324a9d8a522a726e0c5210da136fe1e187c897f32d7c343868b17f2176c16b8848997b03d465e4dbd894e114c07e8cbc8e1b29cc3864dbb85ae1f1c3948beb055a17343b74db9846a1da26a8cd511145366e426884f101e109c6cd4d15846a0aba178cd151a9e32546a885d317d620ec17888409b6f2aac00540e78a7a0f140734a0d817628345f14db58b8a19cc1664c4b90ba34346254db380f2002a6d5c1af1b5622f40054db18d261a3c17f830f07d20f8c691cd2308a536be46686929b5b2b646424dab835e2f8a6d4c05f089d369e069888e899700543b884ca9b4b22944258d5f106d368e06d80dd04cd368643c80d310f50f7e33283df0b8d2f362f68bcc9b3f09141654b07845a14840a6828115da2c1c3c74d9d83f60b1a6cdc22f0da1320e1da83eb0c9a10425fbc69317ee1a3c4998a1901b2320a6ccc2f7065e0d62583c7830e222c1c3b44d97800a019a4dfc9bf1b2b091c33a4d93909e135c4294d9185ee25323dac41f0f691b0e004853d0d85363e41889271089312e412892710712f361de8bcc97ff0c641664be9816612b25d2c23f18960072508c5d30a422bb43c787830f8e2e945088cad141e0dec2638144924702ec123878712460b3427b8bb1836a00b2555c53f048a2aaa20ccbcd14960ef417b43d786422ec2072c5090a0e0394369874f08320df41eb85488f6b17b401f8be889bb14f43da44db89b6137445586ab09860ba4345416f82de18a45ff4c1587ba15225f4c5ed077a0faa105c20b17d12fc61768bf097e7073460a4bb197e62ec2656c37d0bc61522474c0f501aa04921edc62707b51b263648cad11d1362e02d84529aab22d441a4d4b89de129a1f8c3f107ee1eac3c889ac96bb2d7425349f993f2002a690c06308a5347616e822f055926a62ab803e91af1a7c34d86470c36304a215c5290c2e27bc34d8c330f961f34215842d0f221eb44d483f10d3a0cb446b4d0d83562172683c3c917bd33be1ba800a835706ac4264cd58d3e32945ec8d0697c7091c5f14cbb878a0dd42e1840d0ae132c625384a501660ee400e4cad87561292655c7c714cd2df63188b7c88e72ee4239470d878618bc2e142118da61c341084ca7877e00b261ec9db059607ec0dd4c0d819a228a604c1d9062d301e01680b9095915ce3fd887510ee05c42b94bbd90c61ffc66a888c96df2adc11f8d60968b20744fd8846963710746864a9b99f608fc0e68d40952b164c1c84a2b8b3a0e424b1c2f70591231e3fc886910ca20ec32488108fa71a1c42e47898e3e1d1e41287f710ae289441c45d983fa07e42c240cf8e8e1f2a01fc03f000e0dac1b685d9019e129235cc4890a2d176634a84ab15e619d415c8bbc827f33bc4468d5914ce273a067c13f019e133401f836b06da039c6a5455b8b3e335a193c4f509ee00b2173c40f0c7d09c6277802c835712f4429413f827e00fc1b580cf06da039c2a7413f827e00fc1b584ab01662bcc06784cd06da039c173855b064e06ac541836d06ee161c33a823f10b621742ec82710d761f344d98d510d0d17664d988948ab71334016840f06da0da40048b8910110b9e09f803f06d612ac0598af3019e13341b680e706d200241c282e7005a103c27a8b89194d154611f82f3052a074209fc03f06d62bcc276802d06da039c27584ab0166033c09f854f899a32ca138c271152a2072173c36d06d20e141c0801d05ce0c9e2cd880885cf069c2d186750572340c0ef81b383ee07cc2c2413f827e06ca138ca950a9e20120e8c2c503e20d520d9c36d03562a0c26685870cea08ac1bb885510b2148c0f589b3197506ae2ad838305ee06cc00e413f800e1224606844e819f1a3c01f836b019e1674003813f072200645a2413f83a200fc003800906d60db4073813f019e06ac2cb8271090235f2138c03f06d60db407380cf0b3a) (q (ReplayFast.packedGroup 6 0x136626c810b82161422295c0310349132e48987dc88f314c42f8855f1bf2158221aca1d0ed110c61b985408627217c41d8d550fbd0c3e18786930d1e07745eb8cbb06250d86593869c800728d4001433f8e2e19a216dc4910cf10b662fd868e8297295442f4091924e2ea43784003997a000a038c55f149e0dd2009c85b0b1a1fda006c1590f49000e05e80031206000c68c80bd092630dc35c85031be2003441b886d10f620843f78479050601cc68f8709067e1c7416c82db121e10d449483d909950036006801310ea14ac4144013801a209440780bd1be2011461b82dd00260b74192833f15de1fa2022c86710d6377c30d869c802710c43f6400d817a37c461b8013001a217c41488130fc20c9416e804d0506094438788b914fe0d82006c0bd1be230dc0228831104e32d440588330fb22dac23c804d050601cc373871d0ebe024403885a71822052c3698171001910c6192833e808b02f46f88045186e203c16e80bd1be20c943ee833f809a0a0c47c4045986e219c4088ddf10d237443ef82dd13e20a0c38e87110e522dac02289011a3a10c4351812b0342139427388ac84f719e409fc67b053e1242050c87510f21fec2c6855a8007000c42e401380261bca001cd190006028413d813f1062208c6bb8834827f346400180a104f62b2c05e8d190006028413d87410a6204fc192833f113a200c11a8c1f0e6e27fc6dd433f8a6208d419289f70c2a186c6dd871d1b9109ee05e81c3104a20e4007827b02be0a643d2819b032e086c0c2427b950a1e2418e82d70e721f2c19f8beb0d3a081c2e689448387123c14d8680814309ec0018d19186e14b40508831196a208c405831f0385028656580bd014225846af8878814332fc2988c3710ce206c3588d4d004209fc3f489a7019a123c150806d0daa2754128814100861584050811f147925864b08d5f103d25864b08427186e0c740e1c27f019a1c7c36c81c316992586577886a8a5b30dc4b08831196a208c4058833063e09fc296496184f62584565cb2d1169258613d87408edf123c6c547419a2227da13dc00304f63462379c5310bd2157c2b08ce3163909ee05e8c370de609ec4188867108a206c65f831b1bce1fa4396c48f0cf11bce61b885f105220f44098cbf0636379c13f80cd0fc21c7c2478d8b06c11ac618e8dc28d5f37a414387d684f719ec33c827d091e0a8c0098839186e09ec413880b17da1f6213dccbf04f60c6c21386171aaa1c743888b6b0db6207230bc7d70fd614b66f980cc84f7204469e87df00e6269a09fc5311bf5000e42e8857104a02f4001813f04f626c430b427b9a32000c09f884d0a5a09ea09fc0bd1a32000c4b080ed8a6217a42af856119c605840ac8c54800703b44128ae31a3202f4249884d027e214c65f84bd1aba1f2c3e28757000614ae5778878800714c400140ed904a346405e8ae301da214c295852d8a622582295c4bd0a5620f4409822f063a27dc4b0872d0c2a17a43b7452b897a35743e58757175a0ddc2af85e912c103b65658862802714c42f4855f0ac2338c0ae815718a9000e2d28543175a0ddc2af8a3d01821c9c25e880f1b3608bc5a0852b0a5a1abc00186b10de61d04385837f00260f4c0d28b4b01da02aa13dcae3017a09ec6ac8879107a0b5c1f78dfb0ff5356641c84bd124e1f2c3ab871f175a0ddc2b1815f0e8d09ee25e884f1ab209ec3e5815f0eae158c1bb8bac84f709ec6ac413f997e30dc427813f084e1f2c36c852910b137f60ac88f49bf7057c5f288f49bf3338c6fbcd3b026217226fac2a10cf537ce29486d89667050459947358e6a35524d3c23504fe269a6f8c48f0d05370e16b822f1bcd355611a82871b853466412885710aa346405e86789a3334646aa884d0a06261424787dd04fa0c9411a8def884e14845ea4ded844606640cd812f0f1605a41ae81db14c537ae1118199033604bc0c2820103fe199c288835a9bd309fc14187da8c2f185c4474da7912222246d3888a957f21d46528477084e30d422e8b19157d269e066871f134d379e146804d16af2d5c0664de3846a1da438e8a989ad3121c33f46b99ad21ae2033c03701ae019a6dec4871b170a8433f4acb904e217c565883a9ad3355414a829d196d355605e867a9a4325ec42a4d1b90e6204c41e87fb0c9221da680c8190b9e207265dc0d9094d02f651a80bc97af1a4c18588df0949275e45a882c9353214c412880f164e1f74489883891b310844184895905e2eec40c430f8d261a3c18783e3094902f605e88568ab715cc46c836084f71e243e540bd84f602f42ad889492430e9c208454d8c362292215c61b112d097641b886d11221fbc42588211a36244a10ac215040902f621580bd1352097433b844c84bb09ec05e842b135234842a689210f56344427d8d8b089a114c2538dbd091a291400585330cea09741ab8d0089f714d427d4921935228f465d40bd885609ec05e8609007e1eac2a68de2817b33642a68d21017a362c6b440bd89ba02f41d448bd80b6002a3d5c4890899185e3ff8921108110ae42e8bd71bce22542cf827b0b0e34442158b7318820e4c6aa88bd0ba2275c3c887ab116a185a45ec8bd106510ae6888d55109a209442c81ab0ba208d42154bd79bce22542cf8587109e21642948bd69bcf22542988ddb97ca32026eccd930d35) (ReplayFast.packedGroup 6 0x133469c41d1913e153468f869c82773744433407181ca2de403889c109ce13344048ac309ee14cc4df807f09ea04ec0c08327065e087456a82050bba0cbc0e882b705860d542558677177211c20e8c9bf0cea0aec557867703a104ee122802d0cea0cbc10e81b102762b54102453381ca2de403889c109ce13344048ac309ee13d464f859d184a19ec33c846900d6002c1938533065e087457c8af70cce0e0c0fe8d99148a258a035c247017600b40208bcb01be01aa524c9af001527065bc80e5192a139a410c32f005901c65bc82f900e229242638d5880e303945bc82f9053a139c27a84f7098e32746ac8a7d0b3e327c243846908ce003c0cb815d00e2002c12380bb005a27045e54219904208b465e4071864e0cbc193807104320e0c0cc82f7003a07e405982c8997b20843f789c78506271a64ec0e516f2325627b84f5099a26bc016832f036a248c005853d078a2b542e54c238b4236f2506c23f1ac202cc5e54575847e19d44d7800b0176283427b8575005a01041318bcb9b3a0b2a5c8cb9110712ef6334865f03ee08925c8c8571ba625c25bcc4e7099a2c4a03cc07908e12c4e4b38838957f1a2c3448d510ba63252512cced095927ae3e3875a935f0914589499d909a11f43ee494d9b9620d248ec843144a2002471c29b1ad1238613a87091a59226e416886310821f9440b82d10db5207e41d82870fbd00362cf829900191d662668a968e8325c441c409388fa024a39dc27f050a1fc2397cd01103d18f613f899c8027004c42b462b8b3e19e2273ccbd01c913966ca800a89b7077418b447783ba23821fec3e907210d7e6d7868e84f7257c123824500160f1413d432b863e20e213dc53117220ff2137c5f111961a52072c0e5109d05564a4868a822b1cbc35340e590a6039426d8acd047e0bcc195855112b209ec08a8155058a0c644a0415582aa2fca08ac2f312b22f3426381650bde36aa072c27b09b60cac3018115143a0394433888b1036224c44d889f0ba60d7a08ac4db065609ec32286030b4a0394433888b1036224c44f8d2f084e11dc1168b790e3a1d7c3bc8115163226ac535894104de29b431540e5909a214c195827b09b6180c42e88550c8a12f4072880e898f168448e432b8656136c14a8acd047e0bcc133804304f60c242638d271b4e11dc449889d113e34bc2ed89af128e3012263c27b09b60cac1848d271b4e11dc14a8acd047e0bcc133804312b20504125833b054a131c25e89af0eb21d5c35d87cb184618f434385e319461f2c25e868b0d0e11dc06582ee898f136c19583f1861221721afc22d18690cae13d832b06be333c6d3435f89b60be4566432b84f6136c3a18da71a4e217425e842708ee0cac40d8893113a08b42ed8b79180a1d7c3bc87cb0eae2afa195c4bd0656225c072881e8657186c4d5427b89b609ec61284db0c0e2b3413d8a4912b205640b08295047e0bcc13384e50e8202ec42e84c7199e223c471888d0ffe002c2e8858d177a0d7c5268239046e1ab427383f10dae0cac34e44e585e608fc5e5894d114e1316198832f005a0f0c255427b89b613142ce827a898b1cec26384c51099131e4458c9d1139131626d86070e76333c40b888f111a22442e88529084e08b45ec8a4d0db230cc196832b09ca1f2c26284c71ac51cee56684db17960bdc4f5894d048e292c298800b078a1cec5c8c98f147927ae18c8cc48e770f144f58a910b85136e698884e821f0c7c53589671156136c35587d1021e0ba439d44318eae1b642208239046e2e4215dc2bb095610c433a4c939a221a725e6c23f0a7e06dc6af8c930c5e00b405c82cb179a2ada506c0bb141a353425648d1884e23426afc631036a324a6acc85d0ec71d8c42b4d4d877a2ada470c8e10c25352600c80170c1d34c64298d1992d620e2667cd11135532fe11f895e80bb0a6c02e4bcb8a6217cc1de83fc80bb08fc55b8bcb04ce058402e801c9977159401f856098f723244af4c59839e06ea4aec95d00152b2e2ce8aca98ab08b436c4c45845a2dea61ec81b103231144104c23885626aa603c3c5180d2fa6134800a81df091c07781cf0dd201025ebc96710792efe409881712d62032072c9ab1282135c2138477167a14841168b630db21b442b5832b0ef61e040724bad92ce20ea386c3c317d21c325d4c0b9094d2d366d0887296970c141ae4b418b3e1eea59ac59f12192c762668ab895eb34c4421400d82be00340cbc19b032e07cc0c24acb8a622cd2076c59d01d92a6e25c87f480a7014c0054a55899a235a3c6c58914761e344e24a4f8b42362a513c29d1bda2eca4f9c8430db61f9a47cc21b11f1277e30d885a93ab04c42e249a78a4221524a2c9450005258656f8878928b2094497c4cd152524a615089de8f730b4411786db0f721f5247dc5a11be923e62d086608bbb19845138666829f17740a788fa804b10a401243db8b160f6a456c2e51bcd05162c581448baf18942eb44b98b1a12e2049c28d01250fee1fd892e80e314cc03847a5863e269a3c4c01703c50e5e244839683a30cbc0e84741847e30f238bc42713e51546197855082df162c0b746f180362a6a373c00918f51ae60048c588d6308bc611448b891636a22b7c1dd0add1abe2148c708bf70cec35745a78816333a15cc2b91a91156e1b58bbe8a5b08bc25e8af513cd))) (q (q (ReplayFast.packedGroup 6 0x64e20f82f70c16196c09080b3176e0382047c59d1442023c2b041818cbe17f430582f7024202cc07085190a3a0d5c6a58069038213b4035415b853a37ac5d94125810a06c41028085000606c40c0812502b606b40fd81f503962e446af8bcd0f6a14f455b8192839729843308ab7174a2f8c00b81ca835b00ac1d4800304a6000c1c88ab7083e06b21c8c23f13b60b1405980bb17e635820d6c02b0752199c32f81f1035a2e420c0c1b1010a0604102c631172106060c084cd195e06040d8802b075202140018125040a142c1298678840b06c401583a9010a000c5e48125040a094e5c88217836a1ed40d68a2b1b6a02ec2ff42058cce197c0f88217035a28dc30884db07c60fa41628be30ce6091467741ad8bda29cc1c880b3191617fa0c0c1b1010a04940c0820504a6332c32b8b9100560ea401381ad09ba314a129c3df11b508160d8802b0752000c092878704a6332c2ff8b90830306c40ad8085030207d41ef86608303000c129841f1792069c25380b3003a085c330820509b629640c045ff9556137400541cb83b62dba0d8c003039606c419b41cb8006021461f81cb043200b43178b90839702140ad85ff0d0208940eb81d5039625545c8468180061a0420e802c8d03000c61f866507bf185c5c8425387be094a334c3a71635185e3c48a728bff000c61f80ed1721086601480ed0c85056e04280030b421dbc007815b09da13bc016821b04320a6434081990a1608043334219810a000c2d0876f02b613b4277802d0436003c09282191736154633384618a1619e210cc21b09de13b42d08bc90cf2142c33386690cd617fc0ca824502f3076c0b4415b800602142d0876f001e154410d8219053206640cd817902b609ee3c38460843302142a8821b004e000c2d0876f001e04945e482191736324447c8a61032a076c0f18610843302142a8821b000616843b78125179219ec13e84a7016623a410c8a7309b60b8c0d382c5040a08ac0b584a5075609ec433883b10d2374430b427b943a1c5c43a8dd504f51c5e21387690e3a2dec13b86f180e61f6a10cc21b004e00ac00185a10ede003c47c86150c6219ac2ff8195045612940a083ab143a09ec10c883b10d2185e436886511ce204213dc877107a204c43988e710f5086621386d10e1e08646e6831f04f517fe013802b03fa19ac16682c5032a02cc6044551800602142d0876f0aa200b420e82528aa306c4001436d8b4219e213dc27b108a206c45687e884f721546f787dc836302e46a54125800602142ce81b109da13bc092827b005a0db42a88b9b03ea07ec4a586610bfe2e922a8c5510166019c30586f1003a107c4bb894a8aa308fc4ed82cd156e07c44a5454783ea199a13dc00304f6021217ec00915f1049600181b109de13b4042859d0ede003c006802d0436252c09280b305fa0b3c5e582470cf201a428680e085fb02140018bc9036213bc276859d0ede003c006802d05fa086c26685471736324447c81990b9a15422a3c085000606c42ce876f001e003427784ed005a0bf410d894b024a02cc2a385cd0c2d154613e8551045a206c526881c8c2f13343b78bc9005a086c33c867b0a1609f433381fd059a08ac2a8c551175a185c4098c6f0fc1185e30b87db136a203230bc427063e1c5c30b87e88aa3212c18f8ce48a8f086c2ce876f0cd2142c5c642fd8bd214c45be41b1810a000c0d8841d04f6094e28c88e9094d06c600180851752094c13d8547005a1e1c17e8a0d02b2058423041a78f0e06c40d384619962002a17ecab705fa107c230454784f60db62ce82a30cf509ee2ce872c84a7000c2ce876f001e00b410d894b024a02cc253412584361674305801d11f205743358194811f0db41c44085928a000c04784ed09de09ec26682f9024a00b4693832f0aa221744df8427010a191c5d1875f121e1c444078991045a0134141876904a6151c42a419397c6002a042cdf1053e048c24780850b46064c1ad40a3853e028a31dc48f169e10662d1867884f729540474215891e25ba092c08f099a09ec404408f8006023c02b8d58811f04940478331065e1e1c64f84a5194e002a047c787024a29fc047863b178a08521a5c22d1706216210ac787193e19d425384a5071e060411f80b901660b0c181801d00160854653430380360f8c467408f8006015c1818d2710ba04943c38be50016091420c831906620cbc01683c3095223c415a84030a32048c1a580670c8e099c4df808f101d26fe5a6887488331e1c5f2800b048a000c693885d1b22106452583e70b9a0b3c1798513091e191c6f086d5101e20861168c208c8f1fa43f680d30fcd14ce1988820824b000c02b812510ba14cc64983bf9826191c18f83be8a6726bc67a44e795ea21121dfc0d31085049664f84a7016612943c38ba90006002c1df83b90846146409283df891e144a181cbe50f0e327c00542bb845a09fc0aa40ed81ca02e43c38be881cb009c0148c0680e30a8453e40578d261a3c17c830311960f9c46f85190a2634d424781248007015c0388003099a2ba469b405796f20394038800309ee13d407682bb098e2b0c65b8295151a240c49b8467005a015c339824300160f1426e8d3b07d228aa02bca8b0f7a18c410e800b00ae29cc55383df03f60d6a076c07116f20aec26380ed0b3a1bca15dc0710006) (ReplayFast.packedGroup 6 0x4fc49c411b80ea015c09285970236091c4ca802c848f039403a81250b2e015c08d834d048e13fc1cf854d0742128c0054247823609c4102c635043a25fc530850f1b31049602b8125020a02e410282690cea091c38b420580ae049427b84ef04a5049607282450e86015c03a820508ee164c09285510de600b22a8c07500ae03941228743040a11dc2c98125005a1d0c2c981250b360ae223bc11b069a11dc27f420580ea1d0c27682050b260494016420589da15342ff84ed040a09c215cc17f1afd091602b84cd01df2dc442d40e580ae01d40728597023603bc0048245132a00b427b80b9020a19a2077c07501ca35d45e48057057202e4077800b0a1601d402b80e50b2e133456a857c8573165c08d854d0572002c01684a3826a021215cc5970236001c01687870c6a07f42a8411b8816103c2be40e580ea191c03a811b1b2a039415c80270172002c496863f0c2e142c5c442b99b2a19d415c800a876b0fa454a42b98d26232c15c83b90955046e03a864700ea35d40728057076a164c08d81250ede00b223bc39f1a0904963278639036a172c25183c508ee04923c3c4ff18da0d321dac3b501ca015c03a86170f0e13fc1a6854d124631b23c3c6171aea015c3b7c0b901de1c5e005870d878a2bca077c103020a03ba321c68b0bb633421d0c4ff07420d3230bc3b501ca015c03a84090c2e009c54781350a9a0214636461781ca015c01680b9020a142c2fec8c90a8f3164166450b86de2bca1dac07501ca015c277854d04e2081408d43a9891e01c2102c639036a172c0428af083fb07dc0f9857e826b07e40fe857e8237153c02b40e580ae01d40158d7f0816103c2be859b183219d202bc0750a8e04d403a80e500ae165c319841d0752199c28c85130952123c08d88e883bf20640d9c87313e21f9a0b3c50b10d5015e03a80e5026a29bc02b81670b26182401f86431a09059e03a83b501c903b6432860b13e5039603a86170e1a04d402b807501ca1e1c00580ed0b36164c6ba81670c12081433a84a701720b0c0168cb1094a077c1b781b2840b237433a40ed80ea1e1c2fe40e580ea191c03a80ed0b2604d402b820501ca1e1c2f6800b078a1f22076c13500ae01d410281e301ca15343c380ed001617d41e2802d0c721f22072c0e509c91c5600c8a768de70f0c379470d848a328403a46f38c6e23c235cc02b0cd700a419b454d869a24f4479857e826b153409a8675057e129a09ac075026a165c3c3866b117e25d430bc6470c2d19ae09a878700ea165c45f866b0c6615f41ce8c2f00151a06601884e8cd701d42cb8617001209144ca802d017219a616681370746160230bc78700ea165c2fec4a5094e02e41a6836f001504d603a81350f0e17f430b84a68c870e7445745fd917e01d209ac0750a9a04d42fe825285eb22344d5887684a7213c429885b185621620d3c8210fc904d6129878700ea129425380b9026a00b40d388c91a15069e0d382f919620dbc17a840902f60b142c98d030c12336a09ac2530f0e2f9409a81e284a701d432182528c8f091465046438f0e129c45f86178cea09146368cec84a701d42a382531a0a00ac0148ca70949182e11688188bfb1e1c31b8be51b6d094e03a8787117e094a076c0ed0c9e00b2204c5810afa080431f425384a60e8c1b784a484a7094c2fe80750cea129c11f80b9005a10240bdc59b02f616022fec78700ea03b45f285fc8bff17b455545fd87462a942f6c6390059153603a85478f0e22fa285c61910d1137630c88588813102426dc8590c32216a204c83910a6216c4b58d1a87bf173c42c434d8b0219ac2be425380ea14bc2c98253193e19d4123800b18da16042be8a250d7205ec20483c50c7d094e03a85930a5e0ed43c380750b2619ec482852f09220a6c494825300122be433a83830699094e29783a304a623d21dac4a507531024202857c872315fc2068580869b0e2466e86b884a737942c042199ba6215a10bc5a10edd081600d81e280eb000c03a84eb1bb9072e32387ee83632e6c2a38336835b16344dd419387720faa0adc89f0a9a1a72092cbcb17c61c52051c4271745023e6a484da810b091c4a74075928a000c042812500ea08fc4ac82f3052a099c612808f001e019c1658bf30b42056a047cdf1014616840084075824a0214001808f06620cbc0d68181005a30fc42681b10c5e185c03a8192835b000c2ce802d083a13b40c9811b0f3a182c09082e2832710742768667069a1462047c085000604940478193030221340d68631036106b60428125011e064c0018181005621341d481cb0b0e085c0d641cb843a29843338d990a2219e20c9c21d000616744a58d990242182c5318678811f0214001808f024a064c0c08c3f043200b4317884d036321544bd81ad835a203a0c9c0030b3a37c4007815b0de6190c20e84ed0236252c3ce82f714ba182a08dc51906a619ea047c0850006049404781810236161c0c9880f109a06b642b885910aa2c1c3fb4075883a01d401f8cb10a320e9c0908c830039064e3da8d910ce630fc38680ed0059046e001808f179237c461f87870326020408d802d083a199c32f82210c2232c41da8668832730fc076802d083a185c32f41818b42289c3b7800e811f000c2ce8df1001e056c0c0841f05ee064c330808f04421ecc0b182450589)) (q (ReplayFast.packedGroup 6 0x24c459142fb80661b8a171c83b0fbe207c048882684b703fc68641c381fe214a0a5c14b0536268a0a5c0ff0b2e0b6a07fc95b0b2e26c407f80090a72262c1b7814b0c5a15fc0bf81350b95052e2c885970cf2122407f8539001219ec13e89b11236070c48182e300822c9c0a58cb519fa096c17d886910ca0c4c5a989a485f732d459382fb137618544fb425b84b6330a0a5c5970cf2122448189b101fe002429c898b07260b8c02081c308ea246c0a5859110ba19ec13e8a4105f72c9c2bf816b02fe270441281fd0f96096c33085cd0d110b8e2cb891b0b2219e42448633136203fc004853913160e4c003867b04fa11d40e1890301a2217431a82fb0c2a15fc0b5817f03fa298433085cd146e2dbc593814b05c627e434446358b22165c0e1891b136219e424480ff001214e40688633000e19ec13e89030e8218542bf816b02fe07f453086610c2228dc0ee8b6f1ac22c9c1158a0b144d18ce07f85970a7227c433d42fb8d3a360418f892285c7096c4124261884e378a12dc2d7137503fe2cb85911362240c48d82e301fe0bec30a867b04b609845f9869d0a030c641628b2685f715f42c1853b02fe2ff40f981db0cc10b8e1d189e90056282207fc5970cf212244d8891b0386240c0e28a25131619cc4bf8041148a1854319863501fe151c18c869c81ff019c47482fb05c603fc2804a458b0605fc0f981ff03f229846a04a2b82fe160a4bfc95b0b2e26c4512898b0a3e071433d827d0cf2122448d81c30b22240c4bf8825199a2c9c4dd82d710f6109c52249bb907a109c478497f904a16442cb891b136219e424481c51206070c33d827d1456029c4c5851f148a29642c1817f03e625fc23084a701a326ec068885e94b31854319863514b227dc41d4a5981a2352c0164a45964e08d43388725148a289a515cb27145629160b58583148318541b04a2b944e1c743e387291a2a20bc41b89a51065289e5598cf704f128961208ca0941f2e7c42e42fb84d633ec17d841f1779283634e869b141a137c4274a0d863e20fa2c8c4fb0b2128263198c6493f327043e549bb81a229022c8c9bb0a5e165c4d8867b0b220da44c089f184b619d24e4c7e110e2272441e49db909612cc41d49c18e3e2bac412498983fa25fa2c8c52f131216424ddc52f13f126d6279848508dd24362d0890c876b0ed4407498d8292254c01481c08d631ac46a28b8a8dd3073c37482c685df1a1c34583d1018e0bba48acc37152e133447b806d142a010c4ca898d122a30dc689825105ca0b7441149958e721c7c54b8aff11c12646238846d020625524c6cc3711c125de240897692f7205c420831f0c790526240814884e3120457d82710b3625de22689770293052447b497789022554014810312a631824aac1c1089d253e47b8d5308e1252e039847b175d25262448678928b04bc56b46f590ca21fc25788888d971bd44438891095e21b22eac99d10a510ee1728b5685db20a4639883c849b19cc1ba40d18852109c437409f8f06027c0a385d50f8e148c50789a5182a093417687690d96034421d49438d1e0f9c28e47bf8a5e164c1c887be83130b9418f89fb019a06243e846c3851a0c7c54c871f019918e6240823b16c235e209cc1390ce60e442bf86390b6a2bcc01641cd839a1b0a478c8430fb608d4478493d9bd209ca2f7c5ef131a19823ddc5950f7524b63ec88211015177e2ef8b849247148c42148f98b3626c2479c7cb189523c641e884711aa148c505414b90be209c0a58ba70625164629785910af9239e11f826691bb04dc0bf48db90c620ec4088a790fbd22be29d87bc9147228c41648ad85ae2cc2451c891111a210444485d318e51efe2978b108f6b0b5c60b40ed8a6e166c076431586aa0d6c17b830503ba037418a44e9911a222440b84e90ffd1b7634986dd0d1d1e7602c8452836706cc40c43d99132250c44f40398072002a1e9c3d907a6141a3c4c8a30a4622620d9cd170365198e5b0838b0b8e0f940f886628f0f003c0ca46dd8c1a1b72334c6690b051dbe41c8b2b0fed1cd629784e5870a327c2724717807e2824304405b80b61bce33a8ca118a11b1602d88be8d1b166c33c46698a720e8a30bc2830d6117fe42a87f709d2203a2fec59b0cf515463df88be85770b9415d454d85ca1a34116827f1291143e24680708947163c5f04463891a018222dc7cb0f8e259422d846288ef1cd459f4125986e1f2c3e886d50d7e04946894469891a0a8a1dac6b110490e865b085c707132d842aa85ca84e312345a742459aca20c2102c555007d06c6504844c824b0b94127411b9b621a4c50486c508a503b631c8bc681cb0e8c1a640bb91ea2be40b1801b0711021603a83b5007d01ae31c85ca80af03b440c404180ea015c07285390a7614dc02080b9020a091a020c075048a165c0728057010a0104481867b0cf20a7c45f849109ea11a40354041810a09145e480750b2e039429b853b0a7219cc02b88bf017604940158635151e2f2c0d880410b0624f408d404188d6119c02082630cfd06c638a8d06810b01d4122859700ae02141028c3e810b01d402b82450b2e118427681b104e200b404281f112fd09c603a88bf01c9091603a80e50a6e091209fc8df17bd049619b8546823707e404240e580ea0394092811b00ae13bc27b813e848f009c2fe413f8b2e) (ReplayFast.packedGroup 6 0x37402b86d1101e20943fb87a31071015e02b80d081bb29142918bbb1065024e019895b0cf61a3c4998693061a0a8a03bc889128221ca019c68f0d2628644ad8bc90c020b645238bc912b61a3c4998693061a00cc2f5860101b2015c51784a080af2de425584a7080e0f2429c8a00806700cc33c8bc9090a1224068830f09de01d4276846111da25e401640338d1e24cc349830d17922c9c2f586790cf609f447d895b01ba0b3c06082d900ee12142448033021e1c3a019cb27186e015c49680930db219c43958725055a0c4c52c8141025606f436c872b055a0abc3388725030e173410182751b8e05ac07480330402196c28c84cd16161a8c0f586ad0dfa07a2087cc3711721b444e181b280ef1a3c4998693061a2f2459383330bd619e433d827d11f6256c61b818701ba036416780c105b22924248845700ee147c50e89750b3200b4049870f117209d4139806d02d6041c23385808127291402b8523108e1fac36d886880ef30dc338871900ae024c2b48b27186e1b6433887b10e561c6439286bd113624b413a8273055e0ab401980e9025a07940bb86fb0dfe1bbc37b86e50dbe01dc249810f14b21abc0de8150812730dc03a86710f621bac38c86bd1136043c40787dd012620e252cca13101d292634786931792256c50c860105b2291e2298bc317b62802496c92d104d23c64788822948b2cec40c49c38a46371a3ddc32510491e1e43a84df1101050e0a1887e8403085c3c341f3840207cc3304777906a221443c875d89be2ae213dc27b0af9133e267877683af01cc144875d13861c220cdc52f0532057c3dd819b03ae057c5b34a41801214d46fe4a0b8b3e26c24e0c52f15f20b8c05d839d19b925fe14d848f169125a61b482e292a314c42f48adc927f036c477c35706ba07d4113426f8b2609bc23c47af8b3636f23cac3a313d224fa39ac0090a762b5a38dc73515f10bf61c8858115ae337417e40f98ca6147407c85128cd723bc343457594f61c1c41f44f5845a25a438d88d2878f08fc165432f85421e1a133c7950e4a234a101c23514162aca0dbc6370f5d02fe11f81b7017e14dc33a41b7847e00ac0da8bcb058a080c07d81b704d6099c4d78675065e05944e0853d0902006c5588041078d0cbe015823f135e19d42388165138214f42ba801b078e2ac20dbc23f179600dc5458a48817f02fc11f874b17e606dc13586750a7a002c01b82c70cd600b41b88950817f08fc4ac82f3052a2fcc13382c512fe0b2c197802d006e035c27a80be9343166c2cf8311091201d42478475143a115c06888510fba0bfc41284df13411d2e16582c501fa0cda26cc61b17810fb626c850701520fb43a54a2f945e20ec0a5c14b10c528be5aa842d10a51a9e35387dc944f203c2148c54943f134c34d4a098912318c22784bf1a49271e11689c6928f31344a38b9e824f368c09349f9836e367a4f9c4b111de295a4f8c539073e0d3623684f108e20d34236492b8ac2157c0b0892a93a7018c22749d18c321faa15cc2b9005927060ed8164934b134c429498b9112134c43f497f86620b124b5c57f072218fa4a8c105143d0a4e2cd82930cf5248e05684aa91e70a7c6b448e9891e24e2356ca6d0c461b5a27ac3c309ea129216fc53705bd128655a8a96847308dc11c86ad07621282417cb090b951fce425883b13b610a44778c4c83df1a6c0f7869e8f73165c2cd80208ee71d0c34982cf06be08b4410870f1172092c281882510721dcc6aa89850cf11dce45c8087087235544c2867d0546166c03a885110ae10a46e0472384960b4412787230f72361a3a0c83f16d21ff2391c9f310c90fa61f4844c8de70e2c22846e3972a21da31ac47b0eed18ce27c8cea8c4f113422783e9114d0bfe17f86928aef176c52b43df87be21521fbc9510c4e0fdc2bb45958b2a14bc2c041139632044a2c8c14d13a110ee18f827f045a10ea2aac4df12cd11ae14c89a2869b11ac081834c885b203c41c84390a061f744d4804110a210a425784d30e450bb61768854867b012c22142ed895e272c4ce87dd09a60bb4284811110720a5408888390212134c549869f104a0c6452342ed89a612bc214877b0ef21d5c2208443004b0dec012869a85d30cf455642e38a5e2b4c13dcc570b01098e240823b089e05244c681c109ee11b212fc489089d096e5fd883884b3252c3f3422589a6221a0e9c1d31095082e438887b096221ba104c87110f612c413d886e83a732a44b3416d944605b449c41c390ee174c176416d8b2e240c07f80f102da070c42989d30902074c41e84d7152e08fc37941d3890225ac42741c381e212042cb85910386002429c898b06d2114c12f86748387070c29d816500360e2c45e845283872b5c5fe812f03a6076c517898a82db03fc2c88597120619ec1318259038605b45e1855500120da44c5416d82da006c6b8833e8387114c078416d977a0f9419f8bdb03fa0892087c14b107503c64ad81c301e2165c481810f1071052e5fd8860821f2fec42840f18386165c48180ff0b22052c47187730082096c10488f310ba1c7c3ab8b2705c603c4178882f10461fcc3ec8a8502da043a104c53719fd043e088847d0fa21afc535893116ca0d04105820905d2043c1bc842d157903c638f845710722c9c54282d7124e024445a87c5046a1c243938ab901e2))))) (q (q (q (ReplayFast.packedGroup 6 0x129c05385cd02fa20c440d832518e905f6059813595de2092034c3c5070a348a003c5f5147a14c40348005000e02c425382b1141213ac27780750b260392034c5f50a6201a40058be5078a30fc50480750b2604d4035406982fa01a4120895e82fb17d42f98531114e097c03a8593027219d2034c5f5147a12ac25382b10ada16d4275802d02fa01d4245806904bd05f6004817d0f7d01a651e80db056217cc2f48069091231aa059ca3d016612ac1e28c7a83eb07d44fa421f80220292108cb6112162f0c2e1418b845a1484140858b0b2105be2c581710e021c743c7818b0bc205bc1fb8210819b0a14116814d0199086e116814d1649084e48289290b2614bc246896d03ef270457282fc83a7123433e40cd819a0b9438941c380ee12241b681c2832329340c889ac8387030c0328d58832b0efc34f4191899a0e4c63040658b3626c403241798ce6281c45f406580ee1a3403284c709021224129406580ee049434684890902166c06181c30e6a17f4032817900ca003c0ca821b0e6a087c0dd8190832723b42c14191801e065410f8191003a064c2bf8ad70b02142c4764193917e2f6c3ce4191801e06540c883e30e062b6425541918e2a064433985390a021a7430a858313d2197a0c8c57f15ae19541c0819282f306440bc816900360cfa032c1d30e6a003c54181f7032a050452d878b02d2006c00b80650ce6084c3a58c3708ce10b441c406595ae1604003836900ca114a109ca8f17b62d720fbc213045200ac0fb866903f9084e3998a8303a6079400d821303aa25ac3398bdb0e9630dc23386b10086114a0e1c68d00ee04940b5848909022efc06184810912074c23a81e50386097442387db108220f426b845b1466175a12ec4890902030c622871d0e3e1f1c172868912ce0c7c60685d3192d070e240848912e234a20ccc31f1019059e6d687aa824b12341508b9280ef059c0208759008201d409281670332030c3d78b2f164e228c0e1807683330a840cc41c3952e25040e18ca88333123c5c94167824a01d43d780c3024a131c03a859b1be2010442e86c91506059c29188a109ba0bd20b3cdcf109a213c61a8b3713ad04960b384c7008201d41e48261164e166c0618125040e0a3413e891b04ba0bc43e886bf1a262e5c41c4125801e0e5c02083c900ea098461b859b018606640ca827d0282246c12e82f10f96049436a8dcc872f010403a83c904c22c9c61b859b018605ac48d825d05e21f2c3e8871f0d7e24f4689428d82ce268c03a4261879201040618c3704c220ec436885f0fbe1b0c4084261851a203440587d7148a0984409428d964e30dc14683971076217c36187de872f30dc1cb85fb0fba0b9402686db17da1ac436a8877096e20a21cbcde9072d0a3614687ee831f15fc0c78666851b1e2441b8cfd10f6378c4254167886a030c54183c9008221742338167051a0ed43f641679076209c0b389f6876b27443ec89f70fb50a360268839051a0ed2233c80d0eea27dc4054435923e01d2216c8b105ca17ec4f043c991f201d2189c32503bf077c42d4309805628aa0a8c24102a101e645f857900f1030e019831300ea01040618309091e241433e896f053e1b72184c3130082030c1848ac300660c2a184c313018601d4187831300820f241848cb6879300cc1898041164e0f244198b9510690f2659381df19462a4a1cbc9bb10450c2e42d8b2703bf2e5442c40c38066030c2a78a34818700cc18980750082181c347891f0b9a18343498309146a0b3c18588df0956281405386750186355c65b40c3899a30dc412851f123e260c1cb80c3064a28e439587850e3e077c351854b029a1dd21cbc6d90e5628e2199c39f15110c4e08d89bc827f02c4005411b808206c4349848d119604fc08d430f854217f2181c80d045a0c0a186c59d0cf10c0e3fa8b83108d0b9e4068b3912e10b6611682ad8516062213dc4e7109509be6d2889e84871cdc56d42038fae00843ec41ad835a1fda100c679171e19f20d9c1b3111907ae3ff888d1af6223a0d9c1b310d1079e3f581e70fd105de3f88b8310390036138884d0b3e246c4298a7f02ee167c6de800f001a10b20f4c59f0a6a31e20f2c5fb1bd220320d9c7eb11061abc40e417b8fd222044458c71103505de138852f02ee36540bd86e7001505ee0bb82ff04e2167c2978dbd006600241cf8a8902f606cc297826f0be20e0c4cb830307d506ce173863f0052280a0bbc52f14fe167c6de8271006606cc2c0800f033628040bb41b38a5e06cc4fe8825037b185445a41b384e214bc2cf839f02ef23d40c685fc82a3090c636827a821f00cc24483970cf90376564884c8067256c019810f101d024e18d8202806703740198092825b1ff421487f881d31f7c21487e2806703743018033025a272c07440338066165c06e80d912ee213a096c0d9109d043e019859701d20be43dd810f0b4208b43fb828111a6215a087c0330e3a165c11680e905b21d0c21a40e985b200cc2d0859710aa203c3fb883910ae08b40a6828102e20c7c5bd84f50e3a173438889b90d210376019859717ee01d206cc42f10a1024e581885080af20cc40281d70fd500ce52486790d1e24cc349830d12b62f240198485090e26a442640338d26256c019868f0bd60b645248679126603641868bc90c02024c2478895186e) (q (ReplayFast.packedGroup 6 0x30f4242885b164e09ec13f83c90bb6224c215869c819f335c242867d090a025c48d85a300f20f4c2c382b91506033a15cc4851a0a26bc1cf846d08e2133427584f30572025463385d90c9e172c2e683890756120c4b387f3107d0f4e4258d05073e11b42668966879308b418f89eb11610e9629b8d04812f121404b86788313037c16440978b261214038867d1586025c49a846f08e232242788953074a00241e4851d023e026424183d30aca233c0ec869703110f4e30281888793108c1f3801b119d025e242867d012e0f24266851687932b0c2c988d6814321dc6e280a0877f375c1d240b38ff602cc43c43b58bb62faa1cbc8cb08aa02644a143918966249a1b6c7f705130a0414487d686cf05c404943598f9629ac2eb4327896210bc4f985ab18650c563c18a110a91033e42a87f71072033c407430f845a249441042f5891a24e2178c2a313450bb6205840509490b9e019885c85b7361442a42c5860a0d5c1aa812104420072158c2df0bde2c22146c4e306461a7a137c2e51741098e244893884c315840b08159141105f6217817c84bb2a3445e4257891224dc11d89d307aa09261f281e8848f12346054241891a1a0a113c4811846243426385a103ca246c48a4207891a19fa101c46300e9033e06788b083e328f449541e988460ffc278846c83a32c541fd417b88720bb20adc33b0e45053e34282f0821718c433140f18a421e3206ac00903d1030603f8246817716240a740b588d603c2057cae7018502963a180c2801702bc005407f816a002a02ac055001500de01b800a800b001403f40818fbe1f8c5d087ee80d31ff425987f880c7276c41f402f895e042a008c003147a03042f985f10bd217342d28045002203540ad802f10ba167c034885b1be2018c30d8a0c80d321342228069010221bc3f08947009a204a040c31901760a740908357059e0bdc34487cb0daa0c944964069814a1f740268068805f213455a86cb0fa6217453f86cb10a603443e5875715c6110c22087cf0efa1f1439e89650a86141c1e98839109e203c428845d005e095c1b38081093e14b41f6415b8be221742f8800301aa056c00880450bd21734365859f1b7a1a1c3e58757109a17543ee8851173e013459c8a1f102d056e00884850c550366388875a81ab00442cf8afb0022143c008859f1292000c2f880d501b2213a06aca7f002102ee46b84df0aea2052034c94710a1004600885e900d2215a052cb390d3901a64ef869c802301a42f88003008a28f42f985e90a620c640ad8011014a07442ea8cd705ee292c57c80bb19c60da40bd84250d96173408480d50232258c0da85b7005a104426687d30f9e1df4284885283a317a42f88003008a056c0088069014a246c18c8a3d024205ec6ef820303a105ee2fa85f30bd214c417b8a4b06b22be41138b7f03e2338c2e540a58022056c18c8069008a000c2fa8a3d0be617c42f485310aae335c17b80a5024223bc33b8240814b0bdc2e686cb014a0d6406a8119058e258c46481b50b7600b4126839b01a2216c55a885d0d0e1a6c3e5861b0eae04760bd8866814b1b2c1138b7f03e200ac01382c50b9613f44cc83ab08e6034442d8ab510ba19ac34d861b110100462f4801300220c6403480450bea28f42f985f10b9a216c08e829f04920c541ab8207059e037c05288d9147e33a2124c29f05ee23ba101c0b704063384405882b09661b020adc5e90be628f403482490006056a124c489048304845bb415b90b6214c42b88510c36287a034c5f10b9a17a4001804503120cac0ad822910b60b9c383806d0d3e133434e88f700d1062642d832b02b608a439d869d1672186c1168803015a0622114cb2d0d39084e4018845165620c20fac83f085220ea040c9f310a100f601e808081b3217406c885310a21f7441c84b102fb11ec267413986361a6209aca850fb60a243fa40ed914a223c41a87ed109234fc34c88848167083c17440b18ede2092035c86d10c2209c3ef883b0d32218a031c8450f0e259a022ccbf147a17cc022806300d60a54182826d0aba114a035c045000628f42f48b2700d633142408afb0aae1132035c06308fe20e442b8b270d3a186c3bb40458be2000c2f485cd01622c9c035859f008901ae505806b0cf502c62f98305052a17d451e85e91206167c2ac893f04d901ae14a8b27008b09bc03580ad008a12cc4428aef105502b6647886680d71a1c34e87cb0fa22cb438f86bf129a186c4188c1f100501a630d878680b30d740fa8356800702cc003805900d601a4001406b81660164034859300d6001c10982da80d314c403480ac80d714c405883c517ca0e7c19385d900d502c629880ad8cea13ec5c340598a6204d405685f5016601a40038a3d0b2619d41208139049202c402c84a7089e28540be84fe815b08a409a85f10bd2001c05985cd0a62164c12e80ad19d2108467c82031a9e202c602847d009a1f2c3ab86d508922ccc4e340ad8166001c09a82290a6217d42c98241147a03b401680ad120a124427b84a684bb20b440b88910fca218c0268616845308a400380b3196d09061e18637105e0e42114c30f026905f651e80ad1246129c2da85a715a504d62f4885b147a04d403a848d1b5104d603a8007016605f409a8327168504d609a8831194a2a4a0bec5f1000e098c547885d0166) (ReplayFast.packedGroup 6 0x173400f8711045e0a9448487631776167c57d88510746114c1c38385010214c40b0856115222a3c4ea4081803e1f1c16e82a512122eec2cf8851045e1c4460d85cd0746114c3948a39014e3212011c01f004602043dc8afb12e621ca040c85b003e0b74388852f0f8e306c2e685930ac20504509822f04aa1a2c26183dd08721ca453382eb09821acc38286e100030a0c00040238f8e306c2e6871105ba22242c9852f0ac209040a087e50506284a00fc7110f8e0b7400f807500d2008c04080c9173a034a091c2571bf232ea069c88917de0a7c0d340c98f8e008c69980d30a86007c03a82dd0d0a032429b8abe81a71a144e789e68193007c03a87c71a6630c42a1802305ba1a141528c1b157e173431680c88103008c00f80750f8e0b7434282a51836173404085431a662afc43585370c5a165c064c2b10b8902063e382dd1836173403a871110ca164c29785610282284c13e8bee804701a400f80750496008c0408865123e02ae2c9852f123607da040c02300d2007c03a87110f8e092c2a18d3310d6165c6f881810fbe02ac14787f8804701a400f80750f8e032469987110102008a064c069003e01d43888081049603242cb859b035103265f78df104f61f9a040c2dd045e09f414e829f120209440558141009a03243f3401f803e01a600a8838803f1f1c3428069003e1c44398808104fa0a74480814101562154064c5930a5e260447a800912d102ae16e822f04a2240412587c31602361a040c7c7003e2fbc42a8d330047268c42d401f802a1c443e3801f0046218443f8881107e0204055827b0fc502ae6f8859d1609020634280698d96279a011c84d0f8e0b745d0401f90ae00543e382dd045e034c290876901a207d400f8861110a008c0968bb30356279a011c7110f0605342c5843d04a9007e3e3842910d6279c21480d10e521c4416e8685045e092c15286cb093206ac1578bb30632361c034812314260a3c3ef40158e521f1c11788b1063a27ec2e68d1d12ae067400f80150a860b6c01180810156219c03a852107862182055c31d0e5202ac1178b1d115902ae3e389fb11621734394831d1a3a067400f80150a860b6c0408957067602ac2a18711045e092c1528741048a126455d40ab803e0a942d0822712922ad455c402386761c443e382dd045e10e45ce86db1742008c03a80818a6e0922011c7110f8e0b74342874110fa085c0404015803e19143e389fb0e520c744ab80c911620f742e6822f037e1c44342827f12021b3c0a0879f0bce169416d8b0f002a10e403a8bd9015900563e388b1003e19141178729063a06fc4fd83dd12ae0324388827f0d9e1e7c2f389011a3a16a437c812b02a6061c00a87710f8e27ec394831d12ae032445883dd045e2eec3b485030932132200fc7c713f61ca418e8957019222c41ee8d1d045e06fc38882dd027e00c436786c70e161bb400f827f1425007e4fd80c910b60e34011801f0c3e02ac24b86a0827f094412a828b0256216c36788b3027d0f665d985a1053a088c2468a42878712643b443a3808609540a08cbb0ace14c44ee41e1871e2c3425541cd882a134428341618a620f6465d415995e613fc252402f89aa00ba09fc6f902a504ce06f8923078a31a2098c1d903c100e62988cbb039a04c433a81330072114401f8678826312042988cbb1bee0f0c0e683a3091a20941de813107b20084407816102b204fa1ecc15702ba04fe00e813f094d04c62988cbb1bee0f0c0e68a8f02621714320859317de160467f818d0545028e0a187e7014621ca1eac5e317ba32b21e9c9bf02861e1c26f80d3110d0d6e2ed86870f961d5c34d869f03de187407588ab0e920d6c1e7837b07650d6e25184470062149a112cda713160d6c269822501a622021adc88509a6223a0ebc8070fda075c43c421f870a31ea0a4c0950291033e2408c6108e2040c067418b83161e3a0eac055089d048e14f812306b60d5c64681d5003a037c10f41b1836201d20f5c1eb11150f2e5a3875f121e26da1e4c5d114ad04be2b1812f15f102c63e886bf01610e5e24386788603122433e83010d260e5c087438990b6214442c87f710aa213c1ef880f085e148c10d4375885e0a0c1168bd485f7122449b42b9907e12c442540cd908a304c06642a7890a310423884f31bad09ee16e882084af164c56741ab890212140d540858a6e19d45da8151078a0e7c042824c849318b42e240518c3219ba000c051000214aa0e0c079090a0924620847109e6070450a4249942a2bec124807904f60da4153898d003215e412b427b890a113212bcc29007219d2124c07904ad033e0e08dd70de5021e55b80be80f312144b7807880f7324c609831f1b022d4454d40799586216c043848508ae025c48d807b0cfa18ec5aa827d00f2033c1248825186e2c9c13d880d0fe2083c3ad87290d260b3c3db82af0e721c7c47085e113ee24c417d427b8f722092124c4850d1e046c1fe835f1a0a0e7c2368ac106ea13c41e540cf890a11fc04c851d049208ea03dc09712362b0c067859b187a08b4242827b04fe0c7c3ad8ac3012e246c067859b04f60ae418f8c3d04fe161c42d84850f8e2954620846f07262ee4036807b0c7a1c8438f8793172a30344d78db30a7a0e6c01681b51a76172c2e6861511620f6215cc85d012e246c56180cf0b36))) (q (ReplayFast.packedGroup 6 0xb541bc40d9901e1f7416881e5054a30dc2ea884d0852013436d89110e1e370437a40a181b604a202bc85d00ae067c05081f5101e0c4442c8825063a2e52050c19f00ae217405088250066096406c847901d103662cf80208143015c0cf885d014207d40878855104a00cc06c80e989b627da06cc82501b2213405087730fc2259c2aa84cd146a214206cc0a11236121433e80d904960cec151859b14a627da06cc4850cfa09f4050891b05a208bc18e80d902b61b6c2cd81530fd21d6c074852115890366242867d04fa08bc18e80d8833f015c08fc85d00660d7c26d8970823712143f0405790ba015c17c883880af217441c8057164102be53f8593129207da02bc0a510a21d0c412811b05f624dc4818b7301a208d442784750066136c41280a109be268402b81d70a46173c36686a30f32377c05787dc8237150c05287430066046c4a481c10912161c33e829d0711046e412884d01421f7405288510852150c019874309b6216c407885907be08bc291811b068a1fda08dc429053a19f423a86cd0f3202be2d785b1075e0ec41d681a10346067c08d86d10ea602bc35584b5067902be19480ae823708f415586a9015f1a8c27188aa81430284247867d053e085401980c302361a4c3478a2d0bee047c28b851d09da108a050c033014218ec247867d053e01e43968587169e0854057835f071102be4288825164e1ee45cc88128143123c33e829f04fa00cc03c8b4f18b602bc4828ae7104a2c9c05088510eba097a028c7970da2126c028425f908e212442287f5046a097a154c3f30bf1062e290818b13890a5e0fc88dc8503245c6738afa849f191c29785930e35081e31681c505be17bc5848c3911d5013e2e8879b0f962a7424a86868093012402788ba840b0ef42524039800600e20cdc23f0b26166c0208675040a1b142a8867708a105be0a6822d0502093c3bf87110bca05ba0afc5db041e2eaa0acc2a1040d02761b782a8808b167c06a829902be2cd40cb800f013a056414b8c7d04da2ed45a0856303ba0e0c022860e832f057c2cf82990336065a154c39b0ae10a3e12688c8851b14bc4a2856085171f74427885308ee20e2144c8d7099a144a134ca9315fe1c22133c2d71461097e13384b884b312244a4869318be1a3a034c00300d1095645e844e83c318dc2e540e58056009c07241cf84b221fa0ddc7e510e201cc4bd413d827a163c3e0413d900e162c44e413392ce1fd2082c05f01c1030630a8b2909b502e601380b901820024099813d047e151c08284ad06e619d209ec1330182002405c813d03c2113209ecba9091a2bcc09980c10052286c22981bb002e302a099c70d0181040e16d8686818302e425380c111920414081813315e5030646480b917520414166813d018104ce05c82c7039e0ef41348133003906ee004802703762bcc2298b750772232c06f82f7062d09261c28c7b1909032e2178b990ed21b64196875f0ef2252c06542459a32213a120c813085e2052111c0330d0a227429081ea803f007c43a40b7816e209210bc96110e907f63b587cb093e127454982ee83eb0b9c42d41eb912e00cc44c41c7863e2fb45cc8814819b033444941bf90f610ec40941b99542213a0dbc9bf09be0f4c4424025967a137c2598bc10d3e29340f7828d0d6a1d340db88d1168e0f2c012875e836f148426f84b30ad60e541ea83b30cd612742f2876d0f9e0f5a0d8c8130ff620f416c887a8353203c42e87f705b220e20d3c8190c16210c40082ad1131033640d8803019a227a0d2c14d11fd061e2d1867a82c306dc2f6411385e6239a065c1ef0196044a0aec4b30852176c33586870f8a1cf44d9835b093d05662c9896c82af14c40088acb0cbe10742ad85c282a701d424481b0828f127c154869e827f07ac40b40ad913e02b46c740638a6e15f46df8c490f91008e09580631166008a095c6430d0d042e506804106c103ce2b1836911e9034e2bb885481930e7c153408182ae057450440698a6232ea011c865096621fa00fc52110e5005632f86610afe15f420e81fd181e05fa000c00100d2007c00a84890cfa0a740104015803e000400a80230192020442140c98002007c00a80230e220b7411780c90fea0a043e140c98912092c10b81e5130d008e000801f05ba08bc011408189120c32011c71109122ecc564802304a2010c12f402384960a2414187d48003214c011801f002a1ca43e382dd0d0a08bc5388c1b0d1617341ee80010a8602040a081c71442254436786f91776061c1ec8153057204ac5ad8c848103008c00087c705ba306c2e6801f002a1c4411782550086114c1c388390b3a0cfc1118bba80031f1c16e868b18360f7453880230c8a1ca411782db0b4a00043d08325037d00063e38c1b05b6169416e868b07ba29c44848023003e00540798081107e1b3c359870b0dc200040a0814d07b21ff2000c4390e521c4416e822f1426000412a40818f8e306c16d82dd0b9a008c00f8711045e0a94073808104aa010c2298a15007e0e2c5b0810b19b2006400d815909562bcc2078bf503720e82040c7c718360b7434580f30b4a0f745388729045e051c367870b034a029c49784a680471f1c0118d3310b5008e3e386851836173416e868b003e005415280231082212442182b914ce00e4423402390a6008c3e382dd1836) (q (ReplayFast.packedGroup 6 0x6040048851096610a40818c4d174217340e4804d002a203c5f88855045a1b4436686710f021e4c39285e100ee1fda00ac537002901de690885707b62712026c0310012214462685cd000612cc08180230302147c00a89a710ad005649c85970c5a121400a4009800610e4018802303021a14281849300ea010449c85971346209461b848504fa013442c80770f9622d438f86150c46189454985e10012116428f8b1680ef0b6c61b8c1b148a1f5c4098325084e2f52004c5971272121402689a30afa15fc00a8a3700ee00241b7817f004e26246138461095101de24285a713d21e541a98518809b14dc1034023887200c403b8023009a080424280eb10a201d429b8597134618b40e282a3031e11845f289e8809b00c401186850872123c4748a4f00ea214425981a88047203c03b80030d0a10e4018885b0046123c03c804d0082214406982a1172606dc46b404d8062000c03b880f004601e424786850872335c1508b93152e01d40db40238872216c0f2802300ea010429b8825186e2c9c000871d04e622d404e802080471a1421c803110a2008c02680ea813b18540b58c4e80ef01dc21c8031013a01e426d810a813b00c403b88e9172101de0018439013a03ac4288075008201dc412880f05461ee433d409d800600c421c8485040202742598851008201dc66b409d901e00c442d812b009b1f1c24280c71071000e018800310a202ac242830d00f202dc53f81e501aa027426d8c93009a066204ec0d5015600c4242830d00f202dc53f81e500062144259809d1aba30dc59389ea81ab00c40558485061a10e405b8a7f10b629f406a859f00f2000c428852f13e20d3408780f30c2a15ec0a0811302c201f44da4113896610e408987cb0daa079434e831f033208b46e6411393de2d1205bc0ab006212141868079016e02bc1518b48816f00c40558485000621441868079016e027426d8809099a004c259885b19be07b4088c4130a250276242830d0a620044682809d054d024e25984290ed61f2c04940ab800621442598429006202ac1868475091e213c26f8c990ebe1f1c3b38ba10127024c34340ab8872000c4288123022202ac0894123806229fc1d480ea8157000c21c81110155047623a8678822706e410b40ab90b6214426c8856809b1f742598429009a20e4172826f02aa1a7434d87cb0f9a19b4119823106420c8c27087570f3222ac22386a906c6216c63f8858800700c421c8075000602aa088c52f0b2607da057c52f0b26246c05740038872010441280750006268c0de810f8a5e164c63b8ad3031a03ca001c439008229fc001830a81d7124c075880d1026071c3eb40eb81d61f842aa87da81d712cc02682bb0d8220f2074c8510966216c07487cb0d0e176c43986c10fcd03a636a8965014603a426f87e10ff605344e340e9896605743fd86c10fa9034e25986850362069c26f815d0265031e116831f04fe1d6a05ac7d502721fd2037c1cf10e500c621c885300622144020882500ea12f403780b50842131c54b8d5d1ab60c946c987cb0f8a1f4434e8c230daa1c9c35f81e503a22f9a037c43900de00c4062c8510006136c054c041014f22d4412400380ea14bc02080028063214c2698429092601bc21c84bd014e00c40548b9f0882010c1bb80c5159636346128b1f053e047452681b2818b1a6c30a88d7101234e429880110abe15942e2859f0f660a5408940a988722b8c4ce8ac304b500c6429806f014e10a42a18439097a164c01885cd04ae0ddc2208ae3133a23cc12d403189a607bc34d869f085212f452b89f30f8a0fd439e849f01d61b4c455873f0dde2a4c018844706c60f3c1bf40318062031405440a789a610a425e87530eae1cf43e586870d16024e0e4849f018e12741e8869f0d3607bc07583f5118101be037809310a2034c42984d31526209434d86150d3e0c6421484bd043203a43b587cb093a127c343868b0756029c2e682cf13c903a642984bd10aa29ac26981ef085210e442b8521183a1b5c2188ae315862672069c85301262144269842900de12f42b480d30c8a03a43e587c50e7a12745358a93143e1a7c0f78c3b07ea16ac36b82390db103a62cb868702061734263862d05be197c0f98c4702fe04dc2e340d381a6134c34d81ef01d2216c25e868b0d0e072430e85770bbe20645358a71118103a626981ef0d361a7c25e80d30ad210a43e587c50eae1cf442d849f0c3a03ac42a880f0dae05742ed822d0d4e1d143fb8c33053e166c5c98dbd0a4a11d41cc868081a7134c2148439097a02d434f831910b6034c3e2873d093e029c45b87ba812701bc21c80750082209404980b5021e0c4c03a80e90109043e21c8041159903a61498074812701bc21c80750082209440787b910a62e743e586d5152609ec6c988f30fb901be4298439097a096c428804100de2c9c3e887c712821afc0208b27104a01d441c884f046a2cfc3ee84870eb60a1413f87f711f2203a037c4390d1601d40208d5b016a2fe2001c003024500be5e78017127d003e18d84af067610e400782870d322174019806f005e05f448980d5001a065c409406f850e0c6c34c81f4805f10e418d85d51226203c42a802f11f2215a017c111050e0c6c11a84af085214846dc87b101261c7439b87790d7a05d40b98275068200bc0e6806f05a6) (ReplayFast.packedGroup 6 0x19243ff404f889a091c229404d80421fc2025c0b901ce232466082cd158e2ec2023c5a102b1011600488390006011458989771b25011603a814a805f13f44aa846e80571e3c0c840298f22013c4044009801220e2012c1c1137d008e0008242802b12243d58249097e327c6604009800a12244be843a800b2134001c0310872000c0028009004635ac03c8015004a14dc03a8028804b00c400284db0006008c14d80090ce610e40128075038614ec29c8053115d00960188023000a01e402240238012009401588510a6e0014011402b802a215401880150012009429b82db189a1f2c3ab800509b62f043e886bf0f9a1eb40018503005e26145b9802a808b00bc4284025802a00143b140158012000c21c852f00ea214401287cb17420b3c00a82950aa6240a012c6850872000c0028045004a1e44023404594fe0112023c0090a5e001400980310a62136c001801516e615ca012c439001214bc03a8851000a14c426d8bc08013000c018843900120a546b58b73088a00945f7807510a2034402387cb12ca213c26f8c98808f10e40018009052a00c40128bef00ea21445b98ba1109e10e4001803100122dcc14a802517de01d406888511ad6111426f8c9b0125009642a8031000600245b98005004a21443b1891f10b6213c3fb84df02b900be5e0884e804b00240028003006210e4012802389b6008a012c075123e010449b8d6b052a00bc01280590a1a376a017c305060e0ef46b3402584da09940178bb4804710e40544009800a000c21c803100461214004885100ea010421b8825010a0c4a004c0050062008c03c8485001200943e587cd0fa21d5c3d686bf10aa00ae41c8005000600c43b184371306140c3ee885b0fee176c10782911476192c086861f0c3a00ac1be84170e9e1d4436986ab06460832015c291041e12cc2148441088e2f84023808d0a4e0d0c2d6815c804b12cc0018005001235d45fc40238012000c21c803100460094247829b005201d45c984390082209403a80050056210c4008cc9050a099c174819d0b9a0304085402b90720b5c05883b4804b0094014c851109e009e1958b98804b008c0188009000a10e40208825164e009426d81c30dc627dc09a842711e1009641c84390082209411a8b2700ea008c00480050d0a009430a8dbb0e3a1cdc60f869f099a009c09a87d511aa1fea013c59b040a018a012c4390215008e002885a8013000c00a859308721a1400280450012054433a4009909e10e400280c50062000c00a897f0b261a1421c8005008a290417181350012137c11f8a96802b20e4002885b087201d442884b30d0a000c002804500f632fc412839105ae27dc3e8861b0d7e084a004c439000629043428005008a042c30a84db13fa05fc0ff81f90056231466e8825164e095c5cc85cd016620f2002c003087200c407f807510a200141868c250b3a1214085861502ae363426f8dd50f0d00160188003042a03fc0048023090a009400a8005005213cc1b88c40804b11c423784f106e10056001803101fe008c2428015001219cc10a80fb004a00ac01383711bae11b42a084cd152e1a7c0da8bfe804b121404e841d06e200b4153807c8047009400ac0090872000c01880ff00ea214410a8a23126e2dcc23a80230a7e0b6c00a40238012000c49b8475087200c407f807510a20a545b98673042a288c3de8043128e1734011804d0f9605944cf8ba0801310e4001803101fe01d442884b30852085451186850012240c14a893716e611d400a85cd05b6008c3b587cb17420b3c0268a870086012c50781650ea609944ac822b104a1b440a384df003d013600d8221058a01dc18c89ff0cc9012e03382cf13f2365c4128121028e0d74266865d0a3100260048031090a012a004c0030062288c07f82150012107c012804d010e2e42026c031000603fc004804d083a00b4071802501461c7c51187468147000c01880ff087201d442884b3042a288c34287cb189a2e8408182cf039202fc4128b27015a2d7c1b082e11262178c31488c0801301340518003006203fc21c807510a20854511809d088a2e4400a85cd0011028e018867908721854329810b013b0274279851b01ee11ba04ec02d09e2144a026c0030062288c07f8d21087201d442884b3004e013430a8a7502061f2c3c8869b178213342b984851236194c289404d8872000c01880ff00ea214410a8a23009a0a5449b8b73043a11d403b86650b9a005203bc511083e2d2a026c0270056000c01880ff042a0094242804d099a31041df846e809b000c6ba8a96804b00c40018215088a00c400180ff087201d40128850809700c400180ff087201d44288475004b00940a188fc804b10a442b8839004a213a011c851096610a43ab89650886110405187dd0a8a1794023804b0db208dc5854015896610a462689470f961e143ab89650882028c3ee837b06fa011c02587f7028a215a004c5c518861992001c03100461cc401180030d0a002400a891f1ab100560048031000610e44c1880f00422094020885101d212cc242891b10b6168c06483a505b603bc26d81ed099a0442004c023000600c40c0836d0012214425980030062008c0c080150f961f1436a871f144e203c42a866d0852191429185210fee178442b814d187624e44e384df0235005600180230062)))) (q (q (ReplayFast.packedGroup 6 0x2c147844d081a1224036802c808700bc008807d00860dac2294043801600bc008807d0a7a113c24489af0b92015430a803b956a1a6a01bcbc1137d007e27c810714ea00b431b8d588017004401789af003e00dc005807c806f12042268019070a0da46d480ce803f007c4d78011005e00ec00e8a15006e010c03ec8c9139a3412021c03b003a0e0411d4037806e2a2c29e83bb1b1100ee00f89af090200bc0d7844d142a01f4013c67311920dac684401f802200bc2d985b70ade35d468282c90902113450a836915b2021c2384017802e189a008c03b035e009c46480110902007c1f4801d089a0e141b480cf00be2d6200fc8a90899004601d802705862324339802f155601540da81af0022170c45483bb07820074016844d0912123401e84f9020e036c2294011804e23240218369007606d4008802d003e0b0c339802f15560154229844d0912123401e80a100d9010e01d81b5002200b42dd85cd003e009c16182b7119208fc339802f155601540d78ad1049a0e0400e835f10ba084402181170209010e4288043040101b627c8106808711d4244844b1b26038408480670f961f3c38f877d127606ea008c011004e2324021836908a5010e008803b0b76007c01388c9047e19cc0178aab00aa2b44126838100861a14108806d0912230c100406d90a2173427c841100ce104c32b87cb0f9e19e438f877d08ea123461681ba8087217402b80330c6500461af803b0b76007c01388c9047e00bc555805510ba010c485828f073a00440db81948087217402185cd0ce62144551805f01b602340368093837e20f2046c24d08960802036c39306d2102c1ff844d011a11d45348a5f00cd007e01d80270586232411f822b0ce600bc555805510a206d40d7874310ba01b46c984f9012611d4246803d013a010c2258c0b0032036c083802d0782170c14785cd07260e7400887c9098e348400f842f0156285c2588a8114522d8c445401f902621d443987fb003e069204ec09d08a502ae2178c01193102760178aab007606bc02a80270ce6232415b823f00da024c246847509f21d0c42e8d93058608ac42881b50702242c1b583691152007426380e102fe04642c2802d0822104c32d865706aa09f404e842f1932028c3b289650e4a1dec13b8c2d07f1027610489d910e1024e226844f0e860e0448588a9003a2edc32c867880db1d0c2448949159211342278c0b121622a432c8bb6804f00bc555803b00aa06d4545867512be14dc2e08093058e01ec0138255089a113c5ed83e5006a25dc1d380ab0e2a02740368c8709f102ae0178aab0cea14dc545807b0076009c4bb83a7089e00d4692895f089a2f6c1f280930b8201540da83010e8613e4094806d8822041c016402786be120442e802f155600ec02a86750a6e2a2c04982c7059e147c4af802718d20974374833b00da028c40989bf10ea21cc32284c70155028e039843280db1224240885d1b26214423a80a2804f1224240885d1b2600bc555803b00aa214433a853708ea024c16382cf0a3e257c0368027116e028e05184b10416205c11680a8804f009c5eb40a390ba364c428802f067622dc0518645098e02b440982410ec207f2056c22d015221d443980ab82de1fea054c42f087e117a051cda7137e30f411680ca813b0d4433e4093805e2aac33a8537151600dc01d81af0016007450a81b500fe00b42e08055089e114c24483e5074e13e42084055836a06bc05c81e3005a101c5638cf305862a2a01dc02f155600ec02a807d951600dc1664055807600bc339823f1192172c1b5844d091a302c56c81888077114c10f83a0805f0d7c01d86b9007600bc16082bf151626bc6608037001603f45cd807d10ba19d429b895f056a01542e38703003a076c1358093044a065203eca730b8e1ae402ac55b08a500ee01782bf135e19d429b8a8b1982257c01d8037058214cc02a83a108a501563a183190c2a239431788f7036e1a8a017c9af00aa00bc545853d057a01f424083351736172c04ac36b0899021e04a867c80fb00bc54582bd0a7a015403e80870b9618545064087805e0c641b5844d09120272017c35f00aa1ae4682853718f6021c03e8319012601ec04e8481066a00ba04ecd930d3d024e42e8489001230f403d820080ab021c03e885106321d0c2998331013a31ec68280550a3e14dc17b834703a60edc33e89170106122427c89ff012502763a1853300fa2144545853d07820af42e585c903c21854472862f0806004450f8da709120ce202ac07d0e860cc42998087119231ec68282cb0a3e14dc0d785b90b8216f402a8c6915922854041405590a20c64692803500aa0074049840108160fac2258d2b19a613e2049c8f7012630f40e58375137d024e20d8920810f08fc545808705e60974687408d89121452043c23f151626bc6ba8cbf04ba31a40808087173602340d782b3133502361e385c70e062ada043c5c1078e2adc1f0845280fb02e4262833700fa07ec1e38ab7077a12aa03ec9af06be217435c84a709560f1463d8d0500f614dc03e84890012080461e407d817225dc27f407b891a075203cc85d006604f40f588930b1a2002015c58b005501de52b87cb10b61e142ff885880cf295c344881705ca2102015c3150055018e13181c080b3001442e4053911e2104444881710b2) (q (ReplayFast.packedGroup 6 0x5c42c588471b020c54142871d04f22bfc0c14027803a007c0058013003200cc42e82db002e005450e802712e2211c01587f4804f0064019801d003e12040098015002e03340308976803b007400fc00b00260064019885d0006005400b8a1d008204ec430886910ce1fe44328a1f0b1627146a388630f1e2dcc04f8810803b005456189768033004c00b80150032120420c401980320054005801d00ae000c6a3401d8082214400b80150016216c00f885d000621a443387f9003a218a00fc85b0032002c26d801700260bfc4638017002a002c17f804110a210a4009868500f2216c00f801909b6287442b86930cfa0c0c16788cb04fa0f3401387f10e5e03c440c4027845a1adc3668671100a200435d87930f321c643aa85cf017609445288a9d06ca012200fc017090a121c00f401985f2004c00a885d0006349c00980150501005e138884d0006217417f8041002a002c0098a1d16aa1a4c167880f10a210a418787dc8027005c0208851002a002c013801900ae1214001830d10d2219c65c87f910d604ec0098029138900660138019002e007c019885d0062213200fc04110a2005400584db0026016417f880f10ae08b400f886b1142201c2148b80803f203c116884d085204fc0f384af022a007c2948804804f005c0068058803b0f244f184b88033006442e899300ba121c00b8ac3003a0054019885b001601044288857003f2c0c1a5880e803b00cc42d800b09b601740388041002a1fd44028803025a1fc4294822d0da21e9c34785cd03590066001884d002f120425f8c9f002e00d42408451119235b457d40178902253c00ac0150b9a005c297801909ca095a00bc017002a173400582db0d22217200bc0150b9a002c00b82db0d1e217200bc0150b9a00bc00e80190a5e164c12b8561070e0e1409881d902c628541464015802a0064017801d049d005600f8851003200740178017002a009c17a82f0804f006405c88ed0c8e165c00e80270cce17741ff8308804f00644d180b90b2e007410e8349069e2f4401682ed0325007e01b80170066217401386870f96165c00a801f067600ec429401f8e3e00bc00e801900160a8c40781a7123208b40dd801f036100ee00580170066217401386870f9e1df42cb864509a6287c53581ef0c2a00ec49c8475185a276420982210cbe18441e682a8807700bc00b803310ba287c2698037004e165c00e801900160a8c4078847123208b419381b0806f005c2cb8019091a19e2013c493002a005c019885d150200bc2588817045a002c54f85230b2e006449c8afb156a11d410580a30151005e00b8015004d005e00b88510016006457d87170475005e0058015005e007401b885d00ee22344478817111213a41168016806f002c26d8015005e007417c8a1f00a5005601b852f002900de005801904c60c04244802f003a00542c980af16920a8c04b82fd052e04bc1c288c900f60394146808f0e95005600a800b0032098c017801d00c600dc2c38388806f252400c40158032098c180800b0f560054323838f19e21824276853906d200fc204402f803208fc017848900b6113a017c019047e00bc179829502f219d2017c01908c608fc429802f10a202e40cd86750c8e2bec362853901062572017c16d0016134c659401d91f20072013c00b04a5007648f80190b362bec00e885d0b360064092800b0cf212246c9802f00ca009c01b402f8032049400e885d0b3619e42448d9308ea07940178bd7177e364c00c8125001608b401d81830d36259c1ac884080771c7c4b2808d02d631dc2ca88ed072602e45348850805f00642cd86790912364c0058cb2804f0064092801d10ba002c42882db00ce00bc0b587cf0efa1f2c4b28d930b3608b401d842f0db2147c2c08393004e119201dc00b0032049400e885d10a20b6c03387cf0efa364c2cd820b023a2722017c00b10ba214416d80670f9e1df43e58d9303ca00bc01bc851101a090440b88130fae12c431a402f8e3e3044013c0271a8621c2013c22d12ca0b6c42884b100de007c41e87e11392022c2a6401f92ca10bc4a586d90a461faa00ec00b018600641388301024a166c62d867908ea0914428800b111a205c44488710fca08b42918073156a02a200cc84d0006217417c8839109a000c08f40179366148c02887808023001402b400b86be01644d78017003234140058cc1002201fc428853714ea31ec30a835f006d005e00c8a8b0a7a0b0c00b85c906d6299400c8a8b058614f400b85c906d608fc0274017951608fc00c801708a6113406b8246802f0e041c2801714e600742278a8b047e302c00580110c2a19f433c8b4f0132168c31b84230a3a376200ec00b002218542448dd8802f00442da8019001618544c78017091200ea00cc9af002200bc03e8a8b047e00642db85b505920774466801f07020e1400e89630c2605a406f88eb0c621944326844f030a19ec1978468803f114c22680df048d0066017801100fa2a2c00c801f08a60e04013801c803f00bc008807d00322a2c11f8c0b091a007c0d7801d0702113200fc53d012a172200cc02f002201f429e89af0016006402180df00be036c164804b0d2a00f40da85bf00aa0e14225801f00da00b40438c6a811b2dec13b86f11079021e07c894880db103c201851480ab00bc008807d1516) (ReplayFast.packedGroup 5 0x4d4003800b104a03b405a87b5124d006e42e8003000e002c4128d3d00d5005e42e80030022002c412867915f606ac41d80910fbd005626b800b1551004e0038d308023001c429400980662174001884d002a001e008800b104a122400382630cf2004c54984cd017a06e2003c007002e006c02b800b104a12240048c37164e143c0f2801d0eb600044074009800e005c00d8489001600245c98125164e09f40e0801d80ae002c6ad8685104a20f440987e1012600043d2808913d9006e24480570d0a10dc59a8024802f015c3428489000e005c59a84371ab1005e003800b002e0024593801b024a122428281c2802f001c0058b27002e006e5cc8850802f1224005844f0f56020403489dc800f002c4128021101e006c41c801d0fee216c23184570016209402b82d7063a04d411a8b2b0e721c7c25d8d550d4a2e642c9852f002e214400382608037006c41c84890016209402b885b003e1fec3f88001018d007e005882500ae20e4011880e8037002c4128839063a007c43c801b03bd007e244800b104a08d4231813500ae20e416b831d003e1fec00d875b1956201200fc489001620944e98235003a118c09a805710720b5c59583ef132a21d42c9852f13ee07c426d401d9072216c00e81c10016209402b831d05ae007c428875d0ff6057c439401f801612242278d730f55007641c800b104a0a1402684630269002602b8685001230f200dc013090a0704298801d13a6318c00d81e903e2164c144401d8016335a009c91704c6004a00ac00b104a25dc231842080271204227823b029225da005c013109e007400a800b043226aa00ec853003a015c0048003003e213414e8b6c803f007c00e824b00160044244802702ce113a013c01500ae007400889490b0e004c0058851004e21d4401842f0052287416d821b112500a600a8013004e1e1c008894900161674077402790a2005402b801d002225242c384890026002c013842f10ee1fec6ea818b15da21cc2ce802910f1009e00a801d002225242c3822d0016009c50e86cd0f26216457687f6804f214400e80111292161c11680130016167426d87f715c21adc26f852910ed007e00e805700060374004401d803e0074407805700060bec426401f804e007440784c700260054005823f12b20bcc14a8937184a343c5f98cd506320d5c16480f5003d009e005801304a5007e04d8126803b00540058b90803300cc02c401788c61faa009c0150016004c00e8cc7002e002c00c8015003a009c0198013019a007c2408d8d099a318450a823b00c22632013c0170016006400a80271b06007400f80130066217416d8a1d0c42))) (q (q (ReplayFast.packedGroup 4 0xc00588250012005c408883b00020c7439b88db1572364c24380c6802f005c092800b006621741138024802f002c019885d0012004400c8013008e30dc0f28025132a01145f34013800e00240058cb68013005c00482990026007448b8020803b288c004400f800e364a004c017001e00740048007001635f200ec00f00160c2a007c01f003a1f7441c8287001d007600f801d002e01d4573801a801f20e400b801f003a01d442887dd0046006c0058825063610a40088033046a001c0078857004e1ce4014822306ce201a014cc5d0fed009e38f86d90a422472011c01d1099006e42e801b0006207a010c01100ea008200ec311003a008a012c00700160a2c412401d8016007c00b8007122e2bec14c8009164e168c1148039003a2142011c00b104a2174003801f0515008642884d311ad007e0058825002e00441018afc802f004c4e5801700260084012859b0066136c5738023003d009630a803309b614dc1998c80804712045128a1513220e7c45e40218016029a00fc013010a2144008817b1099004e009884e802f004c42780170b26166c0b6800b10ba001c4e58135003e00840118085029d008e2c9800b0c71008600588250f961c7c45a8269010a136a00fc00b002221442698a96802f23e44718135002d007642e80110962) (ReplayFast.packedGroup 3 0x54429805715920bec244867d0fba30dc407832504fa00045e9400580162094549800f000a001c00c80110ad201d42cf800d1b7a006a002c007003200442b4807510a200240058c37002e2094002885d15ce1a3c26d85cd10b615a44268429060605dc0d682d11ade2dac3d44007802215a400b8009000e061c2d183970545001e5aa8839000e00240058825003200442b4807501b22142008c857002620e4004880f001620940088019164e1ebc265884c803320e400c8009001630dc41282d104fe007c4838250803f002c412870f117209a200ec0010eb50066004880e802f002c4128009000e1084003803310ba)) (q (ReplayFast.packedGroup 2 0x15c01980a510b621444d2800715be215a003c00b104a001c000884d0006015c002891f0841001e0028001109a000c1f840018002213c0038481126e0012003c00b104a203c0038001109e001448b829d1775001e000884f09020014005882500ae2dcc5648c37101e1f74192828300390006002800b104a) (ReplayFast.packedGroup 0 0xa0004426800310ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825502 : (runProg 6 (evenMask 217) (s1825502,get4 s1825502 0) p1825502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h36 h58 h59 h60 h61 h63 h64 h91 h100 h105 h110 h122 h123 h125 h128 h191
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u27 := (R (R (R Z4065 u36 36) u91 91) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have good : Claims4 f s1825502 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4041,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1155 71),(R u71 Z1993 71),Z2793⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z4134,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u27 Z1377 27),(R u124 Z2252 124),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨(R u71 Z729 71),Z1516,(R Z2434 u127 127),Z3509⟩,⟨(R (R Z948 u67 67) u91 91),Z1724,(R Z2644 u123 123),Z3775⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4061,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1204,(R (R Z2059 u72 72) u100 100),(R u63 Z2817 63)⟩,⟨⟨Z576,Z4158,Z576,Z576⟩,(R u124 Z1421 124),(R Z2302 u61 61),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨Z781,(R u63 Z1543 63),(R u57 Z2490 57),Z3577⟩,⟨Z1019,Z1789,(R u124 Z2691 124),Z3817⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4094,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u121 Z1251 121),(R Z2138 u58 58),(R Z2857 u127 127)⟩,⟨Z633,Z1468,Z2343,Z3341⟩,⟨Z845,(R Z1610 u64 64),Z2537,Z3641⟩,⟨(R u6 Z1071 6),Z1890,Z2745,Z3866⟩⟩,⟨⟨⟨Z463,Z4114,Z463,Z463⟩,Z1306,(R Z2194 u59 59),(R Z2907 u128 128)⟩,⟨(R Z682 u110 110),Z1491,(R u63 Z2396 63),Z3417⟩,⟨Z889,(R u1 Z1644 1),(R Z2589 u122 122),Z3719⟩,⟨(R u7 Z1118 7),(R u70 Z1938 70),Z2768,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4046,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1168,(R u71 Z2000 71),Z2800⟩,⟨⟨Z528,Z4140,Z528,Z528⟩,(R u27 Z1383 27),(R u124 Z2261 124),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z739,Z1520,(R Z2458 u64 64),Z3522⟩,⟨Z952,(R (R Z1741 u66 66) u100 100),Z2648,Z3782⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4080,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1213 u72 72),(R u57 Z2070 57),(R u63 Z2824 63)⟩,⟨(R Z601 u5 5),Z1431,(R (R Z2326 u110 110) u125 125),Z3319⟩,⟨(R Z791 u72 72),(R u63 Z1550 63),(R u57 Z2499 57),Z3591⟩,⟨Z1034,(R (R Z1797 u67 67) u100 100),Z2707,Z3827⟩⟩,⟨⟨⟨Z431,Z4098,Z431,Z431⟩,(R Z1263 u91 91),(R Z2143 u58 58),(R Z2881 u64 64)⟩,⟨(R u6 Z642 6),(R Z1478 u125 125),Z2351,Z3373⟩,⟨Z856,Z1618,(R Z2562 u58 58),Z3663⟩,⟨(R u6 Z1077 6),(R Z1901 u69 69),(R Z2751 u125 125),Z3875⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4118,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1319 u122 122),Z2203,(R Z2911 u128 128)⟩,⟨(R u7 Z697 7),Z1497,Z2404,Z3437⟩,⟨(R Z896 u66 66),(R u65 Z1670 65),Z2594,Z3735⟩,⟨(R u7 Z1126 7),(R u70 Z1950 70),Z2780,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4052,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R Z1187 u8 8),Z2005,Z2804⟩,⟨⟨Z551,Z4145,Z551,Z551⟩,Z1392,(R Z2271 u100 100),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z758,Z1526,Z2479,Z3564⟩,⟨Z988,(R (R Z1745 u66 66) u100 100),Z2674,Z3787⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4084,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1225 57),(R u57 Z2078 57),Z2836⟩,⟨Z613,(R Z1453 u61 61),Z2332,Z3325⟩,⟨(R u65 Z824 65),Z1563,(R u121 Z2519 121),Z3602⟩,⟨Z1041,Z1869,(R Z2722 u61 61),Z3833⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z4104 u36 36) u100 100),(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1292 u58 58),(R (R Z2167 u105 105) u122 122),Z2889⟩,⟨(R u6 Z651 6),Z1482,Z2384,Z3380⟩,⟨(R Z866 u2 2),Z1625,Z2570,Z3690⟩,⟨(R u70 Z1093 70),(R u6 Z1915 6),Z2755,Z3879⟩⟩,⟨⟨⟨(R u27 Z480 27),Z4124,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1334 27),(R (R Z2220 u105 105) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u7 Z704 7),Z1505,Z2413,Z3445⟩,⟨(R u27 Z907 27),(R u65 Z1682 65),(R Z2615 u59 59),Z3749⟩,⟨(R u71 Z1139 71),(R u7 Z1967 7),Z2784,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4056,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1194,(R (R Z2034 u8 8) u36 36),(R u63 Z2808 63)⟩,⟨⟨Z565,Z4151,Z565,Z565⟩,(R u124 Z1416 124),Z2283,(R u63 Z3231 63)⟩,⟨Z768,Z1534,(R (R Z2485 u110 110) u128 128),Z3570⟩,⟨Z1002,(R (R Z1769 u3 3) u36 36),Z2680,Z3803⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4090 u36 36) u100 100),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 (R u27 Z1232 27) 57),Z2117,Z2845⟩,⟨Z622,Z1460,Z2339,Z3333⟩,⟨(R u65 Z832 65),(R (R Z1586 u91 91) u127 127),(R u121 Z2528 121),Z3616⟩,⟨(R Z1051 u69 69),Z1883,Z2733,Z3840⟩⟩,⟨⟨⟨Z454,(R (R Z4108 u36 36) u100 100),Z454,Z454⟩,Z1296,Z2183,Z2898⟩,⟨(R u70 Z667 70),Z1486,Z2389,Z3386⟩,⟨Z880,(R Z1637 u128 128),Z2580,Z3712⟩,⟨(R u70 Z1100 70),(R u6 Z1923 6),Z2762,Z4018⟩⟩,⟨⟨⟨Z504,Z4128,Z504,Z504⟩,(R (R u27 Z1347 27) u59 59),Z2227,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R u71 Z721 71),Z1511,(R Z2429 u127 127),Z3495⟩,⟨Z925,Z1698,Z2623,Z3759⟩,⟨(R u71 Z1148 71),(R u7 Z1977 7),Z2788,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4042,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1156 71),(R u71 Z1994 71),Z2794⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z4135,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u27 Z1378 27),Z2253,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R u71 Z730 71),Z1517,Z2435,Z3515⟩,⟨(R (R Z949 u67 67) u91 91),Z1725,(R Z2645 u123 123),Z3776⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4077,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1207,(R (R Z2060 u72 72) u100 100),(R u63 Z2820 63)⟩,⟨⟨Z578,Z4160,Z578,Z578⟩,(R Z1422 u91 91),Z2317,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨Z784,(R u63 Z1544 63),(R u57 Z2493 57),Z3578⟩,⟨Z1022,(R (R Z1794 u67 67) u100 100),(R Z2696 u100 100),Z3823⟩⟩,⟨⟨⟨Z421,Z4095,Z421,Z421⟩,(R u121 Z1252 121),(R Z2140 u58 58),(R Z2858 u127 127)⟩,⟨(R u6 Z635 6),Z1471,Z2345,Z3351⟩,⟨Z847,(R Z1612 u64 64),Z2541,Z3642⟩,⟨(R u6 Z1073 6),Z1892,(R Z2747 u125 125),Z3868⟩⟩,⟨⟨⟨Z466,Z4115,Z466,Z466⟩,Z1307,(R Z2195 u59 59),Z2908⟩,⟨Z686,Z1492,(R u63 Z2398 63),Z3425⟩,⟨(R Z892 u66 66),(R u1 Z1647 1),(R Z2591 u122 122),Z3722⟩,⟨(R u7 Z1120 7),(R u70 Z1941 70),Z2770,Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4049,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1174,(R u71 Z2002 71),Z2801⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,Z1386,Z2262,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z749,Z1522,Z2466,Z3524⟩,⟨Z973,(R (R Z1742 u66 66) u100 100),Z2651,Z3783⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4081,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1216,(R u57 Z2072 57),Z2829⟩,⟨(R Z602 u5 5),Z1439,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3320⟩,⟨(R u1 Z798 1),(R u63 (R u27 Z1552 27) 63),(R u57 Z2502 57),Z3593⟩,⟨Z1035,Z1852,Z2712,Z3828⟩⟩,⟨⟨⟨Z434,Z4100,Z434,Z434⟩,Z1269,Z2158,(R Z2885 u64 64)⟩,⟨(R u6 Z647 6),(R Z1479 u125 125),Z2353,Z3375⟩,⟨Z858,Z1619,(R Z2563 u58 58),Z3666⟩,⟨(R u70 Z1086 70),(R Z1902 u69 69),(R Z2752 u125 125),Z3876⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4119,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1320 u122 122),Z2214,(R u57 Z2926 57)⟩,⟨(R u7 Z700 7),Z1499,Z2409,Z3439⟩,⟨Z898,(R u65 Z1673 65),Z2600,Z3737⟩,⟨(R u7 Z1127 7),(R Z1952 u110 110),Z2781,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4053,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1190,Z2011,Z2805⟩,⟨⟨Z553,Z4147,Z553,Z553⟩,Z1412,Z2276,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨(R Z760 u8 8),Z1528,(R (R Z2482 u110 110) u128 128),Z3566⟩,⟨Z996,Z1746,(R u124 Z2675 124),Z3789⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4085,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1226 57),(R u57 Z2080 57),Z2838⟩,⟨Z616,Z1456,Z2335,Z3327⟩,⟨(R u65 Z826 65),(R (R Z1582 u91 91) u127 127),(R u121 Z2522 121),Z3613⟩,⟨Z1043,(R Z1875 u5 5),Z2727,Z3835⟩⟩,⟨⟨⟨Z450,(R (R Z4105 u36 36) u100 100),Z450,Z450⟩,(R Z1293 u58 58),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2891⟩,⟨(R u6 Z653 6),Z1483,(R u63 Z2385 63),Z3382⟩,⟨(R Z868 u2 2),Z1630,Z2571,Z3707⟩,⟨(R u70 Z1095 70),(R u6 Z1918 6),Z2758,Z3881⟩⟩,⟨⟨⟨(R u27 Z484 27),Z4125,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R u27 Z1344 27) u59 59),(R (R Z2222 u105 105) u123 123),(R u121 Z2943 121)⟩,⟨(R u7 Z706 7),Z1508,Z2415,Z3446⟩,⟨(R u27 Z913 27),(R u65 Z1685 65),(R Z2616 u59 59),Z3756⟩,⟨(R u71 Z1142 71),(R u7 Z1968 7),Z2785,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4057,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1196,Z2040,(R u63 Z2811 63)⟩,⟨⟨Z566,Z4153,Z566,Z566⟩,(R u124 Z1417 124),Z2287,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z775,(R u27 Z1535 27),(R Z2486 u128 128),Z3572⟩,⟨Z1003,Z1783,(R u124 Z2682 124),Z3805⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4091,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1234 57),Z2121,(R Z2853 u127 127)⟩,⟨Z625,Z1462,Z2340,Z3335⟩,⟨(R u65 Z834 65),Z1587,(R u121 Z2529 121),Z3619⟩,⟨(R Z1053 u69 69),Z1884,Z2736,Z3841⟩⟩,⟨⟨⟨Z457,(R (R Z4109 u36 36) u100 100),Z457,Z457⟩,Z1297,Z2185,Z2901⟩,⟨(R u70 Z670 70),Z1487,(R u63 Z2390 63),Z3388⟩,⟨Z882,(R Z1638 u128 128),Z2583,Z3713⟩,⟨(R u70 Z1102 70),(R u6 Z1924 6),Z2764,Z4019⟩⟩,⟨⟨⟨Z507,Z4130,Z507,Z507⟩,(R (R u27 Z1348 27) u59 59),Z2230,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R u71 Z723 71),Z1512,(R Z2431 u127 127),Z3500⟩,⟨Z931,Z1701,Z2639,Z3760⟩,⟨(R u71 Z1150 71),(R u7 Z1978 7),Z2790,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4043,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1158,(R u71 Z1997 71),Z2796⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4136,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u27 Z1380 27),(R u124 Z2255 124),Z3158⟩,⟨(R u71 Z732 71),Z1518,Z2437,Z3517⟩,⟨(R (R Z950 u67 67) u91 91),Z1727,(R Z2646 u123 123),Z3778⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4078 u36 36) u100 100),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1210 u72 72),(R (R Z2063 u72 72) u100 100),(R u63 Z2821 63)⟩,⟨⟨Z579,Z4163,Z579,Z579⟩,Z1428,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3317⟩,⟨(R Z786 u72 72),(R u63 (R u27 Z1547 27) 63),(R u57 Z2496 57),Z3579⟩,⟨(R Z1027 u5 5),(R (R Z1795 u67 67) u100 100),Z2700,Z3824⟩⟩,⟨⟨⟨Z424,Z4096,Z424,Z424⟩,(R u121 Z1260 121),(R Z2141 u58 58),Z2859⟩,⟨(R u6 Z638 6),(R Z1476 u125 125),Z2346,Z3352⟩,⟨Z849,(R Z1613 u64 64),Z2547,Z3645⟩,⟨(R u6 Z1074 6),Z1895,(R Z2748 u125 125),Z3873⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4116,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1317 u122 122),(R Z2196 u59 59),(R Z2909 u128 128)⟩,⟨(R u7 Z694 7),Z1494,(R u63 Z2399 63),Z3428⟩,⟨(R Z894 u66 66),(R u1 Z1653 1),(R Z2592 u122 122),Z3724⟩,⟨(R u7 Z1122 7),(R u70 Z1944 70),Z2771,Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4050,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,Z1178,(R u71 Z2003 71),Z2802⟩,⟨⟨Z540,Z4142,Z540,Z540⟩,Z1387,(R u124 Z2265 124),(R (R Z3184 u58 58) u64 64)⟩,⟨Z751,Z1523,Z2468,Z3545⟩,⟨Z979,(R (R Z1743 u66 66) u100 100),Z2654,Z3784⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4082,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 (R u27 Z1220 27) 57),(R u57 Z2074 57),Z2833⟩,⟨Z610,(R Z1450 u61 61),(R (R Z2328 u105 105) u125 125),Z3321⟩,⟨(R u1 Z804 1),(R u63 (R u27 Z1553 27) 63),(R u57 Z2503 57),Z3596⟩,⟨Z1037,Z1860,Z2713,Z3829⟩⟩,⟨⟨⟨Z437,(R (R Z4102 u36 36) u100 100),Z437,Z437⟩,Z1274,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2886⟩,⟨(R u6 Z648 6),(R Z1480 u125 125),Z2382,Z3376⟩,⟨Z860,Z1621,(R Z2565 u58 58),Z3670⟩,⟨(R u70 Z1089 70),Z1905,Z2753,Z3877⟩⟩,⟨⟨⟨Z474,Z4121,Z474,Z474⟩,(R Z1321 u122 122),(R (R Z2217 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨(R u7 Z701 7),Z1500,Z2410,Z3441⟩,⟨(R u27 Z900 27),(R u65 Z1676 65),Z2601,Z3739⟩,⟨(R u7 Z1129 7),(R u7 Z1962 7),Z2782,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4054,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1191,Z2019,Z2806⟩,⟨⟨Z556,Z4148,Z556,Z556⟩,(R u124 Z1414 124),Z2278,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R Z761 u8 8),Z1532,(R Z2483 u110 110),Z3568⟩,⟨Z1000,Z1760,Z2677,Z3792⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4086,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u27 Z1229 27) 57),(R u57 Z2081 57),Z2839⟩,⟨Z618,Z1457,Z2336,Z3328⟩,⟨(R u65 Z828 65),(R (R Z1583 u91 91) u127 127),(R u121 Z2523 121),Z3614⟩,⟨Z1045,Z1880,Z2729,Z3837⟩⟩,⟨⟨⟨Z451,(R (R Z4106 u36 36) u100 100),Z451,Z451⟩,(R Z1294 u58 58),(R (R Z2169 u110 110) u122 122),Z2895⟩,⟨(R u70 Z661 70),Z1484,Z2386,Z3384⟩,⟨Z873,(R Z1635 u128 128),Z2573,Z3708⟩,⟨(R u70 Z1097 70),(R u6 Z1920 6),Z2760,Z4015⟩⟩,⟨⟨⟨(R u27 Z490 27),Z4126,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R u27 Z1345 27) u59 59),Z2223,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 Z714 71),Z1509,Z2419,Z3469⟩,⟨(R u27 Z916 27),(R Z1687 u105 105),(R Z2618 u59 59),Z3757⟩,⟨(R u71 Z1144 71),(R u7 Z1974 7),Z2786,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4058,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1198,Z2045,(R u63 Z2814 63)⟩,⟨⟨Z568,Z4154,Z568,Z568⟩,(R u124 Z1419 124),(R Z2297 u61 61),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z777,(R u63 Z1538 63),(R (R Z2487 u110 110) u128 128),Z3574⟩,⟨Z1004,Z1784,(R u124 Z2684 124),Z3806⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4092,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1235 57),Z2126,(R Z2854 u127 127)⟩,⟨(R Z627 u69 69),Z1465,Z2341,Z3337⟩,⟨(R u65 Z837 65),Z1589,(R u121 Z2531 121),Z3620⟩,⟨(R u6 Z1063 6),Z1886,Z2739,Z3854⟩⟩,⟨⟨⟨Z459,(R (R Z4111 u36 36) u100 100),Z459,Z459⟩,Z1301,(R Z2191 u59 59),Z2904⟩,⟨(R u70 Z673 70),Z1488,(R u63 Z2392 63),Z3390⟩,⟨Z884,(R Z1639 u128 128),Z2586,Z3716⟩,⟨(R u70 Z1103 70),(R u6 Z1925 6),Z2766,(R (R Z4020 u36 36) u100 100)⟩⟩,⟨⟨⟨Z513,Z4132,Z513,Z513⟩,Z1375,Z2236,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u71 Z726 71),Z1513,(R Z2432 u127 127),Z3501⟩,⟨Z937,Z1710,(R Z2641 u123 123),Z3762⟩,⟨(R u71 Z1152 71),(R u71 Z1988 71),Z2791,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1163,(R u71 Z1999 71),Z2797⟩,⟨⟨Z527,Z4138,Z527,Z527⟩,(R u27 Z1381 27),(R u124 Z2259 124),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z735,Z1519,(R Z2456 u64 64),Z3519⟩,⟨Z951,Z1736,Z2647,Z3780⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4079,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1212 u72 72),(R u57 Z2067 57),(R u63 Z2823 63)⟩,⟨Z580,Z1430,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3318⟩,⟨(R Z787 u72 72),(R u63 Z1549 63),(R u57 Z2497 57),Z3589⟩,⟨Z1032,(R (R Z1796 u67 67) u100 100),Z2704,Z3826⟩⟩,⟨⟨⟨Z425,Z4097,Z425,Z425⟩,(R u121 Z1261 121),(R Z2142 u58 58),(R Z2880 u64 64)⟩,⟨(R u6 Z641 6),(R Z1477 u125 125),Z2348,Z3372⟩,⟨Z854,Z1614,Z2551,Z3651⟩,⟨(R u6 Z1076 6),(R Z1900 u69 69),(R Z2750 u125 125),Z3874⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4117,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1318 u122 122),Z2201,(R Z2910 u128 128)⟩,⟨(R u7 Z695 7),Z1496,(R u63 Z2401 63),Z3433⟩,⟨(R Z895 u66 66),(R u1 Z1656 1),(R Z2593 u122 122),Z3733⟩,⟨(R u7 Z1124 7),(R u70 Z1947 70),Z2776,Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R Z4051 u36 36) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1181,(R u71 Z2004 71),Z2803⟩,⟨⟨Z550,Z4143,Z550,Z550⟩,Z1389,(R u124 Z2268 124),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨Z755,Z1525,Z2470,Z3563⟩,⟨Z982,(R Z1744 u66 66),Z2660,Z3786⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4083,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1223 57),(R u57 Z2076 57),Z2835⟩,⟨Z612,(R Z1451 u61 61),Z2330,Z3323⟩,⟨(R u65 Z821 65),Z1562,(R u121 Z2516 121),Z3598⟩,⟨Z1039,Z1866,(R Z2721 u61 61),Z3830⟩⟩,⟨⟨⟨Z440,(R (R Z4103 u36 36) u100 100),Z440,Z440⟩,(R Z1291 u58 58),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2888⟩,⟨(R u6 Z650 6),Z1481,Z2383,Z3378⟩,⟨Z863,Z1624,(R Z2567 u58 58),Z3689⟩,⟨(R u70 Z1091 70),(R u6 Z1912 6),Z2754,Z3878⟩⟩,⟨⟨⟨(R u27 Z477 27),Z4123,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u27 Z1328 27),(R (R Z2219 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨(R u7 Z703 7),Z1502,Z2412,Z3443⟩,⟨Z905,(R u65 Z1679 65),Z2607,Z3746⟩,⟨(R u7 Z1130 7),(R u7 Z1965 7),Z2783,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4055,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1193,(R (R Z2033 u8 8) u36 36),Z2807⟩,⟨⟨Z559,Z4149,Z559,Z559⟩,Z1415,Z2280,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨Z766,Z1533,(R (R Z2484 u110 110) u128 128),Z3569⟩,⟨Z1001,(R (R Z1768 u3 3) u36 36),(R u124 Z2678 124),Z3801⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4088,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2083 57),Z2844⟩,⟨Z619,Z1459,Z2337,Z3331⟩,⟨(R u65 Z830 65),(R (R Z1585 u91 91) u127 127),(R u121 Z2525 121),Z3615⟩,⟨Z1048,Z1881,Z2730,Z3839⟩⟩,⟨⟨⟨Z453,(R (R Z4107 u36 36) u100 100),Z453,Z453⟩,(R Z1295 u58 58),Z2170,Z2897⟩,⟨(R u70 Z664 70),Z1485,(R u63 Z2388 63),Z3385⟩,⟨Z875,(R Z1636 u128 128),Z2579,Z3710⟩,⟨(R u70 Z1099 70),(R u6 Z1921 6),Z2761,Z4016⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4127,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R u27 Z1346 27) u59 59),Z2224,(R u124 Z3098 124)⟩,⟨(R u71 Z717 71),Z1510,Z2421,Z3489⟩,⟨(R Z921 u3 3),Z1693,(R Z2619 u59 59),Z3758⟩,⟨(R u71 Z1146 71),(R u7 Z1976 7),Z2787,(R (R Z4036 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4059,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1202,Z2051,(R u63 Z2815 63)⟩,⟨⟨Z569,Z4156,Z569,Z569⟩,(R u124 Z1420 124),(R Z2299 u61 61),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z778,(R u63 (R u27 Z1541 27) 63),Z2488,Z3575⟩,⟨Z1013,Z1786,(R u124 Z2688 124),Z3816⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4093,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1249 121),Z2135,(R Z2856 u127 127)⟩,⟨(R Z628 u69 69),Z1466,Z2342,Z3339⟩,⟨Z840,(R Z1609 u64 64),(R u121 Z2532 121),Z3632⟩,⟨(R u6 Z1067 6),Z1889,Z2742,Z3861⟩⟩,⟨⟨⟨Z460,Z4113,Z460,Z460⟩,Z1303,(R Z2193 u59 59),(R Z2906 u128 128)⟩,⟨(R u70 Z676 70),Z1490,(R u63 Z2394 63),Z3415⟩,⟨Z886,Z1640,(R Z2588 u122 122),Z3718⟩,⟨Z1105,(R u70 Z1935 70),Z2767,Z4021⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),Z4133,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u27 Z1376 27),Z2250,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u71 Z727 71),Z1514,(R Z2433 u127 127),Z3505⟩,⟨(R (R Z945 u67 67) u91 91),(R (R Z1716 u2 2) u36 36),(R Z2642 u123 123),Z3763⟩,⟨(R u71 Z1153 71),(R u71 Z1991 71),Z2792,Z4040⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825502 ok1825502)
