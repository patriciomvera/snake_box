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
private def s1825502 : Store4 := (node (node (node (node (node (lf 286739) (lf 3154468903) (lf 15906480325) (lf 139104127590573)) (node (lf 118208171548823) (lf 103916265447573) (lf 118761685827734) (lf 16980476092)) (node (lf 14966841503) (lf 68723839311917) (lf 1008928926440472734) (lf 105563317338136)) (node (lf 10847144907794660253730) (lf 13356277955) (lf 131407143297191) (lf 1966192))) (node (node (lf 647215) (lf 35737416622121) (lf 16040845519) (lf 132507192090799)) (node (lf 7969822186296669536392) (lf 4362543129) (lf 1008925627905638552) (lf 3326221)) (node (lf 864779649745649816) (lf 139101174472885) (lf 1013431976446263456) (lf 117659019165736)) (node (lf 101716705222821) (lf 116561924366530) (lf 16175145189) (lf 138552827412566))) (node (node (lf 10403111059) (lf 132504104607913) (lf 5704933443) (lf 132507192107217)) (node (lf 120409073901723) (lf 33539064487979) (lf 53332555816989) (lf 3309861)) (node (lf 12013854883) (lf 516155) (lf 15772475619) (lf 126455917625396)) (node (lf 129204227498147) (lf 126457663250626) (lf 129207851638955) (lf 131956831289446))) (node (node (lf 99516339658901) (lf 12148170899) (lf 119311307415701) (lf 6577340466)) (node (lf 12684894365) (lf 855787295844221082) (lf 53332690001999) (lf 3162443)) (node (lf 125906229436579) (lf 106115691323553) (lf 130307766132901) (lf 116561118134336)) (node (lf 7315365933) (lf 981897982156300482) (lf 110016382146554406048989228) (lf 7315365933)))) (node (node (node (lf 1597603) (lf 11879702699) (lf 5302214727) (lf 9298240007368015970476)) (node (lf 117658348617879) (lf 828761849185206420) (lf 48934106603545) (lf 3162371)) (node (lf 53330676293663) (lf 95507501207548606221221916) (lf 436900847076180000) (lf 119856968712216)) (node (lf 127005338427555) (lf 15235342531) (lf 1071984270166769830) (lf 123159530176596))) (node (node (lf 1695919) (lf 62126769446957) (lf 62128917192781) (lf 131407411994799)) (node (lf 50031738724379) (lf 31339638497305) (lf 50033349713947) (lf 3293455)) (node (lf 1335331) (lf 139100905971869) (lf 7181475939) (lf 126455112319016)) (node (lf 8560118009301034123428) (lf 125358554316997) (lf 1925227) (lf 131956025983066))) (node (node (lf 1220629) (lf 1080969475564863656) (lf 5839151123) (lf 132507057856721)) (node (lf 1286173) (lf 270248416591036442) (lf 53332555767885) (lf 3162411)) (node (lf 29139809902627) (lf 105565935583406) (lf 15772442787) (lf 105565599039546)) (node (lf 129205167055019) (lf 58829979623499) (lf 1062978719843958954) (lf 138554572243056))) (node (node (lf 810733705035423890) (lf 1482805) (lf 14295793812) (lf 1900760)) (node (lf 2214846487) (lf 1548349) (lf 6376087639) (lf 3277149)) (node (lf 125906229502117) (lf 7121298999747529801888) (lf 1062977070778040484) (lf 125357211287616)) (node (lf 15906218155) (lf 5167996997) (lf 132507057873069) (lf 15906218155)))) (node (node (node (lf 1376393) (lf 11745452199) (lf 14027448519) (lf 62129856929895)) (node (lf 3246879176145877762056) (lf 34088618967062) (lf 14564384981) (lf 3227907)) (node (lf 10625612834976808796184) (lf 139101174472891) (lf 123710025179345) (lf 128653061865496)) (node (lf 126455515504802) (lf 46734412128323) (lf 57731273498665) (lf 131955623329876))) (node (node (lf 1812111379) (lf 106114751783085) (lf 132506252353743) (lf 1080995317645164718)) (node (lf 10404368998033204142098) (lf 101716973658265) (lf 14899962058) (lf 3293461)) (node (lf 3422871587) (lf 9298023808193998979228) (lf 6913024067) (lf 102266661453876)) (node (lf 8560118009301034107016) (lf 56630687948871) (lf 131407546245347) (lf 128657893703776))) (node (node (lf 46732801155093) (lf 3557187619) (lf 51132995624981) (lf 1085498367919587504)) (node (lf 6241361947) (lf 103916399648939) (lf 68725987057693) (lf 3211569)) (node (lf 29140078370853) (lf 1581121) (lf 59930162520101) (lf 119859250413626)) (node (lf 1053944578930204834) (lf 120410416455883) (lf 68727060930667) (lf 1053944578930204834))) (node (node (lf 954862087519273109) (lf 252230719546621972) (lf 423386749323591750) (lf 15571026104)) (node (lf 10805829783) (lf 33539064504365) (lf 123710025195679) (lf 3342701)) (node (lf 1026919682631049378) (lf 869299194036617376) (lf 1892455) (lf 138551351017536)) (node (lf 12684992677) (lf 6241755205) (lf 139104127639757) (lf 12684992677)))) (node (node (node (lf 1679533) (lf 16040452263) (lf 14966972619) (lf 7449960551)) (node (lf 119309428007061) (lf 4362543157) (lf 15101272277) (lf 3195149)) (node (lf 106113677893785) (lf 139100906021037) (lf 123709958062288) (lf 102265856147496)) (node (lf 3837174995301750308872) (lf 117111747289283) (lf 15638257893) (lf 125358687682646))) (node (node (lf 5570256915) (lf 132504104607919) (lf 131956429430990) (lf 508967238281003088)) (node (lf 120407060603027) (lf 12953526425) (lf 122060489179290) (lf 3277083)) (node (lf 11476967587) (lf 4362592287) (lf 15504023779) (lf 117659824472116)) (node (lf 10994736874783114616866) (lf 127007486173379) (lf 130307900334251) (lf 128658162139236))) (node (node (lf 117108257235091) (lf 417811) (lf 414379549934633028) (lf 1085497268139327664)) (node (lf 10805813403) (lf 105015911276699) (lf 1826911) (lf 3342661)) (node (lf 10773132750418941878306) (lf 292766964886405152) (lf 486445941139210276) (lf 128655343566906)) (node (lf 3288703013) (lf 120410416439491) (lf 68727060930661) (lf 3288703013))) (node (node (lf 5838659603) (lf 101716973740197) (lf 122610110881943) (lf 8389492828)) (node (lf 12819095707) (lf 68723570860061) (lf 122610245099679) (lf 3219847)) (node (lf 56627600613411) (lf 5033746499) (lf 495453140528185382) (lf 1835104)) (node (lf 1433647) (lf 13758980293) (lf 132507057823917) (lf 1433647))))) (node (node (node (node (lf 141841429446674) (lf 4228243499) (lf 1062963875027697860) (lf 9298240007368016167116)) (node (lf 118208171532435) (lf 101716973625493) (lf 122060220711062) (lf 2072764)) (node (lf 8191210140627843104918) (lf 68723839311901) (lf 1004422578034032798) (lf 1245208)) (node (lf 96218610196643) (lf 13624713411) (lf 1071984270166999238) (lf 2064508))) (node (node (lf 148439304618014) (lf 62125695688745) (lf 8781650092566125297862) (lf 132507192058063)) (node (lf 7969822190145161576584) (lf 3825541145) (lf 1794139) (lf 3162383)) (node (lf 1008894837821505688) (lf 139101174472877) (lf 123709555343520) (lf 119858042454056)) (node (lf 128104447385737) (lf 125358017388738) (lf 15638241449) (lf 123159932829786))) (node (node (lf 12013723795) (lf 864788446912544936) (lf 5704933395) (lf 132507192107185)) (node (lf 120409073868947) (lf 33539064487963) (lf 68725718605909) (lf 3162407)) (node (lf 15235113123) (lf 4228341791) (lf 15504007363) (lf 128654940913716)) (node (lf 129205167038635) (lf 126458200121538) (lf 1071986469458690250) (lf 138553901154406))) (node (node (lf 117108525703317) (lf 12550824099) (lf 14497259716) (lf 1859763)) (node (lf 12684861589) (lf 855787295844155546) (lf 6510338135) (lf 3244363)) (node (lf 99517413531813) (lf 106115557171377) (lf 128108474179749) (lf 117660629778496)) (node (lf 11879686315) (lf 1053955576194228418) (lf 132507057873125) (lf 11879686315)))) (node (node (node (lf 13020446866) (lf 11879702695) (lf 7449731143) (lf 9298226494919463764140)) (node (lf 117658348609682) (lf 846776247694688404) (lf 53332287348761) (lf 3187075)) (node (lf 53328528777241) (lf 106115557187765) (lf 436900847076114464) (lf 123155503644696)) (node (lf 95668787273890) (lf 15235375299) (lf 1071983720075411622) (lf 125358553464916))) (node (node (lf 13825851550) (lf 62126769446953) (lf 1513262256791076940) (lf 1080995317913796814)) (node (lf 50031738740763) (lf 35737953443865) (lf 423388948615282762) (lf 3178773)) (node (lf 2617548835) (lf 7084401006900703232156) (lf 6778806339) (lf 128654135607336)) (node (lf 8560081976655523119240) (lf 1630279) (lf 59930565173291) (lf 138553095848026))) (node (node (lf 46730922074131) (lf 1466419) (lf 6107586627) (lf 132507057856689)) (node (lf 2214830107) (lf 279255615845777434) (lf 68725987057749) (lf 3244331)) (node (lf 55528088969251) (lf 105565935583390) (lf 8634112179769926238370) (lf 1523770)) (node (lf 129205167022243) (lf 58829979607107) (lf 1071985919098699946) (lf 129205167022243))) (node (node (lf 954848893111279762) (lf 33538661834773) (lf 118761551593620) (lf 1900728)) (node (lf 2080595991) (lf 35738222026805) (lf 6376054863) (lf 3342685)) (node (lf 810742502202319010) (lf 869299194305118384) (lf 1044961022799544484) (lf 126456722931776)) (node (lf 11879686309) (lf 7315497035) (lf 139104127639781) (lf 11879686309)))) (node (node (node (lf 147339658756124) (lf 12819226795) (lf 14966989007) (lf 7584211051)) (node (lf 101715094462613) (lf 30789681332246) (lf 119311441764505) (lf 3326211)) (node (lf 88521357631641) (lf 103916399665325) (lf 123710025179297) (lf 131951596797976)) (node (lf 1384489) (lf 55531042021443) (lf 62129454243881) (lf 138552693194836))) (node (node (lf 3422724115) (lf 132503030849709) (lf 132506252353741) (lf 1076488969238724782)) (node (lf 102815008792731) (lf 12416622761) (lf 14899962010) (lf 3211543)) (node (lf 6644097059) (lf 1564735) (lf 6913024035) (lf 105565196386356)) (node (lf 1400875) (lf 1468220762757849154) (lf 131407546245323) (lf 131956428636256))) (node (node (lf 46732801187861) (lf 3557187603) (lf 46734814781461) (lf 8892402629997261095088)) (node (lf 4093878293) (lf 103916399648923) (lf 68725718556749) (lf 3309885)) (node (lf 55528357437477) (lf 292768064666533936) (lf 486445941139456068) (lf 123157785346106)) (node (lf 3288703019) (lf 120410282221763) (lf 68726792478821) (lf 3288703019))) (node (node (lf 1237015) (lf 270245118056103956) (lf 423386749323591702) (lf 15571026104)) (node (lf 12819112095) (lf 33539064504349) (lf 123710025162959) (lf 3285391)) (node (lf 1026919682631073957) (lf 869298094524989600) (lf 495453140528414790) (lf 1736788)) (node (lf 15906218149) (lf 7315497029) (lf 139104127639725) (lf 15906218149)))) (node (node (node (lf 13691617436) (lf 16040583343) (lf 16040714443) (lf 7449927759)) (node (lf 6789122479188201341064) (lf 3825639465) (lf 123709622493337) (lf 3244301)) (node (lf 123705863938201) (lf 139100906021021) (lf 1013431976446263456) (lf 105564391079976)) (node (lf 101716168335525) (lf 125907840311491) (lf 128108608659625) (lf 126458199326806))) (node (node (lf 10134659219) (lf 106114751766697) (lf 131956429430988) (lf 508967238281003056)) (node (lf 120409073885339) (lf 12416524441) (lf 53332555817045) (lf 3178785)) (node (lf 12013838499) (lf 532543) (lf 15772459235) (lf 119858847760436)) (node (lf 102816082665643) (lf 127008023044291) (lf 130307900137643) (lf 131956697071716))) (node (node (lf 99516339626131) (lf 3959840803) (lf 414379549934632980) (lf 811091)) (node (lf 10537361557) (lf 105015911211163) (lf 53332690034775) (lf 3162439)) (node (lf 10773348923201055662114) (lf 106115691421881) (lf 128108474425541) (lf 131953878499386)) (node (lf 7315267629) (lf 129206509461699) (lf 68727060930637) (lf 7315267629))) (node (node (lf 5838725143) (lf 101716973740181) (lf 122609976533143) (lf 8389492796)) (node (lf 14966579355) (lf 35738221977645) (lf 1008928926708973774) (lf 92369177608216)) (node (lf 6912548903) (lf 5570617411) (lf 495452590436827174) (lf 1867876)) (node (lf 3288719403) (lf 15906480331) (lf 139104396091597) (lf 3288719403))))) (node (node (node (node (lf 1335443) (lf 7449468971) (lf 1695823) (lf 9298240007368016167084)) (node (lf 86871620378770) (lf 846777897163571364) (lf 1777753) (lf 16980476092)) (node (lf 1318945) (lf 68723570810925) (lf 1843297) (lf 116558433779736)) (node (lf 127004935774371) (lf 15235326147) (lf 1071984270166999206) (lf 117661971955796))) (node (node (lf 1433759) (lf 35737416605737) (lf 1712209) (lf 132507192058031)) (node (lf 7969822190145161560200) (lf 35737953542185) (lf 52233044189211) (lf 3211535)) (node (lf 1008911880453079196) (lf 139101174472861) (lf 1859683) (lf 123156577386536)) (node (lf 128104984289417) (lf 125358554259650) (lf 16175145129) (lf 125358956118106))) (node (node (lf 12013756563) (lf 1080961229026328744) (lf 6107619411) (lf 132507192074449)) (node (lf 837756402579759250) (lf 279256166205636650) (lf 68725718605901) (lf 3211559)) (node (lf 8338730055520019054755) (lf 106115691405487) (lf 15504007331) (lf 131953475846196)) (node (lf 102816082649251) (lf 126458200178887) (lf 1071986469458690218) (lf 131957099724906))) (node (node (lf 117110136316053) (lf 12550824083) (lf 14497259668) (lf 1851570)) (node (lf 846764701413228692) (lf 846779546229620890) (lf 6510338127) (lf 3211601)) (node (lf 125905692598437) (lf 106115557171361) (lf 130307497435301) (lf 119859653066816)) (node (lf 11611234469) (lf 1053962173398221003) (lf 139104396091627) (lf 11611234469)))) (node (node (node (lf 17717067785) (lf 12819243183) (lf 7449862223) (lf 9298240007367613317292)) (node (lf 18143619768341) (lf 846777897163456660) (lf 53332287332377) (lf 3195139)) (node (lf 53330676293661) (lf 106115557187757) (lf 436900846807679008) (lf 125354526933016)) (node (lf 126455112851618) (lf 1017924579749298371) (lf 1908841) (lf 126458065109076))) (node (node (lf 1204243) (lf 11215908654132681343016) (lf 1513271052884099148) (lf 1080995317913796782)) (node (lf 50031738707987) (lf 106115288703145) (lf 423388948615282714) (lf 3227925)) (node (lf 2885984291) (lf 9298023808194401632412) (lf 6778806307) (lf 131952670539816)) (node (lf 8560118005452542083208) (lf 47834057990211) (lf 495455339820105802) (lf 125359358771296))) (node (node (lf 46732801122323) (lf 434227) (lf 6107586579) (lf 132507057660081)) (node (lf 1946378261) (lf 105016045559979) (lf 53332555767837) (lf 3260715)) (node (lf 29140078338083) (lf 105565935485086) (lf 1876069) (lf 116560715481146)) (node (lf 837765199746654370) (lf 12175256455500821782594) (lf 1941613) (lf 837765199746654370))) (node (node (lf 954862087250813074) (lf 270246767524986916) (lf 1761367) (lf 1769656)) (node (lf 6375596059) (lf 35738222026797) (lf 123710025195735) (lf 3318163)) (node (lf 1026915284316102818) (lf 869299194305118368) (lf 1062975421309026468) (lf 128655746220096)) (node (lf 12685025453) (lf 5436448837) (lf 130307900350669) (lf 12685025453)))) (node (node (node (lf 1417373) (lf 16040452267) (lf 16040730831) (lf 7584211047)) (node (lf 101715631349909) (lf 34088216215574) (lf 15101272279) (lf 3211529)) (node (lf 106113677910173) (lf 103916399665309) (lf 123710025113761) (lf 138548666662936)) (node (lf 26940786663461) (lf 55531042086981) (lf 62129454227497) (lf 119861129461846))) (node (node (lf 1812127763) (lf 106114751783081) (lf 123159329751244) (lf 1974385)) (node (lf 120407194837147) (lf 12416622745) (lf 122060489179290) (lf 3162395)) (node (lf 6644129827) (lf 4362592315) (lf 7181459523) (lf 1474612)) (node (lf 58827831877675) (lf 1468229558850871362) (lf 131407546245291) (lf 138553498501216))) (node (node (lf 10182981046451145187346) (lf 483379) (lf 51133264076821) (lf 1085498367919390896)) (node (lf 6241361941) (lf 103916399583387) (lf 68725718556701) (lf 3350935)) (node (lf 55528894308389) (lf 292768064666533920) (lf 486445941139456036) (lf 125356808634426)) (node (lf 3020251173) (lf 129206375243971) (lf 59930565189709) (lf 3020251173))) (node (node (lf 1677910035) (lf 270246767524872212) (lf 423386749323493398) (lf 2072701)) (node (lf 14966595743) (lf 68723570860085) (lf 123710025162911) (lf 3252619)) (node (lf 1368103) (lf 5033730115) (lf 495453140528414758) (lf 1753174)) (node (lf 15906349229) (lf 7315628109) (lf 139104396091621) (lf 15906349229)))) (node (node (node (lf 385055) (lf 8781505959783715651750) (lf 14966972615) (lf 132507192090855)) (node (lf 7969714099905612644488) (lf 3825639449) (lf 14564368537) (lf 3260685)) (node (lf 123708011454621) (lf 106115557138605) (lf 123709958062240) (lf 1376296)) (node (lf 128104447402149) (lf 125908377182403) (lf 16175145191) (lf 128657222615126))) (node (node (lf 10403094675) (lf 132503030833321) (lf 5839167571) (lf 508967238012370992)) (node (lf 102815008776339) (lf 864792845361676440) (lf 53332555817037) (lf 3277089)) (node (lf 15235063971) (lf 4362592303) (lf 15369789635) (lf 123157382692916)) (node (lf 129204361732267) (lf 127008023109831) (lf 131407411962027) (lf 138553766936676))) (node (node (lf 117108525670547) (lf 12550840499) (lf 396363501956268052) (lf 811059)) (node (lf 12684861595) (lf 102816351084699) (lf 53332690034767) (lf 3211591)) (node (lf 99517145063587) (lf 106115691389105) (lf 130307497681093) (lf 138550948364346)) (node (lf 4094009381) (lf 129207314800843) (lf 68727060930605) (lf 4094009381))) (node (node (lf 10256777031044749778962) (lf 99517816152213) (lf 122060287959238) (lf 8389361724)) (node (lf 12819095703) (lf 35738221977629) (lf 1008928926708973726) (lf 98966247473176)) (node (lf 6912532515) (lf 6644359235) (lf 128108608643271) (lf 1884262)) (node (lf 3288719399) (lf 14027432133) (lf 139104396091565) (lf 3288719399))))) (node (node (node (node (lf 1597587) (lf 4228243495) (lf 5436465223) (lf 8855504637150434525356)) (node (lf 117657945956498) (lf 846777897163571348) (lf 53332287348821) (lf 16980476092)) (node (lf 53328528793625) (lf 68723570810909) (lf 436900847076180048) (lf 117657945423896)) (node (lf 127005338443943) (lf 13624729795) (lf 1044962122311188646) (lf 119860995244116))) (node (node (lf 1695903) (lf 62125695672361) (lf 62128917192783) (lf 131407411994831)) (node (lf 1269787) (lf 35737953542169) (lf 51133398278171) (lf 3244303)) (node (lf 1008911880453062808) (lf 139100905971885) (lf 6913040483) (lf 125355600674856)) (node (lf 6789194545579406164104) (lf 1026937276964839618) (lf 1080992019110461608) (lf 126458467762266))) (node (node (lf 801725406134829203) (lf 1080969475564880044) (lf 5839151171) (lf 132507191877809)) (node (lf 981871590655615122) (lf 279256166205636634) (lf 68725718605853) (lf 3309863)) (node (lf 1351717) (lf 106115691405471) (lf 15772442819) (lf 138550545711156)) (node (lf 129204361715875) (lf 1663051) (lf 1071986469458493610) (lf 138554169589866))) (node (node (lf 117110136348821) (lf 837768498751226002) (lf 118761551593620) (lf 15638143161)) (node (lf 2214846491) (lf 855786745484361882) (lf 6510338079) (lf 3342673)) (node (lf 125906229469349) (lf 106115288670369) (lf 1062977070778040516) (lf 123158187999296)) (node (lf 12684992683) (lf 5436448843) (lf 132507057873101) (lf 12684992683)))) (node (node (node (lf 1245321) (lf 16040468655) (lf 14027448523) (lf 1957999)) (node (lf 18143619751945) (lf 34088618967078) (lf 123709622509781) (lf 3219847)) (node (lf 53330676293657) (lf 106115557187741) (lf 436899747296051232) (lf 126454038577176)) (node (lf 126455515512999) (lf 1613893) (lf 62129454243941) (lf 128657088397396))) (node (node (lf 1543675923) (lf 97318524526761) (lf 132505178595533) (lf 1080995317913600174)) (node (lf 10404224882845128286226) (lf 12953526453) (lf 122610245001371) (lf 3277077)) (node (lf 2886000675) (lf 9298010295745849426076) (lf 7181492323) (lf 138549740404776)) (node (lf 8560118009301034123400) (lf 56630687883331) (lf 495455339820105770) (lf 126458870415456))) (node (node (lf 46731190542357) (lf 3959857203) (lf 1744981) (lf 1085498367919587536)) (node (lf 4093878299) (lf 105016045559963) (lf 68725987057741) (lf 3309867)) (node (lf 55528894275619) (lf 105015844126878) (lf 59930162520133) (lf 117660227125306)) (node (lf 1053937981860438178) (lf 12175328513094859710530) (lf 62129722712165) (lf 1053937981860438178))) (node (node (lf 954862087519248530) (lf 270246767524986900) (lf 48934106488855) (lf 15571026104)) (node (lf 10805829787) (lf 68723839311931) (lf 123710025195727) (lf 3309933)) (node (lf 1026919682362613922) (lf 869299194305052832) (lf 1062977070777794724) (lf 131954281152576)) (node (lf 15906250925) (lf 7315529805) (lf 130307900350637) (lf 15906250925)))) (node (node (node (lf 1679517) (lf 12819226791) (lf 13893198023) (lf 7584210991)) (node (lf 119307280490633) (lf 1515577) (lf 14564384921) (lf 3178765)) (node (lf 123708011454623) (lf 139100906021045) (lf 123709622460577) (lf 98967321215016)) (node (lf 3837174991453258285064) (lf 1459221259950268482) (lf 132506789404901) (lf 123159664394326))) (node (node (lf 5570224147) (lf 132503030849705) (lf 131955422773452) (lf 62129454063665)) (node (lf 102814874558611) (lf 12953526441) (lf 14698496154) (lf 3244315)) (node (lf 11208532131) (lf 4362592315) (lf 7181459491) (lf 116560312827956)) (node (lf 10994520702001000833058) (lf 118211393151171) (lf 130307900334283) (lf 126459138850916))) (node (node (lf 99516071190675) (lf 417827) (lf 51132995510293) (lf 1085498367650955440)) (node (lf 6241624093) (lf 105015911276715) (lf 105180088500219139439820828) (lf 3178821)) (node (lf 55528894341157) (lf 292768064398032928) (lf 468429893160960036) (lf 126456320278586)) (node (lf 7315234859) (lf 129207314784459) (lf 59930565189677) (lf 7315234859))) (node (node (lf 5838675991) (lf 103916265447603) (lf 122610110881991) (lf 68726792364093)) (node (lf 10671579287) (lf 68723570860077) (lf 122610245099727) (lf 3187075)) (node (lf 2751782947) (lf 6644342851) (lf 468430992672604198) (lf 1785946)) (node (lf 8707709976289488486564) (lf 14027432139) (lf 132507057823949) (lf 8707709976289488486564)))) (node (node (node (lf 647199) (lf 1450033) (lf 16040714439) (lf 132507192090831)) (node (lf 7969822190145161576596) (lf 4362543145) (lf 15101272217) (lf 3293453)) (node (lf 123708011454617) (lf 106115557138589) (lf 123709957996704) (lf 116559507521576)) (node (lf 101716705222823) (lf 125908377247941) (lf 15638257833) (lf 131955757547606))) (node (node (lf 12013707411) (lf 132504104607917) (lf 6107603027) (lf 132507192107241)) (node (lf 120407194820755) (lf 1531963) (lf 68725987057755) (lf 3178789)) (node (lf 11476983971) (lf 4362592287) (lf 15369789603) (lf 125356405981236)) (node (lf 102815948431523) (lf 117661570228418) (lf 131407411765419) (lf 128658296356966))) (node (node (lf 117110136283283) (lf 12148170915) (lf 414379549934518292) (lf 679987)) (node (lf 10805813397) (lf 855787295844221098) (lf 6510338139) (lf 3342663)) (node (lf 125905424130211) (lf 106115691389089) (lf 130307766132933) (lf 1572928)) (node (lf 7315234853) (lf 129207314768067) (lf 68726792429613) (lf 7315234853))) (node (node (lf 118207768879251) (lf 103916265447589) (lf 122060287959190) (lf 2072812)) (node (lf 14966579351) (lf 68723839311925) (lf 1008928926708908190) (lf 102264782405656)) (node (lf 6912598055) (lf 6644392003) (lf 131407277777095) (lf 1917034)) (node (lf 4228259887) (lf 15906513101) (lf 139104127590605) (lf 4228259887))))))
set_option maxRecDepth 524288 in
private def p1825502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bde12782a502aa09b237ac335053e0d4a379c3df071907a62e181e90b951bb60f2816a8dab095419a829f0fe51b260a988208d87150c44a46b1841225da009c6d50025000e36a800280471bb401146ad8dda1ac2349c6f30d251a4637a86908d531bd435646a18dee1b2234ec6f70d85008e354802280271a84009469b8d36004a349c69d0025000e34980028d231a4400148138a92204a046c29d011915fe2a1857e92f7011446d49678a76259a427c52f109d24e62c78938929f168c42048d98b22236244cc545113120362a0880c928307944a7486b855e21aa156c2ad128124461fc891092f3168c337497783c6091a4bac10f054e0d524b9c019066125c61ee84b092df0ef42c5496d8ca2105432c496b8b7612da4b4c0d906d9259e2f685c307f2159a4b2c0fb05c1258e2f385e900351a8e3518022860f1344183867c92c30354137469f80261bb434f495f89d21114238495d8ba219ea4adc4bf0f0d256628b865892af19441ff8656918b0c3c4624955823a0dba346c68d0005219e43382de83ff07fc0fe828e92a7012413749518cbe2302037c03d01b601ba4a7c13902e125360a0813f05bd252e25f8678929301dc382494782fa14cc2ba494587f618224a1c1cb05bd25060b3886a927f03bc06c8122822f045c0608102927b003c0d8493b8b4619aa430c4450f0d1f9e17382df01ba1f9a302c5f910c1180e30180190c091b6e37b86da9273149c30a8574926f165445f493584aa0d041634933802e005430349318d0624be25984b103ea0374401801a869703f4080881a86930d2c0128348925b1c943d9875304560cdc1a9492b877e104420f86529253005c00c832a924f121c45e492585120a14071806a92471d64177876c92430ffc21a491f8b4a22e248ec2b30e69246e2d0856e923303f42414917800e002413349158a4e14a43df491381ba12da351c6f70d4524461c183e2921f038c428490d89221192485c24f04d9242605180a50076022a483c24d0fe924162e986789207163c2a949018b8212e247fc5c105cd23f602280c491f7001c1dd80850905099e133866490bb163c42e48f98b32161247bc2ff0cf923d6130866491e714a42aa48f18cba0a3a477c2910ffa0a3a353c6a7004523b62e8867891d70f7c3f082dd097115fe1ce85670afe0e32474c2e90cf9239e17a867c8fb7000c3ed86ba91cb18c42e148e384ba0b8241ac07310692386126826c91bb012446e48df80be0a2a46ec38f08cd236e461866491b3055441048d78b7a0b9a46ac49710e9234e0ca863a91a317342a948cf891a233608785089197014413848c982f615d2463c33b051d2316038804691870014003854a918301dc23948bf845618ea45ec43d08b122ee29485cf0aa922e6159866a916f10f422d48b58c3215ca459c6190ae922c6147819506a522be2238688915b0cd414848ab8ba619ea454c59d0cd51be612a86608d1b1be434646998d32008a453c24d0521229617583548d2f1a5c00948a3887a1a2e028845a8d131a2c34448a180a209ba1e4c3cb07921f7a44fc05102aa0aa413846e18dee1b821d3c38307f20e9a42fc43310bd22760218084906f0c9441b489b87fe0ff42b348998c4a06242c248978bfe19fa43ec3bd10f9225600483bb1127160c448c5870c4a062a447c7ad092a1e62446c779092a1dd2445c7810e3a16543bd48878c4a195a300c67f0bfe180444348898a7215aa2fec67f0bfa17ec443c01b064a1a0a442c77d0b221c72441c11f0145203e312880e910308dc32b487f841e193a43ec6230b0521ee2e6856690f30eac2c548778a4a05d42c24875856a19b2439c2b50cd521b6194832710d921c629d866490df030c023486d8bf6006a435c25d06160a12434c2f5058d219e33185c490cb0e041e0486381860b9a430c5f700350c86190868290bf17dc32c48518bf6214242ec6150a4e15ca42dc2170055216625f850890af16743344855855e19b2429c4ed08fd21462fe801a909f18642bd46b58dee1ad2426c3df096d212e1cf801a90930bbc33e484789ee0f7425c48458c02006a421c59f10830adc335483f892a19a241ec4910cdd20ee248866c907313e424148378646006a41ac3ab090120ce159866e906312fc33e482f855e0dca416c5990cd120ae2f58680881b0ec4238840d0ae520a6157866a904f1ae4366c6f30d99209612782f504d9208e126829b04e120862938554903f127c336481d863a006a40dc49108fd0236126826f06aa023414848198ad615a420085f90035205e2b5856908020e8240ac41f100d204e0e585ca902314a42e785ae901f188c015480d8c3a172a405c5290ba616b2404c5d30fa9201e10d802a900b0fec25b480387f619fa400c2d309651ffe29f86648ffb01ec03c87fb82fa05fc3e8c7d100051fe6024845a8fef030c25947f580ee0a423f9c17b051d1fc62b685670b4605aa3eec00302ae1f723f7c31b0be51fb618d831900351fae13187e984ca002a3f3c5c50b9607d43f2c3fb00351a961eb801a8d331a94347c0130d1e1a623f1c6110ae91a2634480028fc3151c1ef85c88fbf000c3eec0130d121bdc34b47db8dee1a222f9c5f30be2006a3ecc25d06160b823ebc5d90fab0bfc33d47d387b20e323e8c0230d1a1be435247cf8d4a008a3e6c3850706170a3e5c0db0035) (q (ReplayFast.packedGroup 6 0x1b3c36586ad0d3e015425e843f095619841bf8690815722c44e98485049e112c3b9843f09761984256868b0a1214dc05480ad01561f6c08849d3849e19a433689d3087e12ec4e7868b13ea0ae438685990e1d27d63b485990ed5274e3c5859913c21e32458c24f066e0bac15288b091bb1bdc46e8297055219b44dcc4970e0523760aa824f11ba196c4e9848513721dca4e9c24f04e219b43b980510ebe0ae438148dd8cc21ace21f877280fb1c8c38f84bb087e01f438d86b30cda0ae437d868b891a1a2a359c485092e116c1f6c0510df501f626f824f08da0cdc1758661058e0b142558975015a02ac09a837f0df61a3424b86b30cda01f414b829083ff074c1f681ff0f6a1eb439e8725092219b44fb88dd0f6226f437b876691bb163414b8491049e1c940aa852911b907fe0ff8734889b112c330844d0d2107fe1f681d313ea07fc4e987bd0f72124433689bd052e1da419b82eb06a6242c0ca89b093a71e0c37b89d283ff27d412783ed089e074c39787270e461cac4de871b066e0bac16382c512ea02a405686fb09260bac127866d052e0d4c485826f03b207fc0a7805503721b3435749f58e3a0fb44fa81d293f3137c3bb49f593ea16344fbc4910cd127d63bd89f5052e20ea4fac1550a52093c24888dd8aae2374138444b8a6a112c33049f38ad6159c0f9816a93e3226c21a49ef84560d4a1f6c1d307da1cd2370c17b11650fb6248866913be278438e43cf879e0816370869683a708140e983ec880f121c21e84070cc10fb63ba89b307d927b61a089b0916322c448549eb939e1dfa4f4c5eb0cfd279e0048137102d0fb64f283ed0e6927963bc84870ee50fb63bb8779088a093c2a68471088a1dcc25d83ed0cc1074e10281d30f0527861a0829b0daf05ec4d841d38e6a074c3bc46ab8bea19ce2d0856883a71aac3ba848509161ddc127844f088a1b5c3af833705d6198416282c7026a02a405689e113ca19cc14b835304de07ec0e980550d5e1b3429781b893cb16843c0871d13c708ac15283528daf1b5c4e789e18cd2277e2cc877c93bb0ae433946ab93661aac3ba49db85361fca355c6ab0eed275613782c712ea0d54065803101ce02c402a86a90d6d1b7e1a082908d57093c22784450dbe275438d833705d6198423882c5058e25d41be8135015202b434486ab00aa276614c826e93ab274446086fa939f14bc33046df888a093c22786df066e0a941758661121609bc2388473058e25d40a4802f06fa02a44e446df939e14944e9852f0a6a14dc4ea85990cd219ac24e86df0bea159c1cf8687106e0af24ebc41f077d1b7e2d4844508e2166422283ab139a161c10c862f080a11cc03c86de93ab273c297877c93a71b5c3af49cf888a1b224e6c5390b32160a205c39d0719096e29c8566840b1dec15f825b13661dd43bb82050f061cd4222824f139e122c4e6824f0dee1984205875e939f093c39286f70ece26f43d889bb8a521982102c2050ef1102e29489d1139d081622289bb0e2e1d1c37c84450cba14ac29685290e8626f4399833708e21a0c33f82e90b9a179416382c50e8a02ac05689370d22102c10286a69377111412789bb0e5e2736330824f089e14ac29685290e5626f438d833705d60b1c4ba80a9015a1bec344849d0d5619b402a829704dd26ee1278445139a1984296852b0a4e111423884ad095602b44dd49cd888a113c4e6847293a312744e149cf937a1c424e6c155049e111426084bd0536230403c890b04e2015417889cb8d521a6a4e4c0550d121aaa36bc9bd0efd101e23883ed87da141a001c39700061b621f6c37d080e116c22c804d07da1b5a364c24f0cc1096e12d874a87d303a401a80cb015d096e4d983e90e6e1c5c39e873f0e761ce425d843f090e116425684ab072a0e4c05480ad08e210244e4866104b61a444dd86e30d3616441e785d70d912726293852d13750fa612783e90f161c7c3c287930dee1d843c384450cc214a44e3c78f137b19fc34183250be50fa612789b3137a1eb43cc87a509761114243866108b222dc2558377009a0fa423884090daf0e5c36b86db0d1214cc1da49bd8eee26f438e49c5894219b24dec9bd090a27143cb86f7091a1d8c4e18706938b121424484870e161bdc3b389c3857219b24dec9b30eea26f43bc49c190060e34200867e937f14b42958527116e013436f46bd8d261af24dec4bb087e093c33088b70956149c295852d009a11c44ddc4090dbf0ed400186de9373093c3308271121614ac2968053009a0bc43448697136f13241ca8458936b149c33046f785d61bda4d9c9b30f4613a43cb49b389be138c3ca49b184aa0a3a4d7c1bd0b8d26b6005838909011f9e0e587e68d3310a42138698935703d409149a98312162a4d3c9630b852696014841903d3172c0f481cc934703fc0444439882610e2459c52f1165268607d80c4933f24542e98552933b14a42a9498d931a1f142e987ba933710843188999804a14024cbc54909fb097c33244fb89fa009c27d49958a8e19924c9c5430b052646143828d04be05b24c7c29f05421bea4c6c5d10bb21ee24c5c7ad097e1e924c4c24503de261e0f185c4930b0e0c1cc897e92ef001413089769307239c33c85d90e7d260600b80c492ff170c0f4860c8ddb04e4376497d82aa20924bbc05f112b0a2414381f102d9) (ReplayFast.packedGroup 6 0x19ec51c82c5058e176c2ec85d1004227840564021904a052406885050d3e1a3c36786e50372008430b82230cd21634215c42b0c7902b615480ac889b0bd412785050682239c33d8a13058a0b1c14d80d107ea1a7c377869b05ea093c4be882504de17840a480310b561a4422689d506f5129617a824f11ce12941634a45941e274a44fc89f0e39290e15388a0948311ac291851d08260ff421b4a2184de27d6024846491770e041d148b18b2a22ea44fc89f116227843af49ef8a3a148c209843693c30a944f748b191621dba44fc07d0f021e0c12789e1111626f44fa849f093229043dc8711113e1e3a4fac9bd049e28844fa8a4191761dea4fac7b913ea055414d827100920144232878e94430d441278a2111760d0414d829100ee02b245dc15511752886127834105360a44336807705721c424f0ca2113c21df2510c5050b3219a4446824f0b3219ac334849f052e28843814845893219b22ffc5ff10891b9e00986e6947f173c2a949ef866e0bac4f74a3d8dee1e92155c2ab1419133e51c8a3b0d2e133c2ed86789477134417c867c94730bdc51bc5dd0cf5234e49c85d911a6208251ac2ab021e0d5a0bcc53302f215d2519c38314630fe41d14a2f942e11a20e9c33703a528b605382c8886b124c2324135826a10d2515c3a10ad928a62cc866e944f10f423849e385d6278a512c9a1096d287650e84b08d7b178c2b341118dda1722074c5090a0e03a408884290d79288e19b89f894430d043fa4a1f8a92199243cc17510f1287607d84b694370f7c0054a19878e170a50bc0db007a01a24b0c0db08d10bce12782f312c128560d985c494270bdc33d81d7058901f603e87348dbf095436f4a0d866e0bbc0e9c10f06a901f60e9807d14260a6c506495b8996256a506c1d300fa2834509c72514221c8a506c77903a601f41a08a11141a28445008786942312fc4734a0f81d600d405846e982f615e20e9c1d30ef1054612782f511ce19ec1fa81510d530dec06882c686f7135c34986e883a7074c03e83410e3a093c17a8773141e0a5c1548a11058e0b14251824f05ea239c183867b099e075c3368485140e1a6c34986a90d720dea508c4e3140e19b2507c77309462836183824f05ea239c33d84cf02a22834485826f058e0b140a4804908ca1214347869f08aa1b94367801d003e039c0dc85d1141d28361838a0c941f10b4286437b940a0154058827301d6052423a847306f61a42506c4e7049e0bd447384cf08aa0b1a4e5c9cb00a9282e24e8702941301244864a078922127438344358b5606e21fbc3f708692816224803508e526e61ce846288ab093c0a8826f0d2600c435c80b083a7093c03e82f50682280439289b9003a074c15282a90ece1c2c0558797087a28120e9c24f05ea281c137897d11ce0b1c028845108aa1eb4075870b08e6074c3cb4a07849e0bd4076c0ed058d26e639284a31371281633088e70cf60b1426984d50b5604d40eb869f0d9e06e24dcc29b009b093c17a89b902a2239c16384d3009a280e35a86969403132c473404d849e26e4137804d016127fe221804d08b513ae275847080fb01f439a492d8a521d0a479c7450c2a1d02355c96d0869042627189d280fb01f415f81090f6a1aac35687888d571c9412782bf11e61d9c17582a50dee09bc48587ad00a2051c38581d30f2e10f433085250d5624b24fec7af0c321ec2479c6010f5a05542fe867f137a1ecc2e687b10b2a23ca3e7c7b30c261ec2084c1090f0512f625e868b0882110c34646a78a7615a21c8c1770d461f3c35386910d2e12f41c849fb827e07323edc0790d1104263ed810900f927e617589748db30ef4015439188820e4422c41098e3a0a6c084439780261b641cb49f58f3a02ac388492f858e209e05384b28d9b18543b546bb8162209c0dc450b8ed227d42d086150edd0d0e294879c844b0cdc3af4109925e1c740a882250212242c174868282130d0c084815505e318043bd41098292055408481511372093c3b482f10bd617d4341876d0ede0ba44ea826f058e013407386910d361324214850a85e3093c34082e9058e03ac148415185e2054448542258682128c38e82251372093c34182e9121609bc1638155009a014405886b90d6a1aec08886930992142424280ac844b26e4127833705d60d4c485826f058e0b1411082250292013405886b70d721b340dc869113ab110429a8660838315240e085c493a710f4239410985d604241aa49c780ee1bea4dcc24f05e6014c13749318a72165c2b448dd82aa15623edc07d0f061f6c46e871e925f1364489c683125e19fa46ec24f094623743c586010ec20cdc17582a513a923760aa86f70ec217f43c885951176271a3edc2bf0d5b1a0c33f81f512621ab42f585ff0036037407184b708d21b2e20c89108d5b1a0c33f81f512621ab4071801b100612dc01e89a08d5b07d423484010746006c1c1891280fb01f439a41ff8c3a160a03ec07d0ef1074e24b86690cda166415c87af01531b543b3407d83fe074c054807c897b1334264868e88a7196c2298556815327e405487768897110422186888157125c4e140a991ba02ac0548773087e12ec34589b9015b19a433680ad05721c342cc89e10e1d02b64f089f48153093c19b82eb054a25d4163890b04de0b141a980a9015a05240a882210372))) (q (ReplayFast.packedGroup 6 0x5ec3d74b57899624125aac03b01092596080896496a7164429381550aad2d46331858713262d3e10c818a969b2ab434d4b4b8b92170c10a81cc9693170c2e3854904260732194c3290cfd2a6615b8a98968f0f5c00d80b509652d162cf8584968717443a148bd898619e23eec0bb05c91a7630c8742885b1a7435f40838106002a1cac4cb09c6121c21e88bd116e11c433c867d0fba0e5406983b10bbe10b2212c657084a141a207c40f07ed0a561a0825505292d061168744967f078c1214b3d8a2a04744b186549677125423e4b39805a1a2259bc4ef00552cd630c8af496670f741ef83be9107127c15c88829663095439848ad853222b2597c75502aa1c62596c75b0bb21d52595c7330dfa1cc4506c2a114192ca62c78780964f149c2b985910b1e1cb24adc95b0f12130c3d14b2581c60cc2579c43d0cc12b8e14e87f495ab08640154acd84d201f24cfc2a115c5241e2d4899e8c5b0a74483462b8c5600a43164aad8cba2ab22cac2a50b2900861348020930b0e144c24ac78a522b32450c2a71141269621089a4916b14bc45a49a98a8a26a20ebc549158d04d60eb8134881714f420549fb842227ea54ec41715e515762ae8ad4827304e454e47e380821f8a591c59d0f010c461888682924f132c4934b21800a05844924b1f85fe238614c88e0963b012422f4b1b84c6199258cc1370b0d0276333809c962f00140344b158b4220a2589c051053a09ba588c2ef14b52c3e17f833b01190ac61588288961b0bd433d4b0b86762aa2584c14103152c1e09c816c960b0c5c3424b03849a0a4a580c009077d2bfe003806895fb132c33c41db83b607841ac4afb8a4e15d257cc4bb0a110426243810895ef04dc0b64af58a4e164446446a38c2624da110c2210d452bce1c383c095e3179433f4aef85fe09341374985873a2612576c00501890c0e18184d50cf92bae2cc866a95d30a841268ae290f7116433c838f10f52b9e177867a95cb051c4104ae386761fd2570c3df09612b7e144803b12490e261c483c095bb030c1724adb8ba61552373c09900e110b6373842c95b3030c25b4ad7870a0e8a56ac38515492b4e222866095a325340c5404380861992567c06508c92b362e785ac94631f345184acb8dc21d62564c00700d52b1e0e585c8957f0a2414280e3157d2b1612e828515870c4c18a801a9583097c29f8289050a15a42b580e308022afe0fa801a957b167c4194abb8cf219f42ed82f90d2d2ae62488462956f1a0c33f831b10a10ca62f983290d052ad60c38584956714f429f800a9563097c557c26100152ab622182570d211bc600986f10bc127562a889d494ab29542594aab849a26d2554c24d05320a3a553c42909921f7236bc10d099a142234ac0e300d112f6048828f052205ec03b870e84eb1c5c3a087330daa1cc2048c79b0dae1d3a006c051021e094413a8091097a1a540064aa588020e8a551c3f907c12a860f68246953f03740624a9d83ca073254dc0df06dd1f7e143828b056605b23eec4e30a0d09c61ca83930fb9054e090851e8297054c0a587de84a3053c1288270953316943384a978a8218a453646418c82147a13ac2fb02ae09d254ac4f908fd2a462228a909527087c1a94a9189d211ca547c44509b611ca103c4b103fb10842e14131840e07f2095c131025609b20fec1fd06a5110e12c84430cc12a3601787de9517130c33e4a89887e130c22d4a8785f609b40ecc1d906a52a160e485ca9507086c1a64a7f85fe0cec126829904da0a3c0ca8a7e9503130c47b4a7f85fe0d4a19cc24d05320ce403d8290829b0bec0a6826c914b0a6419a88a494fb03c40454a7b8b3e19ba450c2ff114129e62d282bc94ef19b433485a30579228e24488a294eb062c2c54a37860a28da226c49f089929ce144835b051529c61ba83cc903f0ae440f4a6f841e0912536c1c90b8929ae33c86610a9e1162534c10101f60b8a533c49510a9056622586bf02b12996295852d0d11298e0d681b10416091a530c49714bf0aec3364a5d8c2a18ea52dc22b0de9296621e8a41891223022cac1550b2a290252bc3bf0b15294e1ca83930fbd049609280ef14a612ca0f4c62703d1295620c84b694a703d4092448f891e1192528c5ef0bda006a527c2b500ca0a1a526c017002a182a3e8c3af07621f42193c3270652006a525c6ad06331a0c33f831906362926200801a840302ec25b41e785c2079c17341b7840204bc0db4a4782ce15a2522c263001529062aa89d58cba09b2469c67f0d0607d4469801b07fe14642918365127303d409048d381c2038c520489f81c6006a3eec14f0fb907fe2a081fe8da30c142ef867a845b18542c785270bb220842a9893911a619e433d863b03ba04ac1f881fd01ae1a3c34f86d10d8208b43ea81588fc703dc042463d8a86185e2a2800a894b14bc3f144558ac2158c20141e98cc607a2226c11f0149075630e858482a3120420e8864829313a43cc40ed887e12b2056c23f0ca90086010871c809b04b40ea81b88043227c03e802106820a6c05688e705ea130c12780ed009902b628284a502a1008617a824f0042121424f8499092a1e041a088e70cf628e416282c70bb6174406886930d7202b415487050e0e130c52240ad85ea034434f86cf104a05240dc801d08aa130c3b9402185ea093c226834111ce) (q (ReplayFast.packedGroup 6 0x3165fa83a717f6300406280070056108451840c58c220e9c5fd8a33096e031400b801515ae2d2a518ca3118260e8a5fac3a7043628c45fa4c1380322d225fac21b135e2d22539cad900150e9e30883a714e62fd4606c39d17fe2e525fac3a714e6156c60e8bf4980f1fdc60384b0832b00ac20c8ad8825704ac0ca4a738cfe0d2460983a70ac61844539839d073e16842cc834f0052002c4888437078230b46068c2f0a0212645f24c2f921a124401d8480981b30345f0c49917c130b640e88df84c2237a539c349074e158c2ad86110b1a16842cc85a3008a3024609834f005224441c782af183e0ba440e839b10aa002c242826114e6012461584ed0ee61e0c22e867b182b2f6c21e8c149857306c6128c298f8e309e3e186e10e5d309633e84cb0f1e25743c84bf3984a2fcc39c4c25849a0084611c75917a6273c3ab4bf38e621d0c39b8bf30e813086241847d092e1f8a60fc28d17be12da565c75715961c6221dc43b084530761fc838307410246048872098371ecc3d787b1094a1c9260cc74f00421ce260bc5d10efd30562e8879c9827009c4888be69817093c17582c698131cd45fbc0210e95011633284b30962011460343a7874e18445fb8b94980f0e0c00543a7874e2fec1a78c071812302a608c2b70b4d302e5fd834f0052302a597cb2f0e61303660684b48d3b1a743a04c0f8e8e1e843168714981b2f7c2324c09893230242324c0b8a022434604cbdf1729301e0148911096130161c083be98071f1c30c87c2980328cc2584a758b3e29d25ffc0c300152fd625b82d90cc912960bd84a4874f2fd41d38611096e2fde06182d900160e143324bf5874e2f9c4c083a7096d2f7e01e8bde97e709545f4c43d139d2f96336835f0a4526365da8a3f131a2f425c4c98d0cf526061d283a9000e26023ffc3fd07510cb600b8019065918463ff8bfb005618445f28bf517112f9629f856317e52e2630887ff17f600ac5ca82cf0d0a098c1a2820d04360e3c5df8b89176a16345a985a517ca28fe3de87c7147e1f225f2c98d0aa619ec5d7c76905fe1cfa5c4cbbf00122e245b685a6971319541fe83a28c231ffc5d78bfb00560834109821b10b60024199858d17d214fc2b185c5028a2fdc488825f172a12c45f280dd01b21a145fe89a90b42168c24e866709320dcc3c182750f022e2430887590e561b543b646118c2217445868749117e1c625fec477077d2fee08080f909652fe6115876897ef00145ca8bdf08c92fbe4c68bef0f7915662ac877a97d32fa45fac54917d52fa60128009000a2e54062801707452ebe3ff800917d22ebc29f856317e600ac0608101096a24441eb83a097e7098c10b8bf1838a05125f7c7c70b9e1f225f6c7270f6e1b843dc4beb8436084c2e24be980120e8400b83f917cb2f945f3c10101f212d25f2c005018a12da5f1c07d0eaa1d5c116875a97bf036c06247ff8ffe2f7a5f0c5a317a92f7e0138029069d21a6127886897bb14bc2ba4b898f5e1d5c3b58b890e812f6e3c8843d0f3d2f663c7852f0f192f5e5ac872497ab01f43a54bd38e9e10f43a64bd18aa62f1633c8bb197621e2a3ffc2630ffe2f14004838f0b1a16741d1801907f20ff40eb8bd1028e2ed42ab877a97a312c42ce842103ae169452a82cf0d0a16345e8886b16a72d4c5e7cbcf0ef52f462d28029048619525e7cbb50aae241c3a181550e552f363dc86190f6d2f1613187ff04c62efc52a82cf0d0a0e3c5e2841903ae2f2e2c68bc997921e0a5b6c2b316d92f265da898d0aa61dea5e3c2b305092f1600484b107a20e8a5a9c7bd0f861cbc5a9874697871e8427187b497672ecc3cc4bc18f3e138c3d94bbf8a8a19925dec53f16352dbe3b587af0e522dbc3874bbb8f8222cc3e24bb988e62ede03b8702831f063c0a24bb5922a1ee429787b69767138c3d64bb189961eb25d7c00907492eb65d68baf0e0a122c3c44baf890e12243854bad8f2e1e1424687069757132c3b34ba987fa0e825d3c0bb01c60b925d2c01b07ae269a5d1c25d0b8a179c4b187dd95861f7207bc2170699022e07b804101152e863e184c30f4d2e7e00b8019065d2e76052897900212e6e13282e6973314e4240847f083a0e225cbc3fd0a452e5652a8911096d2e4e55886649723198c1444b8f8a72166c5c6c15f102d2e2e29c859b0b092e264fc870e970f0eec0054b85886e148a5c1c20d0ca9201e2108101100d2e06314862700552dfe32b864f03de090a5bec3df16952dee0d781ad03d6091a5bcc01b073e118a5bbc54300152dd60f5824496e710441df4b478936119222ac289050e225422a881c949313c45a3481d863e2072352c90d1572038c524442d896612c405d86a4832b0bfc098835304da2a1c0ca8181085a056a06ac33b0a620352477c6610a6223ba5b8c49108f924e629189390a312a362ff855f01c611aa06ac2ff05320934147829111ee1f54543826f025603541fa8a8c96df08ac51a4b6d82ba0a12436c68310da19fa4ebc58513ae161a160c661058216ba0e3c1c700550c3e187830d00352dae341867f063617fa5b4c4e90eed07660ee81d882ef0a7c12b8177118d2d9e0df82de96cb187c310802a96c70b7c17081c316c302ec00d44938926119a56dc52915b52d7e0f8817096bb10042344abf82ce291c2b58401157d2d6e23d89a296b3) (ReplayFast.packedGroup 6 0x1cdc0aa871e85132b0c16f4207861a071e0dd81c6833b06ec0ce81f6831f28741038c72828b002c1868942808b01140a28b67051212c42598c0716c2200448882d5177e07c40148c010ab6168c0c742898cfe01145b381450d9612dc16982e9197a2efc1c7858d0512327c51fcbb5171228fa65fc79d14b21c42144c14505120e3c2c685a10b4a16745a94bd78ba61dfa5b3c145008a03145eb8c0716c2098c5b34cbd8d9629ca5ebc6cb14e6098c16f8143828619923f4cbd7116505160228cbf0fd21fdc25884b3085a200406081f107ba002c2a481448fd303140228cbd14e628cc0628045197a1fa44384cbf808a03144a18cbf1461330616e85c8997f03140228943198232fa661c5c905ba1992660ccc1018a01144a1855b0b32239425787e905c133060628045128616840228cbf946629ca65ec1d7095e2f2a47fc663095e23fa4a1c26312852f2e1318bca96c312c425983f916c132ee19d876c997303041734cb78c2618ea65ac41d0842162a5b7c7c1184e2dba659c24d139d324617f875e833b067410e4c2786761daa5f8cc910f212f8617f895c9797072c173428997e2011412e8be1179611843338a330512199456c813d00152f2e0228bf104ba119402f8caf17e2119402f800b071e01145828be11466075c5e585a50b1a2fb43bf8907184d32c612e8664995f2efc0054bf197e20e92656c77909961e3a653c78d0e3e2cd43c74c838182312627884b497e301145f0c25d193d16565f8802a8247170c6358630808b19fc02280c517c2329c624859d0b3e28cc1d18017003232b45cf8cab093a199c2ca836b06da091401281228b2b01f464187550e321d7459687310e920bfc2ca4c8180fa320464187550e3222c43984cad94660e8c00b88fd0b3e32ac2308667177e22522acc559028e0a14634c2e90cf531266538be1008a31a46248a33002e00646558491096212dc50e89a10a0200144bd80290c3e32b24ccc029133131a66538be1008a28cc1d18017003232ac24884b1096e28744cd89a10a020014634897a995b07342e34cab98ae1192654c22d0ea9321e6148c87120e2fb2597cc81165e2674010873e994f2f8424c8465008a28cc62b4ca5856e19b264dc22d0f012f8602283a484eb32543c040bf80421d0438b86fd02f60a8c1a0828e808b326c1cf85a30b3216842b1855b008a09d405f8be117ee119205fc0bf09322f52650c0210e6902fe05f8464837b232438b40bf97aa081c0248437017e148c08e801b005606f41748b310e6a0084137829b0e3109d602285a30b32168413a4bf798ae2e54488802717bd09d65fb8274808b326c1cf8563008a0abc40e8ab10509011664d85990b42156c02288e51941328e3b687bf0daa1caa650c563172a287462b8c9f18f61194333828c91cb31ac10388e4808b156c2b185991936168c2c68a9d187a244420c804516e23284230866705113286567866d052e31dc565834104aa1fd43814c9f8ab6199264dc5630ab628ac60e855b1935327624f88549937005c64cc8fd0cc9325e3db87290ed61bdc3a04c958efe129438e49e593ca1dd2649cc6d0f1931d663a87a099231f2426587b298db31b43e14c8f85160a1415a806a91fb12dc50e88fc991b19f4619873111ee1d22645cc3318f21cc2644c67d0cf2248c2e8875b10921dba643c7590f8e1ec43b6872b05561c42112c2250e95321620e83c0808b097c0224c838eb600843a24c818eb200843a140418082002a5a1cb430e8931fe3ae875309961d3263ec757066e1daa103c3dd040d06f60de81c7846207da0a2c1c7028907f61ee81fc8d9b1b343b742f385e60dea63dc0dd11f902fe16484f1017e12ca164c3dd09de12c20a2c5c515aa0512101c79b11821c3a0dcc2c9058e080c0dc4c7985fe1d224b4c0dd12d131de3a78763066a024254dc0e3153531d63cb84cb0f0931ce635802a97f32fe439349a9805626a40054c7182fe01e43e84c6f866a1d82636c4cb0f5d317e3c58c5f0f2531ae2e182150b9131a62e38029039902fe0128631017d319e3ad88e70e8931962ec8b0c98c708b43b74c61846a0daa62fc791045a1e3253ecc01172a29f42324b3789e22cda62ec33b0e91316e240803b8076002a0e0c549038e171205fc0b5017e070400d4c5980ba002a62bc4b114fa12da0e0c1c100152cc61268b3094fb03ec5ef40a586821d72050c0a512ee29f40504b2f8eaa1d6459785290aad31563ae83370ee1314e49f836e98a32e0c33e890512452cae595873c989f313c30a86130f7d313e3e086190f8931361578286989713bc2114c3f84ba30fa624c5a10745311e109820d03ed31162e8876e9887070c2e44c418fd619921a1c3430f3130fe131816e986309746184c3d8cca265c5574c3b8f2610f43d04c398e8a23b43a14145828a002a61bc255139d30d63c982ef0ec12f8e03e8be30eb930ce17a82ef0e6530be023800a97071d544248768934b086c5c146118eba1dc43e186d50e5d0e9e290835f0cd9031630883a7018a30bc2ad8beb134a0e745fd8c139462065400549a5982603141d38c1d134930c6561828a985f031460983a714662692616c72d0ede29fc3a24c13818a0e9c3088bf595c228c63fb800a934b201c2e382db096d0316062861117f60e9c2ad8beb134a2fac51849a5934a00aa518c9710055)))) (q (q (ReplayFast.packedGroup 6 0x149c3a04d0783ca1f82682c8ed0f7d33f629d8cfc8ffb0ec41d787fc9a0703cc07e80a2965b2e0c33c867d165a1764177876e9a031f043db8c9319ff176433c4bdf97b61be2077c0ef17bd33f62e281390ad92f264b18bc8942b0bbc57382c50b9a2852656ccad0f8d31466288c7f176232b42e98ae70ec22d5c3b34cfb8fce002a67ccc330cf5063e2a383df031d2406061890115b933de2e2866305cd33d63c18c2b198d33ce3d08c750ec621243a74cf18d0619fc18b832708020fec677cc5708d133ae2938cea99db1fbc3414ceb904209c42a94ce9887a1b22673ca1717292b960e18adc834f173c4598cb702ea087c57281a6867b0cf434c4ce580c611924b5c0bb12d61f72671c22d0f6533863c8822d0f25337e3cf822d0f410fde32a83f70b8d075e2f381d699bb098c1724cdb84260b8266cc3d119b2100a59ec2390c422cf266cc63f0845335e187834506dd33564618cd384ca1992668c753049e1cf245ac77509c61de20eec77f0c32077445a4ccf861e2d8a483c433120d33362a48bc9199a00aa5bec0090a8e2df2666c6210381332e3ab8cc990921daa663c74b10921d7a0ebc3d703ad331605d84b88fbb09743ee801a997b030c13287f7108e0b9c27c8c91839200aa3f3c54904c61f9a583c1d712860f5c1874a71864e1a12483c5e7008a241a379c5470de5241e2f388d187ae100a1f8c58d071e2344022420583ca2c1a0eec90515b6241c455880b07e2077406b8409040a29c206cc0ef01b20482160c2c112b920ae41581f10bd614ec0b0832707ae2d2a643c4f10965320626a84d30d2d28be51784b291eb23d40054c4b85ea093c162455f8abe0112622c75f185b1f5439a4c2b838e1e0a614c3e315b1307e1c6800a838f071c3b94c1b849a1cd256ec26515b92f761ef838d0b86107c0914bd1896612c405d83d300352f3e0c1802a94db18845364bc987ba187c2e14305860a19f25e2c3d900552eee47182e50426073a597c1f106612b2e01580c1097129f6390879b0f3a05ec5ee4a3f91da1dfa4efcac304ba323a4d0c7830cfa19e461c898d05fe31124c8c17b0e3d26363a188f70ed926062188c4a92d330c412e81e505111cb62cc83a88c7716841d445638e5a1f040bd8bba8ab323dc3af451d861e0b8a22ac71f0f1e1e2c4588736865b19e43c1419d8e961c743be86d50ebd031610a82110b150116022800707060e140ce80c50961074624c851c833b1a1425b8a1d0cca0b4c54f40c5833a11540228383070a063c0048007018a2644012863b03a2158c1c7858d0752005c47e898d0032005c2c6816d0ab20cb46478a3e8ab31e0c5f78a3f055e15622b1c3830b1a158c2cc85a3073609244b48c29159630ac177875e92d30abc40e8c1e8493168c60441d18c7626441c181d1004a26020e8c99107060024003839b005210dc2d1859912d218ac25b89a1002a0744124818d043925a625b89a112d2036433385228c770e0c003839d13be18ea51fcbef165d277e1ce8cbc93230e3c2c68b3711ba26444ef499d89ee13e40154991966e0e0c003839d0c752376210862e8c770e3c2c684b7143a315c53e89a1153e199c00a8a3f1322320213ac4f10055071e2658778833b071c31d8045070612dc05d8455070a063c062838f0b1a09d40ce88dd133a26362cf898c91bb16342cc85a3193e09746148c1b0e6a32446124275870628741c7858d0056108446e8275147e0e0c50e802b0842237413a899d870a0e3c2c6899c84eb168c13a48dd870a0e04004838f0b1a0e745e441c78c7601141c184b70176287422a8385031e0e3c2c68c2d179e071c5f788dd0b3e2ed45e8878291bb071c5f78385071e1634332825d0f0623745e24bcf871e1634015842113bf2f3c13ac3850702002453a838f0b1a30a413a8bef176a2f4213ac58d04ea277a616c045070612dc05d8a1d08aa0e140c78381001203141c7858d073a06740158421179329d45e44c178f221e7c52c8712944b097418582af16a518ee0228383143a13bc0158385031e031425b80bb08aa0e3c2c68a250c762f3e2d18a3f8b3e2f2231dc383143a13bc01584b701760e141c7858d0c762676332825d17de23743de8a3f0f75237646e899d0e8528fe3dc873f17c21da231dc0090b1a16641cd862b031a006c62781bb043a087c0f6878305be09746168c170c7506761c28381071e16341ce839900362f3c2cf822f0c5606741748a3e979f06ec2d3866505a630fc0fb8b61841e082c2c548dd933a23743954b5385be08241b54a25838e2fbc2c6838f0ef626743bf41c78ac60e6c18781c70035115633f804507062d4c2d0800708aa0ea400b8a2488ab0314022800700120e0c1c2818f16c22d4c22a859d0b4a16841c7858d179e12746434bcf808a0e0c1c2818f16a6168453e445d80fa1d7222ac59d0b4a16841c78cc50ffe0ea400b88fd198e199c242801902da16346148bcf08aa2494024849717da1dcc483845d0f39331e42a8bd4998b32ac33384b712d325a44d04b538cfe01141c18385031e0e3c2ce85a50b422d4a5b0c67f008a0e0c1c284f109de00ac6358b61070613c42d08cc51303260425b4cc58b4232f624c8a7c98e71dd45b3c4890e052d8602284f109de00ac1c1838518d62d8222ec43d08b92d862ce85a50b420e141c78b538b1a199412e8b528ab7) (q (ReplayFast.packedGroup 6 0x584560406580ca024441480911ad601946a68d6d036e1d743d087470e2a0a7403b86de836f01946b68b311672213c3a5873500ca35b40db8b31094623c421e834115c61f4438748f191e21c4a427c0651ada2cc4054884f16731e143a787390e0e24be17a8b12909f2cc44278c2291e30d04571484f96621cd40328d6d06822b8c38147d186820bd459c46e5890e10f4265887a8d9b19a4215c66b057212820dbc7371a3e18b4382409181221e0a054cd81022102466b580a90122354c032842b0eae1d343a78bd30e921d6c30a833b036e35ec38c86898b2616be0bd829f0a6723c446441b78e921d6c30a830319121d6426985d112ba273c29785af0602096412b869f0d2e1b3c34481b7075e213a215c0651ad602a40488d530a0a24bc3b5876f0ec21d8c366843d04aa19844e785250a6214cc3b68d7b0e36164c0bd82950af201ec03c846f07621f44346887b04461b94269842a925f09541a082ef125d354e0328bf385e6003c0ce8be982ce0acc56081b1035a08dc0c842f3893e0ad43384091812202a46b58b3117d20bcc3ab8bd30e922fcc39842f3894630cc179876b0ede1d843b18733087a0d0459cc67d09aa134c51b8b0d0d2e1ad4350817e85e730cc29d806516720bcc39c8ae70b9a15a40a388e0967330cc29d8b310f1a1d046a9802105321c3c456849f057601cc470826f028e01242b4809f02362942179c53b1662141403284a305e610f46ae87450daa2b9c42487170b9a176c2ee84d50cc215a457086970a6214cc0af8b3900153576251850505e610f45988bf381aa1982179cc330e6e1e4433e829915ce0fd42ee82f297d32cc46118b3117e61dac3b0876317d21db25f9c09117e602a46ae879f1afe1e726aec0651aba361e24f8d549aff17445734d5d9b0e35746bf4091815202446b541118a76178c2b38569183a0442048c065166202446c487570f1a1dac3a08c3314861c3c6c6c49f0cd1024659887850e9e1d8c39c8c33066a290c14c8707093e35540484d8b9ac20a8437e4d898cd619a424f82bd1b021d7c6c3cb311b0e1cc457486fe9b0f35fc21e81fb1b0b273c3884d7f8e6e1c1403b88ac9af714ec6bd40a98f061df43a580651b0a35fc45c80a89aff35fc3b94cf38a76178c2b38569183a05a40b08b4a9247132c679853b124533ce4248cf29b0b1dcc3bc8d83899632326c0c53b0bc6159c2b48c1d02ca057c5a54d7f9ae21d7a651c6610a5e328a6bec161102d35ee0b38ae1102d35e660e8d7798d604e42e44d75857619aa6b9c48719e7132c3b1843d10f5248e2658cf30cfa10f461b892299a33344619876714861cf26b8c4cb109135be5118704915b09544564d6d893e27720bfc255126a19841628a0f026a05fc14a41fb84aa0a840fd4d6b8e961df43bd8d6b00ca19a26b5cd4d0ee6141444682551ad310f44da4d678ce2127c00785051ac62234381871d04aa0d0403b82a30521359612081af036204dc5af817106e607cc4ac4d63848206bc0d881370322086410b86570a2e0dc26b0c299053a1c02354ca130d51357e3b887b50eba288c38a82bb0c2135763a08d530e1d202e3c5880b0f1d338e3da87ad19c61eba5f1c2af056e2f8a674cce90f413386670878a9ab7125c3374cc9992633226a6cd4d19e9356601e80db00d5355e24b8d55857619ba3fcc24b0cbe1fe41434d53849e22826a8c74710921cca6a7c8490ec12cd63d68725166a1ec2664c75719921f0a6a6cd4d055e0adc5ea4d4d80ca19aa442c8850ef5352e3cc87390e4222c43ce4d498e7e173c3a1409b8cda026c2504d4781ba12ca032c91300c9351630085a303390c9e3418897064d350e3418837100612c26a0c34105d6023269fc7790e961cd4112870313f21d7a69ec7350ee6149c3a58d3b99d21dd269cc07d0ead349e3aa8acd0e7d2bee341867f064e0fec25847fd8c2a149c4f287730ae615d445a87750ffa274a468c8d114e11a8e2e786a28aaf05ec57d406580ca1df2124c07d0e6101960328d270492155a69bc3c3084534d630a87c898ab1d743da87150ee21d1c62a89f8846308c410e44fd8a7e13f2699c05f001534c624c8462815302a43924d2f8e3a22fc3af4d279a4e155c2d1858d1a29349e2ab853b1a372b845c94b2184be2c825cec2b5093e018408d8b9c9953071c33c4bdd8a7615b45ee816111e9326e0f581ed0515155e3c1806501dd0746654875a81df326c3bd40a18f761ee45d888ec80cb1df43c181d101de155c68d85a50b421d2c008807d00ca1c743af877905561c0a032c065056a12740504d1b83a2155c2d2871d0e961dd44e88d2f0e05155e2488d1a83a316843bd85a503a2349c0ce874b0a4e347448385a50b1a34c438e87730e6a093c17a815511ce09cc22b85569a630044157881d01461c0c38e87751a5f01dc0bd82948147047c24f80a3121203f41b64d2d826e002a695c75f038e2122693cd271a3234a631a87790ee60e543ba4d199a3230842594d278b421dea692c38f1571348e2e98ae69a43001c04241d18b4a163468b40ef896612640e880ef08c9347e1a0874c9a3b125468dc47d1a332a742584d178efa345638e86e10efd344e30c877e9a2318643c74d0f85460a4a686c7610e66232c3804d0b88360f8a35dc79d0fea1c420fdc3350fe9039e1a9835503f6039c35d4d098e7e) (ReplayFast.packedGroup 6 0x23da50ac24d0cc1283e1ee8cc51791248e3d087930dab093457946bd818212ca26ac76111ee1e4a269c06509e213bc19082af09b2134c01584d50f1a1e6c3db87c30f8210f42ec8a410cf61c3c174811f06e608341b644d586421354354ccdf0f311356670843d1b061be2269c77d055e019427784f10056359c11c858d0b4a345459e890705db20741b9417f893e2422016c74b0e6a00b4193806509de05fc3c087830ebe0bbc573895d0b9a1dfc5ee853b183a048a114c5a3148d07e62d1883282ff16845f9402d8e6a05fc3c6879b0ed610f401687c306522ed437c402d8f1a1edc032879b087a13c44248ae709a613542e685d90ba6177c34b87c10f7e33340c7800b005a2994176417f8e6a1dcc0bf886d0cfe0ca42e68bb5189e0cac3b187990f3e1e742c7893704aa273c65b8821128e08a40ac417f80ca13bc278817f0ec61e843cc802b15ce337c2e685d30f3a18846ae86d50e4105fe3b984a3087a07e432e85270ed21ef4177884915ce0cdc26984d514261a5c35a86a102fd14c6631876886fb059c04881fd836206b4105819082ef14ec35e4129815205dc09485250cb619746c4873503fa1ebc3c6879b18da1f0c2438a6b124e2bf43db838f0b9a159c2d08bdd1a0a1f020fec177015204a46c48783015205dc094837d00ca266c6c489990a5e14946c1853118ea1e7433c85cd03fa048c67e87cd0b8a0f5c09c8a2a8a631dcc3bc8065133626643bf86e51952157c2e68cfc86fb02a40bb81290e6a14bc293877b0b4233cc3bf412982521df2176c6f90ead04a639a874b06421e0c03282ed13360c844cc81f90f0a1e7c63a8cdf0cfa19e412a879905ee0be42e685db0ba21a5c3ce8661089633f409480450a610bb63a58321162a07e43d08d290f3107e6195877282ef019426c80a909461aa432d81f90f5e1e343cd87570ed61d0424389230f8233240848471154e1b5c1be80790a5a1edc5ef872902ee296c34882ed0d3514b62968a650d221a5c35b82ed141e24d2491c78d0ed61d5c4368c6d10921f0a0fcc1f90e9520ae2d08cf283f31aa429785270cba196c054892303f228543bd8d4510562f7c6514a1580ca266c3b98a151a561dc250ac52f0cba14941a08c7d0f6228543da41f98e6e07e468487431a8a334263ecd710f05248e63e886d0ee6248c6b587a09247149c67c85a10a4a248c3b38d730ee1248e2938cf90b4214bc32e865b0a4a34ec52389230daa1c92491c3410b42121c491872f07620a7c4774d3b8b9a178c57387c699f31ef43b48d710f5931f639b81f90bea3422354c77d0e961aa40ce4a9f894a1c6a3fec89500af015c00546a981521dcc54f87350d521ff45efc2b300ca26646a28167012206440d48aa1048e0a140f78663148d1ff60548773153e1ff45ef4bab91821c323fcc66111d21fe254fc6a910da1ce421e8b310cc11aa63c18d6b0657095457941f98e7a1d1c2658d50826b2b9c5d586788153019454f8d3b0e9613c426c81350efa149c29787730152360c4a78020815309a46c7877b0b4202a465f41358cba13bc13481350d0619fc17481f512520cac0708d8b03f21e343b58a430e1e127c5c241f98a5e360c2f5877e826b197427784f10a0a128c3548cf900561dac3e181f918fa212457384d309aa284c625869f0d9e04d267cc52509de09a4293852f1b2600843bd85a30f0609a467c85cd0ace3074091877e9b271dec2d080a90efd35562d28d549b23111c22489c89b1f35b408f82b9093e169400889089acb0adc6b28a989abf1da4521870c9abb08dc6af46a9849e1d843c982eb10920cdc57383f50d512a7e0328d3b0efa197426c8527153e36246ae874f0e9a1d4c63f84069abb35743b94a9f953e1d2a69ec1390b892a7e134807d0a5e2a7c69e85a319a21dfa54fca9f0ee5362e2fa8af11769362630089bd1769360e293877a953f1e0c3bc82691b0525ee25b897b153d35766ae87829a771d2c69d87729b0311441374d7f857624ea4e4c29911c209bc0a789c89af70bac1278a430dee1bea6bac5a51ae935ae33a8c7510921d8a6afc5a50ca1248632889210cad35765008778899b014c266845a82ff0d040bf42c18ba20b0255dca39157512962c984a4801b0a9c00649458a7a25124b5c96b0035234e00a842c89d7126446943b1876213aa5a9c34516a52eee12e8bba954f121c5534a25868a28924b4c01912d130562278c148b2b098c2ca4b8f80122e3a5a8c00916a1126e24d8ce4832b06543fb4b6d84be2db2352c1f50d49354e1a88d8a97fb10745fe4c7b85a631ea551c38315451a9e2f586a69a9b00c40dc4d4793f21c0a6a1c7790ebe1cd451187028ffb1dec59487fc9a7b34f43bd4cd18a7617ac2b38d790ad130ce17588e0905714ec2f5882b0ad1308e19b8c0a97b712843374bc1975a2f6c3cf8713178223022a5c38b0a952ce63c2876103f61c1257dc3fb0c0d244e57d86830cfe07d46a18d470655019648980648d571aac32c4ae3894219a22fac5f50cfd25264a4878480cb34640324ac19abe1d1a427c84f0e9a1e243b087051866074a4a2c567128a0e32478c7810b261c72457c74b0996239c39a484f9b061d4c668870a8a6318543a7867d05ee0be447686790f3a17342ed853b148e15a434d872102d2164c464817916fa14c4005802d0d2106de22488ae8123))) (q (q (ReplayFast.packedGroup 6 0x6542ea8c408d9b083c0d745d799a6002a2eac67519c60c9c2e68afc8a1b07d4198450b83ea115a243c40107510dde3c1820199da19fa0cac87104ca098c048c00b07be0242094c33b0ebd024629d809111c9014e2f587ed0d09000e3ba87730ef2014c00182af025209741858287009206542fe848704021e0a029c003032a014c2fe850b0f1a1ebc3a087b70f86324c21e848706ed142e3b98779032a014c00185fd0f061dec31a8394880b1694420419580a6000c0ca832118be338c24382af02520974185828700920804001819507630c843c1419580a606541d88bef19c6317c1e6cafd0f050ec60018311025106560298003137a338c62f8783099610f424381950e821edc1bbc24d14d506560ca83950f75065627184cb045a1cfc126840680a7000c0298b15032a1dca135c9911165065600186010252014c156886b02d20abc12e830b050e09ac3c18049032a0ddc3d987b10e4a2d642c988b286ef121c100426b861609741bb8b630f9603a61a3834501d200aa100c4cb116d03a61ee84b680a7000c02985a10d99014e02980030c0206540748772832b1f043df87c3192623b2074c0030c02014c074873d0f6210f465940e9890e153427187830996309461c88b704d6101a029c7730efa04a40018377061e014c5b18265128614ec00583df032a02461008a5080a704a40018345068e0ccc1d8843d00a61cf4392802b049a0a6c20288ee80a7000c1a8809109c6132c24388b702122bf439a878100a601442ee80e88763024429d87790b461b920cac3df11d6266c2e14091800618043c140038eea02440ca83cd00060ebe653878a80070f3404880030a1621b431a8195094617541d787b707621efa1d7c5d5166a0ebc15a83950a19175660187fa8a1b121c5d9850d0e190f36001891f0a150ec66498904875f10f45da848710de175440c8487087a2f0c3e38c030762273c4db84710b5a0ebc1e68aad0dc51756243886f087a2ed440c8487087a1dc45e187c7139e175c2ea84710dae0ebc5a6486f887a2ed43d687bd1033132c3fc42d585aa12dc2a586648c730964348450b81221864048850b000604a418b8b6d032a20140028bb504ba2c142e68933191e051c40c450b812218640ca80910252000c12e83170a16230c43786390176323c0b681f3160923fe57a871c90df0654048812900060c5c5da825d178e051c58285cd0ef620662aa87810b1e1df2402c7b70f761c9c2c98bec8c7309745dd82e50032005410289de832b04a40018639032a075e12e854903961f145d1861f0056030417281d715850656001812904ba142c52d84cd133204a4001825d0a16296c0ca84cd020223fc56c44cd8186240426684b88ff71f0c3de8af50e5d1f1631081c9174518e604881290006142c2a385490be2186231bc20502da07c456e46198f0603be077877c8be30c5c2f88ae5001517c658285f112d5142e0948cb1000513361eb8ac288af2014306432787be2392138c017002a1822048c1290006097422b82710b42024426683270a7e2acc061850b03ce17e40b4831317f6311c0ca450d887a2302285c25d0fee030c4d18bbb0502011a193c50b064e00240b08819002e0c5405d87dd11c607141a6802707c62f9a193c50b064e1352285c01502d2206226acac3003602ec5dd44cd812209c42d08bda864f17dc26640918ee609c4094800300c217dc2d082b501220c9c26685250cde121421e8c2b0ff21e0a266c56707f21332138c45700060c9c26a850b16de09c43b087910f1e1c7c3c985d10b2608ac65b427184e21de2285c2b3138909c613884d5856a27943c187730ef210f426a84cb0f821f1429787f889ab132c51f44cd873629ca22bc0030252103612e887080c30ad403043778a7617b41eb88e4867b168c1598abe84e3121c21e84e31771018612e8ac3158a0a1c0b480610035094e2b680450ad1000e3ba877d0ef204a4129800316d61dcc13887710a9a1864285876d0a761b92138c7730252094c00182710c1e0cf434e88f30bc605dc3e6833f8fd621c2138c12904a6000c5b5860f1a6a1684601896702ee178c3e683a082f3079c0e740038ebe1cd4094825316d61e0c19f82530ee61de4493838f0006163421e82ff049a23840a3856b0a4a1982001c487099627fc49382ff081a09c41bb854d000605e438e4377875e0ddc2b9440d871e121c4ff843d0b460ce447081470ad614942b98575081a0ebc3fd435990de002a0bbc5a102ed0cfe39a82530ee60cfc3bc40d581aa285219fc33f0bea1e0219fc783067b132c47b42a7854e043c286863706b20d5c17d82fd067e0cf2152c71f054a264412688c684e3176c21486388217042c28442538ef61cd449181290cfe33b42e684d50ebe1de43ba8773176a1e043be8487087a1334481858f0aaa09c422b868305d233ac12989d884e327fc138492389aa248c59ec7410e7e2d043a3492389aa1e0c6718c5f1246132c47b876895970f7c5654a2b9796002a491c77d045a0e5466f44d582522adc31a8b3d09aa1f0c3de852712452596132896503ce2c9402344d589aa31d447b876289ab13543bd8a2b087a2aaa26ac78d0f16149c3b082ff0f121354126833b142a02342688d90967b1d0439c87370e7a1cfc1ca874694cb0a6419c8aa9052231c42384a5b932a002a515c76b1926) (ReplayFast.packedGroup 6 0x11dc00583df0de6048c1cd8565103a315c14642ad80d626f4125853b0122019400182b712f2168c24b800f054e267411a81af02ea084410c85c50b9a0ab433d82d505ea1cdc57e873c85ab31fc33c42ad8e8e1c54052829d051d09ae1ef832711fa005c00a860c83b334443c64091800601ac0ec82ad01221b9422b80ab09f209ac66a808509ee1e0c373818d133a0d1411c87e1043a24841a282d505a20b741b584b70cce2a7424042d599aa199416a89ad0cce2d4a3f0c345042a21bc1748c5305c51b9e131802b068a071416f845d85d221ba135c00300d6076404886e508ae02ac27c84f7177a168458a866b0cd211e4124800b133a14f41a2823913e627c432b839b042a335c49f851c84930994061802b008e1fec07186e682bb1e34135878e812301ac00180910dca057412484439042002a124c4f909ee05dc65e4091855a0244035800318be1b9427b84f9104209220bbc345005502460018bbd02ee21c41328090855b0c4403541d980d60c440ec82ad080a18621e6cb5f05bd0766001806b06220adc37284f709f210140ec861912f2168c5de849708f211dc00781fd02ca0f340058265018600ac46287fa84cf1d1c1268266879b26741a2899d128a08d41cd81af061e006c10880bb05c5099e3a38715053a232a0ecc00300d6101427c84f706221dcc41081d90493338c0158345039232f400587e10b9a0f320ecc94f00d505660bd871a80d705640ec886d00d633d20ecc00300d6019427b815903b2213c341867f1252214406e84b707c6001c004838b04cd07660ec857308ba01f4124844314fe1c622b9c5a51aad076662a8573191a132c0ec484f95e20562423c25d191e02ec3fd44cd84ba1994410800b0186133427c8b5b0056011c40cc2810ff51ff626588188ff7336c172415d8a8e0f7c4ce8621150901ae0ac8ab700d6057226ac6590c9e083c12142a189aa1dea0aec75f02ba1364372415d8ef230ac3818811119901ae001806b02ba056424b82b50cde16342d082a117da13563be8d1311fd0a8612e8821132a1ff20aec75f0ee6056455b82a10f0605743d7873d0f6214bc427415d82b22adc0ae878285430804035878309aa0a843b0871f14fe1cda2dbc00b00ff01fc24044d58ece1c9453f873c85431d7c0aec4cb11ee1cd2035c1590b4a2adc3fd80030b6e09741598d57108e3354492816302ba135400b806b050e0ba4150886f8cfa19ec65685d3176120d661084b885431ed438a8771021e0a8441a4847801e09743328997132a002c65e80c3099a211c27c885b005608dc0d745b78b6e0562427c24d05fe0a643308d810cf920d619d8354903326345ab88190ed116de3b980030b4a355c55b857310221b9426c8783099616da410c263143d206633c88f7131a174c39f47fb800605642d28d570bea003c5f485731022346426c87fa90231dcc24687028ff71fec2b941778a7605dc2f18c1d14da330c4ce84b88ae71e243b387b50e1615cc39e47fb985616de284875f021e1bf447b87148ae709344504377856a356a0acc37702b2067221cc2910dbe31720dac7530f121d9c385873d05d6290a0d3c1d30df905660ac8377034e003c0da861887e334043e141b5854e24ec14b884f1581069e6bf861882b30ddc03284d902b206d424283f10872069c3be443986ee05641948d3e87e3003c1538d3e86fb1d841508704854f168c159837c836b0564001837700ca13e426c81b507e20a9c1d58481010a227446d43f192f20acc69f41d98ec21c1439b8a230e9906d61bb81b502b2019421c800309f234fc419877d0f021dec42e83ab09021f8c44e84b70cca16dc2b941b58b4633420acc3770326000c24b82bb1ab625e42c681d9189e1df445383ab090201cc1f882690ee61e046278947176a1d2c12a877f0ef6173c4088821036a056433043f18ff61d7a0ecc58d094616a40ec899707e115ce02288d087e31df43c0877b0a4e21741d5848100fe002c1f886f283b31de43af877d0f022cc43a58735066e18541758c23058a229445688e1128e0a64086803503b2039a221c07d0e910dde1bb844308af175422b856288870ddc221861912760acc2b987670f661ed43d88be10e7915ce3af87830e6a0bfc612444386ee2dac66a8573189e1df422188ff1009110e001877d092e121437284d9034f003c5da877b0ebe1dfc3b984430ef21b5c3c08b290b9e069c675891c8ae70ddc5b58003103221bc26c84f9010a12041d582a7100a313c593876b106a1efa153cc4f114e20cc153878d0f1621743c842a7989e2ed42b982a6801b123400645738efa2ca42b942a78f6e1da43d687bb0e7e1c342b9848d054d229e5da858d0ae61df2437c47f0fc612ca420c4550f2120661bb8b6b0006297c40c48358f821ca42e78936853f0a6414f871690332ed444585a70cde313c15a875f06761df40de8573106a17c23fdc33b0be21cd2371cd490e8917c614c88a680e3038c03845d591e21df222bcc950ef90dde001837704ba265c4388665132a17c40058cbd0186133442384f900562a0c0e48add15860c4c1eb84570b8d0dde0ca83770402317a1bbc3770cea065467180030baa198c2a385490016030c42383890dc6125c37284f908f200ac02381c9174e01c2372cd1900051b8e0618847099611f427c802b039223a456e45d586ee)) (q (ReplayFast.packedGroup 6 0x144410c86568307019400185a51b0e03dc27784f1005608dc007815303062a0c18ac65704cf14443344183846e13c427785a5156e19a428886570cb22b541f981ab04c6058e0f9817081ef000c03285a51b0e003c1f8823701ee0acc0d781b10306058c0d2c7f7062903de03283f1046e009400185a51b0e003c0a98ab7034a2a0c07b8d5d12ae06ac0f9842d0c15069603283f102a62adc25980bb034a258c28681bb05be092c1fb8bb515e6099a225c0770e01069611b80250052000c2d28d87001e35743108ad507e606ac125814704ce06941fbc7610f1e1e4c3c588090e6d099e3ce87630e721e6440487a0834b069413343f3804a00a410a8ad505ce0b7c0d580bb165d0fc600180650b4a361c1f8802b086206521f8c1770005080e2d28668834b06943b5874111421c3a0d2cd690ef505de0608c8682a7000c03285a102a613bc2788177034a00ac10183f115060834109885f0ca217e43ee43f187e202ec6ac860512d2006c219887f10bd0fc612e88e305ce2b0c104885e869f083432b41a58006069403241c5801227ca0bbc00302a613c427780650b42361c00782a7005608dc42f81770176071417487fb04ca19a4036851301c90716032800302a616846c3800f054e13c4277802b038a17341a743858dfa296439c434f9b0e2adc33d826a86432964380431d9b0a1c3a135c7710676303a0e2c2370b42361c32c851114ed054e032800302a610c40d281958a3e036425941538006019435e8195034a09ac01587f702a6211c0b08169062906ee3fb81c503760c565e8800a82a72b0c18a843302a509ae0d282038b420af433541a58b4236320cac0030b42361c007802b046e217c0bb80bb096505de11b85a10c0a006c6ae816515aa06aa090c385074101960018121015200b439a806509a60c843aa87570eb608b43ae4065800602a40168735055e019427884ef09b20fc40078b21054e17543b98177189e29f421e8b670efe290410186e10df505de29d8177032a06941068beb06e6047452841a58a760db41b5811d041e082452885c4832b0d3c318898906d505de29d881d063a0f5c2f68b4a8243000c09084ef09e209ac26c8311032a00ac62f83450f060c8c21e81a5148205da1b4cadd001506966b682b9023e127c48485a7034a0dc20cac00304d60c4409084f109b2065459b8a25068a0fc43b98c4f0f060da41f985d50e6a29f421e8b67064e080a1f9c2b718c10fc66b682b9023e127c48485a300210da6174877306d2305433d417f8572047c0bf40a38572028a135c12109b209ac00183d90ee61dd452c870287b3127c52f83b38b4e19a2156c49f10e909ae5b5812109b209ac00781950ee6313c15682a70baa158c53e8b67087a325410142ad8f061dcc4d08c450cee305c4ae8cbe84d7000c5b5849f032a07442ea87830ac61d7c43a873517c229fc3954121800604840ae8618846309ac3f28566824304841188347068a1fdc5de84b1178a002a118c7f70242253c156862b156608c21b4c77d06bf1cd4193c24d13d508c63fb8bbd0cca12cc2588c07031a097406080bb05ba0c6c00d800b04622f1218dc01907f61fc2156c00302ba0ab43c181210fee2b84005826306360ccc1a3834500560f7425a8813059e105428f811f06be35640bb8287064618b439a43238d521e6a18dc7f715c2002c131800318be1e0c6678b0712860ffc174830b0a32127c0bb873505ef093458941778e1e1c4c116870c827b0d1c0bb412180060574090878306362fbc5c482e905ee09743fb84b3096202ec6478665027a152a18dc82117e90be6298876a85ef1d7c616878282432ef425980bb09621fdc35e800300160f641e984370a3e048416ac49f0a310ab657087f7177a002a135c56b03e6159a11ac1dd01821fdc51541dd804a009c56541d1857625e20aec6830cfe0c4418d87ed07fe200c28f85191906127c09040919306319a001c1d1012201ac25180030bfa101411a8bd5105216343c1815d03ba324c65684cb0fd107765f681dd120a1efa0eec1dd17d908d60358003080a024458a8bd480070744001809100ca13e403582350c3219fc341832315f625ea11ac09103a2000c03284f909ee01ac3008457056e25e42d18497001e0a9c3b98235028e06b45e781fc846b2cc41338735115e1d4c497870a83a301ac001809100ca13e427b82ad03a210140558bd5055e265c414885508ee00ac11a866304c2002c1ef86f318d6100431d4235932a225431082390016016c4b189ab07ee084c1b841d180d626f415680030122019427c84f708da317c0158ce317c60c9c4cb82d5102209ac33282350a4a175444a804906d2132c1f8867d0cf2074417c82f709961be4220845f07e61a3c34b86dd089605f44a385770c360eca1b4c7c30e5e1ef469a855684d7198c130826b001508d611a899719c626540058783099619f433c82e90b9a0a1c142805b02c626ac00d836907ae086c5a442d5864e0ab403589bd0006024403284f7092e0b54331826b15610c9e156806b137a024459e8ce318be1e0c26583f111ce074216ac9950cca0f042a485b6855b024403582ad080a20ac2d08110855b14ec332806b01220ab45ea82af132e098416a855f17ba29442b0831f051a286c62b42d5800601ac04880650a7619941568bd504c2265c15784f70cde) (ReplayFast.packedGroup 6 0x6a415d800e813b00b4269802d013a1664037815d03ae07743fb83f700160f7c4bf409d80de057401681d7085a077418687f7013a002c2f783df005618a44bf41dd83ba175a2a5c01712e515262ce8889033619aa288c3dd0a2114c61318bbf0059144631388128a1b00a41e2c02706990c36152885b102a1612037c3c5061a01ba1e8c21b0c5d0c3633282d9096501be016806f0b3a1fdc186863d10fa06fe26981be861b01bc3fb802d0b3a18f418686230b060ee458d800a861b00b42ce81bf0012098c44c802b018208fe173813f077e161a0dfc7f7005a16740a2c4b1096603041528387001504961dc87d280df01bc01687f7078a0514092823f00160c341e884b5017606fa1d2c7c7195a19e20dfc3110c061fac1d28457129a0b7c0df801b08061054208858a88af11743c143d18052106c19083d1082e167c1878ad10b150c360168599069d06ee17b870a828b01bc3fb802d096212cc0608145005606ec3f58cae837706ec1888bd1070e0c3404d84a505be166461f8603040d051603787f715c20514216406f805a115c03744d384c62efa22bc7f7096618f43328263170e3082037c02d075201ba1b3cd53118d01be0378c41047f00a40138bc5096108d6126873e824b1fdc3138ae119f501be01687f70c7a01ba04ec235152e00aa04dc5870b060864317406f80de0efc1c384b080df08fc22b802d18822f4433284b3002a092c12e81250182022c037802b094a00445a88367013a026a252c59f030e161a22bc7f7005a08d4570845688bf0fdc3f34457877e26a41fbc62900550f1601683a98fee18f21c2c58b135204fc65c43698efe184c3c0436790821dfc4f287811a9610f44dd879917662eaa1b0c5cf0efd0a962c38ad50b0508fe01685390b3208fc5de866504ca002c5c385870b0620d45a8818708360f7c317423f805a166429c834f0fee00b42cc866b105a14e425082b51afe08fc00489f30cca0e6c152423f8a720efc11f8816869f12c4190c41b082e160a16ac585083e161a152c3a1180a2d4211fcd2d0b0d08ce2d28d8681ef03dc5d741d7803210b2016c003005a13b468e41c195060d3c1a641958b2622fa0c1c7c30f921cbc25287c682ef1ef43e487710e5e1a8c3e3415387a6100a08bc7c30ee21d1c397829f049a1fca088c7fb15ba291207bcc630ed501c603887fa815b02a43ea838481530c843b140a384e21432032c26510c500b60018065014602a40168735162a134c3a540a38006019407b80ad04ba21ac18582af050e2c54051800f1ab20b9410285a502a5028e6b680a30b4a0042056c0f700ca000c0888347068a05dc0b9802b166e0a8430f8457015a045a0bbc0030b4200ac21884ef022e04844b68605023a190208bc43109de195c1b0851e8223019400180f70222045c0b9819500ca03dc0888117000605cc01483c505aa08e44ab865719ae145c33441178472000c2d0885f19ae047430289590cd104460328003022e03dc0888173166e060a088c0030b4235b40078153022218cc21884ef0242217c4b6830f12aa1812090c51f06ce19aa08bc065000603dc0908173022e16340bb8d16815b10c4056804517a2147c1e1811d19b2006a0bbc907199e198c59b8a0f046a00aa08bc00302422adc6b68b370fee05dc0438117005610c432b864f047e182c5e883d108bd05de59b8235005610c422b864e82e716946b28d87001d048600185a11ada003c0a9817308660c3c0bb8651024208fc376816b04c60b7a0bbc433061e1814326811d01762a6c07241218b42246c090856882e7193c2fb8605061e047405d80e50a3e148c1b68c8700da2d54277824882a70adc6b18a9881ef01940a980f702ee0654032800302ee05cc0a980f70382084c106823305421f140eb89070a8e2b0c1b4423392ae194456187dd15ba00541fb41c180520f1400182d5000608cc5618433038108ce12e88e305be02ec0618205191d070601483c50cae193c10481c1054105ce0bb80f700ca054c0b981958c420a820b9c17701ee01940018ab702a60654119820d042e084c3c1851102e60a9415085c50a4a14c2152c78d0ec20a9439b417380520f142e6867b05d22b741508907075205ca288c315000508ce0ca817700520f1407b80650006054c119851105aa19a2119c17700520f1407b806500062adc0a9823305ab0a840e48907038218ec67b80c30a9508ce32b864f041208cc0e08a4d0c1614341fd840105be2b743318263183d07062f38963075202ec5cd854a832b05dc07b806502a615240ca82d50ffe19241508029078a00940e086f314610b5616a89a4832b05dc01483c501ee000c0a987f7032a1ffc2a582a08a9305dc07b806502a6155c10682d50ca105ce01280290de617a400581730a9216522abc003032a10cc55b81bb096602ec00d82330ca20874286894d0319152e3f386f300150fde0f989de82ef000c1fb8177069914c63ba86d50e690fde001806502a603dc59b83f70307060c015861f05410fde032815301ee0fdc298824303de07b40f18867054114c60018531086200aa298c003166e195416ac4570541065616a819488bf0f0c4c0445791a6258a1fbc0f702a6000c59b823505410fc612181e303da0b7a0c1c027046a18ca07bc065000616946c3800f01ee13bc278802b046e060c1598671035e))))) (q (q (q (ReplayFast.packedGroup 6 0x171c11fca330aba172a11ac49d14bd085664b875683ef157402241e39496118a0e0ccf10d06292c34a8468837f18a455a417f877e0a92092c81713e605ac00c83a082230c841c382a4818700b4285804481531d3c3a68bd314821bfa04ec0a90ec1026e2e6856717dd01c631485ca80df06fc39f4065805a01bc04d85430a8a150403280c1020205da032c02d00e2167404d806f00ca0274414866b0cd20ae431e84a109ee11e4124409d80ca01c455b802d0b3a026c2a085450a86198c037863d01860774014862513321fec04e81110b12216c092411188f611dc02382810cdd02762a58c2880cb00b4038859d00de01940888b3680cb00b403780710b3a099c27781c1013a00ac0328209110d0276016863d013501c6038809d005a026c29c85410cc601bc0bf84f70c7a030c01587fb0622115a0bfc02d00e2026c2a2854300de26646094071813a00b404d85390a8a198c03784ed09de210c008817f011218f406186370056011c4358070813b00b404e809b0c7a030c2a085450cc607743fd82e9005a026c29c863d0b3e15040f18bef0b6d078e3f6816f90062b6204ec06f02de027420e850108ee19a204ec02d013615042a285430cc601bc04e80290016030c0eec34d02f105be016809b0a8215142a1806f09da13bc1df809d813a216c1e88588813b02740158589001604961088064813b237410a80650015026e016809d0136049403784f109f205ba0bbc02504d505be2ce842b10ad0496016806f013616740568125113200aa092c09d005a026c2ce806f015a0a94092850107760c3425a83150015049605682750223189411c888712ae145466b409b80de044408080c101362f2c33282650abd026e037811109f20274016809b004e00241df81dc813700b404e806f0222040418880f509e2009404d859908ae29a41b781e3039d026e0378111005a009408080c102f21fac013809a8223027409289bd00de00b40b781770b3204440fb8511005507de016806f013a04944de816f02ee1664088802b137a1664088859f040d05de05682a5046a14020b7c02d137a13bc0b78599022200aa0b7c4ef061a117c27781f704e9049604e8311005a134c01681770b32180c022859f013a01bc0b78783024a1fac00580c3047e13dc015845d0ff508fe2808999040f062c65a4125800e0494015823f170e14020b7c02d02ee167c2cc8cb102de180c04e806f09da13bc0158345040e098c00583bf018a0192131c09d005a01bc277802b068a05dc2cc8603008a2fbc2c6823f070e12dc05d801b080614543328c7b06de1e0410f8cb70efd08fe1a280c5071a12bc1e9851c82ef00b4269802d00de02b4186802b02ba01940eb82a5013a002c1e6838702ee0dbc289866882ef12dc1698664813b01bc016809d0b3a02b40bb800904c6226401584f90182040411f4177805a01bc04e859d015a2adc65881770c3a0e145d280bb0aee0f1a298c33b0ee10f1e18681f7005505de016809d19622adc0378177018214c40058121005a01bc04e8177004a030455b859d196213c42c185870c1e05d40c584b7078e1b2c2a48595101621bc3fe8baf0ece1cf440487b08b2b1d1c585877082ef1674056830d02ee002c015831582ba01920bbc59d015a001c01583cd0c4a075c18a40ad883a10842c1409d805a134c01680ad19a602740bb80250182002c426862f0b2a048453a4595815a02740bb802d19a6002c04dc121013505de669866502ee002a285c4010e5905de34187ed18f60f4c25b40ad805a134c0168cb1013a01bc056859902ee04442ca802a846b0eec6204111952e18a40e485cb095e0f7c285811082ef00b405685990b3e32c40bb8b89175e08d43a287430e661a8c38b4235846a05da2dbc67b02ed0f362808b87054902b6056809d00de00b41e685b70a020a941868cbd170d16de1e68cb100de165606085778a62157e005855787be2872298c0ff0202259228fc67d0bb22eba25ac5010db20a921e6c0ad013a01bc016809b079a00944cc815d061a01945c343cd813a01bc01580c102020484135c7eb02f305e41734121870e2872056c02d1962027403784ed09e20a94186827503ee05740908065001619941c0824b13e615ac2b381470b9a02b413583a9893e0742056c4d90752127c056866a875325e40e880ad852e02b20fbc6290392172c0328a1a824300b404e806f09e20c341528cb100560574032800b07020e1c0eb812102de180c037817717120ba425b81f70176006c133840283af083c105858482bb084410a8584824301bc2768bef005a13c404e802b061a32c426c8187168a083c090824b0cd6361c14b800f04d606ac0a380ad9a1a02b43ea8736824308541e681d6813b01bc0168029196a107421085830b3e2c24332406f805a0ea4037802d013a05742ce862308620c8432b851f0a3212d424f812101b10fce39f87990c5a1c321a7cd4b0f3d08d65f787d50ebd0576016809d00de25c40ae82350b32180c0228125188108d6016834f013906fe3c582351abd027601681bf01390e160e185e90b8907761318009000a00941a3862f07090276298809c828b2b6c3bf409d80de0574016809d0fee002c0a2859f0b3232c40b7860303ba199425980c105ba00ac5e884b103ee0e1c5b041dd900219920a2c02d0fee05120ebc20f07e6) (q (ReplayFast.packedGroup 6 0xe465d5879886af100423143558746119a1a1c4fb08750426387879b0f1a04243d7431788c6119420087ca8347068c681834c86270c5c34143038eea1c0c520877285e717644a542ef86c21dea152c59b0a72161a13cc17b0a65042603b8108844f138c13c422385322bba10bc2b31151066623e848109f213dc3f1802b113a1fea0cbc5050f421c542458216829711ec07f82a482171cd422785050e0634fc0328777087e041e25d868a811f16dc3bd8635111612ec46a88110e061c7426f85090a0e042c21484270546041c25d843f08b2116c1c9804b011e052c0cc8197044e088c1c842898a722734141cb4f0b0d09f624c846484f3122c1104217842e1c5213bc7670e1607ec3a94217842e1dc2121c7970f4212fc3ca41a58f2e1e8425f81a50f29085e5e1822083b7247c42b859d1052011c06c81db042e1de446f8491093a090c380871b0ec60a8c03b82770dbe1d2213bc25d06a9090e248849d090a1dd42718703044325444cf421781b212442ce8595042e00242a18893070211a413e8664842f085c2a2816d00320e8c6998468842f275c57b813703d607cc495889283b7011c2ca859d105219ac1408277042e076c552855d00120e0444941db83b6006464d86aa842f11a406c41db89aa0ff43558ad703ae090a0e9c7610e0a074c3a640d990da167406c8377008e20a413c828304760a242ce88290ebe011c11d85950b3a0ddc0ed87050e1a1c2426f843f129617342e982170e21076e2ce8377131e011c11d810f03b61e1c26f88110a11076e19d810f091a0c0c33c85090a1e0d5c1f781db09be1394273869704421c8a144c7150ee21e4c3d5810f091a137c28442838b3a20a4023859501b21b0c032828318a21e0a141c541187909e60238778842f12ac2a0861d143103ee07d89b3175a089410b88c10e9d085e5d689b31182095437c83430c3a173a07dc9b3175a089437f87050e1a1c1c384825515a614a4288861d0e21036606c82b511510366023859d15c5011e436859d1172011c004854311260e1c06c861d0b0a062c0ae85ca81b316743348499105222e402380090a86224c07d806505e620fc2ca8783044a0ee41c3866b052e085c312802b1892029c06c8712842f16140ba86d481f716542ce82f3107e19a424c84850f0603ec3bd87770efe130c48240d98e960bbc2cb40478b3a22e441f882901b2011c10b85451631085e2ce8595117220a441f866901b2011c10b866b050609e413f820503fe0a5c24c848505e605b44498019193607cc2928d0b0cb221b413384b105121b3407d872d0e950a2617282df01f22a0a10bc5830b1215140c58af7041607cc32840d9877e2dcc01486e0808f16743348499090a22e441f82f3105207fc37988930cc621b43a18065042e188c31280d902f2077407e800b008e012407d86e70eed03ee3c2894915221e1a06ccd5901b20c4c32080fb0a05085e2c4818b0416085c108895705111d660c585888e8721b42ce88b90de6224c292866b052e19a424c883f05e620a4366874b186a1cb6112859705de0cac3d046cd8e9616542ce883f117219a424c81ff10521c4c05388930a4a1be439685890316082c443826709660eb636683ad0f091cb631186250e5a1d843c9878f1a461e2a396c3ad190e00aa389c9350eaa1d7445587588de7097c5df46e795121e0a189c28b18620c4c372c43309a9165627e85948dc3188c5bf46cd875a21822cac6cd0a72167445c866b0b2a0e0444482790cc91b763838797119a1d8a36cc77109861d8236ac9ed0e95165629c88910b291b3629c88f48d8f13d424a847e8d8b1694419426384c61cd2354c15110ca009c5aa4695961a31e433d468f83ce2c94170468d892227d462a8b31165609bc17f82f50e9119c6240847d01fe186a315c4910c55194e39e87670c770cec2f841518922054231bc49113ee08d42cf862b88c618ac0a8c151103518ae248861b004e03fc4328b708c372d54232460b903632142404603893219a2260c16900350c8609b89d682171304085423b92b61eac3da84bb0f2506be19083e2835b06bc0d6823b02e11386331838c875b10fc21e8794830319fc1ff85228047060436286c70d1a008c22384e1075a11c2197c5390b320b54197460189222ae45198caa8283050433182d50b0a18a42d98a1d005517f66838b7c8b2f1c0412a85968bf322fc38e45f780ca1d2a2f4c5e9130e19422f3c59b148d175e37f82f70e61173e3308877051d16de2cf88b88b2f1fd43b1445d98a211722cac5390b2e160a2a4cc6f0a9115de51c8c811575157e09f818a8a931e243b0873713f21c1228ac54511290dae0878702865f14e452b41bf8a82167c0df40e186d60dc4187881d03ea03841974511887a19841478a270a4a21e2285c7b10f5a1cf4458872480bb0174234403f807e002a25ac5390cc912be3e385290f7912863a1874512ba1d1a23cc1b70cc111de51983a30b8e0ff4104865288bf003c0d5445d88ba1d1a118c539064224442b3827104610e861d0858888bb1d74605877088af14e4215c39d177a175a13dc27b00bf017c1aac665177e2dda086c10d06a90f4602f863c879b167c33443c7870e264a1d0c543077d0e162cf866a862b25dc31e430d893a074213ac02b15aa1b32135c49d159d099624e82bc84c72c343a542499466) (ReplayFast.packedGroup 6 0x2fbc130806504c61e0a2a4c73315ce1cc21e3c4af0f261d74674874684c316dc01641af80521d62088c25f04c101fe31e857d00fd037608880070a9200b433f83c70b3214e444b85ff035e03721e3c00d0a92019433f868303ea2bec25b80a705d20f1a2e9c54900ca1a0c1748837100612dc05383c7926a1d2a088c549005a18f408880651932044406ec4b701ba1a0a088c67f001a152401683fb0222166430381f50d05044608883c70c2e06ba20dc3bb1325044620d862f1a16009431e81108a9305bc35645338172002a0e0c00d0f0105be03281e30d0612743f6816f038113be15d838489ab1ccc12684d489d7168433444d5939e1db213cc5710e661c5c479833b04f11326126857105320cec08b828f05fe26440bd867d09861c8a252c40500f90be617c877088831bf401086fe832b065438e43bd8cd229e4336431b94861c0a085ccb30f61014e31b87730b4620fc3bc894f00a6168c6ab800f054e042a141c5a30a7e2e3213acd531ac21cca029c6370a7209d46698053171e002a029c275062618dc2d185391aae003400483bb13261294141853900a617ac1cd889b0636100a141c8dd0c5e009c47d42758a72253c2d18d570c6e003413a8587001e06c448b828284eb003431b85a3107e355c29c83bb102e051c0b38441077a23e40078275052e13245988d0d09aa232c39a44d58dfa30cc37f44c98a921d32220c6370a72168c1dd8283902e066c1c2426184c22e1c14143e3801a1264275866c864b01f438c41d393a21dca006c86d001a1cd20dac723087e1c7a0d3c705087e1c22006c00d0b3a069c18885d30b4a093438e829b0fe61df20d3c00d0b4a167439a871d0ebe1df4126829b02f6231a0a6c2250e9e1e5c383873913f21d8a064c4450eed02a6359877680df2304388406b804e0094319400d8d0621b4006867f0bea19a44288325156e01ac24f8d270e6a1d2c38e86f70ebd01ae006886d0cd619fc4288683064a0af201bc73d0e62069c399400d8cfe1a0c487886d156e17ec2fa862300de19fc4288683064a2adc2f2886d01ba17ec03584d5156e21b433f88510d060c946ba866b052e0894037800d0bca17ec06e806b0bea19a424280a916620ba40648533052200dc59881b50bae24d40e984bb099203ac22087650e760534058406b80d612dc259841907c6150c48b406f801a19a455b849509320eb448984f1005a13bc133880f110200aa006c67f10a21a0c1928ab70bca19a46ba886d05d217d40068499166201bc330400d8cfe21443418325156e19ac14b8d7510da064c17485f50c4a0032037c5e700de14a43b6871114861e3a006c06f166206d40e987350e0600343af46258cfe1a0c55b886d121e17ec2fa862388d22a9456b89168baf175c3a645978b2e1d222f3c92d0e7d02a61d680a90431174e1a0874a8b9f1e6c27487a6829305243d242198dfa1cec39c84e91181082e10c820b0ca10a0e14185828b370cdc51a44db89b623022cac2a30fe506c629c82b302ce179c0d881ef02ce298a287c0090a7e35f2272c4bb06d714241b5875e899b168c45c405b80b6002a092c53913e60a2409283b91809123615a849f1451117e210850088af0e0414444438a76178c33943e181be0f161b68373041a0912029c59900a633421c8c59f1aad0b7e004854513ad0b5622b89f2838b0b542c389d7180a071207ac6450a4603d428c421b8e7622f439b40998bc617942e686210b6a187c30e863f0c8600ac07c80f3043602643de87c305be1d1c1c883490a1e06440b188d90e5e0d140d443918e8e1f0c3de80f306e6236415b872e85bf06f44178348837b097417240998c3a17944b185e30c42187c015821b01e603e4321863f0b6a0b7c0de83490a1e0b940c8825d02c619ac3348345057a026407243458576117a0dec0f30c8617341a38373068a0e442e681bd161a1cfa0dec2b70c1e17341e2859103790f162e68b0d0e2d06f629388d903790e463aa8731056e236438c43458c8603cc41742df81e603e432185cd05be0d1c1b982af0eae1734586874085bf0d243b582e504ba1f543a0421b8b9a0ba433d87828397189c4b7410984ba072c08485410cc9072e12e802903921fec16f821b0fc6072c1458287104219941a2816d09ca151c2488019135e01941f04345805209744108665090205b42728547099a00641f089ae839709743fd803d132a110a084c10904ba157410281cb051619942a3800b007a0b841e2802b07120e42084c25d10d60c2c1578205050e0b7c24682e5068a00ac01e80db0212031a2aec2e505be03e41a6414d8d6e1ae4348814d0d2514ce2d28a610cd2121429987610f122334382453394c2042c3bc451189322de423289b918b103de17f80f68a1f072c66e427596f6009413a45038a860eec0a5c47d09e612040a5847c89f315a42b381691095139e0338464840f081c01544e583e605b226ac77709be1de2246c34705bd11ee2c282d50c5d0e46080891883d31504015811103d102d605a84b684a30ae46ad41d5893e215a084c3dd09ee12c207dc54103a902a61d689b3175a0e4412682690cc2027405485270212354c21480fa81a7053c000825104da034c4e5443b8ee222f43b044298b3a167c01044018d060ba417b439384d20bac13683931af6156a1f7c765147a1c8a1c9cd5f0f15))) (q (q (ReplayFast.packedGroup 6 0x6063f6846b012a06021d0c4c310910e5614d82a30df90e4e6928552870b127442b4373857a22a21b3c41d082e12c2197c00d0f050cb65eb877a865703ec2f489fa8593126442b4289932e34ca141c49910aa2ae42738939042f0ff410b4263893a2bfa130c49d13b9097e29e8d32848f124400685730d8a10142d28275107e1a32122c49d0cdd086e135802c842f10dc20884f308f9023e227808e826b19d409a420986a20e4a0f4c67518a105de116839482bb00240f4412989c611d208ec62108ed03660048282818f02f40bb40b7842e0362005c0b7001502f605e800a80b30164005403d807a002a003c007018d001600280c6810b001404241198e0a1c245458714822f1c8c261871e81931b643b240a580da17ac2e680a50f0603843b940a5814a168c4fb80a5061a02942d1860300da03243ba40e1917a1dda052c0a5022e17ac03680bb14a217b42f185cd01c20464131821b0efa098c12f815c81c302942f580bb01c204663a387c304be1cba070c0a500da02ec2e681290e7a1ebc12f8724814b17ac03682470232178c2f5806d0176091c070811704c220fc1998a51023a082468f8289014908262f785ed0bc614ec187894306de27cc1228a6f041230742e54261848e045c05d806d0bde29442f685eb0bc630241878119023a0f1433382608233173411d832c81c3178c2ea80110666045c05d85ef14a217b42f585cd0f02046415c82c901c20db410f80e3089a297469c42c985720c3c1e24289966202fc2208c190e621d4426188a2848f178c2f68a51022e098c03685eb0b9a091a131c49904c304744f742478f061de4094c94b0eed045e2f585cd0bc602ec2ea8129022e091c3b587330e36097e12689da848f0a7c3ea823d84f21d0211bc5d50252045c11b829f0cf202e42648278846f1d9436c8678845f1d9421f8760810f1e6c2c987208087010c04340c9819208363bc87770e06122c26d4189931e1c04151871a82bb1cbc38f88bd0e4502ee2068a510bda02ec033815d055e2074146856508d10576266819c82831f043ab87290e1e1dac3d7822b0b3502ee2f5806d14a2178c2e6818902ba16342d186110cf208ec05c8b9d0176130c1be814082bb13340ae866a831317b440e82af0bde29442f188290b4615841f0828c814b1d743e1872f0e2a029412a859482bb0a5c15786110cf202e40a084c30f521c8c2c980ba828326440a040bb8f521c8c3b28615117d02e65d0878c80e30dcc106836c80db02ec036815d00e202e400140718176057405c859900e201b40b18ae2826b31fc57381350ec102e629d80b9031101c629d822f07be2b841dd899d018a01c2117c53b0313199427e8aae82bb17ac3c180bb0b9a098a0a0c74d1a3e26c205cc3df073a33ba036c5ef14a214ec0368005000e02e425982c90a2213b4278802d0b3205fa036c5ef0a7601b40058ae107be2cdc288802d0b320574038406d828201b412f8870828317bc2f6853b0f9609f4016859902821992036c5ef14a212dc25982c9149216cc276802b031200b424d806d04f906260048189065d01b652880df059217b42f1806d09322e1205dca51017612dc1ef833e841b08345ba420f802211320d6ca33130a2a942e1419782aa15520b1c82d1afe166429c849d10e6049609289e70389054e5048222824300241dd828881ef020424c820300d3037401b861880bb03dc33d40378b3e22e404083cd0922167c050800f006e0adc02e81750e6a01a414e870280d312443818b0300ee1dd202ec2df035900de04080a1079a1264248859f01ba098416f838500d2058c034800f035608dc16f823d039e065c13a81210b9a01742a581530cc61574598820f146611a40248c8d0cee09bc01b420f8a8612c450e8bfd0343203c2c44121801e06ac11e81a100bb006c02e858513ae161c090880e80bb18f456b805c8343003c0d5823703420fec5ae8a17096d06862a5836702a716144eb86470732054a0b1c1a102c605c400c86aa80d3065c16f800f17de083c0d5894116be05c400c801500d2198c117832a80d3275c2c38007070201a4234422f93322b5c517420f845e091c014820f0742075a117c6b117de065c11781ed08f60d9e331832b8aba1a542a44261879a0204050817504ea09820cbc1970f690986248849904c20cac12683670e021d8c1d2c07716050cae19d873284c30a3c12681878e661bf439c82270e7902b66738d308143127415d8a7a8103098401683c70102167c0148187168a16242a18391077d0206040832b04c20aec016859f00ca037401583a50142085c598845d015a13dc292866118a230ea22ec065005a167c13082bb06560e94050821701ba209c112845c874b0aec1d2408184c20aec01683a504c20204195806501ba314425743c786560984016806501ba175c1198217101e0f1c040c49701022a521e3cc51078d0e9624f8a7a8143019406e8d5b01410cae130802d072203741308405005a167c6b6806501431e0c0508bef065614a41d2432b8ee61dd457e843d0f9e1d4c3d982c10f6109862eb840500ca00b4130832b0b3e037441f8c5118a90cae130806501ba2cc42f285970e62179c19587388b2f089459884af0b2e17963b08785133e1c122cbcb310b2e228438145979ac2165a0cfc585033e195a257c4af0eba30ec37c45d781ba) (ReplayFast.packedGroup 6 0x4642a680b9005a0bd433a81170a8221ba08cc67517e2239a08bc0b9005a3194591854d00a20bd433a82bf161a21bc2e6861d022d034602880b9005a0bd433a82bf161a1734068854d18ca21bc3c885410c3a167408bc32b0b89034617a8b0d0b9a00b43c585990a7215a40a3890b052e2baa028c0d3017200b4134805101a21e2c42180e78b3214e441f812481a3014406980b9005a09a42a68c650f2216746b681730e0a045c154871e80a3034c05c802d01ce319402880d081cf034c05c802d00a209a4073859d0b3e3282073caeb1ada0be4386405185ea093c14b82b7057220941378117028e014408c870c817302e4069c0130ebd02e633a80d30172207c0738297056e20940a381170ef604662cc85391112205c0048456822f0bd4127826f104a09a44be83ed0ab5039e05c8aeb0ef63194068c8a90f0102e600980b901a21e1c3d287a70eca039c08b82f90e11045e3c38d6d015616841d687d10f51039e33a80d38476239a068c77305ea2a2a05cc77d00260bd4127822d0a4e19841d6822f01721e1c3d480d1036a2a640e388e681a305542c8845304e502e621f879111ce10fc1d682f50cea093c13482bf0476129c0e382c715320ccc2ad8117023e242c15487048027093c3ea833711ee1734625886903660efc009854d065a02e408c80d10f1a00b4293820f0f0d034612788f70faa173419b8c4b03660efc009854d065a02e437b886901a20fd45098269057e034c25180e706f6141419240e7849e0efc1a882f504d2169410a849901cd08563378465052e254a073c49d1a85034e47b87d50b9a0cdc62581b3077e004c2a6832d023221a41a880d30a9a093c13482bf07de085425389b481a70efc15f85a5048e180c1df85a511ee19d44d98243002623dc19b886901a21f541fa8c4b049e284c17a80d3052e20944ea8697025a11e2069c7d50b9a0cdc62581b3077e004c2a6832d01720bd445588f710d203441fa824f14260d4415f866f048a121414c8277044228140698a1101cd02e61a882f5049e113c5008a43151602e401681198a820a0a05cc2f50cea0fbc3d182330231004e1df863511ee0cdc43480d10faa0fd42e6824f14260bd433a8299104a09bc34f81470dde17842d4832d1262004c2278451005a273c05c40138faa0efc31a824f066e284c47b83f510d2034414c869f0dde17844128c4b0b561b04096815b0326004c37588f7066e21a406887d507ea093c56686610a0a129c26b43bf91ee0cdc43480d10faa0fd4625824f14260bd434f86c10f021f5c1df829912150efe096815b066e278c3c043718bb21e021b6ca990b4a0adc120849d1279083e253866082d30124139814704a615bc29d8bf682cb301c36584b682c3109c26e850682bf14ec0af82528277287428084b0816b038c05a83df185d04e60f8889e807f14ec12985fd0272199409d803f08ce01143344139892214ec1298d7707ba17f41df849d0e960f5c09c815f00421cd40b48161041d057e0af8165041f006c29984b2827314ec1298d7707ba17f44cc81390b8a18c42cc8aeb0b0e30f40cd82bc829305243868a590f3107b61ce833e82a3024c0a8415389222dc424080ff02a5016602c8464823f0ae408f837106da2e7c0f6801b01c6083a0f1c1e30059042e08587ae810f021c53e443b8f2e1e8c1e6873c882f17444a543ff8a72291a09bc56b026e27ca0ccc3ab03310c6624b86688303126433683190d0606041f143fb95f21dca1f2c7810efe1c743bd82ef0e6a14a40cb43cd888a28521e0c5290ef50e3624c885486ab1d9425f8770860b125459d848109ea3482090c59902410be617a82f684b7166412d41c7892212540e340c38a821994558811107be0eec06184e0850718742e240558c262b1a000c0550002353213cc7eb0969097e29f825e847f12fc18241598e821c5c3a2859302b108f60b281aa840f01fc24a82071676120427a8b551219081e48689f7040e01fc11f838111761aa400b857d047908fe24a8462847b2c5c01f8664840f01fc141415396aa34841aa41099586042203fc49510ea01fa062c0c5184e0cec54f8cba818b313c33c85d10eda1efc344872a80ff02ac3c08495023620fc062866d07b2298403f8153040e1d2c10b87330e2e08ac34182e90de9085e214874a840f125433f816f090e080462083bb08fa27041c684f307c9054e24a848f012a148c10b8ab8818b02ac08d883f018a167c59e82f90f02125410387d70f6e23dc06a81530446114462f420785f21ef43e1885d0756120403985310be1031660484950cda125408d883f0b4e01fc11e80c517de3112062c297092a310441086650776092c23e848109da13d410380931702031454b858b0b9a08fc0ba8493118e10ec3b2423d8e8e1dc462083bb090201cc31d42378a82310208dc495023619a20c1c0e305c505663998741053e09e208dc5990b1a12540e887810cda02ac14b815910a611fc3638481173213cc54e88650782002411e852302360254003849307f615b43f886ed03e21a1c11b83cd18860b8c0c18b4306661744126872b0fe61efa1fdc5cd0bfe08da1e6c3cd0e9508f621b83ff00321fc20acc4950cda0a5c05585990b1a074411e80ab092a07442cc80730cda0a5c126829305220cec0ac8c26879b008411e43c79a420f021e2c5d915cd)) (q (ReplayFast.packedGroup 6 0x1d2c06080dd0eee04ec5da824f1846198421f84a900aa1e3a09dc0dd0eee093c1a8815502762b4c29482830e2104ee214883f0ee903063a581a70ee61d2c134835102aa100413a8707087a030409d8218818300340108683049e09a41a88155001e10a40df80c115422d7c0d58175118d069e0aa81a71a821c120d3c4950cda0a5c0aa883f05d6093c1048a430b3e04ec38781a70a4e1b220b7c783062608040b78b6b03021ddc39a877f0ee6093421f83c10cc101be3c1806f042f0c443af406f8f061d7c03782f082b3253c2cc8603024901be2e98777137a1d2c0ac838d10aa299c1d682550eea12140aa84e9137601ba0acc54d137a00340ac86030932163433682b707c905663a587730ba61ddc00689bd0f021cd43bf824f02b222c438e4159887e210c4e7877c82ab003424f82ad0f02297c33682970572056410b822b0e361ccc0aa88b10eda1a0c10082e912161d2a115c00d0f0205641ec849f0cda0ae414b8d8d0b1a297c156822b04020f92115c74b044a10a438b822b0d060ba41a94159893e19b415c800d14be1e041568b6b105a27a43a5815904da278438e4217893e19b415c800d1b1a163452f8781055a0f645fc873f042e080433f87b90b9a32da136c76d0ede2a7c3b542118422157a122c83b182227da001c0030b3208c429c806507fe0cf413888fc83fb134c29c859905a907de30e81ff01f617a44fd8b33101900fe036803e836309742cc859f00ca19940fb83d1062a199c233411d94aa1402003c155049a0a6c136400584ba0a1c1428205037a04746ac80db000a001c02b415f85760912091c3870245025e2d180d90566059c0fc81b1001e025c0af82b117220a3455882290ad607d41cd80bb0c1106c60b385a3056606c40fe4123876e048a163c4e10fd50aa629c83210ad10a763818779141a1d7a141c99f0ebd09f6248882c847b075c0e742278932180c3418a8d0cfd0836699846483cf189c2e5417f805200940bf41df8e66077c39c41cf8e161e5c03b8652830b1c0c3bc875f044e1dd20b2c20d0ee9050e0f7823c8183061416f40b580c60392004c025018202d4004814302ca09740bc810109720e2c3324165828602d400480c1039e059423141cf8d7a127450e8143016a009c4888469039e005457f41438aae02d2063c32d0cf102d606084b3018e1fac08080ff016a2872063c7eb01821af408082e70286031a05ac0c105c2079c1eb8bcb016a006a0e7c009004a073c50e846914d20f4c3f680e3061e0cc213bc23b11da19e433e84ad095617742ed80cf06f210241e7427386261cd20b0c9b3075a1dd4330878113ca1dcc3bc84710eee12ec0b08735137e101a0ebc1d70ee9043617e810c84c31ce4222873a817f1d2c59880be84a71e6c3cf861503c5091e1978780848301dc5748a910e75086619d8b67043218b438142338b5e1c72117c17b0e3908563d082230e71083e5b4877483c705ec2ba85790cb619743ba817b17721c0c2378d0e83bf089c37e41d78e06089c3af41cd8b42181427c41cb8e721d8c47b87a083771cd42ac8782837305544114135826a19e20dac5a70cd506ce0e583f682d3130c67f415f8b3221ca02dc56b0ade198c29f853d0c0a016c145413b805a12640f1412d84ae18e2085c10b0e790476012855c823300042fb80c9822e03243eb801c822f147c33c40d38ad60e0440b40d185e61dea05cc3bb0609014635385eb0ace35dc1fc8a70809b155433d814705d22f1a022c5d90f1500763c584c30f49004e32786510b0a160c21881d71602062a000c00101a6014400984990cda0adc010401380a20004009801d008a00e43b4404580020144009801d05ea093c022871b053625f2022c49904d208cc13a8a20803b000402882f5049e007201cc49909d5007624c8a9913a20074137804904f900761348395053a1bea000c779009a014400982f50cea093c1838b0d0cfa17341fa80010a9a00740a381df1236110c34f86c1159a064c1b6815b06aa04b45168b94803b013400082f5161a17340288013049e09cc0248469073e1d7c2d086ab04822b32000c2f50cfa2c341fa8307009a18d4127832d0b520004378834114250006586832d0b520bd433e83f5060e20c4026805100261b4400e87650d3e1a4c36786af0002051c0aa836d0e45000622782f5049e242c0008272803b2c3419682f50b9a0134028824f057e063c00e8273009211a44868045074628cc08e8c01002e006409d84b7143a108457681cd0491007658682f50cfa1b442d483f5060e20c4127814f0aa21a7c34986cf0d7206e41a086f9189600e400e404d817231943c0401d809a007405840b98cea2c342e682f50cfa014400982bf01721d9c3b7876906aa257401f876c81731de405c82f5161a1734028824f057e20c40778acd0b4627dc3bb816908d20e7c1ce80d10a76057c2b4899b133234f2068c05105ea0afc4188acd0b461ddc1278b0d0b9a05a42348935014e2e5205cc05104d202e40688341085209844fb83f281a31e0402882f50a722c342e685990ad2051c485824f04e619f426883f5089e257451b84cf0d261a843578001853a000205ccb0d0b9a0bd43d685990a7215a413081470e160a74485405185ea02e401680d300a2034408b8a010231047e12d8d7904a504663d68aeb057206ea08bc05118ca) (ReplayFast.packedGroup 6 0x22401280fd02f2331a009c00300220ab40238013009e12540258021010a009c27a83891675012e240847f09e60e22010c0110006011c02780210026198c227802d0eee0ab4041804b004a2d5414582e91515012e24a80b90862012a041c495055a1f8c023891f031a19b441f866304fe08140b682e5002a07ac1a489390c8a10c410e804b871200ac182808280530cb445e4021802614940088855090a113c0018047005a1ddc26182af087e1fe2009c44f0022000c023802d0eee0ab4009885514ce121401040138026000c0088047092a113c0168777009622f200cc0190dc9004e0088003123e011c15680130866013c0148109054100a60018011008e247c0ce4013805202fc0088003008e113c0168777123e0a8445e85cd002502fe0088003008e19a4227802d0eee0ab432280b918e6008601088bc817302e427a852101e211fa05cc02b09e61462014c0110006011c227802d0eee130c012802916ca031a014c44f0022000c023802d0eee00a41578855047202e432a85cd117902e628b843305d900a601280290022000c02382ad009e125405c84d916760f1c23f40b9889e00b43bb84c3087e00442568cb102aa1d2a027c00300220ab4639844f008e00b43bb88bd00060044023844f005a0ab4010404b80060044023844f005a0ab424280218eee130c21f845b08b20524381854f0bbe012c027866104ae294a009c5c5167e1952008c003017e207c05f80110cea004c01088430c31008600980030022113c39a80210e9601943bb80cf098620fc2d380b9046e031a009c0c90eee10fc00980d3942a1cd2009c00301921ddc45e85cd0022130c06380bf02e6149400980d19b061df2009c8570b3a187424a8012819300442278003005a019442b859d0e961254064832d16622c342f38af30e7103262a081f6817f113c00180bf0192034c1de849501a21ddc01685410b3a22a430e81ff057a067c1338ae116e5034e00180c90cea113c0ea802d0eee130c0dd40c980221cd4227878101920194000874a819319d422780c8817f1cd40088675089e02fc08c8780817f000c05f849f002207546aa82a0817f004422780bf01a21ddc016806501021d2c39a82bd085219aa05fc0110006113c24a83bd017e130c3bb80650102302205fc1170f01004600180e70eee130c008849509d602fc4a78781027e034c0088003092a13ac03f80bf129e039c3bb84c302463232069c00300221254275844f017e253c3c0897901b2168c07387770a72140c0a580d30b0205640d980830d8d0566261813f91da263205fc01100061254275807f017e047c15e8a28817f000c008849501ce1ddc275807f017e048c2ea84c3147e158a091c49509d614ec0528c4102460c12008c0e70eee10fc001801109d6121424f877501f713a45dc4011889e039c3bb813f024a00442ea80fa827f000c4a783a901a1004609f815901ce00420acc4850cd104fe0738777098619d42c685990b4603ec008848516ce270c0dd40fb8eee130c33a80030e42072c40f820f04a500460088777098619d4001873511462a4438181bb00e6220a073c003089e00b407d80e6824b14e42cc8124823f14e42cc883f02b103ee001894f089e01943a5802d0b32047c0ea883f01f5034e29c8599171627340cd80d2823f113c032894f19161d2c03686750002128207dc0010e661ce40fd86fc81a3128c06887330e721bf4244824081a30344540870081a3130c47b88a30ec5033e3bb878102d20522066c77d186e1dfa04dc88b07c9024669787808007113c3bc80cd0eee01943a5802d0996000c05b807d080a3232001c44f01221de4066877700da00b42cc80650e96033c29c86750996034433e82e905ea30e433c8c890006044404d82af050e0e3c58e406d805a14e4032806c81a3132c43d8c150cf1033e24289e5102207441bb807c819b02443bc84cb087e03342cc853910f6121441640cd8ef2132c33c84df087e12ac1f5867d03c212b406780910a9a0334068877909be10fc25180910cea113c2658459090a20440e8877d0f021c742ea861504ee1ba2068c43f01221de4265844f0cea1684068845913ca2044128837703750346265867909be10fc25583eb0cfa078425680cf0a9a03361ba8396806300c406680ae8123047c048877701a21de426f843f06a2132c33c867d095612b41f580cf03c21dec3be869f0a4e1b4c33086f9049a0c22068c77901221ddc08f84cb01a2167433c80c70b9a101430e80fb0c9e082c207818b027e171a068c0d10f0102463bd844f00ca1d2c08f8779099619e42ec816f094a02420b7c02d016e1e0208fc779099605bc08f877682df113c33e802d00ca322c05b8b2c823f113c265867d0ef60bcc3af878105fe212439a874b016e19d422784cb09be128c33e82e90c321d7c3be82ff119e05dc39a87030eea15cc08f41558cfa0afc1618ccb136a2e0a08fc2b5000901b6036811e82772b2400a83e081831cd438182eb057e2cc4521877280df037c09340558f060554037816f00aa091c1f1874b0e6a0ca406e877f0152030461b877c81830ca406e80a90eee1dfc0aa85050b6e1c74351877b0b3220b441f888d09d20c0a02ac16f00de1e0c02a874b05d6093c1a88155044e030418d8b3881831d2c006805300410156037816f0f06055412383e30ef6)))) (q (q (ReplayFast.packedGroup 6 0x282a048c4990922121404840718932124445a801d0fce010404187770cca1504242899500b2022c17082e90a4a21c40e18073011203fc0488a91034a01c43cb4091916a1ddc00e87d90122101404c873904c211ca04cc0970f32001e0038720812f1114239409386ca19b2045c01d0fce19942a08995007a01040e1800b003624340e480bd00561704041846508d212641fe83c309f6108a041c1c903860024216802b0832295453982dd1329010600e87e70082020c042c995007a0b9a041c041003a198c12e87eb0b960e0c231849d15fe285c0c1404188d207b4124401d840201042868041003a0b6c16c899510422ffc01e800b01f22a0c04287830cca150443882cf0106171c2e68b5d003607cc145805d80ba2cf2042c9630b8e1434041caa308d1010600e82d9104219942a08525132a2ffc4388041007a0b6c167813d189a020c1248468810726f43bb88070c3e206c048401d90420072013c94b19c50076045801d132a151c16b802709220d2c54185cb01030e0c231407f812619b2013c201003a265416b85470116020c04087770f06025c2e585c91506173404c802701e6040403f8463073210dc042806c812f0074045808301021ddc1c1846300ff1e0c15f84850932127445a81cf097e077c36e823f00fd0076100808b0a1a31042a08525067e020c0408783012e0164053849106960072053c777087612fc2ac81de812f1e0c24c8013167a01641de408b810602043bb89bd0f06025c620808b0a4a0ba41ad866d10761264418843a812f26f43c1813d01021ddc4ca854707b60b5c2e585c903ce201c30f84150b9a02944a58ce309320e9a045c081137a0d1c09e80830fd60cfc62082e50a4a15040e185b90b8216f40458c2f13a22434044408b8eee316401d801b0116104c20e840308c2316c5f284fa8117206c0458091967a0f34191408b885e34da041c25d132a020c18582891899021624c851a810709744ca8821196210341448c2f01fa020c541808503860b343ef4085837a171c5ae8ac2810717040de8ac307f211a2040c00901d20d340408213037a2b0c1eb84b68103208410087830a1a12cc25b83df067e310402c85410102126400983bd16790206004862b0a01016624e805880ff137c22284ab095a2a44284850701960fa41f38a0280e32a3c36e406d929619ec39e82ff0ecd01ae002878280b7118c131846880670bf4137402f806600ba02bc5cd0d09013e0db86be809714ac296404785fe2aa4126812a8053000c3c140258012063c3f58bff05ce295464840218b4a057a00ec4ff0c3611fa009c0130ebd006610383228027001424c801193ea088a002c7730007000c2278011002600640128c9d00fe008400e8541005a0012010c003004a004464e80190a72008200ec0030022009415a80190cc6113c00e8029005a03dc2a2854300ae1452014c0130095007619680030022009464e844f0ed22b9c3a58065003a031a012c0190a4a004c0018505089e0094027854106d200a43bb80650e9601ac02387bb111e1ee421e82c0808f000c00c804f00521ddc2a0802501ee016c0098369065a011c048406b8006006402780290eee150401280f700b6004c1b4832d002221540484029804a006402785410051016e0098019009e1504012832d089e222c04080e0809f009400980ee804b19d422780110026016c012804e80b7253c04b404f803214e400985d5000614ec1b480110042299c53e4025889e006429c802d0eee10fc2748b671771006600880190006299c3ba844f0022000c00c8a67055e0094575802d075a1ddc64e8c7301f500963bd8013004a012e3bb83711179009600c80130022000c2278047005a210c0328855193a0abc025802500e2144c68d404b903a0c7c1eb8c98808f113c0088003005a210c414858d193a0abc009832d028a051c6348025851a0a1409d8ab08033004c008844f00060064012849500fe011c3bb802d00ca214c2768abd0e9611f444580c307760da4558804b00e600442278145028e2b7c14b86de80970cb444587690bf21eea023c4c30022004c00c8cb11659009600c8011089e000c0128047093e0ad4002802d14f6113c032874b00961da4588872680970f143af4005800a1dd2017c02f052100163bb84c30006127c00882b50cde004c2748b2d04ba130c2278a8b01da0ba40538005050a1fec0d188e2808f31cc02387770eea2edc54840478ebe113c032874b004a006412a8ae70bb21c344cf8798804b004c3c0401980261e0400880210b32113c33a8013012e0064088866480331dd400180110042123422786750026025c0c4843d00321ddc032806d0e96089412a866108721aec2bb85370a6a1f6a00cc003002200842468c730b320062010c75f00261e04227802d0eee130c33a80110026025c062840d07421d2a00cc43f098621ea009c011089e000c023802d0eee10fc261801309d61684242887b0022000c00985a10cd6113c2878b15055a247c02386630a7614f4010804b004a013c00c8819185d00666ac800b0c0a00642608c30809f00ac1a681dd07e2002c302896c804b00940358b7f08662ea4561855d017a016c0f28bba8097000c008804700262c54227802d0eee130c6634021802614ec33180030022011c27584950b42113c2878b15005a1ddc26182ad0116) (q (ReplayFast.packedGroup 6 0xd42cc811f14520af408d81c5042204dc1ce87eb00b205fc15480a30ab900d6003800b059200cc00a80350b1a0f9201ac603001500ce005825d0066126402f84648067002c135825d0ef200cc3bb80090362199426989f707a2150c04483588067128c00583130f0609ac003803304fa0cb44a540338eea11140b240158b6e005200bc0070f061ddc00b879d0f3e090c4764017890a01c200ac8430016167c4fb859f0016001c3348499002a00dc00b40158016028400a87830b3e19a424c848504ea00cc01a81870016028412680a502ea2e2c152880f075600244af8776806b1ce43b18b0f0e0d00ce00a87830016167c3348499090a0284003823100661e7439c876317c21e7a019c539001e09d40e781df049a02940ba8b8b054a11ec4eb857f075626640a1895f17a21dda00bc0150f06001c3bb832d00d9005600380dd001618dc0c080a10b3e19a424281d70eee1e5c38580771366025a005c77300061e0c188875f0ee6000c3c1831300ca1ddc21f82bf001612ec26f801480171dcc0018783001a0c4c02a87810016001c2858125024209e2005c8430ebe167c3b98003108601543bc806500061e0c1898777087e0afc25d84df119e005c0058d570df9009602a8003090a12540124031800a0152012c49f0f0a252454840078402001c035401d804a007439e40258eee12ec39b801d849a058200dc76109761d9a00bc065075a1ddc15f875f002b1cd4005c24d053218ec50a88c7026612b4255803501d60dfc34886b7006200cc05740079042005400b803d188211940058bff000e02f43bb854116ca0cfc100848500fd005600b89950a8e0b7400a85c90706258400b899505ba151c00a85c90706097402d4015932a097400b801508d2118c06d8262802b17344ca8399073a00542f98963003607bc00e8465132a097457f80070cda19a44e88a5f012a169c3138629086e00ac2918009004900764ca825d002e0b4c410800b000e007424c849d127e0dbc012800908be2fd2012c78300da1dda00ac007002e09740058015008202cc24c849d16ca18344de823c802f2084003801d0122265412e80170b6a16cc17181f50fde00941cc839d00361474306817101c6203431086430c7e11940c8866b068a0992012c46908c6038c1314017803a001c0488995002e0094234839900de006a012c01d000e024400b899504ba2bfc24e80250386006c1cc8462804b151c04085c8802f007400380910a8e208400580170106038c03180df05c600943428043039216fc042839d08c20174045802b01262e12052c8c70526112c3b1409381ea180a045c421082a146a042c01d000e02444ca800b058e118c20f8499012600aa041c01d000e0244041838308d1020e005801d000e02442a38465093a126424288210b92020c3bb899505a231ac12e89b30d0a03942348783020a0e740428115011502162428b650056189c03fc32300e30264548405d89f6040c5b2802b0c4e1862005c007003a208402e807100160242038c49108c6005c1ce838119ca054a02ec05d1042001c00e80710036243403f808501231fac46b8c40810b01c400d8399157101fe01e89950a8e0f54660407180ba2084248801d0386118c486808500df198c3f5838318850176003801d0b6216d43528cb118820b8c2488463121a0e0450b807f0901010600a8316800f01040e180070fd60174248806f06ae006c231839d0702054c031843480df1f34231405d8082001c16e87eb0cc600743f380830392070c02e85c30f9a0f541ed801b0056118c24c849d008613ec08180df08d1017600387eb01220e0402081c900ba00ac03882dd0cc600743f3808308d2118c24c849d008601bc04940918082072402e802b0b761734038800705ba0b443f5825d0cc600743f380830386102c2708399003608043c181ad0122044c05a40918eee02441de409389f6040a048c49900d9022e42c81ce80bb017400387eb01160e04234408b80ba01042dd8071000e1fac12e8663003a1f9c041840b09c20e640458675035a024424c8b47077902463bb85cd00d9022e3c18055001a0d0a02ec201008216ec2e68071000e1fac12e801d0fce020c3c1808b130a0b1c1dc80a500b9022e02486630eee269c0318091011608543b1409189c211841de408b87560e04231848512bd01c6020800705ba1fac12e8663003a1f9c04187770392070c4de8071116a13ec0458485093a010c048804908c22bfc00b80df020600ac1ed85c3058e0ee4052897f080a024c39c879903721c82048c469003a1f9c02081c30106001c3f582d104ba01c4045849d090a13ec4de88b505ba1ddc0e48399130a0e0c1c087cd0036039408a802b084619343248091012711145dc4091834a10943cb408b88c611944de8399130a1f3400d8a9b0c9619a2038c9bd0932180c4e8846308ca2bfc4c287cd0c962a6a003c01d0fce010404181c9132a199443885410b82022c1708059000e0834231846515ae0ff401d862b078602442a5809300e22e5c27d4091803a1f9c3328541132a016402080070c560f0c232803b18b221c42318ad707fa022c2e08083039206044de84fb024e01c621181030055001e1008491003a1f9c02080830cca15044ca808b05c20ba4292887100e230bc144868f0122026439c83230f321014003409980ee) (ReplayFast.packedGroup 6 0x26018800709320044164800b0cda0a5c00a82b5044a0024003874b04aa12f436f89c718ed005601580548023005c00880150932015433a8abd03f20062008c0550cea126400b801103f22af430c4011802e126402a80070e96009c0088a7b0142089459882970049009e00b8055000e1d2c1868225166209d4012c0010fea1bf200bc75f0e3a1e04003874b1622015200ac0070e960154009c0010e69004602a867500262cf2004c83b05920022005c499040500262488465157205443154007802a1dd4003871d00161df401d878300061dcc01989d10e0605ec013829b0749001e008875f000e1dcc1888028800f00940138269002200540038039093a00ec3af8405002e00240348bbd181a00da01dc011042d00e60088ca50ebd009601380550026000c0128773056e2112012c039004e09a40038031093200940568464804b002c02a80270062180c2c6800700761ca40128bb5065a065c3db40258016005401d85cf0062180c01c80070b420da4012403b8062180c2c680071a2900e601380550006074c0094027804e00cc39a805500060e343b94027804e00cc39a800d0f06002c003886b162a20a40a38bb5065a16342aa877a806700443af402780221d7c13980070e6a21ac0198167004d00ce003801500161e0c45a800306d21dcc13580258e3a1df42ea81e28023009401c80110a9a00ca012c03900ca00541d6801100161e34012831315561cda012c039001600442a68c5f000e00443c180390f1e00f40328777120a08ec0128202807300f401c8021002a00ec1a88184807b001c008854d00160a8201dc0390022153400580070932080c15040398022153400580390302186201cc0150eea004401c854d000e00ec03487810b1e00f43bb800b122a01043c1804304ba0132021c35100d9010618980110a9a001c01d80690eee111401c8aab0e6900f63c08011000e0d8201dc0070016004448a854d002a00ec5f780dd06261ddc1a783cd0dc500ee00383690f0200e4008803b045a1e0a01dc007002200e400a89370e42037418987770e2e11145554035801a01aa008c015000e00443c18055001a0374189803502c200443c18313183500d600a800b000e004402a833b0f06003406e87810eee0da41398aa90be20a6401a879b0f321e743cb808702fa14bc086830d0e0e25d403a82e905f60f2402b85ac806b00d401cc00b0ef900d600380110f0603743bb8445064e09ca008c33b006a001401d8039049a0a6417f8a7f15522c7c5438047011a05f406a815b0022013c5034039800e0cb419d8351002a002c3a08b4300721cf40ef830d0e2e0a7c60d87f280770d4401a8005000e0cb4135800b002a003c153803b06d2175402081848077001c01a832d06a2001413580150072061201ac0030016005400380350faa00ec01e80650f0e1e3c3c6878517b219e433d8ad3128e16b4263830104b20f2201ec77b0faa00ec01a803d0e6a010624c833b001607e4119877c807b0d443ea803b006a005401e826b030900f619d8351002a002c3a0873d0b5e077c18687168077000c00a800b000e0da40ec8bcd0d3a00e401e825d04d627f44a58777001219945de80890a7a0d6201ac0030016005400386790cf6035c180803500ca07643c3878f0f0a2f642d684c507962b4c096869a806b19ec17487d50b1a005439a825d149e00d42428499116a00ec335403d80ce097c0e6403b802a002c14b82b30eea0cec5dc82210cbe1bec3f9870e806b163433440158016001c00a8bb5006a00ec0068783065a0104248803d00861da45e68bed0e4e1edc2c6817b0cf21f5441e883f0e7e0ad44c5890d050206642bd4043802a00d40058885000e00ec005800d002a1e0c020832d176a0e4a01ec03d0083001c00a803b001a1e0c001800b006a0eba01ec00b015618aa01dc015006a002c01d8491076500ee01a80150016001c01d8055100a000c653403b80ca1ddc003878100761e0c001878f082e1e2201dc781000e00d400a831308aa00d40058007062601943bb843f002a1e0401d8369176a1df426a8a150e2e1b8c49b873e80770c4400a800b0f06000c62f801500160912013c0690eee001c3c1832d0016009a01ac6370ee6000c3c1831314c21a0c174873505ee1c0a019c0030f06001c18980650eee10fc0058bb501a5005600a800b000e00d40198055092a000c275878d17b21c7c0ec85d5119100ce019801500ca1ddc005800700d60c4c39a824d0ee610fc0858107063900d600a805300d500ce0198783112e018400a800b000e01943bb877d0d660d7a019c0030ee6005624889b9177a005401d849108ce1fac64f89f68057004c39a40158922182c005c02b0b9a005429c800b0856096a00ac01500561734003832d0d021e0a00ac02b0b9a001c00a832d0cfe1e0a00ac02b0b9a00cc00a800b0a72166412d8569073e0e7409c81f102d62434154402b8056002c019801503f900ae020877700160054019803d006a00ac1c283728057002c004880f09a6167400a802b0cae248420881ae8057002c45480090b3a005411c835d06c62b4401583670341010601e800d0f0619e42518035007a00342ce800b10ae27dc4d984850486026404b403d800e00cc00a809a806f11a45178a17023900d601b8539006900de003800b0592060424c8033002a))) (q (q (ReplayFast.packedGroup 5 0x3c59888c702621e04086869909c605d436f8073028e09bc0248015000a002415d809f0352121424e859f0a0e00b400e40018ef6005c14c800f000e2cc4463817500021d2c1758335002a0014004814d15260092000c00b002e0a64003874b05d60cd400a8193000a003c598800909c61b7c03d8079118e00040ba8131058a1e0c1a9812f043e009400d80230eee1114008802080370a6417581310dbe01e403d833500362eb421e8020804b168c003874b057606a40a3890a804700340048007007e0372010ca65004500160138029004200942b8802d0eee003c00680050f0627a433f83690b9a1e043b9843f032a1352014c0250ae200340078027036a169c18c82bc804f29843af800f000e1d2c01080c0804b1df400a875f001e1cd4003874b001608941c88d4680431d7c00b800f000e2cc43a582eb05322824137401b9ade1d8200cc33712e9005e0078734801b00343c18035002a008400c40158012003c0038bd4801f003c00b802d002a001c3a580a90199005e135800f002e0acc012883b0035005e00b80070e9609540c4800f001a0024112828f045e050200dc02d0eee002c004802709be204425d801b0e0a043c1fd4027801600b43bb84df10220daa00ac329002900960eb800a80330024003829d0e950056003874b0f06002400a829c802f1e0c00580070e961c7438182ab0ebd0056003800f002a14ec05d822903390056003874b001e005410d823501a202a437c4015800e0674007c01511aa005c00a800f0052167c006836913d2009401380188053183c00683690a82106c5c9400f802a005c00780530b3214e408884b4801f005c006800f0f01009624886f3121a19c41dd8d328033070400b400f802a235400b800d001e16dc44580190ebd003e00a8017001a003c012800b1022001c3a5854100520acc2cf81bf0cca08945bd824b156205d41dd815d051e0df414a8073090620e426c84e50eed00a60128027802a030c3bb800b011e1dca012c015107609ec4864015802a1dd200bc0150eea005c2cc859f03b6001c3c18009004a009c06181e8804f16640038600804b001c0058777097e2cb200bc7830006001c3a5866913ee071c6a74015802a01ac2368015001200945d680170eee002c27184e50ee500963af846d02c613bc00687810652222c1b4801985de17e200bc015016e005c3c08007001211b400c8783000604d40b1804480330ca406e4017802a02dc004846d178211b400a8009175a128c00584e3000e1d2c59c809d000610f44e98a59154e1b5c3c186f900f2012c06e85250e1a16640284015801209ac23681848023122c381400b8ef2) (ReplayFast.packedGroup 3 0x143ba8009092221540004009800e1d2c39a8009000a1dd4000883b056e2b32004c0050eea0004003874b00aa299c00940058002001c3a580050ef201541c68012800b00044e880050e3a1c0c03b82a3000e1b7c3a54005800e1d2c12a84e30002101400887030f0201dc54787770ba61e0c1a08129052a11cc2248447099e28ec35a86db036e05f409783b50596007c05840018ebe00143ba801700020a64003874b05d6242c0a78335001e2cc4137802f118e002c00a8193000a00242718019021a003400d844f1392111c29586c8801b005c14c80070e960cd4005800d05d60d4c10f88a5020a000448581570672)) (q (ReplayFast.packedGroup 1 0x1dcc001878300aa174c05480090e6a002c3be807d0d92253c6c1400b800e1d2c00480050ee6000c02a8001108601f2004c001000a1dcc00183b0800b) (ReplayFast.packedGroup 0 0x4003874b000a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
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
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s1825502 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1122 7),(R u70 Z1950 70),Z2797⟩,⟨Z507,Z1307,(R (R Z2220 u105 105) u123 123),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u71 Z732 71),Z1496,(R Z2433 u127 127),Z4019⟩,⟨(R Z921 u3 3),(R u65 Z1670 65),Z2639,(R (R Z4109 u36 36) u100 100)⟩⟩,⟨⟨(R u7 Z297 7),Z1168,(R u71 Z2004 71),Z2836⟩,⟨Z577,(R u27 Z1381 27),(R Z2271 u100 100),Z3380⟩,⟨(R Z786 u72 72),Z1520,(R Z2486 u128 128),Z4038⟩,⟨Z988,(R (R Z1741 u66 66) u100 100),(R u124 Z2684 124),Z4130⟩⟩,⟨⟨(R u65 Z405 65),Z1207,(R u57 Z2072 57),Z2888⟩,⟨Z622,Z1433,Z2333,Z3495⟩,⟨(R u65 Z832 65),(R u63 (R u27 Z1547 27) 63),(R u121 Z2525 121),Z4057⟩,⟨Z1037,(R (R Z1795 u67 67) u100 100),Z2745,Z4154⟩⟩,⟨⟨Z459,(R u121 Z1252 121),Z2158,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u70 Z673 70),(R Z1477 u125 125),Z2387,Z3661⟩,⟨Z880,Z1621,Z2580,Z4091⟩,⟨(R u6 Z1077 6),(R Z1900 u69 69),Z2776,(R u6 Z1077 6)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1139 71),(R u7 Z1971 7),Z2803⟩,⟨(R (R Z525 u67 67) u91 91),(R Z1319 u122 122),Z2227,Z3317⟩,⟨Z749,Z1502,(R (R Z2458 u64 64) u176 176),Z4023⟩,⟨Z937,(R u65 Z1682 65),(R Z2645 u123 123),Z4115⟩⟩,⟨⟨(R u71 Z313 71),Z1178,Z2025,Z2845⟩,⟨Z590,Z1389,Z2294,Z3388⟩,⟨Z792,Z1526,(R u57 Z2493 57),Z4042⟩,⟨Z999,(R (R Z1745 u66 66) u100 100),Z2700,Z4136⟩⟩,⟨⟨Z421,(R Z1215 u72 72),(R u57 Z2080 57),Z2897⟩,⟨Z633,(R (R Z1453 u61 61) u157 157),Z2340,Z3517⟩,⟨Z847,(R (R Z1582 u91 91) u127 127),(R u121 Z2532 121),Z4077⟩,⟨Z1045,Z1860,(R Z2751 u125 125),Z4163⟩⟩,⟨⟨(R Z468 u66 66),Z1269,(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R u7 Z691 7),Z1481,(R u63 Z2394 63),Z3746⟩,⟨Z889,Z1634,(R Z2589 u122 122),Z4095⟩,⟨(R u70 Z1093 70),(R u6 Z1912 6),Z2783,(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u71 Z1148 71),(R u71 Z1991 71),Z2807⟩,⟨(R Z553 u140 140),(R (R (R u27 Z1345 27) u59 59) u155 155),(R u124 Z2252 124),Z3321⟩,⟨(R Z760 u8 8),Z1511,Z2466,Z4027⟩,⟨(R (R Z950 u67 67) u91 91),Z1698,Z2651,Z4119⟩⟩,⟨⟨(R u1 Z373 1),Z1191,Z2045,(R Z2857 u127 127)⟩,⟨(R Z602 u5 5),Z1415,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3418⟩,⟨(R u1 Z806 1),Z1533,(R u57 Z2502 57),Z4049⟩,⟨Z1003,Z1763,Z2727,Z4142⟩⟩,⟨⟨Z437,(R u57 Z1225 57),Z2124,(R Z2907 u128 128)⟩,⟨(R u6 Z642 6),Z1459,Z2345,Z3546⟩,⟨Z856,Z1587,Z2548,Z4081⟩,⟨(R Z1055 u69 69),Z1880,Z2755,(R Z1055 u69 69)⟩⟩,⟨⟨(R Z473 u66 66),(R (R Z1293 u58 58) u154 154),(R (R Z2191 u59 59) u171 171),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨(R u71 Z717 71),Z1486,Z2412,Z3817⟩,⟨(R Z896 u66 66),(R Z1638 u128 128),Z2594,Z4100⟩,⟨(R u70 Z1100 70),(R u6 Z1923 6),Z2787,(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u71 Z1155 71),(R u71 Z1999 71),(R u63 Z2817 63)⟩,⟨Z569,(R u27 Z1376 27),(R u124 Z2261 124),Z3373⟩,⟨Z777,Z1516,(R (R Z2482 u110 110) u128 128),Z4034⟩,⟨(R Z977 u148 148),Z1724,(R u124 Z2675 124),Z4125⟩⟩,⟨⟨(R u1 Z386 1),Z1198,(R (R Z2062 u72 72) u100 100),(R (R Z2880 u64 64) u184 184)⟩,⟨Z613,(R u124 Z1420 124),(R (R Z2328 u105 105) u125 125),Z3446⟩,⟨(R u65 Z824 65),(R u27 Z1540 27),(R u121 Z2516 121),Z4053⟩,⟨(R Z1027 u5 5),Z1784,Z2733,Z4148⟩⟩,⟨⟨Z451,(R u57 (R u27 Z1232 27) 57),(R (R Z2138 u58 58) u170 170),(R Z2911 u128 128)⟩,⟨(R u70 Z661 70),Z1466,Z2382,Z3641⟩,⟨(R Z866 u2 2),(R (R Z1613 u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z4085⟩,⟨(R u6 Z1069 6),Z1889,Z2764,(R u6 Z1069 6)⟩⟩,⟨⟨(R u27 Z490 27),Z1297,Z2203,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z726 71),Z1491,Z2421,Z3868⟩,⟨Z902,(R u1 Z1653 1),(R (R Z2619 u59 59) u179 179),(R (R Z4105 u36 36) u100 100)⟩,⟨Z1110,(R u70 Z1938 70),Z2792,Z1110⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u7 Z1124 7),(R Z1952 u110 110),Z2800⟩,⟨Z513,Z1309,(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨Z735,Z1497,(R Z2434 u127 127),(R (R Z4020 u36 36) u100 100)⟩,⟨Z925,(R u65 Z1673 65),(R Z2641 u123 123),(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1170,Z2005,Z2838⟩,⟨Z578,(R u27 Z1383 27),Z2276,Z3382⟩,⟨(R Z787 u72 72),Z1522,(R (R Z2487 u110 110) u128 128),Z4039⟩,⟨Z993,(R (R Z1742 u66 66) u100 100),(R u124 Z2688 124),Z4132⟩⟩,⟨⟨(R u65 Z408 65),(R Z1210 u72 72),(R u57 Z2074 57),Z2889⟩,⟨Z625,Z1434,Z2335,Z3498⟩,⟨(R u65 Z837 65),(R u63 Z1550 63),(R u121 Z2528 121),Z4058⟩,⟨Z1039,(R (R Z1796 u67 67) u100 100),(R Z2747 u125 125),Z4156⟩⟩,⟨⟨Z460,(R u121 Z1260 121),(R (R (R Z2164 u105 105) u110 110) u122 122),(R u121 Z2943 121)⟩,⟨(R u70 Z676 70),(R Z1478 u125 125),(R u63 Z2388 63),Z3665⟩,⟨Z882,Z1624,Z2583,Z4092⟩,⟨(R u70 Z1086 70),(R Z1901 u69 69),Z2780,(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u71 Z1142 71),(R u7 Z1977 7),Z2804⟩,⟨(R (R Z526 u67 67) u91 91),(R Z1320 u122 122),Z2230,Z3318⟩,⟨Z752,Z1508,(R (R Z2459 u64 64) u176 176),Z4024⟩,⟨(R (R Z945 u67 67) u91 91),(R u65 Z1685 65),(R Z2646 u123 123),Z4116⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1181,(R (R Z2033 u8 8) u36 36),(R Z2853 u127 127)⟩,⟨Z596,Z1392,(R (R Z2297 u61 61) u173 173),Z3412⟩,⟨(R u1 Z795 1),Z1528,(R u57 Z2496 57),Z4043⟩,⟨Z1000,Z1746,Z2707,Z4138⟩⟩,⟨⟨Z425,Z1216,(R u57 Z2081 57),Z2898⟩,⟨(R u6 Z635 6),(R (R Z1454 u61 61) u157 157),Z2341,Z3521⟩,⟨Z849,(R (R Z1583 u91 91) u127 127),Z2537,(R (R Z4078 u36 36) u100 100)⟩,⟨Z1048,Z1869,(R Z2752 u125 125),Z1048⟩⟩,⟨⟨(R Z469 u66 66),Z1275,(R (R Z2169 u110 110) u122 122),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R u7 Z697 7),Z1482,(R u63 Z2399 63),Z3749⟩,⟨(R Z892 u66 66),(R Z1635 u128 128),(R Z2591 u122 122),Z4096⟩,⟨(R u70 Z1095 70),(R u6 Z1915 6),Z2784,(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u71 Z1150 71),(R u71 Z1993 71),(R u63 Z2808 63)⟩,⟨Z556,(R (R (R u27 Z1346 27) u59 59) u155 155),Z2253,Z3327⟩,⟨Z766,Z1512,Z2468,Z4028⟩,⟨Z951,Z1701,Z2654,Z4121⟩⟩,⟨⟨(R u1 Z376 1),Z1193,Z2051,(R Z2858 u127 127)⟩,⟨Z609,(R u124 Z1416 124),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3424⟩,⟨(R u1 Z808 1),Z1534,(R u57 Z2503 57),Z4050⟩,⟨Z1004,(R (R Z1768 u3 3) u36 36),Z2729,Z4143⟩⟩,⟨⟨Z440,(R u57 Z1226 57),Z2126,Z2908⟩,⟨(R u6 Z650 6),Z1460,Z2346,Z3603⟩,⟨Z858,(R (R Z1609 u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z4082⟩,⟨(R u6 Z1060 6),Z1883,Z2758,(R u6 Z1060 6)⟩⟩,⟨⟨Z474,(R (R Z1294 u58 58) u154 154),(R (R Z2193 u59 59) u171 171),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R u71 Z720 71),Z1487,Z2413,Z3823⟩,⟨(R Z897 u66 66),(R Z1639 u128 128),(R (R Z2615 u59 59) u179 179),(R (R Z4102 u36 36) u100 100)⟩,⟨(R u70 Z1102 70),(R u6 Z1924 6),Z2788,(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u71 Z1156 71),(R u71 Z2000 71),(R u63 Z2823 63)⟩,⟨Z574,(R u27 Z1377 27),Z2262,Z3375⟩,⟨Z778,Z1517,(R Z2483 u110 110),Z4035⟩,⟨Z979,Z1725,Z2677,Z4126⟩⟩,⟨⟨(R u65 Z396 65),Z1200,(R (R Z2063 u72 72) u100 100),(R (R Z2881 u64 64) u184 184)⟩,⟨Z616,(R u124 Z1421 124),Z2330,Z3469⟩,⟨(R u65 Z826 65),(R u63 (R u27 Z1541 27) 63),(R u121 Z2519 121),Z4054⟩,⟨Z1032,Z1786,Z2736,Z4149⟩⟩,⟨⟨Z453,(R u57 Z1234 57),(R (R Z2140 u58 58) u170 170),(R u57 Z2926 57)⟩,⟨(R u70 Z664 70),Z1468,Z2383,Z3642⟩,⟨(R Z868 u2 2),Z1614,Z2570,Z4086⟩,⟨(R u6 Z1073 6),Z1890,Z2767,(R u6 Z1073 6)⟩⟩,⟨⟨(R u27 Z493 27),Z1298,Z2214,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z727 71),Z1492,(R Z2429 u127 127),Z4015⟩,⟨(R u27 Z907 27),(R u1 Z1655 1),(R (R Z2620 u59 59) u179 179),(R (R Z4106 u36 36) u100 100)⟩,⟨(R u7 Z1113 7),(R u70 Z1941 70),Z2793,(R u7 Z1113 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u7 Z1126 7),Z1958,Z2801⟩,⟨(R (R Z521 u67 67) u91 91),(R Z1317 u122 122),Z2223,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z739,Z1499,Z2435,Z4021⟩,⟨Z928,(R u65 Z1676 65),(R Z2642 u123 123),Z4113⟩⟩,⟨⟨(R u71 Z311 71),Z1174,Z2011,Z2839⟩,⟨Z579,Z1386,Z2280,Z3384⟩,⟨(R Z789 u72 72),Z1523,Z2488,Z4040⟩,⟨Z996,(R (R Z1743 u66 66) u100 100),(R u124 Z2691 124),Z4133⟩⟩,⟨⟨(R u65 Z411 65),(R Z1212 u72 72),(R u57 Z2076 57),Z2891⟩,⟨(R Z627 u69 69),(R (R Z1450 u61 61) u157 157),Z2337,Z3500⟩,⟨Z840,Z1562,(R u121 Z2529 121),Z4059⟩,⟨Z1041,(R (R Z1797 u67 67) u100 100),(R Z2748 u125 125),Z4158⟩⟩,⟨⟨Z463,(R u121 Z1261 121),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R Z682 u110 110),(R Z1479 u125 125),(R u63 Z2390 63),Z3690⟩,⟨Z884,Z1625,Z2586,Z4093⟩,⟨(R u70 Z1089 70),(R Z1902 u69 69),Z2781,(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R u71 Z1144 71),(R u7 Z1978 7),Z2805⟩,⟨Z528,(R Z1321 u122 122),Z2236,Z3319⟩,⟨Z755,Z1509,(R (R Z2460 u64 64) u176 176),Z4025⟩,⟨(R (R Z948 u67 67) u91 91),(R Z1687 u105 105),Z2647,Z4117⟩⟩,⟨⟨Z368,(R Z1184 u8 8),(R (R Z2034 u8 8) u36 36),(R Z2854 u127 127)⟩,⟨Z599,Z1412,(R (R Z2299 u61 61) u173 173),Z3415⟩,⟨(R u1 Z798 1),Z1531,(R u57 Z2497 57),Z4044⟩,⟨Z1001,Z1757,(R (R Z2721 u61 61) u181 181),Z4140⟩⟩,⟨⟨Z431,(R u57 (R u27 Z1220 27) 57),(R u57 Z2083 57),Z2901⟩,⟨(R u6 Z638 6),Z1456,Z2342,Z3522⟩,⟨Z850,(R (R Z1585 u91 91) u127 127),Z2541,Z4079⟩,⟨(R Z1051 u69 69),(R Z1874 u5 5),Z2753,(R Z1051 u69 69)⟩⟩,⟨⟨(R Z471 u66 66),(R (R Z1291 u58 58) u154 154),Z2170,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u7 Z701 7),Z1483,Z2409,Z3756⟩,⟨(R Z894 u66 66),(R Z1636 u128 128),(R Z2592 u122 122),Z4097⟩,⟨(R u70 Z1097 70),(R u6 Z1918 6),Z2785,(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u71 Z1152 71),(R u71 Z1994 71),(R u63 Z2811 63)⟩,⟨Z565,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u124 Z2255 124),Z3352⟩,⟨Z768,Z1513,Z2470,Z4030⟩,⟨Z952,Z1710,Z2660,Z4123⟩⟩,⟨⟨(R u1 Z379 1),Z1194,(R (R Z2059 u72 72) u100 100),Z2859⟩,⟨Z610,(R u124 Z1417 124),(R (R Z2326 u110 110) u125 125),Z3441⟩,⟨(R u1 Z811 1),(R u27 Z1535 27),(R u57 Z2505 57),(R (R Z4051 u36 36) u100 100)⟩,⟨Z1013,(R (R Z1769 u3 3) u36 36),Z2730,Z4145⟩⟩,⟨⟨(R Z443 u2 2),(R u57 (R u27 Z1229 27) 57),Z2130,(R Z2909 u128 128)⟩,⟨(R u6 Z651 6),Z1462,Z2348,Z3613⟩,⟨Z860,(R (R Z1610 u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z4083⟩,⟨(R u6 Z1063 6),Z1884,Z2759,(R u6 Z1063 6)⟩⟩,⟨⟨(R u27 Z477 27),(R (R Z1295 u58 58) u154 154),(R (R Z2195 u59 59) u171 171),Z3158⟩,⟨(R u71 Z721 71),Z1488,Z2415,Z3854⟩,⟨Z898,(R u1 Z1647 1),(R (R Z2616 u59 59) u179 179),(R (R Z4103 u36 36) u100 100)⟩,⟨(R u70 Z1103 70),(R u6 Z1925 6),Z2790,(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),Z1158,(R u71 Z2002 71),Z2833⟩,⟨Z575,(R u27 Z1378 27),(R u124 Z2265 124),Z3376⟩,⟨Z781,Z1518,(R (R Z2484 u110 110) u128 128),(R (R Z4036 u36 36) u100 100)⟩,⟨Z981,Z1727,(R u124 Z2678 124),Z4127⟩⟩,⟨⟨(R u65 Z399 65),Z1202,(R u57 Z2067 57),(R (R Z2884 u64 64) u184 184)⟩,⟨Z618,(R Z1422 u91 91),Z2331,Z3472⟩,⟨(R u65 Z828 65),(R u63 Z1543 63),(R u121 Z2522 121),Z4055⟩,⟨Z1034,Z1789,Z2739,Z4151⟩⟩,⟨⟨Z454,(R u121 Z1249 121),(R (R Z2141 u58 58) u170 170),(R u57 Z2927 57)⟩,⟨(R u70 Z667 70),Z1471,Z2384,Z3644⟩,⟨Z873,Z1618,Z2573,Z4088⟩,⟨(R u6 Z1074 6),Z1892,Z2768,(R u6 Z1074 6)⟩⟩,⟨⟨(R Z496 u3 3),Z1303,(R (R Z2217 u105 105) u123 123),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z729 71),Z1493,(R Z2431 u127 127),Z4016⟩,⟨(R u27 Z913 27),(R u1 Z1656 1),Z2623,(R (R Z4107 u36 36) u100 100)⟩,⟨(R u7 Z1116 7),(R u70 Z1944 70),Z2794,(R u7 Z1116 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u7 Z1127 7),(R u7 Z1965 7),Z2802⟩,⟨(R (R Z524 u67 67) u91 91),(R Z1318 u122 122),Z2224,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨Z746,Z1500,(R (R Z2456 u64 64) u176 176),Z4022⟩,⟨Z931,(R u65 Z1679 65),(R Z2644 u123 123),Z4114⟩⟩,⟨⟨(R u71 Z312 71),Z1176,Z2019,Z2844⟩,⟨Z580,Z1387,Z2283,Z3385⟩,⟨(R Z791 u72 72),Z1525,(R u57 Z2490 57),Z4041⟩,⟨Z998,(R Z1744 u66 66),(R Z2696 u100 100),Z4134⟩⟩,⟨⟨(R Z417 u105 105),(R Z1213 u72 72),(R u57 Z2078 57),Z2895⟩,⟨(R Z628 u69 69),(R (R Z1451 u61 61) u157 157),Z2339,Z3505⟩,⟨Z845,Z1563,(R u121 Z2531 121),Z4061⟩,⟨Z1043,Z1852,(R Z2750 u125 125),Z4160⟩⟩,⟨⟨Z466,(R Z1263 u91 91),(R (R Z2167 u105 105) u122 122),(R u124 Z3098 124)⟩,⟨(R u7 Z688 7),(R Z1480 u125 125),(R u63 Z2392 63),Z3696⟩,⟨Z886,Z1630,(R Z2588 u122 122),Z4094⟩,⟨(R u70 Z1091 70),(R u6 Z1909 6),Z2782,(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u71 Z1146 71),(R u71 Z1988 71),Z2806⟩,⟨Z538,(R (R (R u27 Z1344 27) u59 59) u155 155),Z2250,Z3320⟩,⟨Z758,Z1510,(R (R Z2461 u64 64) u176 176),Z4026⟩,⟨(R (R Z949 u67 67) u91 91),Z1693,Z2648,Z4118⟩⟩,⟨⟨(R u1 Z370 1),Z1190,Z2040,(R Z2856 u127 127)⟩,⟨(R Z601 u5 5),(R u124 Z1414 124),Z2317,Z3417⟩,⟨(R u1 Z804 1),Z1532,(R u57 Z2499 57),Z4046⟩,⟨Z1002,Z1760,(R (R Z2722 u61 61) u181 181),Z4141⟩⟩,⟨⟨Z434,(R u57 Z1223 57),Z2117,(R Z2906 u128 128)⟩,⟨(R u6 Z641 6),Z1457,Z2343,Z3524⟩,⟨Z854,(R (R Z1586 u91 91) u127 127),Z2547,Z4080⟩,⟨(R Z1053 u69 69),(R Z1875 u5 5),Z2754,(R Z1053 u69 69)⟩⟩,⟨⟨(R Z472 u66 66),(R (R Z1292 u58 58) u154 154),Z2179,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u71 Z714 71),Z1485,Z2410,Z3816⟩,⟨(R Z895 u66 66),(R Z1637 u128 128),(R Z2593 u122 122),Z4098⟩,⟨(R u70 Z1099 70),(R u6 Z1921 6),Z2786,(R u70 Z1099 70)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u71 Z1153 71),(R u71 Z1997 71),(R u63 Z2815 63)⟩,⟨Z568,Z1375,(R u124 Z2259 124),Z3372⟩,⟨Z775,Z1514,Z2479,Z4032⟩,⟨(R Z975 u148 148),(R (R Z1716 u2 2) u36 36),Z2674,Z4124⟩⟩,⟨⟨(R u1 Z383 1),Z1196,(R (R Z2060 u72 72) u100 100),Z2878⟩,⟨Z612,(R u124 Z1419 124),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3445⟩,⟨(R u65 Z821 65),(R u63 Z1538 63),(R u57 Z2506 57),Z4052⟩,⟨(R Z1025 u5 5),Z1783,Z2732,Z4147⟩⟩,⟨⟨Z450,(R u57 (R u27 Z1231 27) 57),Z2135,(R Z2910 u128 128)⟩,⟨(R u6 Z653 6),Z1465,Z2351,Z3632⟩,⟨Z863,(R (R Z1612 u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z4084⟩,⟨(R u6 Z1067 6),Z1886,Z2760,(R u6 Z1067 6)⟩⟩,⟨⟨(R u27 Z484 27),Z1296,Z2201,Z3178⟩,⟨(R u71 Z723 71),Z1490,Z2419,Z3866⟩,⟨(R u27 Z900 27),(R u1 Z1650 1),(R (R Z2618 u59 59) u179 179),(R (R Z4104 u36 36) u100 100)⟩,⟨Z1105,(R u70 Z1935 70),Z2791,Z1105⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),Z1163,(R u71 Z2003 71),Z2835⟩,⟨Z576,(R u27 Z1380 27),(R u124 Z2268 124),Z3378⟩,⟨Z784,Z1519,(R (R Z2485 u110 110) u128 128),Z4037⟩,⟨Z982,Z1736,(R u124 Z2682 124),Z4128⟩⟩,⟨⟨(R u65 Z402 65),Z1204,(R u57 Z2070 57),Z2886⟩,⟨Z619,Z1428,Z2332,Z3488⟩,⟨(R u65 Z830 65),(R u63 Z1544 63),(R u121 Z2523 121),Z4056⟩,⟨Z1035,(R (R Z1794 u67 67) u100 100),Z2742,Z4153⟩⟩,⟨⟨Z457,(R u121 Z1251 121),(R (R Z2143 u58 58) u170 170),(R u57 Z2928 57)⟩,⟨(R u70 Z670 70),(R Z1476 u125 125),(R u63 Z2385 63),Z3651⟩,⟨Z875,Z1619,Z2579,(R (R Z4090 u36 36) u100 100)⟩,⟨(R u6 Z1076 6),Z1895,Z2771,(R u6 Z1076 6)⟩⟩,⟨⟨Z504,Z1306,(R (R Z2219 u105 105) u123 123),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨(R u71 Z730 71),Z1494,(R Z2432 u127 127),Z4018⟩,⟨(R u27 Z916 27),(R u1 Z1659 1),Z2626,(R (R Z4108 u36 36) u100 100)⟩,⟨(R u7 Z1118 7),(R u70 Z1947 70),Z2796,(R u7 Z1118 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825502 ok1825502)
