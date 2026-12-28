import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1825501 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 11363464596172608782372) (lf 16980386011) (lf 3211535)) (node (lf 119309428007063) (lf 139100906021037) (lf 7181459523) (lf 3359067)) (node (lf 15100813469) (lf 127008023044291) (lf 130307900334251) (lf 131951596797976)) (node (lf 129205167055019) (lf 1513271052884099148) (lf 1080995317913796782) (lf 138553095848026))) (node (node (lf 1695903) (lf 3825639465) (lf 1135030266031145116) (lf 3522857)) (node (lf 120409073885339) (lf 12819325103) (lf 13134550210374361710628) (lf 3359079)) (node (lf 55528088969251) (lf 120410416439491) (lf 68726792478765) (lf 116560312827956)) (node (lf 15906218149) (lf 48933972369429) (lf 1085498367650955440) (lf 15906218149))) (node (node (lf 46732801122323) (lf 34638576115739) (lf 105784551419033653416149022) (lf 3359035)) (node (lf 1286299) (lf 5033730115) (lf 13208364209916567371846) (lf 3424627)) (node (lf 2751782947) (lf 1679563) (lf 132507057823949) (lf 128655343566906)) (node (lf 12819226791) (lf 12617969311018801217558) (lf 25502392428) (lf 12819226791))) (node (node (lf 2080579607) (lf 855786745484361882) (lf 15101321377) (lf 3244363)) (node (lf 10805829783) (lf 1459221259950268482) (lf 15638257893) (lf 3383707)) (node (lf 97318121824421) (lf 7449731143) (lf 7584211023) (lf 126458065109076)) (node (lf 434227) (lf 15101272279) (lf 3326211) (lf 434227)))) (node (node (node (lf 13020446866) (lf 846777897163571364) (lf 14698586269) (lf 3326223)) (node (lf 6789122479188201341064) (lf 16980091061) (lf 15369789635) (lf 3318163)) (node (lf 2617548835) (lf 126458200121538) (lf 129207851638955) (lf 1376296)) (node (lf 1053944578930204834) (lf 123159329751244) (lf 1974385) (lf 131956428636256))) (node (node (lf 1812111379) (lf 12416622761) (lf 1826911) (lf 3178801)) (node (lf 120409073868947) (lf 12819308721) (lf 130307766132933) (lf 3359083)) (node (lf 99517145063587) (lf 981897982156300482) (lf 68726792429645) (lf 125356405981236)) (node (lf 4228259887) (lf 1531272257522515988) (lf 679987) (lf 4228259887))) (node (node (lf 10182981046451145187346) (lf 105016045559987) (lf 123710025162959) (lf 3277117)) (node (lf 12684861589) (lf 6644359235) (lf 128108608643271) (lf 3252619)) (node (lf 6912548903) (lf 15906513101) (lf 139104127590605) (lf 1753174)) (node (lf 1450033) (lf 119311441649815) (lf 16980476092) (lf 1450033))) (node (node (lf 118207768879251) (lf 68723570860085) (lf 15101272225) (lf 3342673)) (node (lf 12819095707) (lf 125908377247941) (lf 16175145189) (lf 3506559)) (node (lf 8560118005452542083208) (lf 14966989007) (lf 7449960495) (lf 119861129461846)) (node (lf 417827) (lf 15101272217) (lf 3482023) (lf 417827)))) (node (node (node (lf 147339658756124) (lf 846777897163456660) (lf 16980386005) (lf 3162395)) (node (lf 1269787) (lf 139100905971869) (lf 15504007331) (lf 3440993)) (node (lf 11208532131) (lf 58829979639883) (lf 1062978719843958954) (lf 123156577386536)) (node (lf 11879686315) (lf 6107603027) (lf 132507192107185) (lf 131956697071716))) (node (node (lf 12013707411) (lf 1515689) (lf 6510338135) (lf 3473717)) (node (lf 1946378261) (lf 855787295642878112) (lf 1062977070778040516) (lf 3309935)) (node (lf 125905692598437) (lf 5436448843) (lf 132507057873101) (lf 138550545711156)) (node (lf 7449600047) (lf 14564368533) (lf 15638143161) (lf 7449600047))) (node (node (lf 117110136283283) (lf 105015911276715) (lf 1008928926708973774) (lf 3178821)) (node (lf 4228128799) (lf 15235326147) (lf 1044962122311188646) (lf 3375485)) (node (lf 127005338443943) (lf 1695823) (lf 8855504637150434525356) (lf 1884262)) (node (lf 132503030849709) (lf 122060220711062) (lf 210014103650366) (lf 132503030849709))) (node (node (lf 117657945956498) (lf 11658617006051033448476) (lf 1859683) (lf 3473749)) (node (lf 14966841503) (lf 125358554316997) (lf 1925227) (lf 1245208)) (node (lf 58827831894059) (lf 14966972615) (lf 132507192090855) (lf 128657222615126)) (node (lf 12550840499) (lf 1558297154224275482) (lf 3178761) (lf 12550840499)))) (node (node (node (lf 13691617436) (lf 1396146674166186006) (lf 16980287693) (lf 3178785)) (node (lf 10404224882845128286226) (lf 4228341807) (lf 1876069) (lf 3391845)) (node (lf 15235080355) (lf 129206509478091) (lf 68727060930667) (lf 131952670539816)) (node (lf 11879686309) (lf 5839151171) (lf 132506789224625) (lf 138553901154406))) (node (node (lf 801725406134829203) (lf 34638710399019) (lf 6376087631) (lf 3408183)) (node (lf 4093878293) (lf 104465954111648) (lf 1062977070777794724) (lf 3457393)) (node (lf 1026915284316102818) (lf 7315529805) (lf 130307900350637) (lf 119859250413626)) (node (lf 16040468655) (lf 48934106488855) (lf 15571026104) (lf 16040468655))) (node (node (lf 810733705035423890) (lf 855787295844221098) (lf 1843297) (lf 3227975)) (node (lf 4228112407) (lf 1017924579749298371) (lf 62129454243941) (lf 3473789)) (node (lf 126455515504802) (lf 7449747535) (lf 1957999) (lf 117661971955796)) (node (lf 16174686381) (lf 53332287348761) (lf 3187075) (lf 16174686381))) (node (node (lf 13745439023113) (lf 16980091067) (lf 6778806307) (lf 3408215)) (node (lf 10805829789) (lf 1468220762757849154) (lf 13355938164705535475754) (lf 123155503644696)) (node (lf 102816082665643) (lf 1712209) (lf 132507192058031) (lf 125358956118106)) (node (lf 12550824083) (lf 122610245001371) (lf 3260685) (lf 12550824083))))) (node (node (node (node (lf 1335443) (lf 11363464596172608782356) (lf 15101288605) (lf 3244303)) (node (lf 119307817394325) (lf 139100906021021) (lf 7181459491) (lf 3391835)) (node (lf 15100813465) (lf 127008023109831) (lf 130307900137643) (lf 138548666662936)) (node (lf 129205167022243) (lf 132505178595533) (lf 1080995317913600174) (lf 125359358771296))) (node (node (lf 1695919) (lf 3825639449) (lf 1135030266031079580) (lf 3195179)) (node (lf 102815008776339) (lf 12819325087) (lf 13134568226422339960868) (lf 3408231)) (node (lf 29140078370853) (lf 129206509461699) (lf 68727060930661) (lf 117659824472116)) (node (lf 15906349229) (lf 46734814781461) (lf 1085497268139327664) (lf 15906349229))) (node (node (lf 46731190542357) (lf 11584834534455804051498) (lf 123710025195735) (lf 3391803)) (node (lf 10805813397) (lf 5570601027) (lf 13208364209916567371814) (lf 3473779)) (node (lf 56627600613411) (lf 15906480331) (lf 132507057823917) (lf 131953878499386)) (node (lf 16040452263) (lf 12617996333166656798742) (lf 208915598770236) (lf 16040452263))) (node (node (lf 5838675991) (lf 1548349) (lf 123710025179297) (lf 3260747)) (node (lf 12819112095) (lf 117111747289283) (lf 128108608659625) (lf 3408255)) (node (lf 97318121824393) (lf 7449862223) (lf 7584210991) (lf 128657088397396)) (node (lf 3959857203) (lf 14564384921) (lf 3350935) (lf 3959857203)))) (node (node (node (lf 17717067785) (lf 846777897163571348) (lf 16980336845) (lf 3178773)) (node (lf 7969822186296669536392) (lf 16980091053) (lf 15369789603) (lf 3342687)) (node (lf 2885984291) (lf 126458200178887) (lf 1071986469458690250) (lf 116559507521576)) (node (lf 1053944579064422562) (lf 131955422773452) (lf 13577312605488510992464) (lf 138553498501216))) (node (node (lf 3422773267) (lf 1515701) (lf 53332690034775) (lf 3375413)) (node (lf 837756402579759250) (lf 12819308705) (lf 130307766132901) (lf 3391851)) (node (lf 125905424130211) (lf 1053955576194228418) (lf 68726792429613) (lf 126455917625396)) (node (lf 7449468971) (lf 1531270608053633044) (lf 203416228479026) (lf 7449468971))) (node (node (lf 117108257235091) (lf 105016045559963) (lf 123710025162911) (lf 3309885)) (node (lf 1286293) (lf 6644392003) (lf 131407277777095) (lf 3449251)) (node (lf 6912532515) (lf 1679557) (lf 139104127590573) (lf 1785946)) (node (lf 62125695688745) (lf 122060287959238) (lf 25636487262) (lf 62125695688745))) (node (node (lf 118208171548823) (lf 68723570860077) (lf 15101206689) (lf 3375445)) (node (lf 14966579355) (lf 116561924366530) (lf 15638241449) (lf 92369177608216)) (node (lf 8560118009301034123400) (lf 16040730831) (lf 7449927759) (lf 123159664394326)) (node (lf 417811) (lf 1008925627905638552) (lf 3514795) (lf 417811)))) (node (node (node (lf 1417373) (lf 4228325399) (lf 15101239453) (lf 3195163)) (node (lf 50031738724379) (lf 9298010295745849426076) (lf 15772442819) (lf 3490145)) (node (lf 11476967587) (lf 58829979607107) (lf 1071985919098699946) (lf 125355600674856)) (node (lf 11611234469) (lf 5704933443) (lf 132507192074417) (lf 138553766936676))) (node (node (lf 10403111059) (lf 1515673) (lf 6510338127) (lf 3506485)) (node (lf 4093878299) (lf 104466222612656) (lf 1062977070778040484) (lf 3375473)) (node (lf 125906229469349) (lf 5167996997) (lf 132507057873069) (lf 1523770)) (node (lf 11879702699) (lf 14295802005) (lf 1900760) (lf 11879702699))) (node (node (lf 99516339658901) (lf 105015911276699) (lf 1008928926708973726) (lf 3342661)) (node (lf 6375612447) (lf 13624729795) (lf 1071984270166769830) (lf 3391869)) (node (lf 127005338427555) (lf 5436465227) (lf 9298240007368015970476) (lf 1917034)) (node (lf 11879702697) (lf 1777753) (lf 210014103650366) (lf 11879702697))) (node (node (lf 117658348617879) (lf 12685107381) (lf 6913040483) (lf 3490133)) (node (lf 8191210140627843104918) (lf 1630279) (lf 61030076801099) (lf 116558433779736)) (node (lf 58827831861283) (lf 16040714439) (lf 132507192090831) (lf 131955757547606)) (node (lf 12148170915) (lf 14967070923) (lf 3178765) (lf 12148170915)))) (node (node (node (lf 647199) (lf 1396149973103722518) (lf 16980287645) (lf 3211553)) (node (lf 10404368998033204142098) (lf 4228341791) (lf 59930162520133) (lf 3424613)) (node (lf 15235113123) (lf 120410282221763) (lf 68726792478821) (lf 138549740404776)) (node (lf 12685025453) (lf 5839151123) (lf 1085498367919587536) (lf 131957099724906))) (node (node (lf 1220629) (lf 34638710399003) (lf 6376087583) (lf 3424567)) (node (lf 10805813403) (lf 103366442483872) (lf 1892455) (lf 3482023)) (node (lf 1026919682362613922) (lf 7315497029) (lf 139104127639757) (lf 123157785346106)) (node (lf 11745452199) (lf 52232641470487) (lf 15571026104) (lf 11745452199))) (node (node (lf 954848893111279762) (lf 855787295844221082) (lf 1585320401457315920) (lf 3342663)) (node (lf 6375596055) (lf 1613893) (lf 57731273498665) (lf 3506557)) (node (lf 1384489) (lf 5302214727) (lf 62129856929895) (lf 119860995244116)) (node (lf 16174686377) (lf 53332287332377) (lf 3195139) (lf 16174686377))) (node (node (lf 84628054252196339615170568) (lf 103916399665325) (lf 7181492323) (lf 3424599)) (node (lf 10805829785) (lf 1468229558850871362) (lf 131407546245347) (lf 125354526933016)) (node (lf 102815948431523) (lf 62128917192783) (lf 131407411994831) (lf 126458467762266)) (node (lf 837768498751226002) (lf 122060489179290) (lf 3293453) (lf 837768498751226002))))) (node (node (node (node (lf 1597587) (lf 11363446580124630417428) (lf 14698586317) (lf 3260687)) (node (lf 119307280490633) (lf 12685058221) (lf 15504023779) (lf 3440987)) (node (lf 1008894837821505688) (lf 117661570228418) (lf 131407411962027) (lf 98967321215016)) (node (lf 837765199746654370) (lf 132506252353743) (lf 1080995317645164718) (lf 126458870415456))) (node (node (lf 13825851550) (lf 3825541145) (lf 1135026967093543068) (lf 3244331)) (node (lf 120407194820755) (lf 105015844126878) (lf 128108474425541) (lf 3424615)) (node (lf 55528357437477) (lf 129207314800843) (lf 68727060930637) (lf 119858847760436)) (node (lf 8707709976289488486564) (lf 48933972254741) (lf 811091) (lf 8707709976289488486564))) (node (node (lf 46732801155093) (lf 11584834534455804051482) (lf 123710025195727) (lf 3440955)) (node (lf 12684894365) (lf 6644342851) (lf 13208337187768711561254) (lf 3506547)) (node (lf 3154452519) (lf 14027432133) (lf 139104396091597) (lf 138550948364346)) (node (lf 16040583343) (lf 122610110881991) (lf 25502392380) (lf 16040583343))) (node (node (lf 5838659603) (lf 33539064504365) (lf 123710025113761) (lf 3342667)) (node (lf 14966595743) (lf 125907840311491) (lf 16175145191) (lf 3441023)) (node (lf 6789194545579406164104) (lf 14027448523) (lf 7449960551) (lf 131955623329876)) (node (lf 3557187603) (lf 15101272277) (lf 3416479) (lf 3557187603)))) (node (node (node (lf 1245321) (lf 828761849185206420) (lf 16980336797) (lf 3227925)) (node (lf 7969822190145161576584) (lf 16980091037) (lf 15772475619) (lf 3375457)) (node (lf 2886000675) (lf 1663051) (lf 1071986469458690218) (lf 117659019165736)) (node (lf 3288703019) (lf 131956429430988) (lf 13577312605488510992432) (lf 126459138850916))) (node (node (lf 10134659219) (lf 12416622761) (lf 53332690034767) (lf 3391797)) (node (lf 981871590655615122) (lf 12685090993) (lf 128108474179749) (lf 3457387)) (node (lf 125906229436579) (lf 1053962173263995074) (lf 132507057873125) (lf 128654940913716)) (node (lf 4228243495) (lf 1531272257522401300) (lf 1859763) (lf 4228243495))) (node (node (lf 99516339626131) (lf 103916399648939) (lf 122610245099727) (lf 3350935)) (node (lf 1548445) (lf 13356277955) (lf 1071984270166999238) (lf 3187075)) (node (lf 6912598055) (lf 15906480325) (lf 9298240007368016167116) (lf 1835104)) (node (lf 1369155862660497452) (lf 122060287959190) (lf 25636487230) (lf 1369155862660497452))) (node (node (lf 118208171532435) (lf 68723570860061) (lf 123709622460577) (lf 3391829)) (node (lf 12819095703) (lf 125358017388738) (lf 16175145129) (lf 98966247473176)) (node (lf 8560118009301034107016) (lf 13893198023) (lf 7449927727) (lf 125358687682646)) (node (lf 3959840803) (lf 1794139) (lf 3547567) (lf 3959840803)))) (node (node (node (lf 1679517) (lf 1396149973103820838) (lf 16980385997) (lf 3244315)) (node (lf 50031738740763) (lf 1564735) (lf 15772442787) (lf 3514795)) (node (lf 11476983971) (lf 12175328513094859710530) (lf 1941613) (lf 126455112319016)) (node (lf 12684992683) (lf 5704933395) (lf 132507057856689) (lf 128658296356966))) (node (node (lf 12013723795) (lf 12416524441) (lf 6510338079) (lf 3522869)) (node (lf 2214830101) (lf 104466222612640) (lf 1044961022799544484) (lf 3408241)) (node (lf 125906229502117) (lf 7315497035) (lf 139104127639781) (lf 116560715481146)) (node (lf 11879702695) (lf 118761551593620) (lf 1900728) (lf 11879702695))) (node (node (lf 117110136316053) (lf 105015911211163) (lf 1008928926708908190) (lf 3162439)) (node (lf 4228112411) (lf 15235342531) (lf 1071983720075411622) (lf 3416479)) (node (lf 95668787273890) (lf 5436465223) (lf 9298226494919463764140) (lf 1966192)) (node (lf 16174686383) (lf 53332287348821) (lf 210014103650366) (lf 16174686383))) (node (node (lf 117658348609682) (lf 12685107373) (lf 7181475939) (lf 3539285)) (node (lf 1318945) (lf 56630687883331) (lf 61030076801067) (lf 117657945423896)) (node (lf 10994520702001000833058) (lf 16040845519) (lf 132507192090799) (lf 138552827412566)) (node (lf 12148170899) (lf 14967070875) (lf 3195149) (lf 12148170899)))) (node (node (node (lf 148439304618014) (lf 1396149972701069334) (lf 1135030266031145164) (lf 3277089)) (node (lf 120407194837147) (lf 516143) (lf 13134568226422340206660) (lf 3457381)) (node (lf 1351717) (lf 129206375243971) (lf 59930565189677) (lf 102266661453876)) (node (lf 15906250925) (lf 6107586627) (lf 1085498367919587504) (lf 138554169589866))) (node (node (lf 29138736029715) (lf 33539064487979) (lf 6376054863) (lf 3506487)) (node (lf 10537361557) (lf 1597507) (lf 61029942616135) (lf 3359091)) (node (lf 1026919682631049378) (lf 14027432139) (lf 139104127639725) (lf 125356808634426)) (node (lf 12819226795) (lf 12617996333166656897094) (lf 15571026104) (lf 12819226795))) (node (node (lf 954862087519273109) (lf 855787295844155546) (lf 1585320401457315872) (lf 3162443)) (node (lf 6375858207) (lf 55531042021443) (lf 62129454243881) (lf 3539325)) (node (lf 89464347826477860678582308) (lf 7449731147) (lf 7584211051) (lf 123159530176596)) (node (lf 1080961229026328744) (lf 14564384981) (lf 3219847) (lf 1080961229026328744))) (node (node (lf 88520954929301) (lf 103916399665309) (lf 6913024067) (lf 3490135)) (node (lf 15100813471) (lf 118211393151171) (lf 131407546245323) (lf 126454038577176)) (node (lf 129204227498147) (lf 62128917192781) (lf 131407411994799) (lf 128657491050586)) (node (lf 1482805) (lf 15101288661) (lf 3326221) (lf 1482805))))) (node (node (node (node (lf 1597603) (lf 11363464594523139899412) (lf 16980336853) (lf 3293455)) (node (lf 119309428007061) (lf 12685058205) (lf 15772459235) (lf 3490139)) (node (lf 1335331) (lf 126457663250626) (lf 131407411765419) (lf 102265856147496)) (node (lf 1053937981860438178) (lf 132506252353741) (lf 1076488969238724782) (lf 128657893703776))) (node (node (lf 1204243) (lf 31339638497305) (lf 1135030265628426396) (lf 3260715)) (node (lf 120409073901723) (lf 12819341497) (lf 128108474425509) (lf 3457383)) (node (lf 55528894308389) (lf 129207314768067) (lf 68727060930605) (lf 123157382692916)) (node (lf 3288719403) (lf 1531272257522516036) (lf 811059) (lf 3288719403))) (node (node (lf 46732801187861) (lf 11584834533905444192282) (lf 123710025195679) (lf 3522875)) (node (lf 1319069) (lf 5033746499) (lf 13208364209916567142438) (lf 3539315)) (node (lf 56628003282983) (lf 1712333) (lf 139104396091565) (lf 1736788)) (node (lf 8781505959783715651750) (lf 122610110881943) (lf 16980484285) (lf 8781505959783715651750))) (node (node (lf 5838725143) (lf 33539064504349) (lf 15101272273) (lf 3178833)) (node (lf 10671579287) (lf 125908377182403) (lf 15638257833) (lf 3473791)) (node (lf 8560118009301034123428) (lf 14027448519) (lf 7449960527) (lf 138552693194836)) (node (lf 483379) (lf 14564368537) (lf 3449251) (lf 483379)))) (node (node (node (lf 1376393) (lf 846776247694688404) (lf 15101239501) (lf 3408153)) (node (lf 7969822190145161560200) (lf 139100905971885) (lf 15504007363) (lf 3408225)) (node (lf 3422871587) (lf 58829979623499) (lf 1071986469458493610) (lf 119858042454056)) (node (lf 7315365933) (lf 5839167571) (lf 13577312605488242360368) (lf 128658162139236))) (node (node (lf 10403094675) (lf 12416622745) (lf 6510338139) (lf 3424565)) (node (lf 2214830107) (lf 12685090977) (lf 130307497435301) (lf 3285391)) (node (lf 99517413531813) (lf 1679437) (lf 139104396091627) (lf 131953475846196)) (node (lf 7449468967) (lf 14564368581) (lf 1851570) (lf 7449468967))) (node (node (lf 117108525670547) (lf 103916399648923) (lf 122610245099679) (lf 3547567)) (node (lf 2214846487) (lf 13624713411) (lf 1071984270166999206) (lf 3219847)) (node (lf 96218610196643) (lf 1941709) (lf 9298240007368016167084) (lf 1867876)) (node (lf 11879702701) (lf 118761685827734) (lf 25636356158) (lf 11879702701))) (node (node (lf 86871620378770) (lf 68723570810909) (lf 1013431976446263456) (lf 3424597)) (node (lf 14966579351) (lf 1026937276964839618) (lf 1080992019110461608) (lf 102264782405656)) (node (lf 58827831877675) (lf 16040714443) (lf 110620845065368920025317422) (lf 126458199326806)) (node (lf 3959840787) (lf 1558297154224275530) (lf 3383707) (lf 3959840787)))) (node (node (node (lf 1679533) (lf 1396149973103820822) (lf 16980385949) (lf 3277083)) (node (lf 50031738707987) (lf 516155) (lf 8634112179769926238370) (lf 3375461)) (node (lf 12013854883) (lf 113813212455107) (lf 62129722712165) (lf 128654135607336)) (node (lf 15906218155) (lf 6107619411) (lf 132507057660081) (lf 131956831289446))) (node (node (lf 12013756563) (lf 1531963) (lf 6376087639) (lf 3359031)) (node (lf 4093911069) (lf 104466222547104) (lf 1062975421309026468) (lf 3441009)) (node (lf 810742502202319010) (lf 5436448837) (lf 130307900350669) (lf 117660227125306)) (node (lf 12819243183) (lf 1761367) (lf 1769656) (lf 12819243183))) (node (node (lf 117110136348821) (lf 102816351084699) (lf 1008928926440472734) (lf 3211591)) (node (lf 6375596059) (lf 15235375299) (lf 1908841) (lf 3441021)) (node (lf 126455112851618) (lf 6376005711) (lf 9298240007367613317292) (lf 2064508)) (node (lf 11879686313) (lf 48934106603545) (lf 3162371) (lf 11879686313))) (node (node (lf 18143619768341) (lf 12685107357) (lf 6778806339) (lf 3359063)) (node (lf 1297054836638056472) (lf 56630687948871) (lf 13355938164705535475786) (lf 119856968712216)) (node (lf 10994736874783114616866) (lf 8781650092566125297862) (lf 132507192058063) (lf 123159932829786)) (node (lf 12550824099) (lf 14698504347) (lf 3244301) (lf 12550824099)))) (node (node (node (lf 1433759) (lf 1515577) (lf 1008926177527169180) (lf 3408169)) (node (lf 102814874558611) (lf 516127) (lf 13134568226422340206628) (lf 3539301)) (node (lf 29139809902627) (lf 129207314784459) (lf 68726792478797) (lf 1474612)) (node (lf 12684992677) (lf 1744981) (lf 1085498367919390896) (lf 138554572243056))) (node (node (lf 46730922074131) (lf 34638576115755) (lf 6376054815) (lf 3522871)) (node (lf 12684861595) (lf 4765294659) (lf 61029808365639) (lf 3391859)) (node (lf 1368103) (lf 13758980293) (lf 139104396091621) (lf 126456320278586)) (node (lf 16040452267) (lf 12617996333166656897046) (lf 2072701) (lf 16040452267))) (node (node (lf 1237015) (lf 846779546229620890) (lf 1585320401457250336) (lf 3195211)) (node (lf 10805829787) (lf 55531042086981) (lf 62129454227497) (lf 3359103)) (node (lf 89464347826474012186542088) (lf 6375989319) (lf 7584211047) (lf 125358553464916)) (node (lf 1466419) (lf 119311441764505) (lf 3227907) (lf 1466419))) (node (node (lf 101715094462613) (lf 139100906021045) (lf 6913024035) (lf 3539287)) (node (lf 10805813401) (lf 127007486173379) (lf 131407546245291) (lf 128653061865496)) (node (lf 129205167038635) (lf 1513262256791076940) (lf 1080995317913796814) (lf 131956025983066)) (node (lf 33538661834773) (lf 15101288653) (lf 3162383) (lf 33538661834773))))))
set_option maxRecDepth 524288 in
private def p1825501 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14cc00c492186060dda2ffc5ff0039247e0cb8186923b09bc2e241af836206bc10a491b853e10d42e74689822609622fdc0110d1217ea48cc437072e0ef248bc5190b85245623685a2869316741a485a09227039415c49118da619e2487c0c70031243641c88ba9217040415b45db8bb60002416c82d04b1242613c85c88cf71b2c33d83be920f045c08a8258920b16b4243848b030e096236fc6df0b19240e3f586769203052c23f84c291ff15942e547af87021ebc00e48fd8306096247dc1330d1523e606f80bb020923de07e80a701e523d6006816c8d6713ac2da46a18d661a82479c32305b123c61cb875a8d9b16342e1854f8da61ad21a1c26104b202fc1a145418a8615022a6c54d002e153a32ac6cd0ca923be239855f0985154600a80130aa102de36b86910b8a02dc22e48cd8b4e23342e648ed8836106400c48eb882a105c00c48e987aa224a473c20d0412032402d48e586920e22471c4ed11191afe35f85aa91c313a425c48df868e167a3fac1270fea20da44ac47308ea1e52358c6b1112a19da2ffc6cd0bfd1fd63fa820091bb0b3c19548db8b5622541de48d983c6080246bc08d011e00b403a48d583c21f1a469c51b0b8119be365866e8d371b2c34d48cd919a1b9a468c523103e1f8c2e048cf80a2082a31fc64f0c7d233635384c0806f00dc05548cb9132172a464c5590b991ae635d86b8918f07d42d748c5890a04cc27184b49187145c460c475093d22fe10b80670429180e301801c9033206422e48bd9136085a349c6950d2522ee28c85c091130014054888891730c9c3da825707f522de28a84b2916b09a42e248b38a1616b412d47e38fc61b4236fc6df0d671b8435948b183e2096a457c055011d22b641c85c4915720e42e548a98da61a3a453c03b05b60ed241bc1270fc118de41b8636914b141413048a387c620fa3f3c7e7003922860228204913f052426145e5829216ac26185e50d7d227610a889b8dca18ee365863a91331b94352c6cb0d4918f633e86950c79225e04380810071125e0018005092d225633c86d50d7d19de03183be8bdf19ac03185ef0cee0efa448c8910405224e1c783a6912320c4315488f8aba172a413c4750a2e1574413849e911b08b42da488b871e0ea2444c32b07f5221e2b284c0910b10c42e545e78bce1a6a441c565098522061cc85d690ff146c2e1487d89ca16d2358c1e70b55176e36785da8beb17d400e45f38be60042303c38f0bb301141d445d78bb2175a2b7c01d0ade181c34486b090f705bc0b983f107de024c04b8313061e1eca43cc045024e089c102465d8d9a1972177c2cf067e0bba43bc87508320a3243ac5c908362032439c5c510e31b442f786df0f5520961c388248ce700d4037428d851a19ca437c57902a6133a436c415100e172420b867290d70d04194484986062122434c34f0032105c2aa486786960baa432c00706021334268857902a9218e3c183e10ed921863a683e10e91217e3aa870909be1d3a42ec5790b41216e3b684d90edd216642988578a961efa42ac8530a8e1efa429c5c905161efa428c75109b61c223dfc40d0f7d213e1b783650b412136081808c8f9f15e43e7484b818e2032424c5770999211e28a84b0908b0a5c40e4843833e0062420c471027e133a41fc22f0b6d20f611785b49077170441cc7f30da120de3708696906b1fac1de48338d9619ea418c6e10ced20be24385ae86b30d5c1ac468b83e209cc10446098d16178e00e85e30c11209e41385ca905b16b4286482b859a0c1a414c56b0b95188605482608a83150400c45ed8bda1882413c7f30d2d20962a085a2901b151440648238bce18ba410c5e70cdd207e2af84730981207621885ce90370dcc2d048198fe61a3240bc1c100491f0e3e186de902b13942d9435986b2172a409c22b0b6d18b636a862c9023110c1e6480f8fe6173234cc6d50d3120362a380188c231b34308480b8b9e0d8c2e64601803a026c30086138d9e184a404c44d064a0fea403c54b003120162738803846216d2369c6d50da520061f085b28fff0f742db47fd842a1fee3d8862a8bcb179435147f988520f323fbc32707f518d62f686348ce70a2c00c45eb8bd619ca319c2050ce61a54319466d8daa19b23fac5e90c611fce37086de8c8317bc32047f189c216ca3f7c5350b911fb61de85d50fd719ec36586e48fd308ac2da47e78c06196636486588c4f1abc31347e583c609a410047e38dc21a823f0c473093d1f7e1f485b68fbb0a1400c41a787ba0f320bac1a702e91f6e32e86cd0ca11f6625a84b3069a0baa3ebc3730f951f561b980248fa7060c28947d188ea145c27c47cf8aee00923e6c5710a251aa637086a88f97071401247c98ab61e12033c06700ca0532353c6bb0d4d05360a5814d0f4f1e9c000469d80760ea22f4c5e90d391f1e03182168f8b052410a47c38bde19aa3e0c4b7096213ac09b47bf88160062141c2830a751ef6141828100311eee0fb87b983f200221a1c50d0a26068c1a180188beb18042eec0110bba17d23dbc55b0985175e2eb80008f6b124c19385108f67000400885d70d9a17ca3d8c6e10c6d1ebe2ff86cd0ccd14ee29e853b00311eb60f8827304b51eae14b85cc8f530c8416c47a7803a176c36786008f4b180400e45e78bce1b5a3d1c2d1059e142a3d0c2e70769) (ReplayFast.packedGroup 6 0x2be3a48777015e25b24b7c0cd083d25b62d9896b8b6a08cc1f54831800e04443ec40af8d1a02bc38f468d8e9a0f543a340af815e1d2a164c7eb0b9502be3a6839703c613a424c8967015e0b241de40af8cf219f433686e90b96157c05785d90ec90b261cb87470eaa157c2e586e50dd219bc3028693059102be33e88310dd21a342e785cb05360a642af80af0ec9036605a80d90ead25a649c8297044205244b440d981b21c7a4b4c89b128d03663a6877701b21d241e9874b03c60e5c4b289510b66259e27087508b7b08cc2de40d98eee03643a4496384421f1206cc0d90e95240e14b821681b30e5c06c861d0dd6240c49c495188f6159434186878dc6172a06cc0d908e2259423d848109061a1c27085b312a214fc1d784b092a70dcc182495189e20e5c4a883bd0cfa1ba449c495189c20e5c17987e709a215640e185cb0b061b941a88833077e01944a8468781b211ec3a840d9872e078c46d86830bfa1af417986790d1e1b8c3158687077e173c2e580d90ab204743f3895312c6259c2af89610f35259e4b0879492c714fc27484b3090e1d4a4a9c88f0aca21dc3cb47e7890a1384266460b890a12c21b0c367071102d63a78237016a1ddc3a4874b06c21d5c38f83d3072e1f9c1ec81e312a61b94305860492a708dc30e893e8fcf078c4b0878708ea1a0c37185cb111e15943c488150f090d861b0874c8c1711d430e860a86c30e5c1b087310fce0a5c40e86e503ce18123f3c47512c21cb21b0c39703c60d8438d87e70d061b8c4b0871710ee223c38c47e788ea258438b436183c60e5c1b0881d0dca181423c847708e60e5c37286e310661a041de83f107de025c4a9461d87ce256a305c9610dfd0d860f183970c1617f435e862b0d0e049c1cb83f10476088446c40d981b20a642e58361003a18741f8845d0126258a305c47908ee049c0f18397073e1f9c316868107e2024c04b823b040e236411380490bae182a4b2c9610ea5258e11d80f7044e23623f3c3970cf20efc1de80d90dc611dc23982990b960d843f382fa92c3106c20c895f8a761d6e14685c88a3b1a4c1de82c988b60906164835507520e9c020833712c107b60f18682816b1ccc3bb80b50e421c1439387290e4a1c8c1c883d512ba19b434083a707e20fbc16f82dd012a024c04b81ed077a19f437485cf0b960a64120835d0f4a1a0c23c85da83db1a641ad875b0d0607b42ef89530cc217dc26d83150a3a04923adc47308f2254a05ac1e30eee02d43af875d0eb21d6c1e983d912b61bca3adc75b072e2574340868308e611dc23c83f107de025404b85db12a60ef433e86e90b9e172c14c835d0f4902d60f18777016a1e0c3b68779072e0f544ae866d0d021a0c1d3888b07e20fbc162804500820254199895f077a0d6c4b0c2e10ca219542eb847f05f5257e33e88310dd21a342e78299015d25763718938816b1d2c38480b507a625743b583db12b61bd24aec3d307ae0f5437c895b846616da4abc9390cc71a0c37140b58eee1d243a683910cc619e434783bd077e116c22e80cf04420d54093839112ae11dc23c89590cd619d4327863507e20fbc46c8093012e0cc405a495988f211dc239888b008225424abc1270722078c30286bd0b561a142f5863507e20fbc44588d901260cc4022826501ee25562f0861c8cc70e440f1866d0d021a0c1d3888b07e20fbc239847708f211d416f8047008a010404a8953077a20c4346845b08ba0d4c07b83150cc618724a9c35b12a30bec4a7c0010cb525360f1866d0c5a1a0c10288d908ee11e4023804104ca175c2f9894b85be0e9a4a4c6f9015e1bda05ac2650f6502be1c8845b08ba0d6400e861d01ee02bc05a83f1075219bc342477792921ddc21b876a929310bc2188768928f079c10a434383060d0a4a2c37d06f617d24a1c9390e652506072810482a7054c26a493f92721bba441c47b110524f644a851b093924ee23a849c925724ac3cd851b0f2124e614b85ce926f0dd42c28935803e115a499c49508a707cc2d7445188a600842284931892616ba497c48f09991f263e48786925b082c10881f3027124ae28c85230f1d2196211881f81960ed23fac1dd033a1b860c8850c8dab0b3c17186ca8d8f000c0fa86c68d9f22d42e085230e511b2e28586c10aad1afe08986be8d93049c3f246c780a21b16106820b033e04e2361c32705b11b0628581970a251afe0c98136824b04943f046af89b61fd234ac48f10c9193626c881e8023193400840018c9a000200ec6af0039178635785e08cc71abc33145df8d92177a306c6c90c19197e367865e8c471b3c31146058d961812341c6d50d7d1a0636a86828c871b5432145fd8dc217f2327c6e10d01191e32786468d0f1a54343467d8d2a19f22d5c6c70b551af636285aa8c0b1b042d545fd8d7a16aa2fcc6c30b550076302801c802317f400845f78bee00422f0c5f9002100062f080008bbf177c00047d3892a1f4a468c4d911a123be26c88ee91f713ac401483789b620da437c49110dd1f3624687cc8d1708ac345418d845223ea0bac18d02e9237619f88dc925313ac2dc4129825204bc0c3484b84f2212c15d49278a5e17221b4c37506d2168235dc59d06d6168a356c6bb0d592496098816c8c5f1b2c31746ab8daa1aaa0b0c161099d03ae075825a9097212c2e449238a62)) (q (ReplayFast.packedGroup 6 0x1dac21f81aa815f02bc0d5c2670b9d02be0f1826901ae10fc122876b0c8a18bc0578202803b1c4400e82210356099c2e641ab83c609a42b185690ada06ac3c487870f0a090c24684e50c8a191c31786dd11b21b242e1811d116e1e0a00ec71107da088400e83a19016099e37180418da622d200ec269003a185c45a81e30dae1b44317864100820912103c1e304d222d436886410fe6091412185cd0b9e10d410387090dae0fb41348221035618bc0f188d904ca080c020811f0742185c302862709ea05da103c8b50da21fcc2e78433086a173413481e30c82090c0d582450dae18bc33783ed130200743d286170136011c10383a9021625ba020c1e304ce080c020809a93030e5402083a892ff1a9c2fc4835887a20d441446538866194a000c0010e3d25f623a872c92f720342e449798e5e157c39549758d760e2242bc8570b91036623c84770bb5025e21888268003000406c878b012e101c3ae4097812e1c424b9c04507ae222a04bc1e310b21e0c093885510a60e8c3c485150f0e137c23a849f0d2e1a7c2fe8635071e025c3b540d981b21d5a4b7c393072a176a4afc2db09691fe608a8184824718e437182170b9e017c3fc40d981b2048c000495d8bfa1a5c24f494d87a225262268024928b0c0c012475b858a1a0a329c35908b5048e384822102450e96008865305c10d4e28a840d0eb6127c23a853b0ea505f63b889650dfd048e384812312920e94214843110a6078c11b894509321454206885502fa01141a982050b4a18c42f4885f093d05f629d87bf081615644a6855d0ee2102c3df853b02fa1bfa1d2c853128a214c49c851503c61b94371869b0c5e0e941024949824e25224a6c70102fa1dca4a4c853128b103442c88550a76072e3c8855d0f1d048e3848945086a048c0e587aa927f11d43b841cb8dca1b9c31786b904ce099446c82630b92103449f86e50c5e236413185c90a2a1a6c206826504ce1b9c35c875b093e11d428a88550a76072c3cd41238f561c240918127128a10d437286e70c5e1ae41338853081a24fe42c885510be24fa4a2c70903c6172c37286e30d3618bc4a288d9040a098c02285c90a2a0e9428e885909471bec4b2876c874b1d6c24f84a30b4a0e944a64945824e21643a7426584ca048c46c475b89321d6a49fc515101a21643c881cb8b1a162c0e58944918313a42da417d87c60f341e5806b00d202ac1fd836d05a60cac004853b092a05f42864827871e0efa3adc85510bd19d61c7860484cf078c13380470405199610180b1048918ce0938473106e15b44ba44a1824e128a06cc0010eae101c38584a108621d6433280d90c6518060d586008ccb087c11385b707c61bca06cc40d08161994372875b0a7620343b180d90ec91996093869b0c5e236413185c910aa145420687650a76137c460876289431284319c8590ebd128609388550eca137c41387630747102c206895e873b14ec2e4400180021c7a198c57109990006000874c81b315743d54097824e025c0f18205015f01144b286f8812f087c11385b707c61be204ac8610b6d000606c80af00020e72049c2050b4a0e8c250400186621d9c3c0842f127210bc1c881e30dca1b8c374866f0c0a1a0434985d907de0fc43818093012e02541f1800112ed0cc64ae89730661186e1f185b309c213a43bd877f08bf157c3d543318e96172c2ac85cf05320a6c0f182370e8e0e44198845f12ee0f4c1f186fb129225bc348868f0dfe181434084f307dd117e1c881e3044e01142ec866b0cea193c31a83f10476080a198c12706620f8c3788353844e0b2a198c5b7043e0b2c119893e8597011431985d880030b2c23a84790bb6000430d866501ee117c1988353062925764b9895d0e95175e1c983950bad25961f1895a92bb1b94337895d0e8e0e442ec896512ef16cc2db82330df613844b486fc92bb257410f82270b6e25961f186f092bb049c37181e312ba1b8c2d2896507a625343a349658dca18bc0f182050b6e1d1c02282330de12576341848387221d1a1cec71b0e1e10bc385839103c60e7438b84830cd6193c3f985fd07e20fbc2e785cb012e025416582990ab20d744b786030e2611e42ef4483890616dc11986eb0bb30f6c2ec448387a60f8c1d480450dd50e760f189390dca1b8c30286430d020e74241887b07e20fbc0498097012a0c3c18885df0bee180c13282990485036605780d912ba1e2c3c1872707ba16dc4b8896512c21e1a4b2c4d7043e0f740f18711024e11d445386390dc624e414b82170852017c0d3495d8e3e25744b2497589421e9419d85dc8837172420d853a92cb25943ab495d8e120364057895d12e710bc3a5495d92ba135c4b8c3dd0b6525764ae874f12e2087c3ff4971824e11d40f183dd114f1a6431684a1114e08121cec481073a1a0a32ec4b50962068409b40d9815e0f742d984e101b21e043c587310e361e64217896881b30f742d984e109d2135c32e842907960bcc4b9842f0f121e1406c855f12e21e1a4b9c77f0ef6157c06c877d12e311ec26086a70dce1eaa06cc0d911d9197632e871e90d70524441465d87ba16cc4b389690e1103662a584870b92067c0ca84b70a1a1444173836f10d502d618a865d0be502be05a80d9015d14761ea838f0dca1ba433788330a3a18124b7c4870a6a142c2e4834112dd) (ReplayFast.packedGroup 6 0x11e60f08218821311e4084849e93b7001c18249d9800a01624ebc96500dd275645685cc915322a42e049d388620e3c1de8911922217024e8c4730985025e1ea8096939f0b4c18346d585ce1b52423c4e10b690d8e37286e30cde1b4c1d385c105b6211a1abc35706c6162a4e6c7f30b9d272e054825e9393146c24f4087810e0172008c011070119062918640938f0b44176497f83ce25fa4e2c683138718e43e349c1872e198c4c94907920e05524dfc0350b5d26f629b82e50a160dcc16c49bb90d61d024dcc0cb10ce26de002805a936b060c28849b1841a082406489b084fb07c4104827b84f609f400c49b383e6122c1068209096612d4064834d1363068c00c49af869e033400c49ad882e23ac40682810b9105460a884ce935712242458008935307cc4d3c1f5001125de0f089768c8f1dbc3238736934b0334060825c934710dc2e547e18a461f824d0c1930309267e0638104933b030405647b38416083c1168138878310c422d412587820d7c1df41218fc2049409087b2933713b42dd4999891a15f446c4997887a20a24cac397086e0efa4c9c4370b9d26461cb842b077d034e1ba850a81a3034406985ce931f0f5c33b498d87220ea24c5c1810a2526262ae85cc930f038403a498589ce16e2303c2dd0bbd17be1c883d70c0e10dc2f749838c36170a10bc15509a9036e14f821701b6173a030c29f00c2085a4bbc47311b51fee3fd820285330fa414c47df841a0a9c107464984661f7a2f0c5e10c9209c215fc4df057d25be119808892d3156c4aac47b0bc9240e0dc81dc866f0cdc44948d983021432468c6d30b8219b4341849b074d230e1f08812916f157c3664891871e0f5c02288910ced208e16f82dd0f65203e2fe86d08f6f14e429b80188def01541054291851e0a4400c46a98b9212cc06688428d43085c32dc63f0b5518c612d819504c1178e458825f037a247a2b1c13309650cc60fb8008857f11d42b188c2835b0d0400c41a9891a0cc206ec8d10a4603740d686b481bb157c31885cb06be17340d480dd09b211cc291858b0bfe178c333865b057e190624e85e90db2170215fc35f057e0cdc17c843106fd18c6291883a835b1b4c2e041a98abe136429181ad035223bc350858c8c13039c0374481891e124400441e5842e06b410c403d807a079410143a188f61eda14cc103011d09962b884ce848b0f3c1b8882a835710dc3b6417787220fc206bc1d90b3d0196384806503561d5414b80d6823f203c36840d7844209a40f183a1116a1b5c368862f0c821fcc3f282650486091414c85cd023e035c0bb41ab852e06aa220c6d10c9e0fba032c0650e110d4e2f586bc8473003c0464227871e1c2a032c001104601943ab417d876a103c0a2c2cd05d901960f184590eaa01941f483e507c2051442f817d10c61bd43ac8127044e011414582050ee218c42f488c282fb051403283e507d2078c21b817d044e1bec37986f7024e0a2c1c788530dfe0d4c23a856282fb05f411c86310bd2255211cc2390dca1a6c4aa42398aba17343a781271186236434b82390d521f420bec28b0ea50516032845910c210dc42c874a80cb08840f1886d00ca05f4372869b0c5e05143a783bb89be230a0bec1e310da0a5c03284290f5615740a2862b0f62085c02f828b079a1dc20a2c28b02f90506304844080cb078c21f843d086e0a5c48186e50c76085c4a383bb00ca05140a08605116e12043d34903886e1eac2ae88b7851610043be486d882e21b243cc4170739208e00087550eae078c411885f051622dc372869b0c5e18ec48183e907ca25543c786ff10f21d8a481c28b03c6240c0be895591861d3a0bec78f02fa049c1108205008a10443b1490383c6240c46182970442085c03189769187049c461490383c60a5c11082170b6e018c11986fe916f223c3a9482392721b9441189690ea1208e22c84e10b6621840f184e10b6a16cc1f4863b043e1854378480b8b96223c2af8794900f0f942db428b882e0a2a224c44b089200922b1c5e90bf10a6614c85630b9915262a4880685170e7414588ea8cd311ec3414011802219a2332c6650d9217cc36ec5250b811b2613685c48ccb09ac29385c280ef20cc337882700ee222a323c149128d050e23f814309851916167833f05d90df61be833b0b1505de3d2855d02ed189e17584b68c47163c3aa461b9046080a133c26708b918661c783bc8c2f14b425840f78d7e1442067c45d08b6033c07b837d12a9185614b87c68c1b12542d74601864e002227ac0bd005e01620bbc62302ed0a6e14d82990f490006000871e803b079c4814001803a00043008221003a000427a86018e221c3c14b860c89eb1d3400e8001052e13d431a86dd116913d630686010d921de430a86f709ea06aa30ac60d116a1b443f9881d0c361da2306c42f035510d641c85ce84cf03dc2ff861880930524263401d8e9a007400082970e121d1c024821f044e06ac21882670b6d01261f681e304d2180445a86d70da218bc32087f3040609142e78029086a026c30a860d09ea0122300c1e304d2247436b86d10c5e190433244f5886610d40f18269116a1b5c368862f0c821fcc10182450486173401e8600867b0f9c378426787ba0f9c37a4207867a0e22057c8d904ca047c3d9401d80020a5c1038711003a02bc11386f912ca))) (q (q (ReplayFast.packedGroup 6 0x25bc44942498fbe2af451180e905a20b341678007052a0b6c26b8a99080e09244958abf004a2a5c10b85af06ea2aea55fc92b052a135c0e281c109aa2a5e54b875684931f7c55e8a99143a0ecc00384ed04ea0924556813b14f308ac1054249953228743ef8abd03b2001c002824914f12af63ef8a95094a2aba4a4c94914512aee12983fa955b07c45564ab989d20bb255bc1bd036e0692511c2d1059e144453787a304aa0fec0788a22956b12742f486990db21ad42c6879f11a61e6a559c17f0a212ac63b884310f0d03a607880e8955f1eec2d7493f927e1db2556c1f702752a4e0f88a92953b29bc0bf850d0a220c942c2424984a209240d24a9b87e6142c1ba858494cf082410881f500b52376002832711b91f7e54e84ad094a0d2c54d80f10fbe0b9c27484eb155a299c2228403004a00640de81b7034a1f745414a6781e2299a556c007000a110c2d78859084e032c06681fb155708ac1084aa98806006254dca9b0fbd2a9e39a80650e412a9645a8aa38e5e22ec3964a2f8196033410747df953a12b443383fd076629ac3ef8a2f03ea1f7a536c00114da1d12550c03900112a7654c83fd153a03c45508a6794ce115a550ca9d01e22a6450e83b30696113440b8025038a2a840a289c705da13542d78005000e13bc0fd8231025e1f741084aa1953a11340788a99004a07141fe834501ae287254fc7570eaa19043a74a9d952a2a6e00282cf11b92a561a582ec91bb2a541fd40e9804203a446e83fa95330d2c17842ab88de0aac2db4a979486170436b86d10d361fcc24e8a590b992a5606080e901552a4e13d820e91271d1c51f88930e91226644c89ee950b298c1c78a8495231e743cc886b0e3526ee1e883cb07c61822383c73f13761c1a547c74500ca1cc219fc33f059e0baa323c6470e192a3639b80650e452a2e37186d30b862a263aa8a878a321d4a542c5190ee12a0e38f80650e652a06167800894ff08c42774389859a0c121a2c345071129f609d81a4842f139c10b4a7b815200221d0c149074129e600482d10b5d29de1c788d494eb0f14182492b92561e4c3ce85170f3d1c4e389878d0f1e27bc539c89910d529c62e785cd14a2157c5294a6f838a06f42864a6d80021cf439f80dd0e8529ae2758a5e94d30084533c0230549299623d84c294c71d941c7877294c31d8c23d876094bf00043994a5d8e6e0e3c39a4a5b8dca173a52cc78f0aca1e3252bca4312561d5440586e50d3612743a74a5594a60374520ca410ed9294e3c284310edd29463b984310f11293e24885ae949b122c4f54a4b8f2e232c3cd4a498dca291e4198a45877e018c3784a43912a1e3c23d878c948310c43c14a3f947e290437983d90eb929061ea83d70df128fe3b5875907b61bd205cc1f10a1a14c4491827b017128f60fc826094770a3c2a385c8947326a42d74a378b5a0832271c48509c604ac3ec43df80aa0f7a02cc3b5103e016251ac301001128ce0ec8941056d1f2e1ba80f10f9517c61938184801717c4005419983320772518c367060928be0f98008945b0d3c51682b70566031c1198019032e097412c88f901be07e420080ac945b0d3c0ce80190182269412d81b303ee07742978186921f08c415982b503ae243a3eec2870fb922fe31d860508fa22fa515c4ef107928a61ee83ca91971594465888292a7133c4a984d0847b1b9437186ab0c0a08f427c427784ee09d400c4a27850223b2512c4370e95288e1ba8024944315cc2ba80248bc3063c2f0499d84be0964074899c943f096412d817f0142006250ec409080a00621efc3df0769272623a89c89437067c09e4a19852217240d0820e936304cc2b184b5069a26c250bc1490f090e2e2378347071528560d181a10421153e2a7858a878303041e04a13805a01ba075c0f101d524be2d684d1125e28460e18154941f103c2098018941b174c44c89d0830b144428581bf0309282e03880f29413142c2878495037a061219bc6e50d2210c4442891b132e15b422d80b70b8a17043d28337031e17724cdc231133525a627384ce8783039c4b440b98142097a008c43107aa0e3c37286e30dd219bc41986d30d26224c44583bd0b8217141e082df01720bdc2958010915316842ce83790a2a22a422d436586ca081a10ec29703ce0872503c8ab0b81281606e872e9407119408089230b3d28061f083ca93ff1a0c37185d493fb22ac46949fb888a00924fcc7f30c9e173c2e583ef03620d742b749f7864a0c9c182484d87d208cc42649f583ce1c72195c341065510ae1ea842b08b527ce1c789f1901e17024dec013084d25a601980aa85df0bbc1fd80c10696109a3fdc38f07aa236c2d582f705ea18fc45f47c78ff61f1a49ec1c3004909062d2824091ab13744b4489183fa000218bc493062d1f860f088908b0313c449e457f8446235226cc4d90fc110862bf80230b01107620e8015084101de1eb807680cb07f40324317862e26f2448c22311211b5616886d4910f11ec44349ef8aca17320a9c49102a526d624a89b48ff306ec3fc49cf86da273a4d0c11313411826019860891cf000c09688e693db00ec1d649eb83ee16ba4f4c42f08b5279e218888e87870f0c3f5881c93cb000c02c49e389d21fa24c1c269130527860228223040510ce219882893bf09a42e14117822e05524eec1130271) (ReplayFast.packedGroup 6 0x1fcc44183570b9a0a7c0a64a5585b20022519c1e10e3d27be01289cd84a60c841fd49cb8fe6273452989ef156126f60fc89ca922f0c9c16c850b06e62b9241dc83b0b99053e0a7802491b302a4318825b07f6287431480cd0682109a458c6d3122d065635f8195026d1ad64d284268c8b15d446c462987fe2aa22c0c9cf07a112b619285730a1507362ff86290399092600b89bc834b22c412f81bd030d06560cf825c83170d141a589d708121384322818b07f6069417680050156037c00f8021138e001c0a28a1d049212b43da819503220ada256c4e50943160c10b41a5868a0d2c4eb84e1138e16bc322818b07f60bb40038407143a0ecc0a284e709ca092416d84d715e22c245498aad049e095c4958217034a15640e484a10b821e743c984751569128636b869b094111ae01280a707f50d161a2834b05e2214c1a5818b068a11ac53582cf07e6001412483fb018202ac00c84270042037c1c585b1056a066c15c44a58e1a1dbc3b8814914c911ae27484ad094a0d140c5834b0492189c19f82cd07f60304053801915661604235458f8eba1c4453b878688d7030421084d7084e09dc565802506ee0de423582b70eaa07243ab86b512de163a35ac6b511f31b4c45d87528f7309ec0f8820e8b2704bc10643458316164c1a2840708120b6c26b87b914ae001416782d107f602ac0108ae514862a7a3dcc18b0696164c0a28a2907fa0d14203824905b6135c52a8a1d0f7205fc3da4593943a062c12482e714ae28cc054800903ee2b6a1a2c18b069613a455c80050c8a0ff450e840904920fec2c988f90156008400f83450b0e035a549ca9303e2064c57d48f983b209dc15b82b3046623e22c9c4e90c8a062c1fd834b138e2ae450e82490f461ed456085730b2606540128aab81be0ada3dcca1d0f7216b424a8a7b0c611ee655983f70f7128ce1fd8b0d0c6207e454049d789c20bc21f9c4e905e1062e4eb83f3089e1134221818b0696092417884ad004a214c5194a4b8e321e5c0a48a4a9467109c06580cd14662aac5854a33819a031c4d281b3056d275e1d783f3089e0d2c519814505da0f3c00289d692cf09dc12e49498b821d5a250c4a10e9d0fce1a583f3080e0bc442c83f28b030a0442b43f3869616041788967126a0d2c2c08145031628744a4800705a20fcc5828ad5042d2c164b38a1d12920b4412487b501a606540c88b1087e7259c50e8581031610a449b83f30eae1d4c4b789fd0e9d25261fa824912910fce1f987a30a1e05fc52b49678b020d2c1fe82f08b03062c1f984290696129427084eb0b0224dc49a850b1466259c1754a3387ea09241738a1d1293295c3dccb0d0f7218c22c0c4eb09c212940c583f3069609241fe8403088a111c23082eb00322b9401280070842073c15b8157032a071a0c5c34b09d213b455c8145138e0bc40028007075e10240c5844f129216bc2c0881303f516065568aca831713a41a582f107fa101c50e8409075e2ae400384ed09ca092416d84d7126a2c4c519818b102604ec00081d9034a2c141318580946709dc30e8a32962713a41a582f107fa28744e38ab904921e8c3da80d30b260654588c45701ca0ada587c1bf03761352586c1f702f60982585c4eb15052c1e226844f00492b561ba85829523111c012496785a20b34003821709ae2bbc37286e30d4a1b4c5488967125617024b3c4d715aa259a49dc1f104e608ac58344a1894224ec396458d950e1632584c17909de16bc1278aad034a06e40da84d4894324ec2508716960f09640d982b2959709dc5658018960b00043a245818e82160439e4b038e922c061eb86f095ff0adc0ea802495fb1c84093870a95f709ec12c4af984ea2b2e0bc8aca95ef1dc43f086fe95eb146c3a94af384ae1442578c51104ae16ba47ec1f711f921fe0fb887e95df25bc2e54aed814e098236fc88f0aba1b7a575c37106ea1352574c1e111a921fe0c182608bcf07c42d745818b02179c43f4ae7936a0022572c50b1582161249ac0231269295e5358a9480fb01f41584a558eae1d5452a8a5695c7037439e4ae1846216da56fc0dd0ea91c4e14b871295ab2b543aa4a6b894a219c51c8a6a8fc71f8c45d4add80ca1cbc39587050dda05242af8225052e22743d54a6b87fa29aa56dc4a50b5d2b66499800895af0fa44094ad58d4a2b4e3a983a10e111a363468748841f083c104822f00b516662cc82b895a30dc41834acd92722b343a0403380660022567cabd0b952b364478742806f02ec01b4acb839e0692069c32501a502fe05f803695931dbc33b86fc958f1dc433b86fe958b23543754ac3916a1cda0a9c02502a600224fdc75f13f61d9a560c50b037e144255fc7ab0e792af655d855f12721d0a55dc9390e7d2a5e00f858494471d0c45a872e93f71d9406e876093eb111c4fd4987879e224e0168008809f013c00447df83c227d2363c2970e89188e04786c7130e022a21ac8f9056d092616d84d7052a0d2c3ef8abd059e0b3451180e9049212b417384e909c213ac2108893002610d4012890904ea109c22283fb06ee09541bc81a50392188c4b7c96f0abe15743ca46238b9a1b9c35c862292df1e5c2b2879a886b0a5455b826304960a041fd84290eae10d42e24893801e001414a80190142032c063840307f610a42e786e50cde0a84012844d00ea)) (q (ReplayFast.packedGroup 6 0x1442de87df007a1cfc39a8a5d0e3a1d04377866907ae011411180630c1e18e433c807b00c2079423c81250bfe05240054243852e042a01ec0510b7a00f43ef871f04d201442de82970de2042e02282230f8d00f63ef87610e422ca43b18b230de609a42bf82230c7218ec31686430cd21b9401e87e504860e642ea810b02e210f421f87a6952f157c2ad4a9587aa0e3c2188363157a2212539c75d0e422ca43798845113615fa536c1c50b0d04ae09580f68d3b0fa434e40f7890e14b425884b3067e03da533c4870a5a12c4259833f026a04b40c2412b890e14b425884b3067e04c4095818494a70cfc56089a10a21257e08e895e90c3031c07945bd87d216f2413c7330ea21d3c41380510b65209e45888270e8e116443083e90de2087c14b81e7071e11cc4e246a18b760fa4006845903821d443a784730e8e21843788709071e079c14b8063044a1a8250dc1db02d605b40888a1b027a0aec0d089148383076c0b5816d022205640e181c10b4211b415c4a3b8f161e0c57d8784946f08ac1188a6c92b31dbc52983d5071e27cc1de865312b128ae55c875e817b0f8c2dc405b805e02f402d4a0d87c61a7611a85b88b53077c2d4869d041522c6413822b107f08c452f422982ca08a42134165869e0592413c0510b6908a606680c7057505961a385a280cf21443a7405180a2101c028885900a210040288067045222c42d883e3001a1efc2058853051a075c0d08a7702ca130615d8a6901c6205a033c74f0982019c3a8855f0e3e1d1c23987330e922994586479f80021cfa260c4c109da1d52260c051080208a652f806780a2135c200879f141a28ac3a880670e9d02161168853160a08a43df883f010a2852033c7330abe11cc34687ab0dca20cc35287470982130c532874900ce209a515c22d00a222c4205840d0f7e0f8c1488a668f3f01443cf87548b331e7c429822b081a0a243df8a2b034228542cc8208941b01443cf84ee918f0524506479f94761efa2ccc03100b50146028875084370fa408182330716008446b4051843601445858ade8b270c241bb45578abe1e7a245c55f0f2105360108a9681570d3c2ab4051845605340288345143a02ac1d885b688a7122c22940ab826a28dc50a84b680a32b8c0a6805107fa16643a78b2d0ead0146116821b00a22a540c582e30aae0ecc50a40518b3208b458980ab15b207d40288593143902ae2b680ab0615220e0288008829b1d5c4418adf09d6086c26b896f118e1d1c39987530a32079c0a648c78f361c6453988c691072b7c1a2821b090e220c51c48e783e6239a599c07300712cc65328a068db3121c25b8917025a1b622a7c54f0b812b7e56f875695c7086c2774adf84362432554cae30e85243656f874e8c4724344f3421b8ea2086c3ab43c180aa08bc1f3862284370f042cc83fd09da1c243a687330e92187437882970292018c11288451136086a2ccc3dd11610f06274874f0b320f0233ec67d0d791666399847310220ffc2768b3115521c7c36888b481db13b4007823302060fa4046846f11ae03b42cc4b3188e6003c11587dd165e1bc438487470e92018c1c781e70292196c10e4b2f82060fa404688d701da0ad21e0cb2f07821ccc593c5890e9a1d1c3a48a65002224e2113c2270e1922c659383cc878313a445884ed14be08ac49983c1139e0fec0608249124604e42f88185001200bc51b43c192660bbc1e8856d0782224c18f8249084e03344964b2f89d21d3a596ca6513f922c63a8875709d21d3c26b84ed0e1222c43a94b2b800a01ba594c2970e6920461f08811164f0f2c4e783c092ff290c38487530e8e1ccc1c7897f10d515962b28770964b15943a94b238aca1d8a1e0c3c107f50c86112821881570084002832101560fea52ac37306de2952590cac30e451ade19386b70be12c7e45d8794894f16b42538208962f121c58b46c1864a1b0217ac3250d95019e17b82f500cd2c763cb878d1637148c2e04b1986820fea58bc50d134212da256c92309592aa63a387490e3e0e3c5544b158a1a16b41304b1380262872588c17f16121ed4004494f929e0be2586c38f0d0d2c260bf89bc94ef1efc0eb82b28d0f07b4343422984520a243df812f03ae29dc10481f302b207041594b0584520a2420387bf081a299e0978a6695f703743c44acb818603141054ab98eca03743b34ab58ee603743ba42078b3e081c28749dd8a622772558c1f704bd024e0f08473024e088443580930d452ab60de825a9553078c2fe4a0383aa15d45014a9f84ee0a8415b40938d3218b404986829527000c02d4a77845204bc0b24497892e29ae0fc85ae94cb1d24218874c93fb1d4c2b289fc94af09dc50f45f1800e124c2f849dd863e26d24e8c493064e12b4322846a91b302841fd48b190d61b0e45886a2893b02a40fc88d910120984227818100490d0e24a81f706850e064da88fd063e09da19cc1f911b1034622e845b01a217fc333838105be0ce424e456d89261b0a0a3c1470ada27420c9c19313b918ce2b5863291631b4c469423d8dc608f445848c78f561d0a441c487064e245c35bc3fb01821eda029c4ab0a6e1edc3ee805304210d5e1ab835f0d6e1a9444346d9918e0022121c26903c6090a1a2c4a90689156e1348872829b11ec2ad88bb140e27c436b86d90da20e4c1ca86a50d72) (q (ReplayFast.packedGroup 6 0x27c2067c3d5093225bc21885cb0dca1b8c33786d30eae1714551888b03fe1472023c7470ea2009c18b8277019e287c0fc88fd0ff6121c02387890012157c193880f0a2a1edc05083fb0852281a067c02705420a8c14a8811071e011c53887270e22009437281e104420d4445f40478ff6009c0238295019e0e04413887e819f121c3fd8047052a009c18b8277143e077c0fc80cf0a2a203c00440cf88620f544f989d3097e281a023c43107aa29c437286e30dd219bc41986d30d26222c04b85c10e3e1d5402380450a4e033a413c0a10f6d20463fd84870e9a13ac1c783d506c61e9c442480f864e22e449b850a8ff721643ab46078cde18141d381eb03d2181a13dc43104f5174e4b785cc84f725bc2e940b983e212540c187fb017215cc01280a704be277413d47fb8aea060405c419f832604e40cf89bc8fcb1d5c3f0c90d0ea11f1e193891715822a6c177479d802a004c2a9477584f6006405081a484fb07c413d827d041604d402d81a487432b1c1d086ea8e6f23e43714317890e14dc18f8ac115ca2a6c18b83fb01522b9a39ac4eb045a26c2350c4b7031612ca348c7bb105d18ce318818681a713a4069462783c2181230bc72b0e5228143984599864e11aa25ec3270a2512b643f800885ef092405540d1881610343de897a80230044442881d08620e3c1ea82f708e607844bb86050bfa12f414e86910d2e034221ec32511b212b21cac00b088e1114042822b08520e54012843d0ec21dbc3c687990f2e0e3c2918abb0dca1b8c41986d3131e170c37e826302060aec0db82b4887b021421e858b956a1db221eca2b071e0d540ac43958ea21d24115800b088a111c01286a103aa135c276897f14060ffc19bc7dd057505b61f488d682b3079c4ab406182660184083c16d02d206d40ac40d3890e185a013c03d001610a401384710b4a169c1ca871f01a61e143b0876f0f320f54083866d0da6234447485c10f1a0b6c28a84b109d21b6458f8796820f1b8c55d40d3807a009c1ca8757007a009c083800b126e24d423d847108520d5419b87730ee2157c503851501a62b9458b87a30a1a0c7c4d08626866f1d1c3a6800b126e24d43aa855f0ea62a5459883450a2a2c5a083c03d004e1c7c23d84730e9e13a45338752804f1d4438f8733010a1d5c005843d126e021449a8429066e1d643b98ab50abe21cc50381e712721db4135826d0a2a149428c86e50be61dc430285d7162e041c0c58026887b1ccc04289e3087a1dd4593876c887b02143ab83378e8e0e3c3a681e70d7a17f430285eb0da20cda042c859010a1662095c4e914cd00f6005803d087a1ccc22384290ea20e54239847b0e8e04ac1aa88fb00c904ae0fe858b0e9e13a4095879c887b1ccc01e84010eae10f43a3458b8b7a040c11983e909da003c46b443d887a1d22084c2311436266a01ec00b02121d442d3842903fa11cc23d8395007a1cdc39a873b0e7a1d0428e85cb0abe162c3a1403d88e618cc214803d0ee61dd42af88ab158500f6239863303fa00043a384710e9e13ac3ab868d00791e9e2af87548c6707f43a784e90c6600023cec79d04d22bda319c23103b60da422b80f11225162e274812a872b21641d18a4286ab11cc3a741098ea2002c21481fd0c661e9c39b87590ee6157c2e586870dca1b8c373839507261a6c35286d30d722c843ba885910a61db442d851511de19342c5810906aa253a3d3c7330e8e0e3c31981e30f8e0e8c30286e508522bba319c73303fa18cc3d347c7887a1d5a319c2330002076c276836908ae03c431947a783fa215421487a70f8e1dd4561883912711f1e3e386f90f1609a43f047c783c610f438186c704461fea3d3ca730eb11ace11a86b283f7001400381fa8de7167447285a0887b0e3c21e46a9808e0ea2319c0fb057118ae26d8632866f0f5419b412189b6048211ec5190479171e2e38908874313741d042f785ee20d2076c0ed0b79183e22f8a76834b07c40d245c78b8e28b22fbc0171431178e0f885e28be30a8449d414789b6051a2adc39f1509138e00384e28983001c49744b983c6260a23fc3910bb111f61b88a7487670ecc4dc40bf849e02fa01bc0df006d117e0d189ae887b078c40788b486fb0df417043d790662b220b3ca430d05014651f8a630ee61c0452886768017002c200800b00a2102c20687bf02ce215c2a4819f0d5212e4244886682cf002c0288167111a16620b3c00b00a2297c3df8853033a0684205828d046229dc2608166848725d42d1420387d616ca0a1c9ab0b5d002e0058811116104963aa84dd0e11042e399871f12de156a013c55f0e6e21cc3d5826b04da1b9437186a50da622ec2e087710a2a14942438563096617dc386813509ba227c0a185f108fa002401385de80f70e6c4404061825a26ca005c0510fd2002a01ec1e3071e22d41b186d714e2265c33786050536260423e847f0bb5002e4138051116216f400587450ece1dd439887030446018c00e86390cda25ca005c0510b7a1f7c005803d0ede1d6439b87730e461bd413480450446080c31587f308bd00f600587330e3e01442de80610fbe09a401e8269052e042c54b86fc80c31d84390876516521bcc2af857f1136173201ec2430e01002e02885bd0fbe04ac00587590e6e1c8c37a829704d2011411182030c561ec447d86468017) (ReplayFast.packedGroup 6 0x259452f822b12661fa440983c5004a01342d681f500120c9c2b68ac1069a0fca026c9310d8a15d40ea8009009a248c4a08207037a0ae2034c3a300a6004404b800b089e113421483b713f6009451d8a37025624cc0348353025216bc0978471024a1b1401d81d3046e0af42e285c1155209b41358acf02b21b941c9866f0d4a0eb419d85dd0be6195c2eb814b120213142b582f883a71e6438d87930aae1b1c46341298b5a07d40948008825f074c4998429126200243ab82370b8a1704131851504160824026812f12820064158831f038a2822034c12b00a60e8c0088097001611341f180690b5a04a44d4412b80a60e8c04b800b0852185c3ab8237057a22d45544069926216bc183849500d1014e04b805300ee04ac27480f680a7121c2d780970452297c1158053068a1b643db84ab050e032c10840538022025c00584870b5e08a452f805303ea24cc115844d0b720f1400483270ada2b9417284af0fba0ecc1084053845602f41a280530db108a61d181df090e025c0058429002208c449484eb07c600340308b0703a605ac09f81bb0386143428a822905aa0d441348979140d0d4639f87430abe281a16ac5c3046f1b443f98ace84531e6439887030aae1b1c1118050817f2c8c3b040978022025c28e8229017e10a408d8965089e1d5c58381d5046e267c54f834f11bd08de1508559037e07fc131843504b907fe45685ca810f07e4054802500720e0406480868237049457786e50d4a07fa05fc3510a3a00441248229012e259421f8497017e001c0fb85af02360b5414a82a3054201bc012858107a20d9c1fd82f30fae0284213834f0b36135c11b42d58eae0964130826304ee117c4dd834705e60c1c1b9859b09ae1d4452185c50dae1a94262888702921c5a05fc96500120b542d780bf05460a844f740bf801213644cf806f0b020f441fd82fd017e2bfa21fc01112ca13a42da84f105520a8c1508165004a109c42788d886a314741248229012e1f9452682d706a2122400480a906720fec1508341030e09dc4de4351949a16bc0f8813709660d143e042d7869e154a114c51d002208a41a882d7087e0d5c004443f889e11342b7849c86a3004425f8357087e14c44e8800884531474008835108521134227822886a30d4428e835709150d46008851d149a0d4418b882f03f210fc227844d0a5215be15080248a53004428e8a4d06a20c5c41781f9087e113c2268277004a06041fa825c8a3b00444b280970b8e0a8c42c83a3092e01bc150851d05e6253228ec855012e04942e38295074608da28dc73103c21cc4381851984462282114c357004a0a840c0849d0012124c19387b50a2614542ac8a070ead025e0088231012e23ec3f281db09da08a2278c011149a092419c84d900de16041e883fb0012028416a82cd084e0d3c25844d98042007c053846b030e0d044b3448b80220bbc17b848b001212fe24e80a905460a84404802489170b5448b443f884e0f5e050860107f5025e118885304f225943df860f03ae025a1d0c4ed14190e06556825e85af124c1938b070aea262a16ac2d705aa0e02034c00900d20f3a1c0c9bb07f50d5e0fb860c86a71d1c1ed86f0835f0f2c1e689cf035d0d4624380d30a5a0cfc3228af1160e0fea195c22f01790af658e879880c313ac116806083ff07fc525427b86560fea11bc7530ea22264443421381920172092c1250ea107fe5698750835f18241fd418d94d60022094c2f70f8d033e0d180aa81730d34178409785760a8c4cf401180221d22028c89d0b99011e30d85c4804f0d4c2ec40118e8e1d34008822b004e07c4139820b007601442f8868b008e0f5404b80b904b20a5406740b98252064a04bc2730d1602e403b81390a662c42008c04700a2215404b8a4300221d84395878d0f2a1e6428d81fe812f0144023858910aa13c400887610f0a1cac3c68799071e0f540f088d10c7219e434786e3012e194c442891b103a084c0d7856e80231d1c3a68051008e21543ab874f0b12004438f407789da200a028c0510456009c0f88273041600ec023808500ee27ec51d83d50f1a1e5c3cc8523111620842e04077808e014404289fb14760f54115802703e209cc105803b0d1604740fe823700ee222c33586710cde1fcc2f486d7031a13642e0852914a21b5c2e285c107aa02dc2f0418d8916221203bc051010a1d5a028c047031a01444958a3b0eae170425f86d080a31d343a3802710a61efc0ce818d07aa0e3c2188351046208cc2e3829504f601441eb86e480a308cc118843107aa0e3c13d82bd0dca20cc3528077074201421a8c3d504f20acc15d829501ea0af6218881904f5063602383a3147627ec3ab838f07aa0634395878d0f2e078429188d10b8219e434786e30dae19bc4ac418d831a1e44008872e831b10c42af80dd110a1ca40f0851c808f011c4f1874710b2009c023818d0d1604b409a822b03e209cc1058381034a02a43ab877500760d4431187890f921e1c38880090a32285c26e858f057a122418d82e5119607ac0f485df05b210fc1ab860305e60a74466462387aa222c33584bf8fe610c45774381862e032c00c40cf8862173c3e1888a808f011c274896c808f011c42c8351019e1d1a1a8c7850f2e1e543118798819f216402380cf0e4e1e243c3878b0a3211ec0ffc38f03c2))))) (q (q (q (ReplayFast.packedGroup 6 0x7c06881070a9a2be413b890f027501a600582370016025c27080a108020ffc314806902222c24012845f133104460e98009064e1b2a04bc0a10802002c1ff862900d2034419c8097001214e419380250afa1b2a034c069031902860058111004602842478491091a002405483fb06820bd41248427030e03344de42f5822202840058491091e002405483fb0682123401187bd137a247c48442d1864a0b42177c1f7149e002a168c57b0fa502864f580a082f707dc20587bf0f7a05ec12f42a586da085a050c0a1022229ac2d789cd001108a60548b191111044609580a081a306f440b87d7099d028600580a109ca034419c82290902212411b81108453028406883390016139424082290aee133417f89eb00110a1e4e987488453034419c800b09ca04440fb886f004a029c12d85b504660abc505411181a2002c27281110492136401281d50af21bca088c339012e0f5c49140a1801609f419c81110142008418183cb07a20f8c03740a1801608dc005827d02220ce416880a1050e0bbc1144287850e002a050c27d067213845268a350142084a088c00b04fa0ce416882a5022227ac168800b00120bbc16ac2ff0f510446011824909c2062416a82d7096612c4088834b030e1ad216ac57b06861f9c17f800885a3120400542a5854a002c13e8339057b092416b82bd04db24ac3ab826d0b810af627084b30962084c166834b0f76002413b8688854b002c13e80a1050f0bdc04b40a184fa025c3db80a1134a140c1fd427d900a171a136c6d10fe609ae3a4874d0eaa279c3a9423783ee293a114c249001228d416c8341084e26945878186844f2cc43ab4097812e2664012421389a213340e18582840f0d0c0e9c57d0049054e26a8153022a2bb20e7c7530aba1d520e3c5170ea507063af876d148218620dec4d1127a13320d7c36f06da13320c4c4cf06e613420a1c3fb0152094c0a14185964a1d42097c4ed0d39002e008800b08860f844b281ae823f04bc381410b8292014207bc381137a0cc206bc1e10cc50186109838080b70e3c4c7403d83f21882005c0110016016c01e871f13c60e54399405b8022002c03081f10d1609cc115820b13c6035c006805b04be064c27681bc81af16f408f84ed001d0186005801100c20a8c15080f7021200943a381d30ae6042c06b40f7802213a401281c1038e1aea030c00b0022018407b81090e8e06142ba81d2830b002c03080f70022042401187470616061426b8189039d06160ea83490b422a7c23685b281ef075400884e9104a2a7c0808541122a16ca030c00b002226b403080f7021227d40c280250ae61d1c0e9c74f10a2073e103871e81ef004427485bd001a06f407b85870382209435d827712161502030c00b002226b40308109039e135c0e9871f0e8e081e3a887530e9e024c38440d7870a035c31441d387fe295c2d689f5087a025c01241cf802226b42de89f5067201c447b802502af0e140ab410989da042434e800c80c3004427485bd001a06f40ab838704ee071c2ce806103b21afc09b81f704b1071e2a1862880c313a44708061096507060ec8628837b08c40e0899a831306041ff81bd07e62c540548188837b14c449182f1014228f40c441a188ce16ca0c4c3430ada00220c2c021012e161a0abc59b0b420674314410b8a6618a2042c0070cb9018616882ea80170044085803d0e3e002c1ca80850e7a1cfc3a180dd0e89002e008803d0e3e08ac0058447088a10a442c81a1001a239c03081250e8e06144b789f50eae055c0c481c905660a542ea86e510661a94252838f16021d4c4c78ac910d61baa0c4c96f0eaa202c37386b90b19055e4b78421024a055c1318285031206f40e481c7052a2a2c2ea41bd92de1d5454386cc830b121c0c281bd039e06dc53782bb02021eda0e7c487056a0acc08081b903661edc28641bd854a16143fa82b2830b121c3ee8285063e14dc0c2410b8022042c222844708c20ffc3148025039e2a7a0d0c5bd0466040c1f488d709d6003a0b6c233020605b2098c0c30575047e1198b2e8217004408584010fc9046e11884eb03ae04c42de88f48217042c008840111f6003c1ff811b052a086c08f822b11ce09f208fc757034225bc08f81bc82370044314840307fe23ec092840102160ce408d875703421694113896f037a1b5c352889f094a0e3c3b041bd94c6170445d855b0ec506863a8871f0e121d54094c1e111aa1d4a085c011080204a43ab83ff0c5209dc58481a105460a8401281bd092a042a0dec295153a0bd428a8559107506863148b0911fa042a0a7c58b0edd04d60f089e0825f1bf438080dd0df504a6094801082570a8c2b74129862e121c20186290f6e05fc54e8ab307ee259a08dc1350f71042e0048493064e0ffc17886cb0ada29541854107896a0684258409780d2029c19c84ac80d3007c010859880a708d4494404d8d9e288a008c04d012e002c214801110aa01dc0298a5f0fd2135c3ab8069020e1e5455d883911a5041e4fe80698e261cf2029c01100ee025c4f18a5e8023004404b800b00a61f944298085081a25944a087bf08be067441f82ba80a7025c02680110016113c226842910b2046c5668231125213ac37283e30c5e0034030874700a604740b4814f020d014e085851a809b004404b800b089e1134029806900ee) (ReplayFast.packedGroup 6 0x11042e041b18b9606c42e7427f89ca139c03241a582d6105c2a4412d85da0ed2089c12d022605e62038038825b09fc2e4834f025a07c40018179073a00642f1802f0bed05e600980cb0f65044e13f85c9069e04b40f8899d032e23b400c81790196044c3d9412d83e209fc2e487ef0a92152c0608a2f025a0692147c28f0b91071e0e3874e852320a42b5835f098d099e3298266837f06fc0b54281932a10dc164427b824e229a136c34b0769092602183a8848b12143f382299422134210dc0130845085e24084cc842713943f4420f82aa134a047c20f011e1d62107c08f11e1081e034885c83ef07dc4158021142508162e085c5066a02cc2f041d1879e0f2c07781d083a70f740e941f787ba07da0e9c02d03a607de12281a683a7074401080ef105628a20e8c06f000a1064176402d876a016401680050397069c56883ce8383018c1ec899081430f9c05041bf8a7a23aa0afc3e50b6501e60f086970d3e1ec42f6863508f2057c03c8204837b0d4c3a6416b8b920a04475416983962afa09ec16b02d2075c09e41bb8b5a0b620dcc34f083d023e1c8838f0ed1015e02b822f07ce031c04741af851217220d0c4150521067e09f84d2831b14cc370859c83171a0c420821482f7139c4464179945e083a023c223008d058e0f8820a82c311d446d4087891a139c04340c585660ae413b87dd03460314149415382a60fea018c0310011054e1b682d304f505460eb89248113003c04440a5814a09ea0a1c48502770b9c526818c8223139c2d940f1844612e2075c48f0b5d03463a7870907761c7a067c4e70b6902a626f86408143012c1da40878afa0542030c7d90cba04dc00b82ea80bb002c0d7818a80a31454258892a807b15f428940398016014401e848f0922123401c80a701e2033a01cc00b00ba139401e805100721fa42da85b3046612041f5844d078e021a02ec00b007a12342d6805108520174226848101520094150838104fa098c0e9875680bb002c01c803d090a1234248848f00a224d4004826d10a609e448f89bc8073002c01e8485092216b40288443088a2014007816d00e61204054819f004a00e43458060807b002c01e805d00a2111c22780a0819f007c0a140a189ca25ac40a405d8016014401e84e503760174437802480bb002c01e84e500a206ec0de805d08ae0c040688153037e002202ec1bb152215e40ea885d0692119454f403d80a200f407880a700ba21fc005827d088e028427085af03f20682050c051007a03c4053805d10fe1eb407280ef089e111c00580a1105e07e40048327019e0b3425a84b10cba1edc22f8231134a0ac427f8160819f09f426884c105b208c4172892904ee109c1f582b10196058c04440a180a200f4227805d001603c413e8447004210a406782f3060a0b4c12480ab0a16156405040cf80a200f407880a700ba21fc005827d085213342ac80cf001207e4075826301ef07fc3ab40cf864e2a6416c40a18d1a1d5c2e586e50dc620cc36981b91636070202ec051007a113c005805d0042001c182811080bb014401e844f0016007c07880a7025e07e413e8021088e0af201ec03d07460144005805d0142138406780f705a2009207bc00b00a200f41d1805d0142138406780250746138406784e702f102860dd81bd01ee115a02ec00b0746111402e84e1019e009202ec44501a2081c22280a1152100f6028800b007a09f415083f5004a2b540bd8371042e06ea01ec00b046e002c01e84e10a9a062c2738051085204ec3ab805d0f76002405481d1089a00941c0826303a7171436887f30ea6223c3aa41d188ae24d40bcc15515d5017600282d5004a017451a84568277002c01e84e709c2179c09d854d00a211140128af90c5101761508b0f05b20fe418d8966807b002c11b800b00a206ec068802500ba00f4034817903a20adc23185b283a30ffc13b41bf80ba00f20ddc37106ea13320dcc77314c60ef20d7c34d13ad0686004832705ee142c0c584cb0ad903de1808aae819f26642be81810a260fe419380cf01ed05e622b8a350379054e22b89450379050e3dd812f8c660982050c57d0302144c01e860080d306e40da84ce80bb06ec0df84ce80a3002c0508051091e1244246805d09ca04bc114800880bb02840058051091a1214248848f0b5a2014034800b0042046c00480a9033e100c345800f04360174599406984521202028c0a10016014403484e5025f15dc0ab406985de01a208dc303140101a600580a100a201a40118401023613842a6818b05aa002405483fb06de0a9208dc023001606240d783fb07fe18a4054827700120bfc16c82f10286046c48340698af61b0431440518142002c03484e502a60144003886f004a029c13d40518142002c034815304520024314812f08d60b4c028412f89ca07440d0885c80a3002c03484e50142054c1148179099a06f426885590af2029c09f85af03be045c2da85b3025e087c234807101e60a5402841538ae218a40bf85330a1904460fb80070006007c151858302a501a61778068812f27243a9406981421004034800b012e13842a684e70bce04ec3148af904ea0094053811082f328d450041118452002427384e10bce04ec200854d07f60b4c31484a102f22adc12e409780d20284200800b0426179c1148009059a0b4c1ff862908d6)) (q (ReplayFast.packedGroup 6 0x13bc052c1750fca139c44680a4822316b44678480814b062c08883dd09ce067c0068231014a04fc03b871f027a088c378413d87ba0f94378813d08f2018c3a4413d8c761b9413540a582ee04f202cc0a507f62a0402c419f87ce08d44c2418b900a002a052c005004202920b6c29702da1d520c3c023041d02be0f980ae82eb05d420584010f7e214c146819d01c608ac20084070016201401c8a5e81c70aec15980e3133d05d620584010f7e101c005803902ea214c2db828d033a033c15d8083142a297a0bac401080e00e411a822f14bd05b64c48752819f08d4067416789d216ca0b2c077000103f601080fd08960e2a0b0c6ed00ca1bba076c0ed0f0d04c6388878715d21e22076c0ed0ec5040e37f8ac50df903b637f877d08fe1cb2075c6fd0f0a176439540af83ea28d4114406d80da02bc30e874680db04c4057806d01d61d1a036c06d09ca1d44057874700da13b4384806d09ca0ce40e9816108e61f7c0b281490e921c7c37880630442196c10c40af82ca215403684e509da135c19c8131015e26b414587df02ce18e4351870701da1d443a5810307c216dc10f82970f8a1c22081c7510e921c24580843710d60222076c0af00da13b40078965046605b41f480ed01de040a057c13102ca05d44b280ae82eb04c4519806d09ca1d440b0847302ca04c442a8174826301b42768339045604c20bac6bd0bd61d3437882ef0e9504c609881ae815f02bc38f416590aa21dc049410f87960f3c0e880ef14260ed2057c06d09ca078427684d7067202bc4b080eb02ce18e4351861d0e0e078437882970446185432340af80da13940f0810f055a02bc27681e10e1208843e28750821f215403684e509da0ce44d689090b8e14542978595052a212c10f823303f102be0b0806d09ca13b431c8699015e242428a810e815f058403686390c5a19b427281e109da0ce40b3828b124e1a343a382630e661c244c086a912960e9c0f68221058a02ba0b0c3390e9d03ae51388748127120c3a540898e821c5c18f86fe80db03ac0ed833902ca14bc2a388690f7e01b447680eb101a032c06380c108be145404987e90112290c04786830d460584394872d0e0a1cac26d886a82c31d3c2fc85e9021f1c2441b87508113077c3ef838104b6097c15482a3030e16ec00180750111024e19c81650a5e151c43487bf00da23b4075859110fa084c346821f0eee023c15482330b8e1f7c04987df021e19dc33c867f0cda1a0c31f811912e62ca40c5411992fa1ca2087c6ef0df61bfc14b847502c2043c179819e81271c8c3ac876b0dea24fc013406d82ca03ac2cb8591101a031c060854711da1efc19c852f10d2151428a85b50b661fa410f83e300ee075415485c701261a54036847d09a6133408c815481271f7c0ba80930e9905d63908b2902e9024e38f80671486024c1c8802703861bea049c77d0ef21dec049870e80db1a541968921004a03cc1e4806d042d03ae03b80ea82eb1d843af81750e1503ae0b2852f067203ac2da854711da2034063886908be151411982b7057229a42d981fb07d50ae653686f283f70adc54f82b1004a0da424b806f07a20d9c3eb85a083f3019c52186830dc61d340e18a59057217520e1c5f90bd2127c0fc8afc81d71fa42da821f0b66059440680c70182151c47687bf067214bc434845f01d60adc14a83eb076e070c2ac87cf05461f7c3a6874705ea07e439482b9094617543e185d883f31c7c0fc87170dd611d401341f9824e0b2c37841c38de6008c181884909a612440aa40eb8b660f4c2da83e30102023c07585ad03be070c11b81f90452002417982ff0de615643e7877708a203cc14a89ff0fda24fa075c0eb0b5e124444b8008838716b40fd82f912a613340e18116855b0a5c399408981120faa0d5c76f086e1dea0cdc1ab0ef105962e480cd0b66059400c819b0b46119c12141658b6a0ab40b2433989d214fc19c85b5055a172219cc53f09d2168c2d9846702ca090a0dac1c3036a1672198c0c7071508e62ac89d48207040c11c4229845213320dcc1b90b910c7e03182250cee18f400e431b860228e2098c289101a151c2ca813112590c5e242865d048a018417f83888187030c185c2b5057606dc0ee42f9860a28c440d4177800e12444a9414382861972042c18909a2254c1c4808482eb08840f088370c6e1f12087c1e70cb6251a045c3e7045e0154045402b88e60b7416f86a5072223bc2af864d0c0a172c08786e30d021aac0bb83ef00560d6c2ef86250cc20c5428b86df0fa221ec0ba41a189ce13ac17c81a110f10be61f2800b07d20f4c52183b7011e1d2c37881130e6610dc35842f78abe268a17ac3910e950bc62ec86f085d700e43a5874d085e1d1c1758039083a044c484834f04f2243c14a8a5b0cde0bbe23f871e85d71d1c1c88039083a044c4028909069e09e448782950462107c06382bb03b61d4417587010dda157c0f0842f0ba2254437286ff0c0a1fbc23986fa85d71d1c01c841d100a24241a78279121e0a543a889650eee296c08982eb05db1c7c1c8862685d711cc23d874f0fde1d4a16cc42f140d0b560f0851885a31704410898c820b2b2c08242c983062ac215ec42f0e990ae63c1842f0ef10ac613b82a3056d02f611980bc84cb123413241eb83d207ac2ef831307dd0a963fc85128527) (ReplayFast.packedGroup 6 0x23ca097c5c90aa206e208bc12703c2088410086af0c5a14ac0a340dd802e07640bf80dd14f903ee036822b051207b406381b881d70b4c17e8ae481d306ec3dd40bb8696051407740a7802e086a040c57b0a25016601185af022e062200fc0eb000e03a41fe80a7003e0a8c05d8195025e16b41078a1d02a6101c202827512ce065c0c8820d01f6016415982310b62090c11487e480ff020403f83b4841f0394106c2a3014e2874202896703220ac20cac2a3014e101450e817f12cd041e05185c081d7029c50e87bb054618c2074ca1d014e03ac17387bb0d2203a431840eb949a029c15186310b5a07c408384eb032a12dc0d180ea8383148428f85f2816f0e5c4e086830c0a0a7c33c868f0dc6070405b40b58d021b4c45d85c10b8a0fc41f785270a4a02cc163835b01690816089871e83ef1c8c1cb8724839b07343b7415b82b604940fb42038e661f7c56e41fd8ede1dcc2af81f483f71a1436b86e507e20fbc49c820483f328943a441f78f4e07d60a485cb0dca18ec41986a50986131c2d285a70e92052452286f107720c8206cc14f086e03643bf41f3936a0d0406e400380060f3a0f6c28906160774147416384e6058a05bc1b1016e099a054c3910a460a4c2e086d10fe6193c44780a907e1077615d819d0615076e1f8823b0b9d0756098872683a72c6c3a741d1860204d20e6c4730ed901a62cd859d099e13341c2806913b60552070c1fd01c2088c37541c98202294c35041c389c212144008084837b148c3aa41b785861d6a0d9c017002610920cdc37b085a116a0ccca270835037600384950331016e0cd86fb00b61db206cc14f033606ac21b80dd0f0102a629185c10da21fcc36b866f0b96173c0d8856101aa1e9432f80a906660b7418a40a981520eac01480d8833f1c64380831f0ee503e61ee8815018a00b2077c3dd14520f3c07780f882bb057435141998a1a14441b78328826304c43c24087810e12920bec4850ac503261ee80c9076905de3aa874b0ea61c243a78749038e1c7c1cb8475035d05861cb822303c22712071c8ed08be0674071413f87ca204a09ac3e114020f3c2258b2a825b13840bb410b84d204d2080c4e10c1503fe3ed831480bb12342d789a9015e0c9c180805d037500c64b28031081e03fa018c03107c205f2018c9710202259408582cd028a07dc00a84c90061042e1f0897102022594016881f09920c04018c9e5006216ba080c96507c225c42db822d081e13bc07f84c9063503fe1f08a01079e112c07cca13165604b2078c48d155d03ae0cb825c81cf1c24070c221044a1bb2064c34b138d03161ee88128177029c3d640ad91362112051caf50e9d02863ee82b5056604040ec8018800702840738002814300cc0738004813f0f9440a409d9266220a045c9730f860bda03cc837044a01e2038c4310785002604f800880df028c004404b80960022017c02f0011001600280ac80c300140384003800602b202bc00300dd011647d80610a6a011429685150116027402b8750813b25e441d40578f4e173437286e30c761b4c04e805681171cc43cc871b0aae022a04ec1e112c5018629a80450f6e14dc2968487052a027406280c9014206f4541827711fa1974030833f059a03841c6851501ea02ec07c8967030213fc01283770852252436d869308ba1d32050c52d006a011404e80c50192200414a87b7020203840508b2881c314e429b852d090e09dc47e82b70cba077448181b3067e144a064c0c5013a0a5402280350a721edc29b85350a5a121c2548a8304ee032408082b703ba06cc4d240c984ee145406482b7017603e412d89670f760604281802503760bf404787550eee1d5c2e08a070dae157c33780cf81d61d82064c1dd120606cc011801f04b2144c22a8673061a160404787550eee1d5c1498a070abe1dea062c52d024a003c14a80450a721edc29b85350a2a1d5407f8233019e031415a81c904c6032414c879f116e2a3a067c23304ee0c2a050c7df15ba0584546871d0bde1ce204ec52d0f6e104c01a85350a2a1d5c3aa874d0ea21d2c2af82d881170784110810a810f1dbc26e870c80eb26fc03840578b821c6a022c5370fba08ac29c87b70a5a1fa427584ab0186084201ec2bb00ae0ad201ac539014200d450e8010806b14e40458035143a138401e80a1033e080a01ec487008a0c9c35b8301160e2c3c01e4045890e16bc22989a6806b01d406780e10a6a14b4050808b0a2a121c27080f1006a2a3c0008aa702c21c742e083db008a1b5c337862f075a257c16a40358a2a14d404580a101c2033c243853909c206643db8087004a02743f883eb09c616bc22781df0d6e0fec3ec800909fa031c08e803512d203cc09f8295036e1d9c39887030a36088c3fe41b78b821b5c31d82150de2088c38f40f18e761c9c3c586f90eba011407840cf819e02840458a5e83330c942bd82a50311033e06780e180ea002a050c5390c51022e01c80758a72287202bc1b70331015602a822f07ce003c02b88af0116038405088a300ea0f040fa82e90dee210c10640a1811608bc1f388af01c202841ef807482bb0784239822109b609ea0a3c4db0292187c31c86a30dc6057406d8147052207320d7c1e1024e25720cfc7f10d66138424283e7107a021618b88310109062e1f385b682ef001c1808244827b))) (q (q (ReplayFast.packedGroup 6 0x554233820680a70f840ab830480a312340a3402391f60044026805100220f840b3896500a61d2c101808b012210ec21c80230dae1b942e285c11546174c0c7826f053a17fc02b81c10f35015e36e85f48047004402883e10b7e0e7c029874b02ce2594101808b039e024421483cd00be280421c843b024a18ec04c86d10fe6174c14a8755151216dc07e854f1656015c1bc830708de008c0d98867055e0b5c09b8905096d02662e285c11546063c070891d03c207943d285ff0bba0704292879a8123049457787371495022e1f08167090e011455780eb026902161c886850dae1b94042405180a61d2c1c8801100a2059c1e983e90e9210dc522867910661b4c34086e50215021604885c080a30e7c02988fb00a20214092808a810b02640578053073e014404240af87a616ca04cc05309ae1384275808b010a0f4c4ad8b0081170044386864903f207f2042c755001e1d2c008871f0ea2157c04582810de2017c426405380220e7c00588fb0385014624284e10109013624284e1100203e2024c74b0eaa012436b85c10a4605c43b640498c5e20cc02d8049086e1bd4386812705a90126054870d0bde1baa01ac85f02ed00a61ea8619048210aa008c39f00521d2c01c873300160044109816480230e7c02680290e9600d401c87330016121427085bf039e00440288297107500461cf804d00521d2c01a81cf00721ccc0088871154900460248a65073e0134014874b006a002c2df8011025a219a024c39f009a1d34014874b006a073c00584e100721ccc02484850b7e014c56681ff0dca1b8c13182690cde1b4c55185c1002202bc028822b04160b6c4f640358016121401c803480a724e437183630da6156c2e0404987a61a341a9805306560002014c04d072200a402484e1090a0d8c1e987f080931d3401486e30da6170421783910d020fbc19a85c5031e0fc4059804d093202c404c80290dca1a9433786e30e9a10bc1c8804d073e0e9c1e9835300a61d443aa8709024a157c05a8048813300a4372866f0dc60e44026874d073e13a404c86d30b8210bc1c8868107de0cd42e2818f07e202cc24c80b185820e92014c74d085e0e441f6804d073e056401480b1131a0e9c01d82db017a034c4f188c10466033c47f80ec817b172c2ac8aef159e121c02284b1096e143427586bf0456058a058c39f022900a63a6804d02b20e4424c839f09c200a428a810105b602661d3868d017a0d4a014c42f0362172c2e783910b820a4c368835d0c9e0fc406a85ff0f4a1944309893900520eac160833305c100a601480b10131056621783910cd619bc32786d7021717042e28091831e0fc405983ef066a173c2e581b101aa0d742fa404d809a1d2c085874d085e0e4404886e50dc61b4c34085c10b8a0fbc1f883350166063c3a787510bf611cc325860502b2078413840918e9a10bc49c87330b9615642e78295072206140b586850dae0fbc1f885c10b8a0c34048851504c622ca0b5c74d0e9e246c21781b107220e7c3a884730866180c30381158d1a25941a9410b8e9a01343a5842f072212ec0858589022a1b5c36887f30c9e0fbc186816b0146246c16c81b113f20d74279860303d618120b5c4e5091a01dc2b881a904ca142c2988361040e05543e98942822b13942e081070a2a01dc2b882650b3606d41b28155022a143a085c16b085e042c2e581b102da1d542e285c1031e158458d86dd0e52246c48e85f482db10bc08581b10b96173c0b584bb07221b5c368866f0c9e1d541f8856101aa1d3c38f86030152148c0f082f10cb21c244f8823309ce2614506847707a60bec143416b885e0e44109810b0b9e0a543aa81d30da2193c1f880910f5a0ab2085c6e30da6074c3aa405d839e22ac083404d873e002c01c8733009a042c109816f02da002c0b5805c82df0e7c02680390e66299449c416b82f6002a085c39f001600e4399871f009a09fc45a86d70c5e24e40858a65017a1bc2026c74f073e00e439986e30da61704291816b02ca01320b5c00b04261d5201ac0350391030e4db8013018502561f086f481131d5c0448113146605ac0368095043e16dc13c846911d60aec0eb81dc812b05e43a584110906044c38f8411037e1d1c0bc874b0c921164036816f0eaa1d4c37882bf0e1208c42f7809482df05e43a581a50c9211640b8876d10c62b840b741718bde1bea0b7c06d037e073c0d2880107c213bc2e380fd052a0a844a283e114020f3c214805f117a1752044c757011221b43a740f991f613840af8084811305d43a5828b0e6605bc09f88130fd2230c04781e70e920f4c03681cf0e66192421b81a10112067c23a85170d0617e44ff86e30d5a2ca407c86f082df12640ba828b00da05bc0af803107ca135c2db823102ed05be39987470c921bc40ba874b07221264036828b039e1d5438f8753038e078c23a816f057e1c220b7c391046220142db875107a619a42fc86e30d5a03e627b84f906220c4c187817102e605bc07c85fd0cd605f412485dc82fb0a6c3d2843b13fd03e60f7823f0bb6175421d87a4817702ec07c40ad86b21eba00ec0ad00390576239815d113d054e3ff8a7f12e1004600884e1090a05f439a88c50f3a26a41728426828708dc24284e10285051e2b881a904ca06343fc89f70f9900de4d488dd0fee00dc15a414585fa) (ReplayFast.packedGroup 6 0xb6019803d02fe0604027802d0b5a1eec126804507ba01241a78019103e0b341e58449008d012628587a3063a207c00c4045805a16b4019803d02fe013c3dd824d141e011c1f3807508a2095c0c080450a160c74191801910c20092022c033009200b42d6803d02fe013c3dd824d03e2283c02383e700ea0f4c22889610eae299412b874b03021454281834f01d2006406380f3004a0bfc02280ab00ee019c02587230ede1db437a870d0292049c03c404b872e24445224049806600f40bf804f005a16b43dd824d141e0ebc023c961008e0b8c36a87a30032031c2d98595056d011e432834f009100ee031833c805b00cc032825b04c60d0c2d7848d08e220bc498803d009e05fc06688ed141e00641a5802d1542023c1da805f07a61d5c532874b00661eb401d858900ee011c39181f70cf607ea023c1e1008e1dbc3b681170e19011e1cb867d077d00ee51d814f0c2e078405b402d807a060401d802500660d0c027817f00ca096c06680190696283c2d7848d12620274449804b0762011c079802d08a1011e15785b6807700cc1a1803d009e05fc476875700ca096c0668019141e098c2d78509091a20bc498802100de00ec04e889300960ec403981a700d2185c08f81e1008d01ce1b8808a80df02445504065807a00cc1a185af091a1424498804f030205fc004802f00de0064012808f141e0d1c184845106ed013e0bf8a1c807b00cc1a1803d009e16b425e87ba809f24c453d8260807b00f401989a5009e006403281a304b209740f8861d09e9019613b882c807b00f4027c34f0682143a01ec033134a258413b842304b220b41f287bb12461b541da4033809e094c1ab85af091a11c44988a7b0e9620bc0048033005e0954125829512c204ac53c8065019200f403b892301ba06b4287403d8c2e00f40a7406592c21d2c14a85590f9615cc0d380d9029e185c2ea839701ad013e1ab804e80b70b6451d404f80ca016c3a5829512c204ac151875701021a44557804f08e212341318277054e062c18c85b70ffe01cc1f2845104720212040c9610eae04ac02d874b1262124c19182510a26144404085590f9615cc1b58515008a0b6451d83e50555013e02d8961054604ac03287bb0d222abc12f8471091a05fc2848505009e2a8430e80c900e50246047807307ce09b2047c3dd04d9013e3a58295009e224c0258019010a0dc450783b10117261c2284085834e01a430b811f02c2053a034c3830b2501960f8893104e6027453c405b82560c942028a1d07f609dc0bf87cb04be16b4360405789d613b4273813c80a7170436b87550d3603443a94051813e00c200bc2f30e92005c4c940498682142a021c4930a02002412f403f80161d5a01ec1e1138100de1ba814d08a9008e3d08690802f1fac48c400b8e8e001e008800715ae00dc2388017002211641cf800b007e12340e7803d0e9600e4399804300461e44431878f071e08f40b44023806e00fc01e874b091a002c00b80228087204c003403d80161d3c0088037007e123400b81cf000e230c01e403f8016005c3f0400b806e001c00586d70b8a098c11584a70fd1002e47d800b0d4a00dc2428017024a004424381cf000e230c252400b873e00dc242800b0e960e4400b8487039e10dc4d18b01149100de0038011073e08ac56b88c3160600dc423800b0e96023c01f86d710661d2421b8a44807f001c00888c30b8a1d241cf80070022230c1158037108e002c047874b15ae2c0c21b8a47010900de3a78011000e230c00b80370e961f8440287550e921c2421b80a8807b00f40de85c0807b1b443f989a30e9100de00b800700220e7c01b8023839e008a01bc00b100a00e44098ad70456010c01f803d08c600dc2d74043850a18a2011c39f00721ccc0038011001620143f484d715ae08ac00b80a300461a6c04b811d007e098c43885c2807f084410480c31351008e1cf80390e661b943d54017800e278c1cf80070022084c005874b07222b5c471822b1026230c1e980230a2a00fc34286d70dca17141318017125a00ec024898d027219ac104868b03be1ccc2fe81db086e073200bc01703b2028402182951192167a024c0cb1525010e2368387066d00fe3a583910cde20cc1d483a700b61bc424d852b007e010c30281e91045008e1c885c105a21b5c34d866f10660e9c02d86f105ba0b7c01f80430e1204843a840078022192401185bf000e012440287e48093001c00880230b7e0e7c22c885f0e3e019439980390e9601241f088010eaa13bc0e880f1014601740e7854f085210ec21c883b02360cc414e85ff084a199c197837e800f008c008810901ce001c3a580230022042402886d70da218bc31d82ed0e3e1d3c2d387f30722162423a84730e12036c3a8812713f2205416a84370129014601180110212001c3a58391020e17042e28515031e014c028871f123a1d3c0f086050bfa17e42d586e50d2e1a9c31f80db00ae1c22028c48d00a1015e03387510c56227a029c0110b8214540118107021211c402883550ea1014640a84e50ae20f84034400780460e7c008810908b20fb40058039102a139443e87330fbe0f8410f80510ea6014c36b86d110e218ec3f985590ace15a449c80db000e0504238867480a7028c3ef89df02321bb43918297071e2712003c4e5102a13342678053000e)) (q (ReplayFast.packedGroup 6 0x1d5c14b85cf00e21b94371863b10661b4c321821d077e0e6c1cc86650d92184432a807b0296043417d82470036026a005c0030e66264441986e5108900260208122800b0f643784003801e1d24005870900121d440068757000e1d1c30e86f102920044110800503c200240018063043218ec372818511090016002874c801b002c002801103c20024007800300da05d42e381cf0e961ddc14a87550baa1b94374866f0c7620cc3528693010e0e5c2bf810313fe04c430e8a61112a00a2005c00505d60014007800315c20f9c0068013046201dc00580a500ae054450e401395c20f9c002823101c62422002c089000e00143a38231100d001600283fd00120224008800502be135c00780030e96004c3b78715072e005452180a3035e1e3200ac009001e004c0d5800502be192400184e9039e0052009c74b01120044002815f09ae0f94007800300260e5c3b8870d0aca0574435876d09d21f8c3b9401380120044002815f09ae07840018013148617e4353875310d61c22009c74b00120044002815f09ae19240f0800f000613a40e7870902b6179421b847b0ee10046008871f0112001c09f87468023004c38f807700da1d5c0078009000607c434582730456204c4f187e9023a29e452180a30326135c3a7849f0d2e272c14a82b504ba037c0084013840a000c38f868b002e04cc00940178006003c004875714ca001c0e7874700aa00563848751024a07d2008c0830209003e00b8003001e00540368757000e00240088a43017e1d8c3b0870b0ebe136c361889e802f00540078965017500560078009000600542df817504f202240a9812e802b003c0048757000e27ec007800902a5004e052874b0006073c3ab80a30012016a008c01107ba2b82008c747000e0224175400f801e002400188fb002202241f0800702ce1d8c3b08a610e161d9405f81250fc6227a008c8fb12ca003c009806d0eae00443a3401380721d2c0048003039e049401f81130e3e1d440f080130eca1e6c38c839112a9004e38f81e10e8e0e440ea8103004e004c23d87168027120c094871e801f0f744ad83dd001e0b9c1da881f0912179c4ec400f949a003c44983dd076a1eec56d8970801f0f740e58009801e14540098485001204ec08040138026003c28a8003014617243ab4013801e002400180130146289c3ab4013801e1454004810105d209da007c0130012003c40281428027005c3a580150026002400f87cf046e139440280190b421bcc1b38186803300240ec8a1c802f004c3a68003002a01b43ab85c10db61a4c36887f309ca162421782d9123606c42ac881507a627a4454837903b2166c2aa832f01590056001801702ea005400788050069005e00a80130eae2994001805c802b000c0078805002a014c3ab401580120f7440285c712ca043c181812a8027003c02680130006002404f800f100a014400a84d702ed00560af800880270ff4004400f801207c4139822b022216ba005c0030eae29940e785cb0dc61b4c3a5800b0ee222ec3b9400b87a6008a004c747000e1d5c03680890072000c402827d04f204ac097848509c20162002c00b0111000e0028089000e000c3a34005800a000c01f400592120014141853b001e16bc29d80c10a6a0a0c036801909fe09740e28013002a00841ba83730011005627e87bb000600542c24013800600e43a580190a76030414184ff04ba0a5427e87bb0a6a1a3400b8012803314ec00182eb000a0a0c00787bb0b8e094409583230a2500561808013817206ea007c5ad008500261e583d107c619ca002c005050614ec06082c8800b000c01c818303e5000e001802d0ab200cc1ab800f000a1eec557800914f6141412c801304ea283a009c2630eee004c20c80f680271ef42114005801e00cc4988257134a003c498825709260014288831d002600540cc8422802b003c49882570926001428882cf03e20f9401283b4800b003c498824f04ae000c0168559006614544d2834f0a7600640ce822707fa2aac002400f805a00cc00784ff08be0972007c033005a00dc4988357001e00bc01883b503320f941f3801480630b8c01e8018802b0f4c009874b000629942498075126207c4016855900660ebc21180a70f820c7456080e905e6005407a85cb0dca1ba44198693123211743b5402f806600b401b800f126207c4012c61d13b1004e02787b4801f032c019802d001e141c4d2400f800600cc01680370926003c1f3807507ca1444027893115821144009402380760a02009c3af018e03a407987d4801f00cc0168037092614440278ac10026000c01188ed141e031c007801588a203cc51080250af61f92007c00312b60182001c02d00660d5c001800f001200da007c3dd103e004c00a82e7059a03bc1e783cb0812283c035837508a9000e0188357005a00cc0018019011e00bc00780378f762294557400f8062000c00c808f07ba00b4498849305c60c740f880e9028a2b0420289d9141e0c04012806b034e039401b83a1001e08cc046402f805e24c4249831d15e500f62d687bb059e2aca001c03307ba00c413a817f04b209742d687bb15661ed4169800280630f74016803309f60d3c27f845f0bce2abc12e89a5003214ec49187b7033a00f41da84f50062029c1fa81a700fe01f201ec3dd059a00c41e583f5014d) (q (ReplayFast.packedGroup 3 0xc3998009000a1d1c0038089100a0002004c0050e8e001c3ab817501121fa4004875109ce03ea004c0050e8e001c3ab881307a61fa426b8289045602243a6806d0eaa05d43a582bd0126157c2e586e50dc61b9c374866f0d021ae434983a70b520fbc0cd802b036e0ccc1be895101fd00160028749018a000c399871f001200143a487ff04622242004c0050e920f7400187330112230c30e87df0e3e1bc414b8223001100160018733000a1d34044861d027e0f942db86f10fbe1c7c14b821f0082270a002c61d000a1c243788063044a000c00e8732800b000c39981e7086201dc00286f10eaa018c005874b02ea) (ReplayFast.packedGroup 1 0x18733000a1d1c0038757011201b40ba87550e96024c15e80090e3e002c3a8855f00021a1c47d83548017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825501 : (runProg 6 (evenMask 217) (s1825501,get4 s1825501 0) p1825501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  intro h32 h36 h58 h59 h60 h61 h63 h64 h91 h100 h105 h110 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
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
  have u96 := (R (R (R Z4090 u32 32) u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have good : Claims4 f s1825501 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1291 u58 58),(R u110 Z2358 110),Z3384⟩,⟨Z563,Z1516,(R u57 Z2505 57),Z3733⟩,⟨(R u96 Z781 96),Z1786,Z2733,Z4028⟩,⟨Z1045,(R (R Z2034 u8 8) u36 36),(R Z2854 u127 127),Z4138⟩⟩,⟨⟨(R u71 Z312 71),(R u27 Z1377 27),(R u110 Z2378 110),Z3515⟩,⟨Z616,(R u96 Z1562 96),(R Z2565 u58 58),Z3784⟩,⟨Z849,Z1889,Z2762,Z4052⟩,⟨(R u70 Z1102 70),Z2121,(R Z2910 u128 128),(R u70 Z1102 70)⟩⟩,⟨⟨Z431,Z1440,Z2404,Z3589⟩,⟨(R u110 (R u70 Z668 70) 110),(R u1 Z1647 1),(R Z2615 u59 59),Z3837⟩,⟨(R u27 Z900 27),(R u110 (R u70 Z1940 70) 110),Z2791,Z4085⟩,⟨(R u71 Z1153 71),(R Z2194 u59 59),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u71 Z1153 71)⟩⟩,⟨⟨(R u27 Z480 27),(R Z1480 u125 125),(R u110 Z2465 110),Z3665⟩,⟨(R u71 Z717 71),(R (R Z1716 u2 2) u36 36),(R u124 Z2675 124),Z3881⟩,⟨Z978,(R u7 Z1977 7),(R u63 Z2814 63),Z4117⟩,⟨(R u57 (R u27 Z1220 27) 57),(R u124 Z2255 124),Z3327,(R u57 (R u27 Z1220 27) 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1317 u122 122),(R u110 Z2362 110),Z3390⟩,⟨Z574,(R u96 Z1520 96),(R u121 Z2522 121),Z3756⟩,⟨(R u1 Z795 1),(R (R Z1796 u67 67) u100 100),Z2745,(R (R Z4036 u36 36) u100 100)⟩,⟨(R Z1055 u69 69),(R (R Z2059 u72 72) u100 100),Z2859,Z4143⟩⟩,⟨⟨(R u1 Z373 1),(R u96 Z1412 96),Z2382,Z3545⟩,⟨Z625,(R u96 Z1618 96),Z2579,Z3801⟩,⟨Z873,(R Z1900 u69 69),Z2770,Z4056⟩,⟨(R u7 Z1118 7),(R (R Z2140 u46 46) u58 58),(R u57 Z2928 57),(R u7 Z1118 7)⟩⟩,⟨⟨(R Z443 u2 2),Z1455,Z2413,Z3602⟩,⟨(R u70 Z676 70),(R u1 Z1656 1),Z2623,Z3854⟩,⟨(R u27 Z907 27),(R u70 Z1947 70),Z2796,(R (R Z4103 u36 36) u100 100)⟩,⟨Z1163,Z2205,(R (R (R Z3206 u122 122) u125 125) u128 128),Z1163⟩⟩,⟨⟨Z504,Z1488,(R u110 Z2474 110),Z3696⟩,⟨(R u71 Z726 71),Z1736,(R u124 Z2684 124),Z3885⟩,⟨Z1001,(R u71 Z1993 71),(R u63 Z2821 63),Z4123⟩,⟨(R u57 (R u27 Z1231 27) 57),(R u124 Z2268 124),Z3335,(R u57 (R u27 Z1231 27) 57)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1321 u122 122),(R u110 Z2367 110),Z3441⟩,⟨Z580,Z1526,(R u121 Z2529 121),Z3760⟩,⟨(R u65 Z821 65),Z1866,(R Z2751 u125 125),Z4040⟩,⟨(R u70 Z1086 70),(R u57 Z2070 57),Z2889,Z4149⟩⟩,⟨⟨(R u65 Z402 65),(R u124 (R u96 Z1419 96) 124),(R u63 Z2388 63),Z3568⟩,⟨(R u6 Z638 6),(R u96 Z1634 96),(R Z2588 u122 122),Z3824⟩,⟨Z884,(R u6 Z1909 6),Z2782,Z4061⟩,⟨(R u7 Z1130 7),(R u110 Z2156 110),(R u124 Z3098 124),(R u7 Z1130 7)⟩⟩,⟨⟨Z457,Z1465,(R Z2429 u127 127),Z3632⟩,⟨(R u7 Z694 7),(R u65 Z1676 65),(R Z2644 u123 123),Z3873⟩,⟨Z931,Z1958,Z2802,(R (R Z4107 u36 36) u100 100)⟩,⟨Z1193,(R (R Z2222 u105 105) u123 123),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z1193⟩⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R Z1502 u32 32),Z2488,Z3712⟩,⟨(R u71 Z732 71),(R (R Z1745 u66 66) u100 100),Z2700,(R (R Z4020 u36 36) u100 100)⟩,⟨Z1019,(R u71 Z2002 71),Z2833,Z4127⟩,⟨(R u121 Z1249 121),(R (R Z2299 u46 46) u61 61),Z3351,(R u121 Z1249 121)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u27 Z1346 27) u59 59),(R u110 Z2372 110),Z3469⟩,⟨(R Z601 u5 5),(R u63 Z1549 63),Z2541,Z3776⟩,⟨(R u65 Z834 65),Z1881,Z2755,Z4044⟩,⟨(R u70 Z1095 70),(R u57 Z2078 57),Z2904,Z4156⟩⟩,⟨⟨(R Z417 u105 105),Z1430,(R u63 Z2396 63),Z3574⟩,⟨(R u6 Z650 6),(R (R u96 Z1638 96) u128 128),(R Z2593 u122 122),Z3829⟩,⟨(R Z894 u66 66),(R u6 Z1921 6),Z2786,Z4081⟩,⟨(R u71 Z1146 71),Z2179,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u71 Z1146 71)⟩⟩,⟨⟨(R Z468 u66 66),(R Z1476 u125 125),Z2435,Z3645⟩,⟨(R u7 Z703 7),(R Z1687 u105 105),Z2648,Z3877⟩,⟨(R (R Z950 u67 67) u91 91),(R u7 Z1968 7),Z2806,Z4113⟩,⟨(R u96 Z1204 96),Z2230,Z3318,(R u96 Z1204 96)⟩⟩,⟨⟨Z529,(R u96 Z1511 96),(R u57 Z2497 57),Z3718⟩,⟨(R u96 Z768 96),(R (R Z1768 u3 3) u36 36),(R Z2722 u61 61),Z4024⟩,⟨Z1032,Z2011,Z2839,Z4133⟩,⟨(R u121 Z1261 121),Z2317,Z3376,(R u121 Z1261 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1292 u58 58),(R u110 Z2359 110),Z3385⟩,⟨Z566,Z1517,(R u57 Z2506 57),Z3735⟩,⟨(R u96 Z784 96),Z1789,Z2736,Z4030⟩,⟨Z1048,Z2040,(R Z2856 u127 127),Z4140⟩⟩,⟨⟨(R u71 Z313 71),(R u27 Z1378 27),(R u110 Z2379 110),Z3519⟩,⟨Z618,(R u96 Z1563 96),(R Z2567 u58 58),Z3786⟩,⟨Z856,Z1890,Z2764,Z4053⟩,⟨(R u70 Z1103 70),Z2126,(R Z2911 u128 128),(R u70 Z1103 70)⟩⟩,⟨⟨Z434,(R Z1450 u61 61),Z2409,Z3591⟩,⟨(R u70 Z670 70),(R u1 Z1649 1),(R Z2616 u59 59),Z3839⟩,⟨Z902,(R u70 Z1941 70),Z2792,Z4086⟩,⟨(R u71 Z1155 71),(R Z2195 u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z1155 71)⟩⟩,⟨⟨(R u27 Z484 27),Z1481,Z2468,Z3666⟩,⟨(R u71 Z720 71),Z1724,Z2677,Z3882⟩,⟨Z983,(R u7 Z1978 7),(R u63 Z2815 63),Z4118⟩,⟨(R u57 Z1223 57),(R u124 Z2259 124),Z3328,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R Z1318 u122 122),(R u110 Z2363 110),Z3412⟩,⟨Z577,(R u96 Z1522 96),(R u121 Z2523 121),Z3757⟩,⟨(R u1 Z798 1),(R (R Z1797 u67 67) u100 100),(R Z2747 u125 125),Z4037⟩,⟨(R Z1056 u69 69),(R (R Z2060 u72 72) u100 100),(R Z2880 u64 64),Z4145⟩⟩,⟨⟨(R u1 Z385 1),(R u124 (R u96 Z1414 96) 124),Z2383,Z3563⟩,⟨(R Z627 u69 69),(R u96 Z1619 96),Z2580,Z3803⟩,⟨Z875,(R Z1901 u69 69),Z2771,Z4057⟩,⟨(R u7 Z1126 7),(R (R Z2142 u46 46) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 Z1126 7)⟩⟩,⟨⟨Z451,Z1457,Z2415,Z3603⟩,⟨(R u110 (R u70 Z677 70) 110),(R u1 Z1659 1),Z2626,Z3861⟩,⟨(R u27 Z913 27),(R u110 (R u70 Z1949 70) 110),Z2797,(R (R Z4104 u36 36) u100 100)⟩,⟨Z1170,(R (R Z2217 u105 105) u123 123),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z1170⟩⟩,⟨⟨Z507,Z1490,(R u110 Z2476 110),Z3707⟩,⟨(R u71 Z727 71),(R (R Z1741 u66 66) u100 100),(R u124 Z2688 124),Z4015⟩,⟨Z1002,(R u71 Z1994 71),(R u63 Z2823 63),Z4124⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z2271 u100 100),Z3337,(R u57 (R u27 Z1232 27) 57)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u27 Z1328 27),(R u110 Z2368 110),Z3443⟩,⟨Z590,Z1532,(R u121 Z2531 121),Z3762⟩,⟨(R u65 Z824 65),Z1869,(R Z2752 u125 125),Z4041⟩,⟨(R u70 Z1089 70),(R u57 Z2072 57),Z2892,Z4151⟩⟩,⟨⟨(R u65 Z405 65),(R u124 (R u96 Z1420 96) 124),(R u63 Z2390 63),Z3569⟩,⟨(R u6 Z641 6),(R (R u96 Z1635 96) u128 128),(R Z2589 u122 122),Z3826⟩,⟨Z886,(R u6 Z1912 6),Z2783,(R (R Z4078 u36 36) u100 100)⟩,⟨(R u71 Z1139 71),(R u110 Z2161 110),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R u71 Z1139 71)⟩⟩,⟨⟨Z459,Z1466,(R Z2431 u127 127),Z3641⟩,⟨(R u7 Z695 7),(R u65 Z1679 65),(R Z2645 u123 123),Z3874⟩,⟨Z937,(R u7 Z1962 7),Z2803,(R (R Z4108 u36 36) u100 100)⟩,⟨(R u96 Z1194 96),Z2223,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u96 Z1194 96)⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R u96 Z1508 96),(R u57 Z2490 57),Z3713⟩,⟨Z735,Z1746,Z2712,Z4021⟩,⟨Z1022,(R u71 Z2003 71),Z2835,Z4128⟩,⟨(R u121 Z1251 121),(R u110 Z2304 110),Z3372,(R u121 Z1251 121)⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R u27 Z1347 27) u59 59),(R u110 Z2374 110),Z3470⟩,⟨(R Z602 u5 5),(R u63 Z1550 63),Z2547,Z3778⟩,⟨(R u65 Z837 65),Z1883,Z2758,Z4046⟩,⟨(R u70 Z1097 70),(R u57 Z2080 57),(R Z2906 u128 128),Z4158⟩⟩,⟨⟨Z421,Z1431,(R u63 Z2398 63),Z3575⟩,⟨(R u70 Z661 70),(R (R u96 Z1639 96) u128 128),Z2594,Z3830⟩,⟨(R Z895 u66 66),(R u6 Z1924 6),Z2787,Z4082⟩,⟨(R u71 Z1148 71),Z2183,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R u71 Z1148 71)⟩⟩,⟨⟨(R Z469 u66 66),(R Z1477 u125 125),(R (R Z2456 u46 46) u64 64),Z3651⟩,⟨(R u7 Z704 7),Z1693,Z2651,Z3878⟩,⟨Z951,(R u7 Z1971 7),Z2807,Z4114⟩,⟨(R u96 Z1207 96),Z2236,Z3319,(R u96 Z1207 96)⟩⟩,⟨⟨Z551,Z1512,(R u57 Z2499 57),Z3719⟩,⟨(R u96 Z771 96),(R (R Z1769 u3 3) u36 36),Z2727,Z4025⟩,⟨Z1035,Z2019,Z2844,Z4134⟩,⟨(R Z1263 u91 91),(R (R Z2328 u105 105) u125 125),Z3378,(R Z1263 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1293 u58 58),(R u110 Z2360 110),Z3386⟩,⟨Z568,(R u96 Z1518 96),(R u121 Z2516 121),Z3737⟩,⟨(R Z787 u72 72),(R (R Z1794 u67 67) u100 100),Z2739,Z4032⟩,⟨(R Z1051 u69 69),Z2045,(R Z2857 u127 127),Z4141⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u27 Z1383 27),(R u110 Z2380 110),Z3521⟩,⟨Z619,(R (R Z1586 u91 91) u127 127),Z2570,Z3787⟩,⟨Z858,Z1892,Z2767,Z4054⟩,⟨Z1105,Z2132,(R u57 Z2926 57),Z1105⟩⟩,⟨⟨Z437,(R Z1451 u61 61),Z2410,Z3593⟩,⟨(R u70 Z673 70),(R u1 Z1650 1),(R Z2618 u59 59),Z3840⟩,⟨(R u27 Z903 27),(R u70 Z1944 70),Z2793,Z4088⟩,⟨(R u71 Z1156 71),Z2201,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u71 Z1156 71)⟩⟩,⟨⟨(R u27 Z490 27),Z1486,Z2470,Z3670⟩,⟨(R u71 Z721 71),Z1725,(R u124 Z2678 124),Z3883⟩,⟨Z998,(R u71 Z1988 71),(R u63 Z2817 63),Z4119⟩,⟨(R u57 Z1226 57),(R u124 Z2261 124),Z3331,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z1319 u122 122),(R u110 Z2365 110),Z3415⟩,⟨Z578,(R u96 Z1523 96),(R u121 Z2525 121),Z3758⟩,⟨(R u1 Z804 1),Z1852,(R Z2748 u125 125),Z4038⟩,⟨(R u6 Z1060 6),(R (R Z2063 u72 72) u100 100),(R Z2881 u64 64),Z4147⟩⟩,⟨⟨(R u65 Z396 65),(R u124 Z1416 124),Z2384,Z3564⟩,⟨(R Z628 u69 69),(R u96 Z1624 96),Z2583,Z3806⟩,⟨Z880,(R Z1903 u69 69),Z2780,Z4058⟩,⟨(R u7 Z1127 7),(R (R Z2143 u46 46) u58 58),(R u121 Z2943 121),(R u7 Z1127 7)⟩⟩,⟨⟨Z453,Z1459,Z2419,Z3613⟩,⟨(R u110 (R u70 Z679 70) 110),(R u65 Z1670 65),(R Z2641 u123 123),Z3866⟩,⟨(R u27 Z916 27),(R u70 Z1950 70),Z2800,(R (R Z4105 u36 36) u100 100)⟩,⟨(R (R Z1187 u8 8) u32 32),(R (R Z2219 u105 105) u123 123),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R Z1187 u8 8) u32 32)⟩⟩,⟨⟨Z513,Z1491,Z2479,Z3708⟩,⟨(R u71 Z729 71),(R (R Z1742 u66 66) u100 100),(R u124 Z2691 124),Z4016⟩,⟨Z1003,(R u71 Z1997 71),(R u63 Z2824 63),Z4125⟩,⟨(R u57 Z1234 57),Z2276,Z3339,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R u27 Z1344 27) u59 59),(R u110 Z2369 110),Z3445⟩,⟨Z596,Z1534,(R u121 Z2532 121),Z3763⟩,⟨(R u65 Z830 65),(R Z1875 u5 5),Z2753,Z4042⟩,⟨(R u70 Z1091 70),(R u57 Z2074 57),Z2898,Z4153⟩⟩,⟨⟨(R u65 Z408 65),(R u124 Z1421 124),(R u63 Z2392 63),Z3570⟩,⟨(R u6 Z644 6),(R (R u96 Z1636 96) u128 128),(R Z2591 u122 122),Z3827⟩,⟨Z889,(R u6 Z1915 6),Z2784,Z4079⟩,⟨(R u71 Z1142 71),(R (R Z2167 u105 105) u122 122),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R u71 Z1142 71)⟩⟩,⟨⟨Z463,Z1468,(R Z2432 u127 127),Z3642⟩,⟨(R u7 Z700 7),(R u65 Z1682 65),(R Z2646 u123 123),Z3875⟩,⟨(R (R Z945 u67 67) u91 91),(R u7 Z1965 7),Z2804,(R (R Z4109 u36 36) u100 100)⟩,⟨(R u96 Z1198 96),Z2224,(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u96 Z1198 96)⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u96 Z1509 96),(R u57 Z2493 57),Z3715⟩,⟨Z739,Z1760,Z2713,Z4022⟩,⟨(R Z1025 u5 5),(R u71 Z2004 71),Z2836,Z4130⟩,⟨(R u121 Z1252 121),(R u110 Z2306 110),Z3373,(R u121 Z1252 121)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u27 Z1348 27) u59 59),(R u110 Z2376 110),Z3472⟩,⟨Z610,(R u63 (R u27 Z1552 27) 63),(R Z2562 u58 58),Z3780⟩,⟨Z845,Z1884,Z2760,Z4049⟩,⟨(R u70 Z1099 70),(R u57 Z2081 57),(R Z2907 u128 128),Z4160⟩⟩,⟨⟨Z424,Z1433,(R u63 Z2399 63),Z3578⟩,⟨(R u70 Z664 70),Z1640,Z2600,Z3833⟩,⟨(R Z896 u66 66),(R u70 Z1935 70),Z2788,Z4083⟩,⟨(R u71 Z1150 71),(R Z2191 u59 59),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R u71 Z1150 71)⟩⟩,⟨⟨(R Z473 u66 66),(R Z1478 u125 125),(R (R Z2458 u46 46) u64 64),Z3661⟩,⟨(R u7 Z706 7),Z1701,Z2654,Z3879⟩,⟨Z973,(R u7 Z1974 7),(R u63 Z2808 63),Z4115⟩,⟨(R Z1212 u72 72),(R u124 Z2252 124),Z3320,(R Z1212 u72 72)⟩⟩,⟨⟨Z554,Z1513,(R u57 Z2502 57),Z3722⟩,⟨(R u96 Z775 96),Z1783,Z2729,Z4026⟩,⟨Z1037,Z2025,Z2845,Z4135⟩,⟨Z1269,(R u110 Z2356 110),Z3380,Z1269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z1294 u58 58),(R u110 Z2361 110),Z3388⟩,⟨Z569,(R u96 Z1519 96),(R u121 Z2519 121),Z3739⟩,⟨Z792,(R (R Z1795 u67 67) u100 100),Z2742,Z4034⟩,⟨(R Z1053 u69 69),Z2051,(R Z2858 u127 127),Z4142⟩⟩,⟨⟨Z368,Z1389,(R u110 Z2381 110),Z3522⟩,⟨Z622,(R u96 Z1614 96),Z2571,Z3789⟩,⟨Z860,Z1895,Z2768,Z4055⟩,⟨(R u7 Z1113 7),(R (R Z2138 u46 46) u58 58),(R u57 Z2927 57),(R u7 Z1113 7)⟩⟩,⟨⟨Z440,(R Z1454 u61 61),Z2412,Z3596⟩,⟨(R u110 (R u70 Z674 70) 110),(R u1 Z1653 1),(R Z2619 u59 59),Z3841⟩,⟨Z905,(R u110 (R u70 Z1946 70) 110),Z2794,(R (R Z4102 u36 36) u100 100)⟩,⟨Z1158,Z2203,(R u110 Z3204 110),Z1158⟩⟩,⟨⟨(R u27 Z493 27),Z1487,(R u110 Z2472 110),Z3689⟩,⟨(R u71 Z723 71),Z1727,(R u124 Z2682 124),Z3884⟩,⟨Z999,(R u71 Z1991 71),(R u63 Z2820 63),Z4121⟩,⟨(R u57 (R u27 Z1229 27) 57),(R u124 Z2265 124),Z3333,(R u57 (R u27 Z1229 27) 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R Z1320 u122 122),(R u110 Z2366 110),Z3433⟩,⟨Z579,Z1525,(R u121 Z2528 121),Z3759⟩,⟨(R u1 Z806 1),Z1860,(R Z2750 u125 125),Z4039⟩,⟨(R u6 Z1077 6),(R u57 Z2067 57),(R Z2884 u64 64),Z4148⟩⟩,⟨⟨(R u65 Z399 65),(R u124 Z1417 124),(R u63 Z2385 63),Z3566⟩,⟨(R u6 Z635 6),(R u96 Z1625 96),Z2586,Z3823⟩,⟨Z882,Z1905,Z2781,Z4059⟩,⟨(R u7 Z1129 7),(R u110 Z2154 110),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u7 Z1129 7)⟩⟩,⟨⟨Z454,Z1460,Z2421,Z3620⟩,⟨(R u7 Z691 7),(R u65 Z1673 65),(R Z2642 u123 123),Z3868⟩,⟨Z925,(R u110 (R u70 Z1951 70) 110),Z2801,(R (R Z4106 u36 36) u100 100)⟩,⟨(R u96 Z1191 96),(R (R Z2220 u105 105) u123 123),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u96 Z1191 96)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z1500,(R Z2486 u128 128),Z3710⟩,⟨(R u71 Z730 71),(R Z1744 u66 66),(R Z2696 u100 100),Z4018⟩,⟨Z1013,(R u71 Z2000 71),Z2829,Z4126⟩,⟨(R u57 Z1235 57),(R (R Z2297 u46 46) u61 61),Z3341,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R u27 Z1345 27) u59 59),(R u110 Z2371 110),Z3446⟩,⟨Z599,(R u63 (R u27 Z1547 27) 63),Z2537,Z3775⟩,⟨(R u65 Z832 65),Z1879,Z2754,Z4043⟩,⟨(R u70 Z1093 70),(R u57 Z2076 57),Z2901,Z4154⟩⟩,⟨⟨(R u65 Z411 65),Z1428,(R u63 Z2394 63),Z3572⟩,⟨(R u6 Z647 6),(R (R u96 Z1637 96) u128 128),(R Z2592 u122 122),Z3828⟩,⟨(R Z892 u66 66),(R u6 Z1918 6),Z2785,Z4080⟩,⟨(R u71 Z1144 71),Z2170,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u71 Z1144 71)⟩⟩,⟨⟨Z466,Z1471,(R Z2433 u127 127),Z3644⟩,⟨(R u7 Z701 7),(R u65 Z1685 65),Z2647,Z3876⟩,⟨(R (R Z948 u67 67) u91 91),(R u7 Z1967 7),Z2805,(R (R Z4111 u36 36) u100 100)⟩,⟨(R u96 Z1200 96),Z2227,Z3317,(R u96 Z1200 96)⟩⟩,⟨⟨Z528,(R u96 Z1510 96),(R u57 Z2496 57),Z3716⟩,⟨(R (R Z760 u8 8) u32 32),Z1763,(R Z2721 u61 61),Z4023⟩,⟨(R Z1027 u5 5),Z2005,Z2838,Z4132⟩,⟨(R u121 Z1260 121),(R u110 Z2311 110),Z3375,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1375,(R u110 Z2377 110),Z3509⟩,⟨Z612,(R u63 (R u27 Z1553 27) 63),(R Z2563 u58 58),Z3783⟩,⟨Z847,Z1886,Z2761,(R (R Z4051 u36 36) u100 100)⟩,⟨(R u70 Z1100 70),Z2117,(R Z2909 u128 128),Z4163⟩⟩,⟨⟨Z425,Z1439,(R u63 Z2401 63),Z3579⟩,⟨(R u70 Z667 70),(R u1 Z1644 1),Z2606,Z3835⟩,⟨Z898,(R u70 Z1938 70),Z2790,Z4084⟩,⟨(R u71 Z1152 71),(R Z2193 u59 59),Z3158,(R u71 Z1152 71)⟩⟩,⟨⟨Z474,(R Z1479 u125 125),(R (R Z2459 u46 46) u64 64),Z3663⟩,⟨(R u71 Z714 71),Z1710,Z2660,Z3880⟩,⟨Z975,(R u7 Z1976 7),(R u63 Z2811 63),Z4116⟩,⟨Z1216,Z2253,Z3321,Z1216⟩⟩,⟨⟨Z556,Z1514,(R u57 Z2503 57),Z3724⟩,⟨(R u96 Z777 96),Z1784,Z2730,Z4027⟩,⟨Z1039,(R (R Z2033 u8 8) u36 36),(R Z2853 u127 127),Z4136⟩,⟨Z1275,(R u110 Z2357 110),Z3382,Z1275⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825501 ok1825501)
