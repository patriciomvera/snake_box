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
private def s1821195 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 132503030849709) (lf 14967070923) (lf 3416479)) (node (lf 117658348609682) (lf 105016045559963) (lf 15101272225) (lf 3162443)) (node (lf 8191210140627843104918) (lf 55531042086981) (lf 15638241449) (lf 3408255)) (node (lf 26940786663461) (lf 16040714443) (lf 7584210991) (lf 128657088397396))) (node (node (lf 1695919) (lf 12148170915) (lf 15101239453) (lf 3326223)) (node (lf 7969822186296669536392) (lf 8389107771) (lf 15772475619) (lf 3359067)) (node (lf 11208532131) (lf 118211393151171) (lf 1071986469458690250) (lf 131951596797976)) (node (lf 102815948431523) (lf 5839167571) (lf 1080995317645164718) (lf 125359358771296))) (node (node (lf 46730922074131) (lf 846777897163571348) (lf 53332690001999) (lf 3162407)) (node (lf 837756402579759250) (lf 139100906021037) (lf 128108474179749) (lf 3408231)) (node (lf 55528894341157) (lf 120410416439491) (lf 68727060930605) (lf 116560312827956)) (node (lf 11611234469) (lf 14295802005) (lf 1085497268139327664) (lf 11611234469))) (node (node (lf 954862087519248530) (lf 3825639465) (lf 122610245099727) (lf 3522871)) (node (lf 2214846491) (lf 5033730115) (lf 1071984270166999238) (lf 3473779)) (node (lf 1026919682631073957) (lf 14027432133) (lf 139104396091565) (lf 131953878499386)) (node (lf 11879702695) (lf 48934106603545) (lf 208915598770236) (lf 11879702695)))) (node (node (node (lf 13020446866) (lf 131953275027628) (lf 122060489179290) (lf 3547567)) (node (lf 48930482233365) (lf 105015911276699) (lf 7181475939) (lf 3211601)) (node (lf 6509830173) (lf 125907840311491) (lf 61030211084331) (lf 3539327)) (node (lf 6789194545579406164104) (lf 8781650092566125297862) (lf 7449927759) (lf 123159664394326))) (node (node (lf 3422724115) (lf 837768498751226002) (lf 16980287645) (lf 3326229)) (node (lf 50031738724379) (lf 68723570860077) (lf 15772442787) (lf 3342687)) (node (lf 11476983971) (lf 117661570228418) (lf 1071985919098699946) (lf 1376296)) (node (lf 129205167055019) (lf 6107619411) (lf 13577312605488510992464) (lf 138553498501216))) (node (node (lf 46732801187861) (lf 170428060811302) (lf 6510338079) (lf 3195179)) (node (lf 1946378261) (lf 851282596235411612) (lf 1062975421309026468) (lf 3391851)) (node (lf 125905424130211) (lf 981897982156300482) (lf 139104396091627) (lf 125356405981236)) (node (lf 12685025453) (lf 12617996333166656897046) (lf 203416228479026) (lf 12685025453))) (node (node (lf 2080579607) (lf 101716973658265) (lf 1008928926708908190) (lf 3522875)) (node (lf 6375596059) (lf 6644392003) (lf 1071983720075411622) (lf 3449251)) (node (lf 56628003282983) (lf 15906480325) (lf 9298240007368016167084) (lf 1785946)) (node (lf 12819226795) (lf 119311441764505) (lf 3129454) (lf 12819226795)))) (node (node (node (lf 147339658756124) (lf 3959857203) (lf 15101288605) (lf 3195149)) (node (lf 101715631349911) (lf 855787295844221082) (lf 6913024067) (lf 3424597)) (node (lf 123705863938201) (lf 125358017388738) (lf 109411845445267746617638954) (lf 1245208)) (node (lf 8560118009301034123400) (lf 1513262256791076940) (lf 132507192090799) (lf 131955757547606))) (node (node (lf 10403094675) (lf 11363446580124630417428) (lf 1135030266031079580) (lf 3522841)) (node (lf 10404368998033204142098) (lf 8389107765) (lf 13134568226422340206660) (lf 3490145)) (node (lf 8338730055520019054755) (lf 1663051) (lf 62129722712109) (lf 123156577386536)) (node (lf 1053944579064422562) (lf 48933972369429) (lf 132507192107185) (lf 138553766936676))) (node (node (lf 117108257235091) (lf 170427658059798) (lf 6376054863) (lf 3424565)) (node (lf 10537361557) (lf 12819316894) (lf 61029808365607) (lf 3375473)) (node (lf 99517413531813) (lf 5436448843) (lf 130307900350669) (lf 138550545711156)) (node (lf 15906349229) (lf 122610110881943) (lf 1900760) (lf 15906349229))) (node (node (lf 10256777031044749778962) (lf 101716906541208) (lf 1585320401457315920) (lf 3440961)) (node (lf 12819112095) (lf 13624729795) (lf 62129454243881) (lf 3391869)) (node (lf 10847144907794660253730) (lf 6375989323) (lf 9298240007367613317292) (lf 1917034)) (node (lf 16040583343) (lf 14564368537) (lf 3162371) (lf 16040583343)))) (node (node (node (lf 13691617436) (lf 417811) (lf 16980336845) (lf 3211535)) (node (lf 119309428007061) (lf 1548349) (lf 15504023779) (lf 3408215)) (node (lf 2885984291) (lf 47834057990211) (lf 130307900334251) (lf 123155503644696)) (node (lf 10994520702001000833058) (lf 132506252353741) (lf 131407411994799) (lf 126458467762266))) (node (node (lf 12013756563) (lf 103916265447573) (lf 53332690034775) (lf 3277083)) (node (lf 102815008776339) (lf 68723570810909) (lf 128108474425541) (lf 3391845)) (node (lf 55528894275619) (lf 113813212455107) (lf 68727060930661) (lf 131952670539816)) (node (lf 7315267629) (lf 1531270608053633044) (lf 1085498367919587536) (lf 131957099724906))) (node (node (lf 117110136316053) (lf 3825639449) (lf 123710025195727) (lf 3408183)) (node (lf 12684861589) (lf 175925618933792) (lf 128108608643271) (lf 3482023)) (node (lf 810742502202319010) (lf 7315529805) (lf 139104396091621) (lf 123157785346106)) (node (lf 3154468903) (lf 118761685827734) (lf 15571026104) (lf 3154468903))) (node (node (lf 118208171532435) (lf 1414163272303001626) (lf 1585320401054597152) (lf 3178821)) (node (lf 14966579355) (lf 1613893) (lf 128108608659625) (lf 3506557)) (node (lf 95668787273890) (lf 14027448519) (lf 7584211047) (lf 119860995244116)) (node (lf 7583703087) (lf 52232909905947) (lf 3227907) (lf 7583703087))))) (node (node (node (node (lf 1335443) (lf 132503030849705) (lf 14967070875) (lf 3449251)) (node (lf 1253401) (lf 103916399648939) (lf 1013431976446263456) (lf 3195211)) (node (lf 1318945) (lf 1459212463857246274) (lf 16175145129) (lf 3441023)) (node (lf 101716168335525) (lf 14966972615) (lf 7449960551) (lf 131955623329876))) (node (node (lf 13825851550) (lf 12148170899) (lf 16980385997) (lf 3178773)) (node (lf 7969822190145161576584) (lf 33539064504365) (lf 15504007363) (lf 3391835)) (node (lf 11476967587) (lf 127007486173379) (lf 1071986469458690218) (lf 138548666662936)) (node (lf 129204227498147) (lf 6107603027) (lf 1076488969238724782) (lf 126458870415456))) (node (node (lf 46732801122323) (lf 828761849185206420) (lf 6510338135) (lf 3211559)) (node (lf 981871590655615122) (lf 139100906021021) (lf 1062977070778040516) (lf 3424615)) (node (lf 10773132750418941878306) (lf 129206509461699) (lf 68726792429645) (lf 117659824472116)) (node (lf 12684992683) (lf 118761551593620) (lf 811091) (lf 12684992683))) (node (node (lf 954862087519273109) (lf 3825639449) (lf 122610245099679) (lf 3359035)) (node (lf 2214846487) (lf 6644342851) (lf 1071984270166999206) (lf 3506547)) (node (lf 1368103) (lf 1712333) (lf 139104127590605) (lf 138550948364346)) (node (lf 12819243183) (lf 53332287348761) (lf 25502392380) (lf 12819243183)))) (node (node (node (lf 17717067785) (lf 131953275027624) (lf 15101288661) (lf 3383707)) (node (lf 84628054252200188107210772) (lf 105015911211163) (lf 6778806339) (lf 3342673)) (node (lf 6509830169) (lf 125908377182403) (lf 61030076801067) (lf 92369177608216)) (node (lf 8560118009301034123428) (lf 1712209) (lf 7449927727) (lf 125358687682646))) (node (node (lf 1812127763) (lf 1482805) (lf 1135030266031145164) (lf 3211543)) (node (lf 50031738740763) (lf 68723570860061) (lf 8634112179769926238370) (lf 3375457)) (node (lf 12013854883) (lf 126457663250626) (lf 1941613) (lf 116559507521576)) (node (lf 129205167022243) (lf 5839151171) (lf 13577312605488510992432) (lf 126459138850916))) (node (node (lf 10182836931263069331474) (lf 170428060811286) (lf 6376087639) (lf 3260715)) (node (lf 4093878299) (lf 1135011022429847708) (lf 1062977070777794724) (lf 3441003)) (node (lf 99517413499043) (lf 1053955576194228418) (lf 132507057873101) (lf 126455917625396)) (node (lf 15906250925) (lf 12617969311018801217558) (lf 1859763) (lf 15906250925))) (node (node (lf 5838675991) (lf 12416622761) (lf 1008928926440472734) (lf 3350935)) (node (lf 6375596055) (lf 13356277955) (lf 1908841) (lf 3187075)) (node (lf 6912548903) (lf 1941709) (lf 8855504637150434525356) (lf 1835104)) (node (lf 16040452267) (lf 15101272279) (lf 3129438) (lf 16040452267)))) (node (node (node (lf 1417373) (lf 3557187619) (lf 14698586317) (lf 3244301)) (node (lf 119307280507017) (lf 855787295844155546) (lf 6913024035) (lf 3473749)) (node (lf 88521290514584) (lf 1026937276964839618) (lf 131407546245347) (lf 116558433779736)) (node (lf 8560118009301034107016) (lf 1513271052884099148) (lf 132507192058063) (lf 138552827412566))) (node (node (lf 12013707411) (lf 11363464594523139899412) (lf 1135026967093543068) (lf 3162395)) (node (lf 120407194837147) (lf 8389107757) (lf 13134568226422340206628) (lf 3514795)) (node (lf 1351717) (lf 58829979623499) (lf 68726792478821) (lf 125355600674856)) (node (lf 3288703019) (lf 1531272257522516036) (lf 132507192074449) (lf 128658296356966))) (node (node (lf 99516339626131) (lf 1515577) (lf 6376054815) (lf 3506485)) (node (lf 12684861595) (lf 12819218590) (lf 13208364209916567371846) (lf 3408241)) (node (lf 125905692598437) (lf 5167996997) (lf 130307900350637) (lf 1523770)) (node (lf 8707709976289488486564) (lf 122609976533143) (lf 1900728) (lf 8707709976289488486564))) (node (node (lf 87421443301523) (lf 1531963) (lf 1585320401457315872) (lf 3473729)) (node (lf 14966595743) (lf 15235342531) (lf 62129454227497) (lf 3416479)) (node (lf 127004935774371) (lf 7449731143) (lf 1957999) (lf 1966192)) (node (lf 8781505959783715651750) (lf 15101272217) (lf 3187075) (lf 8781505959783715651750)))) (node (node (node (lf 148439304618014) (lf 3959840803) (lf 16980336797) (lf 3244303)) (node (lf 6789122479188201341064) (lf 4094124085) (lf 15772459235) (lf 3424599)) (node (lf 2886000675) (lf 56630687883331) (lf 131407411962027) (lf 125354526933016)) (node (lf 10994736874783114616866) (lf 123159329751244) (lf 1080995317913796814) (lf 128657491050586))) (node (node (lf 801725406134829203) (lf 101716973625493) (lf 53332690034767) (lf 3178785)) (node (lf 120407194820755) (lf 103916399665325) (lf 128108474425509) (lf 3424613)) (node (lf 29140078370853) (lf 120410416455883) (lf 62129722662989) (lf 138549740404776)) (node (lf 4094009381) (lf 1531272257522401300) (lf 1085498367919587504) (lf 138554169589866))) (node (node (lf 117110136348821) (lf 466985) (lf 123710025195679) (lf 3424567)) (node (lf 1286293) (lf 1441184869865881632) (lf 131407277777095) (lf 3359091)) (node (lf 1026915284316102818) (lf 13758980293) (lf 132507057823949) (lf 125356808634426)) (node (lf 7449468971) (lf 122060220711062) (lf 15571026104) (lf 7449468971))) (node (node (lf 86871620378770) (lf 11584825526706189451290) (lf 15101321377) (lf 3342661)) (node (lf 12819095703) (lf 46734412128323) (lf 16175145191) (lf 3539325)) (node (lf 126455112851618) (lf 14966989007) (lf 62129856897103) (lf 123159530176596)) (node (lf 3288703017) (lf 50033349713947) (lf 3260675) (lf 3288703017))))) (node (node (node (node (lf 1597587) (lf 132503030833321) (lf 14698504347) (lf 3482023)) (node (lf 18143619768341) (lf 103916399648923) (lf 1859683) (lf 3244363)) (node (lf 6509830175) (lf 1459221259950268482) (lf 1080992019110461608) (lf 3473791)) (node (lf 101716705222821) (lf 16040714439) (lf 7449960527) (lf 138552693194836))) (node (node (lf 1543675923) (lf 12550824099) (lf 16980385949) (lf 3227925)) (node (lf 7969822190145161560200) (lf 33539064504349) (lf 15504007331) (lf 3490139)) (node (lf 12013838499) (lf 127008023044291) (lf 1071986469458493610) (lf 98967321215016)) (node (lf 129205167038635) (lf 5704933443) (lf 1974385) (lf 128657893703776))) (node (node (lf 46731190542357) (lf 846776247694688404) (lf 53332690001951) (lf 3309863)) (node (lf 1286173) (lf 139100905971885) (lf 1062977070778040484) (lf 3457383)) (node (lf 10773348923201055662114) (lf 129207314800843) (lf 68726792429613) (lf 119858847760436)) (node (lf 15906218155) (lf 1761367) (lf 811059) (lf 15906218155))) (node (node (lf 1237015) (lf 31339638497305) (lf 1008928926708973774) (lf 3391803)) (node (lf 6375612447) (lf 5033746499) (lf 1044962122311188646) (lf 3539315)) (node (lf 2751782947) (lf 15906513101) (lf 139104127590573) (lf 1736788)) (node (lf 16040468655) (lf 53332287332377) (lf 16980476092) (lf 16040468655)))) (node (node (node (lf 1245321) (lf 1466419) (lf 15101288653) (lf 3211529)) (node (lf 84628054252200188107194376) (lf 102816351084699) (lf 6778806307) (lf 3375445)) (node (lf 10625756950164884652056) (lf 125908377247941) (lf 13355938164705535475786) (lf 98966247473176)) (node (lf 8560081976655523119240) (lf 62128917192783) (lf 132507192090855) (lf 126458199326806))) (node (node (lf 5570224147) (lf 11363464596172608782372) (lf 1008926177527169180) (lf 3227927)) (node (lf 50031738707987) (lf 4094074925) (lf 1876069) (lf 3408225)) (node (lf 12013887651) (lf 126458200121538) (lf 62129722712165) (lf 117659019165736)) (node (lf 837765199746654370) (lf 6107586579) (lf 13577312604388730732592) (lf 128658162139236))) (node (node (lf 10182981046451145187346) (lf 1396146674166186006) (lf 6376087631) (lf 3375413)) (node (lf 4093911069) (lf 1135011022027194524) (lf 1892455) (lf 3457387)) (node (lf 125905692565667) (lf 1053962173398221003) (lf 132507057873069) (lf 128654940913716)) (node (lf 12684992677) (lf 12617996332616565440534) (lf 1851570) (lf 12684992677))) (node (node (lf 5838659603) (lf 12416622745) (lf 1843297) (lf 3375425)) (node (lf 10805829787) (lf 13624713411) (lf 62129454243941) (lf 3219847)) (node (lf 6912532515) (lf 5436465223) (lf 9298240007368015970476) (lf 1867876)) (node (lf 12819226791) (lf 14564384921) (lf 25636487262) (lf 12819226791)))) (node (node (node (lf 1679517) (lf 483379) (lf 16980336853) (lf 3326221)) (node (lf 119309428007063) (lf 846779546229620890) (lf 7181459523) (lf 3490133)) (node (lf 123156108132508) (lf 125358554316997) (lf 131407546245323) (lf 117657945423896)) (node (lf 1400875) (lf 132505178595533) (lf 132507192058031) (lf 123159932829786))) (node (node (lf 10403111059) (lf 101716973740197) (lf 1135030265628426396) (lf 3195163)) (node (lf 102814874558611) (lf 8389107741) (lf 13134550210374361710628) (lf 3539297)) (node (lf 29139809902627) (lf 12175256455500821782594) (lf 59930565189709) (lf 126455112319016)) (node (lf 3020251173) (lf 1531272257522515988) (lf 132507057856721) (lf 131956831289446))) (node (node (lf 117110136283283) (lf 466997) (lf 105784551419033653416149022) (lf 3522869)) (node (lf 1286299) (lf 175925887434800) (lf 13208364209916567371814) (lf 3441009)) (node (lf 125906229469349) (lf 7315497035) (lf 139104127639757) (lf 116560715481146)) (node (lf 3288719403) (lf 122060287959238) (lf 1769656) (lf 3288719403))) (node (node (lf 118207768879251) (lf 33539064487963) (lf 1585320401457250336) (lf 3522881)) (node (lf 10671579287) (lf 15235375299) (lf 132506789404901) (lf 3441021)) (node (lf 127005338443943) (lf 7449862223) (lf 62129856929895) (lf 2064508)) (node (lf 1450033) (lf 1008925627905638552) (lf 3195139) (lf 1450033)))) (node (node (node (lf 1433759) (lf 3959840787) (lf 15101239501) (lf 3260687)) (node (lf 7969714099905612644488) (lf 4094124077) (lf 15369789635) (lf 3490135)) (node (lf 6644097059) (lf 56630687948871) (lf 131407411765419) (lf 126454038577176)) (node (lf 102816082665643) (lf 131955422773452) (lf 1080995317913796782) (lf 131956025983066))) (node (node (lf 1220629) (lf 103915996881045) (lf 6510338139) (lf 3178789)) (node (lf 120409073901723) (lf 103916399665309) (lf 130307497681093) (lf 3457381)) (node (lf 55528357437477) (lf 129206375243971) (lf 62129722662957) (lf 102266661453876)) (node (lf 7315365933) (lf 14564368581) (lf 1085498367919390896) (lf 138554572243056))) (node (node (lf 810733705035423890) (lf 466969) (lf 123710025162959) (lf 3473719)) (node (lf 1548445) (lf 1597507) (lf 128108608413863) (lf 3391859)) (node (lf 1026919682362613922) (lf 1679563) (lf 132507057823917) (lf 126456320278586)) (node (lf 7449468967) (lf 1777753) (lf 2072701) (lf 7449468967))) (node (node (lf 117657945956498) (lf 105016045559987) (lf 123710025179345) (lf 3162439)) (node (lf 14966579351) (lf 55530505150531) (lf 15638257833) (lf 3359103)) (node (lf 126455515504802) (lf 16040730831) (lf 62129856897071) (lf 125358553464916)) (node (lf 7583703085) (lf 1558297154224275530) (lf 3326211) (lf 7583703085))))) (node (node (node (node (lf 1597603) (lf 97318457409704) (lf 122610245001371) (lf 3514795)) (node (lf 48929945346069) (lf 105015911276715) (lf 6913040483) (lf 3178833)) (node (lf 2214830105) (lf 117111747289283) (lf 1925227) (lf 3506559)) (node (lf 128104447385737) (lf 16040845519) (lf 7449960495) (lf 119861129461846))) (node (node (lf 1812111379) (lf 12550824083) (lf 16980287693) (lf 3277077)) (node (lf 1269787) (lf 68723570860085) (lf 15772442819) (lf 3318163)) (node (lf 15235063971) (lf 127008023109831) (lf 1062978719843958954) (lf 102265856147496)) (node (lf 102816082649251) (lf 5704933395) (lf 62129454063665) (lf 131956428636256))) (node (node (lf 46732801155093) (lf 846777897163456660) (lf 6510338127) (lf 3162411)) (node (lf 2214830107) (lf 139100905971869) (lf 1044961022799544484) (lf 3359083)) (node (lf 99517145063587) (lf 129207314768067) (lf 132507057873125) (lf 123157382692916)) (node (lf 11879686309) (lf 12617996333166656897094) (lf 679987) (lf 11879686309))) (node (node (lf 1677910035) (lf 3825541145) (lf 1008928926708973726) (lf 3440955)) (node (lf 2080595991) (lf 6644359235) (lf 1071984270166769830) (lf 3252619)) (node (lf 56627600613411) (lf 1679557) (lf 9298240007368016167116) (lf 1753174)) (node (lf 11745452199) (lf 14564384981) (lf 25636487262) (lf 11745452199)))) (node (node (node (lf 1376393) (lf 434227) (lf 16980386011) (lf 3178765)) (node (lf 101715094462613) (lf 855787295844221098) (lf 7181492323) (lf 3391829)) (node (lf 123705863954585) (lf 116561924366530) (lf 13355938164705535475754) (lf 102264782405656)) (node (lf 8560118005452542083208) (lf 62128917192781) (lf 132507192090831) (lf 128657222615126))) (node (node (lf 10134659219) (lf 11363464596172608782356) (lf 1135030266031145116) (lf 3424537)) (node (lf 10404224882845128286226) (lf 4094074909) (lf 59930162520133) (lf 3440993)) (node (lf 15235113123) (lf 126458200178887) (lf 68727060930667) (lf 119858042454056)) (node (lf 1053937981860438178) (lf 1744981) (lf 132507192107241) (lf 131956697071716))) (node (node (lf 99516071190675) (lf 170428060712982) (lf 6376087583) (lf 3391797)) (node (lf 4093878293) (lf 12819316910) (lf 61029942616135) (lf 3285391)) (node (lf 125906229436579) (lf 1679437) (lf 139104127639781) (lf 131953475846196)) (node (lf 15906218149) (lf 122610110881991) (lf 15638143161) (lf 15906218149))) (node (node (lf 5838725143) (lf 12416524441) (lf 53332689952801) (lf 3408193)) (node (lf 10805829783) (lf 15235326147) (lf 57731273498665) (lf 3375485)) (node (lf 6912598055) (lf 5302214727) (lf 9298226494919463764140) (lf 1884262)) (node (lf 16040452263) (lf 15101272277) (lf 25636487262) (lf 16040452263)))) (node (node (node (lf 1679533) (lf 417827) (lf 14698586269) (lf 3162383)) (node (lf 119307280490633) (lf 855786745484361882) (lf 7181459491) (lf 3359063)) (node (lf 2617548835) (lf 1630279) (lf 131407546245291) (lf 119856968712216)) (node (lf 58827831877675) (lf 132506252353743) (lf 131407411994831) (lf 125358956118106))) (node (node (lf 12013723795) (lf 101716973740181) (lf 1826911) (lf 3244315)) (node (lf 120409073885339) (lf 68723570810925) (lf 13134568226422339960868) (lf 3375461)) (node (lf 55528088969251) (lf 12175328513094859710530) (lf 59930565189677) (lf 128654135607336)) (node (lf 3288703013) (lf 12544182333624451366932) (lf 132506789224625) (lf 138553901154406))) (node (node (lf 99516339658901) (lf 3825639465) (lf 123710025195735) (lf 3359031)) (node (lf 1319069) (lf 175925887434784) (lf 13208364209916567142438) (lf 3457393)) (node (lf 125906229502117) (lf 5436448837) (lf 139104127639725) (lf 117660227125306)) (node (lf 3288719399) (lf 122060287959190) (lf 15571026104) (lf 3288719399))) (node (node (lf 118208171548823) (lf 1414163272303001642) (lf 12986944728738332016672) (lf 3547567)) (node (lf 12819095707) (lf 1017924579749298371) (lf 15638257893) (lf 3473789)) (node (lf 127005338427555) (lf 14027448523) (lf 7584211051) (lf 117661971955796)) (node (lf 3288719401) (lf 1794139) (lf 3219847) (lf 3288719401)))) (node (node (node (lf 1695903) (lf 12550840499) (lf 16980386005) (lf 3293455)) (node (lf 7969822190145161576596) (lf 4094124061) (lf 15369789603) (lf 3539287)) (node (lf 6644129827) (lf 1468229558850871362) (lf 129207851638955) (lf 128653061865496)) (node (lf 129204361732267) (lf 131956429430988) (lf 1080995317913600174) (lf 138553095848026))) (node (node (lf 29138736029715) (lf 846777897163571364) (lf 53332690034719) (lf 3326245)) (node (lf 120409073868947) (lf 139100906021045) (lf 130307766132933) (lf 3359079)) (node (lf 55528894308389) (lf 129207314784459) (lf 68727060930637) (lf 1474612)) (node (lf 11879686315) (lf 14564368533) (lf 1085498367650955440) (lf 11879686315))) (node (node (lf 954848893111279762) (lf 3825541145) (lf 123710025162911) (lf 3506487)) (node (lf 1302559) (lf 4765294659) (lf 131407143297191) (lf 3424627)) (node (lf 1026919682631049378) (lf 15906480331) (lf 139104396091597) (lf 128655343566906)) (node (lf 11879702699) (lf 53332287348821) (lf 25502392428) (lf 11879702699))) (node (node (lf 117658348617879) (lf 105016045559979) (lf 15101272273) (lf 3342663)) (node (lf 14966841503) (lf 55531042021443) (lf 16175145189) (lf 3383707)) (node (lf 1384489) (lf 13893198023) (lf 7584211023) (lf 126458065109076)) (node (lf 7583703081) (lf 1558297154224275482) (lf 3350935) (lf 7583703081))))))
set_option maxRecDepth 524288 in
private def p1821195 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21dc2f04979852608940d7497782da124c26a49758a5e1e02497c227125d240e28085d28d7f240c35f497386860bda4b8c3a90ef125be2d585e110cb1bc436947e1852e0a3c06987e08ad3157443245678ace005c2b4467d8dd619f24b6c4f311a525ae10a82788ad70054009856a85a303ec07f880c859f0b4400e82ce92d31cc43d3896783fe0b524b2c429084e00624b1c423084a00624b0c015002e0b224afc3df119d2576121823f01b2017a4adc2a10ebd25661b2839a92af096c4aac2150491254e28188ca8dbb1b742e4495184d61cfa4a7c1ed02f1253627f84ca929703ec1ed4949800a001c49648d9890e12243d948b7916e236446a46178dd6185a4a3c2ed069525162e488d9078d250e108822c9283083c3f9493f8a66177a2d6c1ff0b5924f627684b08d231ba434846bb8dd21aea317c6e90c5d24ee28f84089273083c49bc92304aa24d637a89338cb6092a330c6770cc124c601c80c0925f00d4148492d84521732339c6d70ce524ae276885d11ba17aa494c8dd0bcd249e2b985e8924b13dc27149238562178a36bc6d90dad248611185cc923f12640aa84f9098d246e296891a923b01ac12e88d50cbe092a48dc489096524662e28248922f092c3fd82488c37186c00d485390a611ca358c6b30d61245629785de922719bc16b48c7800a02fc4634911868e1f641468408921f0c2c26184db05ed241e08588d5120e11ca486c52b0989242e14c85e292130a9c2f149078d2e1aaa482c8170ddd1bf637e89038dfe1b42480c21f052123fe02c80a491fb21dc2f148fb90ee179a47cc6f10d5923de2ba848f09a51a4e032869291eb083c11648f3807a0be41e14873827e204a32bc8730cad23c628d829691df0fb443f48ed8a5612c2475c3e511d3042c23948e7808e08c2472c16b09a918060b585c909aa180436e48e38bd6238612488df8e06196e374865a91bb1c0c361c6e90d85197e34e86b30cbd026604c80950075236e00180050955236634c86f30db91fbe3f788c891af09b405248d580d60f22469c1ff0b55234614c822c919f0e841d948cd8aee179a465c26b0ba523261d083b4918f0d2c20448c58e1219d616b86098c1219d2461c58309a5230622185e68f8f1f1c35d48bf8b06135245ec24903020b5245dc5330bc122e627d85d2916f08542e445f58dda17d2308c611003522d6107824a91670a6c16b460f8c1e00422f9c04707690ede1db84b08be317cc2f848b1808e08ba340c6eb0d010c4e176835b062522be2f28429108d22b62f188ab90921bba431c39910c522a601b807a914f16540bb84e2914b0d741a44889864e2222451c36b003210942b748a186ce0c3a44fc007064a2276270889b89ca16540bc48998ed60fac3b348978ee61ca4279876c912b16542df48938aca1faa448c499098d223e3b784ef0e511fae20d87ea911b0fa41ec48018b2a2002445c1e50b7122262c984e0910f14ac2614885862e13a2441c1cd00312206242816309c521fe13685d490fb09b42e9487b8942138243cc5df10ef209437748758af22122439c6ff0d6d21c640e83c68d371ba434d47ef8fde0f1a34bc6ff0d2d157e16382c50abd21be24d85cc90db02fc01d455f8abe0062310c6a90bff006c2ff862090d7172c291468f8d1e1bcc356486985d60caa2c4c5890bcd219e05f829690cb156c00c48638ab61702423c55f108d21863e3865090bf1f1c348485d8af2216e24384d290b3110c2f54857870a16fa42ac5e710a72094355485183da008a427c4fb0ba12136337864f8de6193a425c45707ad212641285e88d731bcc35c48478ac20062422c6570dfe19b2319c6eb0c65210e2f583750bd1186600d80b10c3218d6376863490830c3400c483f8542178a41ec5c90c9a1bfc36d483b88c20d1420448398aca0062378c6f30de120de1f585d0906b2094326483387ce1752418c249105f1f4c32646018c021b02416c43d0bd51af621b83d68d2b118c1ed46558c121952303c6070d291a4e18b83d8876f0edc35e86d90d2520ae34a86b30ca520a6379868e904f09ac2eb48258dfe1bf2331c5cb047d182e3058662904713dc2e848218a9e179240fc31d078e0dd426945ef878e17bc40ec69b0dd21c0a40dc6390c971b3c325481984220a9c11648178dfe1afa40ac3670031204e24384b290230374218835d06d6149a407c3f30ba920361f383d68c07083c37e87030c16180c326866d0cb608bc16b80850495202e0ea81989013131c26283690aba0062403c4c7098a0da418747ff870a1ffa402c3850045200e244852d0a1d20062c980228d8f122429987cf0a1a1bbc37f86c68fff07c401147fd833a0a4a3fdc06f00da1fda3fcc65d0d8b1b6436247f782da05bc3e5c7cb00011fd601e83b48c0b181435e47f380d6092a3f8c16b04911fbe34b860b0d191fb626484c30a0205623eac00102821f523f5c41900311fa616185548fcf0b0c16080188fcb08943f1c22700111f86291852903a21f7e1af80188c2318642fbc0110bee18423eec57509a91f6e2f980430be317c400047d9894e0d1c29347d780021f5600885f10dd6183a3e9c6ff0cad15562ab855500311f4629c87cf856217823e6c34105ed1f2e00d85f50dda18623e4c61900351f1e30186f48f8b0bbc17685208f8705cc27247c186160f0a3dfc0590785) (q (ReplayFast.packedGroup 6 0x1ea43a8873b0f6e10f4311467d87ce174427b84ff09d619f421b83d5062e1e6c21e87a70f460cdc2bc89f10f491e6e3ce87990af20cdc3cd89f1891e134c4f4c6c50e0a17a219bc33712c919f633e873e8d0305ac45f467d87ce174450386230e510cde2b2849b0bca07340e184c90a46149c1858381114906ce19b86810c1d012e4ea867d095a06cc02587850f521d443c982110bd618a61ef83a10e061c1c348869b13e2187a199c6b108e1012e3b384ad13aa283c50a89e90e9a1d043a3874507420f7c2f587030e021c1c348869b0d421ac41da83b3078e0f241fe83ff08e6009416f833301520214182804b0c5219ea4f4ca11042228544ea8a17075227a43d28a030f4612642e985eb0e06196c34d83c7062e13940b1825312a9285e39785d304a608442f5829b0e061c24328865b0c1222f645e894293d3084450a89d5075227a45018770942b126c2a785e509860d9c4f7c0dd085927a64ea89e9075212b41e3831713de12644fd84e503de05e4509c0070242201a4f7c2110efe27bc2f54a0f9422283c39f4a118ed60f7c3b24a0f8ed21dac1d4821109fe12b450389e9078e0ea43b287730af2179c4f7c7030e0e1a4430f86b113dd06ce0d9867c941b21644d68a098c121c22311c5eb04ae05ac31141b383661cfa311c8df12a906ce0d9876a8bb7156427f84c48367188c3b383dd07c61da410883af07520a6c42c87030e021c24328861f0cca182413b8279023e02a40568a09141a176c12982d5045e07540d9804d0c4e192c247819a941b13fc3b98729141707fc13082d494131744503c4f70edd188e4ea87670c461da2502c7030e021c2432886650c1208bc13c89ad05ae031c01380e10162013431286368c4708441d783a90536216438187010e12194434d861f0cca18241e3827704f226b4173811f015202b42f88623009a09541174a03891e160c500c6a313ff1c042f349fd870a0ca24fdc49909ee13824fcc499098527d61bc839a8cfb1db4139867d13aa1d9c3b4873f075208444fc883513e927e641a873093ef1c0c10a861e93eb278410883af0916123414d88590e061c0438486510cca182413c89ad015202b438585f107e2188c2ea804d04a608ba4f9c04d0be2188a4f8c6b1078e27be18f847093db0a6c4f5c1ff0d9d278e18280010cf50c7e173836d076a0ecc0218357063d276e10886a28cfb19f43a940e381c600ac06380ae8cfb275433e87410e4a1d1c3a487450e860e8c1ef89e710521a841d983ff07fa0c0417f80a9015a276c4f483c693b71ae41b789e30d46086c2fc89db0d0a17f427783370a6e04f24f1c487091a276a33ec9d50cfa1df441a872a8cfb08444ea89e30f421e2c3cb83a907be279c41486a10d460ecc46483fd05c6010c1a989e9078e0dbc18fc3050cf219f42f88493063d27a634e87070bd518b6316861a93cf1c042f549e393c61ca24f2c3f50ba9278e4ea883493c317ac4efc6a30e0127761ae836705ed19fe246848b090e2324021867e93b70dbc33fc31f000219fa4ecc301076520d637288350bd5275e31a87c88dcb0a6c37249d593aa1e54225878893ab10f42218786833f067c29249d387860bac1ec49d185420b523f0c1ab0fc1273e1c7838d0c2127364ce8520939703f403f48bf891e22fa4e4c5750a19271e46c85330961271624484b0936726cc3dc85330f5d270e1c385a11383007423549bf8952119e11085cc88cb119c00f8464937b129c2e649bb81fa02024dcc4a309c1049e11085cd024e08fa4dbc241048e08840ad49b584b6097438549b38a5e14e43d649af81b60f0a44fc1bf0a45217617683070de51ba600182230dd11bfe29c87488de7148436f85708dbb048c36e46ed827e2062375c4ed0e691ba602a86e7848609040e6815a8dcb0844130813f04591b8e12d82d48dc30d1c17b46df8a42071429446dd83820562367c21504b605ac124884505a904f609e88128d67128c44f46a789da2172335c1df135d00463358010800319ac000463f8cd618fa314c66b0c51006e353801a8c271b3c30945fb8d9e17ea2fcc6e70bf118b6373862c8c4b1b9c31246838dda1a0a324c6ed0c91191e37586468c831bac320461f8dd2187a351c6f30db91a8637986a28ccb1bcc332461d8dfe187233bc6ff0d4119a633b86688c6319dc31846a58d661a9234ec6b30d39172637285c88db71b8c2e4461f8dbe172230ec6db0b91185637085c88037187c00d46138c3a006a008c615002117f63098010800317f400045fb8bf600022fcc5f90001180e12c8602921f128c48749a189362682439c4ef10e5229e25288a6930b07044c2480b8366202a4a3c35b128d26c628085d6935f06fc10449ad8216098c16b49ab81ba10d400b82cc93530c9c27446fd8dfa17a21bec5bb06fa170236cc3450942165c29046cd8db21b324d3c8251199269611686518dd219424d1c44b0ef11b2637986c893431544290835b0985267e07c8290933b152c2a680189337069414746178c2e006a4ccc1c5035d0ae615c85e283bb07741244997889217aa4cac44b07520f1a4c9c52f0bc10d962dd83650b7d26463788698931f23344c6c877122917d62fa800090d721ac147498b83ae09224c4c5c711a9261e2968780930b048c0af4983825604a414749818dfa16aa4bfc06b0e2525f62bc877e92f7) (ReplayFast.packedGroup 6 0xa9c48486f50dde19443058825045e09e413b85e9007e18621d2c3e707e21c52119c04b04661cc41d28261121a18ce31985ea921b084415380e908a609e43c486670ca208bc37680470f4227b438c43a58e620e9412b890d0c6617a2486c211054e16042c3858b03b61e9c3d287a304ee128427d86670cd2194437d89430dda1784099890d0f410e9639883f704ae0e94325c8430c671c04309c6f112110ec6319860e874b0a9c30986391212084437a86ef0ca2182c4b482788467084415389090dde182c412827904ee17a42f5844904661ca437a83f7054e095c0ed86510422250c151822f12d204d41d886390c3e192c285819a8467242437788250bd6111c22485e9054e0844305827703b609e437a86510d220fdc44986130f9218e4058804904660ed408c83a492d30844152822f008602c2449c3a700860ed2354c6c50c29162622888710b11012e025873e8ca712243a6463b908e1792311c74f0af21d2a2ffc74d0aee1d3a1cdc37d0735176e44985e48277110c513404b809604ec3d485db082a1dea2edc73104220fdc13983af0536098408686e5045e250c3d0804702661c644f68789074217fc2f487030e12187c30484850bb625a22ffc62313ae126424d87a30b061e92086c2610536084432686530c9e182c41286070cde09e413b85e90bd60b5c07481db06ea031c30b85ff0c761aa408684551473011c1f088c8827704ec3ba4a37815a0e961d283a70be928c617c84c68c37126c26242fb8c2e186c2fc82fb0c1d28a609481ac8d7b1964380824b0bd6019435e49f580da17c209dc9f50276012a512c29b1451275e4a488068c5b187435b84b286ef118401142fb874a0bec1d941dd80e200ac13c407184960774316807082771ca412b813a8347004433d830482771ca44eb813b146210dc2218377144a19c42b982730832106c14d884703461faa1bbc2730ae608442f2829912c2106c4a182c90c9a193c0e4860b0cde09e405383770ae6068a519c4a10a45068e4d682d503fe068a1bbc5bd07360ddc2044a318e5204ec5128a2f8e0617aa515c8250bd504ee515813f0bd6112409d88930836211c518413b84e617944b0841b059217940e4841b0532110c21b813f0ae609cc09d864f0cde26b416a8a2f03fe28cc0d1413b8bca072420d8299027604d409f857304220fdc13982a5045e010c0238a2f1466068c0ff85770b020b54337866504f209dc51ac0b11036066a0d1c72103461e42519c4ff0b7528be3c581a30e3528ae5178a2a946315543d785770f5928ae1fb8a2a945b12243c74a258ca20a6c4a149d78bd2289422384490e06194415283f713ad28962f387090c1228945164a2f8e12182451242a3854604ec4a14a2d87ee1ca42f38a2b8e061c0433287090c121944152821105360b544a1822f04f209dc0fb81fb026a010c05886370c72192c0cd85f9074a125430f4a29808e26b4426822e83470fb41eb83d500ee01d4060840906fe0bc41a580090aaa12a40d18522944f0e841e44a258536041416b4a2380d61c2a152c211054a2886024822e93af1c2430487010cca1c0c3288211053609e413b822f05aa009c05881d513ad18d611780c904f109ee31a8649033609ec01380b0943f19243e44a1d8936154c2644a058a760e3c2d444b7827e12da4fac04b0eea08441fb84150e56281421b8449088e110c3bb84190fd6287c50e877d0aca0a6c51089f50bd219c433786510cca08bc13c8277004e032430cc1db0c31288614d82110e061c0438486510cca1824117827905aa26b416b8027018e07dc02686250c35287e12982650baa0fb43894a1d940a10dc22187770fd6106c20c8a1d0ce21c0c4fa8555108e1e044f8878293eb179414c81c905aa26b42f481ff0e2615cc3c183ed0b7a27d41ea4a1d8ca21b92502c21107ee0a6c1308a050bd5286e2aa85e48097012c39f4a198b1a1382025c04b0ed527c62bb85e893db0fb42e884f709fe1e8c4f687a68c4f19a4384462389ee13fc055c7a30af21e9a025c623009602ac31388bd93e217aa41ac3ed0ba213dc27f87990f3a1e6e2bc85e88c570e941d385f08c4f1c2430487030cb61944108829b04c222f22f9c3a30ec902ae397872b074602aa056c3e50be502ae21e8211078a0a6c2f587030e021c2432d861f0cca1a84304827904ee0ff44d680ad0156047c174870b0bea0fb431585d500e2094c12546238096188c31387a90f2a1e843a382110e620f9c2ea89e704a61e6c3d286e5053620d4326864f0c162094337827904ee17a44b483f9032a15cc2a4861d090a148a3cdc4eb04a60f9c1088731027e12243cd8a178cb21c04507c5eb049623ce21b80651019189e39f8623009623cc31344298bca10a42aa48f391e61e5c21e83e70bd61754381870904a6194432d86090536262e16a894303022552479c835042210dc1f385d5101a094c03286e50c9a1f4c125462791e6084431183af00961ccc397843d053617ac38187010e12194432d86650c1209e413b89ad015202b438583e9053608442ea825305aa250c11781b7131604e4026819b0c96189a479c7290c46012c47989f1887a1da2479c8f309d6279e1f385d091e7279c3b688f304a620ca479c13f091208441f3879b8d72193c25a88f3046119f626384c3039e0562311c04b07ce174427b867d0f3e))) (q (ReplayFast.packedGroup 6 0x2bf616085e490eb1aec328887509692bee0ba84e295f3127424f800895ef088457ac22300112bce56282170bf11a3e1ef804914a61a3c4644af1841e2bbe12a824894af0e3c3ea4a378c1a0924125816b00d61c72306c78d14ae1d5a109c18d0b9e0622046c1fd0c21002e023810b0426023451b860d00152bb606e80d505252bae1b4831095d3112c2f34ae786b60d22572c1c904112b8e162896495c307040d64adf81aa030a56ec241048a09ac0ad47d5888611c209ec30105fe1f5209bc813027a04dc3eb42138272084c1184adb894216645494ad988c60f5a56ac3a915a92b5e0fa82d495ab112c1e4408b8216022a569caad0b8e02b2568c44b0bd52b3e1d484390791039607285ea959b07fc158896e95970b542f08ac98de219ba563c1d705a92b1610c83a70d452b0e1f088d495830e8c1da41b7836e0b5255fc1f105a52af6158820f04aa1c0c3848abb8ca2196c304822d0492060455a4ab988962ade3128922956b0ac416a4ab3841e0954037824a94430abc51048b384aa22ca558c0ef01012abe27e85d6955b0ac4555c047155308bc3288aa78dea248a552c50304e12a8e43085e0954315dc4014a9f82f213a254ec24b01d617aa034c069049520be417822e95370b8419a4a998aea2a5e2478600819b0b6406682d4952b0d5c4674a938352148a548c6f10bbe20a435184af076503e607f80f9052518ae315863d02852a3e245848d0be12a360c7819303c20822545c3ed151309bc2ea4a8783fe1b8a48ec3e11239045605280a101de0452542c68f08e52a0e18082ff0fad2a0630e86ee94ff03cc08a4a7d8aa6154400c4a7b80b2090253cc015002615ba53bc29904891f2e18d831d0f950b1e16282c7003120562f282c5058e2052538c5e5098a03744414a698cc2172252fc5730b75297614881c3052d294615089ea949f076408d81989333240414a81e9133128660aa84c491630ac4130813f1161262e1128008926b083c49a87ce92cf25b435c86d2820f0ad408382da91631aec32884b310eb1714116430386a60c0a41aca69096120ae1ae80188fab04e43ea47dd89422862334c5790cd217a2376c4b10d9f181437b85de8cd314e443c464b8de2177a319c22f10560ed22c0c0f500f5142e2518509894a0022229c3c301ba2102228c48f0fb90fe61ec838310d10a8e225878a83370e8c1ff410d821a1ca208cc119036a066a086c10d0c661dcc12b82a70422192c48486f50dde1944305882510320a8c13b8a4f04f10996333870304c909ee29c85a884cb09dc28485e883b719a437d410d821a1ca209ac6070db5047e13188b0821b084401f898b021a1ef414d826114a10436108810d026a0fcc1f783eb023e1ddc38a829b04c2259c4268264826b04342078a71026a193c3378966826b047c10881db089a113c09a841f14be0a6c4b3822f04ca19c433680430cb6209403885e8826b113c22682a30422208c20f827b07460a6c4b389430ce219bc33681350c3e199441282770b0217a4285883484f71dfc4b38579109219b20edca5d12ce208c33688750f31047e108845308a2112c14d826112ce19c4337866d0ca219944128943045e0a8c13c85810bd204d4064827a821b0844236829b023e0fcc1f783eb0e421e0c3c882650896043208fc26105360844207879d089a113c367864d0c9e182c412866f04ee09e42f482d507f2076c0fd861d0f92142c08f86ec8d9f098414d82110dca250c11787af026a208c20f87b50f060e8c02186cf02d607dc4aa87c90cb217d424886a294eb120c1b18379073929ce1e1841d12370bac188462189e6246a22ac62108a929c612985d494df109450d4a6184c229824c5c29b04c217ac38187090ca2196c304898a94db1074188491b827e246a535c5e7119a15e43d94a5194a2259a534c6050c2916062c085e89073158c41c4a67891e1a8a532c0110d151f6e3ed860e8a770c0429d84b694c714b42584a6192ce28242f54a518ce219bc33686510cca2094151894304f2294413b49678536259a52fc6e50ef92976372879694b7099c02542a98552296c307853f0bbd296e15585e285530aa42a085e094b3099c08582d894af05ac4aa41678926059c26a4a5585da0d6c1884a53821211ca528c843149f17a409a80e903b61f242bb86ec949b1bc432c4a4b861e1322132c26511612186430822e91f3242447c8470949313dc2eb463584c618d2523c3a1078d09ee2bb827b0f91282e14d8a0a948b121c30f4a438a8e130a520c4c9147f1b742934a3d853626b251dc4a90b9902a605483fe910b058c4424a2581f200ea4f6c3470011275e198852092d30344018805c921b19943374619842208bc13c8277008603a430c48358f921bb6324819a8c6b084451242b9832a148a01fc03f0e7d013610a824a80970a8408582d6807f013402582b904ae0134025803f05731cc431a872e807f1dac026804b007e195437d8908807f18d415c86ed0f2e20d438b803f0c6520d631a89090dde209442c88350f0d18d621e86328c4b21dc2f544d781ce00ac058423382d6135a026c76b0466012c3948765009a094c132863308860e942ea404d87ee084415382b912121bd437786510c16209411782790bd6009c22480b10c6e189401f804c8573084415382b90dea1bbc328860b0c6900fe22384490422) (q (ReplayFast.packedGroup 6 0x30d42f54c4585d60ca2621c7bb0b061eda54fc4fd153d310605f8008987f05ac2284c3d842a0e8454c4a638f621eec53187bc987726cc2f0436186c20c5261cc6bb096130de1588748986b282452d41a7936630d43d84131834e04c261ac7bb0a5a1ef2619c7330f561eb459e8c3191ba1a02617c5eb0bd2303c2bc8c10985b07c40f485229857140460f4c29891e1352613c7a30eba1d2c51e871c984b1d843a787a70c6a1c82611c78307421e42610c781091e1dfa5ddcbbb0e61307e01f8752983b1d5c1d08754896b1aec25a876c9837081c2de44b5980212d42ce874d027e1cda60cc7ad0b061eaa535cc0113661dcc53587030d7612c43b64c1784d608fa5d7c7b10f6e1cec3a8820f175d30563c984430f51304e608866917ff2ffc3c54c118f46110c3c64c0f8f22110c3d34c0d894a1732605c49f16b130263d1878d0e6a1ecc38e8b5514122f3a603c7b5117e1ee2602c3c9180701ac3884c0191b21eb424787aa97ff110c3d04bfd97fa2ffc38983e30ef52ffe1ef83e10e312ff63c4877707ca1c525fdc361061d036605b80d905292fe61b58520939b006419f89cc97ef087c291854b133a2e6e15e8b9a97eb03d401a808097e7089c14b4bf189320f641eb838316511aa624786a897df0b142b085e497db2bdc2e64beb8b96090a5f4c149100d0fa602c83e897cf126427c84e2959b14bc56649678c4214b44b34be583b609e202ec3c3135e01725f1c6350e392f86192800897bf0c942744bdd83c616f25edc5990b2e008a5ecc5bf0b72072c1034bd7868e06b24b7c1ff12dd2516150804b0cde215637885e286f3036c02f41d98322063c0e38208836b128c004414586f20ca208bc11703b206d40a2447590aa11d231ec3a1128905160b8863d028913462688bd0922f196c30f8491122d2f5616a884d04592f4e1f383d493370b044cd455f915e157c57185e497a317a4494c7010de2248a45fc583125222fa5e7c1ff14b120f63728487107927f627189fd09c92f3616089648377112c3b441b7837606da5e5c25b042e05941244bc9870e008a5e3c58f0b22008a56fc295051e03dc56f4bc5851e0a440d280b700312f0e20b841300310fa61f483c2964b12245924bc1839a057a5dfc2c70bca073c1224b0782aa28642638369160d2ef61e989ca977705ac3d1439d89060d8c1ce4bb983a2073c1234bb795922cc2532c47114a629925dac5550a452ece06a8b6e976300bc03d499f81fe267a5d7c25702d613bc243813f096a1adc3e98248975b172c27289b9175707bc0bc4ba9883a2e9e2108018974b2bcc2fe41ad8a4e14840f581ac9747106420d82c7143528962e580fd14492e861bf82f106912e7e27e84e296df03d45b74b9d8a5e1d325cdc0b7052919062c1874c8c7b190431e414382d605b40a142b3856607f416a407980f200225ccc0fb00752e5e1788328819f110c1ef83a10e061c0438386910d361bc435888cf11920f1c2ef85e30faa0c04067831d0a8a29925cac21504a12e4e0398008972323ec2ef4b8f8c4a177a5c6c6690e9d2e2e2dd8b89837e081a5c3c5e910ee2cc25c2c3eb07a92e0e47d893e970311640114b7f8c4a2cc25bec58313d12dee10a873c96f30d741a54b7784aa092a5bac3a11502177a5b9c01308692dc63b085390eb52dbe01a80c096db1c3439e8b6b84ba012a5b4c4ed0ee523de24388f696cf121c49e48f789a613bc276873886270c4c20480d506ce10d2354c6a911ed2a161f2810b150a02b2045c04704c6022a5b2c0d905992d8e12a820f090e2d861d083df128a172418e831b0cc2245a5afcaad0e152d760f78022962b2ab438e431f8b860c7a54cc4f11531271e115803e8673129c19c494184ba1fca2cec507138d166e12c8940885f166c010859c885710ac00a842e95e71714579410d8456043219cc339162924d612a893490bb0bbc42e4b1389122c4a556c263155914ee279853a9187123c4614b3d8b0617a2586c4a916190c0e17083029453079c5144b1f86fe2cf225ec4bd163d2b860918ae08b0300d42c04b5b82b2132247ac25511e92d6611285cc96af04842724b55888623325a9c00300b90a9e1538aa296a30a845434b4f8562180c2f5426984d2090a3e1c3290f8504ae0958178969b2b245434b4b825605f25a4c12302b52d1e107824c968b001402e499188860e841e389910bbd06e60dc81bd05b52d0e24384d495a7098c569413b87be04ea4f4c48709de05ac4f484d48dfb15dc37e896c968307dc30b4b3f90f220b259ec2f106552cee34d870310b12ce6158820f045d2176185885c966f0ad42f1408d83f2023259ac54103fa16aa599c25d008e0ac4107882f905e1fca443c7030e021a4437883b30bbe0be44434b3185421782597c2b305a92cb609988129657090c017895c96530bcc1954b27817e0a52592c5330965299653283928ddb14e43764b238bd6042c4294b2185de0c4258fc2ef15d52c7635186590fe52c6e1d489df15a12c664c18178962f00dc2e64b158aa20c24290838505ed2c4e296850c96231a043af4b0f8e12182416a490d842a1b8c4868276961b06ac2934b07848608fc06c8b069617087c11f82bd85760af400c4b098442127c121823f098a131c06c8369160f074400c4b0589fa209a581c6a50e0d2c061b580dd00312bfe2128963108e) (ReplayFast.packedGroup 6 0x10043e28525034a304a4ddc42f06ce102c18a442f86ee100421b8367097213dc280842f1386270429088d7140e0c3a46bc40304fa0c2c5e188759826167669387e314b910be27b84b906ee100421b836704fa102c208845908b60c3c676802313021c043788cc50a0210ba1bbc40308020d9c13e82f909d613fc28184fb193a246c5908315001e001400383bd082e0f045e18415081626ec231837713a61734659859d045201ec53f88d68b3b067410f8baf05260a6461985e30b3a341c37a873704ae04fc43a49bb89fe0d9c18a840b082a2f0c1e08417077a32740028503001e13ec201827d05f213ac69a8d37137629fc633c09d18cd34de21b8a5d043e345a69ac4ff06ce0c545e18503193a13ec3e287d90ae60694699c5e91a631c0c697c65b1a5b1d4c39489570edd34ae3d48ccd0eb134a60f581e709d11ff616087fc916322c437a4d27844a068414b4c5980be1b9a588c8dd0bd61c0c3618b1105423162692c5011891348e2308463004534861c3859e99ab116c0114c4f8f8e1cfa503c2ef05d6001c54f84eb13021c0c38086c30de2315c50381a70bbd281e2758cd5140d27162f581a70e061c0435d86f1096e1ec462787ae896f12dc4e2874c989f1eb467c8748885f001c27584f7061210bc0bd80190bd6329c0ce870503e61b5c0fa81c90eea0a3c10f8c5d189e16aa68fc19d0a0a17341428c9103a607940f084e8896f271425b87369a3b118c1bb4d1b807e1d8a68cc2851922074a68bcbaf096a28ba68ac7671a270f843884d1189121eea687c7bb0f4a1c7c3a6895b135934363a0813f0e55342e3a687810f4a022c38f4d09857a0a3a683c7490ea216743a64d058a661dc2097c12f0b99340e14685269a03149c14685cc99ef089467b4cff8e6a160c39b4981994e179a466c8cd0aee260267ec383070e13a20bbc225094a04c40bb8022981330243da4cfb841e2a62650cca10e7533e6158899299ef06ac14b47c7843e17322cec59d0f8e22ea67ac78d0e5a2df43c74cf38efe1cac5be8780826304c40114cf1961a0022676c5211966168265fc03f173a32fc3ad87270e7a15dc4b349c180422702633cced0bd232a42f585831821304e6158c6694d71dd43b98c1314d533be2bc89e899db237438187090d761824661859d186533ae334877299ab33543b94c2b897222845f68c2a99d3241448a4ce7821a33963a7874b0e4a1c340b5857904be238647085e89857102c6154ce3994e33862f48cdf8e021bc46524cdd91ca1c9266dc7b313d61cda66cc4b90b99335e1d0876699ab1b0c669c771187e1ca2668ca110ecd333e122823f04da017a666c625107d332e455883e92af05ac4ab4cc98bc60a84491873c998f0a84158873c998b1dd4652c5e30bbe256c297883f0ec1237662b88dd1949330e3af87bb0f4a1cdc52d871e99830e0c1954cbf8ec204343a74b9d8ebe04343a64035806a0022498cb9d0e9d034e0698930997b1e3446a871c99772a643854cb980d61c6265bc1ff0e6532d60b7806d0f9532be3be8caf0f0932ce29081eb0a4d32c600e85a0995f1e0c334877e9703116c5c04cad87b232ae017800896f7083c5bd4ca98f1e21643d24ab1814a1ba455880a0994b1edc59e87ba994304fc3a84c9f98d6178c49f895a97932db43a3427d89d60d9c1678ca105da2f24632827d098213fc27b8501193e32941694ca7994e15e42bb87b2994f1ed42c187b8994b326c14c82810582102421b8775194718942f14c9f8fd6006405b80db0812317c21b85eb0e061c0436186f118ae31864918c7a84fb0b3c6508bc918ca0bbc17582ed000e0be42758c63082a09f40d38ca30046318454f85cd070e327a651c1a709d607c40f684e918c331843ba427d859e32841778c6317862f2463282d30a06078c2e68c9104f932861678c670972324a1bbc37717a5327e14484089923087c6484c9d89fe0c4264dc1e903c6074a5e4c2ef05da149c61687c50516102407f8bc8993312c430286b90dee1b4c2d587bd127e1ee264bc1a50a4d32563c784430f49319607f8c6499271f942e64a2d945a1e2a648c22502b9323e2e584a918d9317e10f8c5e991b30b40d285230a4e0d142d0427d850e09f40e94c8b880214841c385a083b70a840ed8908991308fc123822300bd321e2e689bf15e932162088018990703fc2308851004607c42744c818f0a0e843c94c7f8eaa04343a04c7998f21e0263ec90918f71d3c48a874c98f32cf43bf4c7781b603741224c758eae01ac3874c73842a2a62638c2a10f0931be2218b9083b7076c13b4c6d80760022635c83f0eb52f760f88bdc8ddb1dd43b986ed0ed931a63b187b70f7a27ac39d4c6786ce0c42531c1a714c5319600f80f7128e1022631c367062924b6163892c98c330042ef86f50dde1aec41284b1183217a2531c6b90de2177c5314c5f857a091262ec739157a1d3a62dc8dd1679313661183a1189931662f587030e021b0c37885e318af1eec3db86810e7530f662b8c3d0e85315e107810d0ebe30743ae872715321d8261ec74f0e7a1d343a08725187a1d2a62ac3db07aa0fb42c04b118eba2c443934c538ec604343a8435b86b60bb4187460d8c1a1cb2628c7a70f461e9461f8730989f14bc3b84c4d8a5e1e3a625c211053609e2624c73f021a1d4a623c2ed00111906320874a986b)))) (q (q (ReplayFast.packedGroup 6 0x26da6d0c4ff0ed9367e59e8ca89a831dbc3ba84ff0eda13ac28187291a821dc26cec533170d366e002807a9b330fac4258d9787aa2c7c5d94d958b061e3a6c9c5830ee136462c187809b1f08543a94d8d8b9219846964bb3976610225f2c21505422f94598408b8eb21d5439e808b0e1d362e3da8d8992ae1ce251ac7b312ae1cda1a0c78f0fe61c7a0eac78d0aea1e42060c01f000a0d04060840881c30b5416b81d501c228d240dc81b0161361e3a484870e9536161c2838119c5347e53f8bd7868e347c5eb49c9891e272250ec417178629f450e81c10a451b7e1a286de9b07121c30e4d81868a1bca3fdc31d06361fea051c0f101f6028a5b8c5df0bc60a845b84d7f8a72177a6becc231ae52fe619f8bf894731e143c98a390ea135ee5e280089af30d742044d778e4a05ac3a54c47933a311a6bac2a10de2199459882770a560ae26b9c2150d4535c653f89ba9aaf1d943b3873f0742355a40cc819179135be2e6893b817e24ec5934d6d8a46172c14b4d6b9a921dd26b4c793107e1d5a6b3c7890f26012c3ab4b4380ea00222bec83f0eb1075e36286d70afa2d0c0eb85aa918b231459e4b2d890e2cb26b2c41b0aa92cb6409813d096127fe1d089fe917f069459341898a5a260445f88cd0e06058c0fa86bb165a06224ffc9db13fd32260a88c8897732ee45e14d638cd21e9a6b0c79b0f79357e387883f0e4535763c886690f252e662a58b989ab7089414a4d5983d20a426abc2110c39355601e88c891b7236c6a9c2270b9935463ab82110e85353e3b384430ed5350e2a68d4297af001c2538bd69a9b129c1a386de9a9720fc3ae4d49907e1d4a5ccc33f16191b7611386dd1732008a6a3c4a7068e311c549820a9a8b02dc2044b9b843e2e6c00c4d43857608140d2815103a535063408d3b9a761b0269fc0bf044e1b7441d829708c606a401147e1895208943f04bc5844e1b725a4c21f057a2f12597c36d09a51b8625386e091db111c22487c9166e17da0b4c1690b162d0a0fdc1fb165d03b627582f911da03b254dc1c116910dc61b88a9a9a7b04fc5924d3b8de224fa69cc1570fd534de198850c9a6b126c1a38c851a3f102406a8a7c92df0a844b74d1d8922134a68bc921001112fe25f80ec9a0f15d4455891499eb1f3c39f4ce385ee002264ec20f0e7d326616087ea992b05ac340820f0ff20922648c8251456304459e8c94964f089c5934c85868e0bdc290838519d9319e43c85e89377087c05f89ba8dbb02fc52e829108122f0c63080dd06ba10d21bbc6dd06ee0562549c591152531862068c84989f2c7c1ed4c47868a163c29042b7856e178a615c41318bd2dce1a0802294ff005c5b949bb88120d7415e892d92020a54260c1e9035d12e655387ba8343102405f81a1033a0024190820a86ef0734149427d81da0d9c46b841709ee29541bb840904fa0c4400280c1003a007c590800712362f4c205841509f612e43e2857314fe303c60a85e90e021bc42ef853918d512e627d84b78b3e2a7a13ec0ed06ce235c27b8b210b9a29541bb84090622001c20a8bc30782246c27e84fb04fa0be42758d011a3e2ebc6488285051a069c54f81d30ae607d425b85df0f761ec42448c98896f1bd435d84b68417008c05e840883632ffc2f540ed81da0d9c18a8c4701da26ec615837708360bb42048367085e140400280c1003a082c003801f0fd6130425c8ced036224b40e94c4786ce0ddc07689bb18560bb42178501000a12e4275840901aa030400f8ced19c62372614c72d0f1a1e3c0b58c28937713fc26084b901da0ddc1b38a4b06b6001420480d50032325c5b789bb14d5304e37889150ee12dbe15e821f199d29ae3ba8c610ddb1bbc412859d994e17a225ac16b0e550bbe491874c81db0ddc25a80ed082a105c17c84eb0b3a304c00282ed05de1024060801f19da3004376459d86ee0d9c25a891b17a6102c076841504fa0be42758a6b178616740d287d8896b2f0c1bb827d0616304c53180bf0012089466c40ed86ee0d9c27f891b17a632740028503001e2954205841517860f0420b83bd04fa0be42758409188e12d45b780c101da319a25ac4b5175f317c10f81c11a1112d66198cf5175e12d468b86f5088624fc3d24c4789fe29541b38503164232745e187c5192e15cc699459d978616742e584a9188229722cecc97080a1672531c4091a4e29741138c4691af13dc18a442f89fe0c520e1c1c30a4d0dde46b842f08c611841bb8403080210dc1b3827d062a12e427b8501004633b453187eb0ffa301e69885ea96231ce43da816b180d298e28084f709d62c4427589810e061c0436186f118ae27164918c4e91af10541de842f08c60ddc200843706ce0be427588d712360c445908d1d07b200146598a6309fa175403d826d1389298e2758c01086e298c3808980998b1cac3c0877d12ce1d0243ac5df0ee912de25b876c885f0d9c2178415062a10bc20787eb10ea0bbc00389c106ee0d9c26084f70a02322c66281b10416074c1638c1e998b10bc503c7eb13770b042ed442f86ce10bc18a89bb13820d9c217891b06ee2f0c43a800705de281c6628d21153d33165e18875085e0ddc21b87c50fb215cc0d28a7f8bd21c0437887750bbe33345b84a0793762f0c2178377086e270c50387750ee2329c5c1876c90eb100c13e8874940f) (q (ReplayFast.packedGroup 6 0x18e461e800115560ae43c88d950bf61e3a15cc2cb05722b361f987f495571ecc3da8ca70bf529463bf87830f0236442fdc52f170d0ae62fd8da1057128fe38687210e3e2b343854639800218e408c48b78936151c26184c506b628fa31cc2cb16f622dc31c875d0efe1d2c1508aab0e3a233e1f985d0916f2dec3bb87570e860a845558255154e1c5432d83f30fea18323cdc25504ba1c3231cc5d30ba20fcc13880b10bf72dec2fd87550e7a2ccc38745fb85420ae41d085fb1ba619643278a67023e1d322fdc70d0e3e15f66ee8aa685731d04389806b126d076e24d8de080031dd43b787530596000415c81db119629420edc11900020ae43b281db19490ae63a982cb023200041828cd10eca03143c483a1042a0ae2182c49b0a8e130c262835b02ae053c0d640c583b6031441f86f51bbe196c2a3895714321cb20edc5cb0936127424f8ddf116e178c004826d053203a60278240818b03a441f4001818a1d4c668811905960fdc3b28de90ed60a8466486f50dde1a4441280010f361e42000c49b000103163a98119059633440ed80c48573367c3d28a670e01076e66486ef104a076c24d8d9e83b733243778825060a1d0c1088ccb1b3e076c2b9854705710c1666480e98dde209437a8691119e0be426185471b3d03162be877a8163126c2a384c3098a0d6c0a981490359000625688cf05f2130c53e80c50c161cfc6ab82111126124424985fb000218e433d830506ae09e447c80e90161329666882cb194a341c3c882a113d637843964d07907e1bd4348865b119e0be426381551a5932963b38ca51a0e1bd40aa8691098e0be44674d079a0e32926f4cb7b0ece32941d086f50c3e379e24787709bcb196c30f848f1469378e0a788069bc3055450c88070aa62f5a6e6c35b1ad332cc570852692b709bc2e948b79b9a2ff46ef8d690bc60e844ad848f088622da6efc6ef104a367a6eec48f0c3d373638c8dcd0e29376e3bd87770e8237663898a3d14122162518c1331461375e4228dd2926f085449b4dd58cb62a9a6e9c215128104663a9876f0eda046416585d0823304646e2876508da22641f9871104a608541d08487163931a63d48763053618d4391826f18d1294652887a69ba31d743bf8da18e96206c38e4d638f521e846b187a2823304643b749ff8f2630544ff411982323682025c2530f6e352c02586f107da09b45bd86bc9b9f187c5534aab84c62aaa6d1c2150d4619644a04d2b87da175a569c03101a2017a564c3ed0feb09bc2eb45c7841a171c3fa82408f971f2c1e3481b84222ab240cc7431b9a1d422becdcf0ea9115642f8ad28233169416585d304a637442e883ed0232012e3ae87b70f461c746a58ac9009504662d285d31ba217441f683c507ee1d4c12981190f5234ac38c857d199608541ba86f50b16196c03484548233094c6e9826b1b76121c6ea8da316f6332415086f50dde1bec328861f104a182c30483a7167a265c2f4827704f22db440c858b02320a9440d4dd58f0a1c4c3a08cc9159228f26e9c7751a0e20fa6e8cdcb1b8e1d5c3aa87630eb637243ac4dcf8f0a1ddc6e6c44319992df63d0873116fa1e926e5c75d0f6e30446664dc9819e21626e3c6630ee932261b58c889b8b0b2c2e94c8986c61702447c88f0ed90b2e16584151911370e3ab87770f1218d438a4dc18f161d0c39689670f1d36fe3a4852d0e9936f63a4896d0e493226165840f059636c46444c9584b632526d8c501183e13fc28084bf1b6234ce6538d329b6f1c0c2f44db18a9e35026d7c5db08320b1a644c2cb081e32246d88daf0a062ecc1f68c251b6e1d745f1c77f0e962f8c3d14db78af236fc6db87590e8e36f438c4dbf8eaa1d043898dbd8bd20a6c3014c25984a1e0a6ddc75b0e921df43d086350e3536e63b58db78ea61cfc6dac6350e2136c63b68db119121dbc6d9c5790e7e1d9424387530ece353c4ff4db19b62140c3b94db18596103c6d7cc89183d36b63ad89c70e91322616584eb081e36bc6d68c890ede1db43fdc579090e33442f487030d361b0c3b284d309aa353c3b387fb144d322613582cb1766106420d87eb07da0b1c6444daf859633ac3b94dad859633ac28246fd8a5a1bf2677c7a119de1cc2692c21502d6096c4714ceb97de1faa165c2cb0edd1fe661487f90c1925d64ba8cea9a0f34bc37a4c35807e1cf2165c2cb1a0e349461a4dab865a0e226d4c5790f79369e2bc87ae9963007c6584da58ec61e143d48da38e4618d43a84a3994721c8a2b8c36b0ae136865aa877488cf127c2334d9780aa0022528ca510e6125be4b787289a0f1dd46cb8c350a020b2c2758c31994e30c4683877098631ee439c8c310bd1365e61a84bf059634d624d8d3517d9350624d84c9190a053c68b41c7838e07241224ceb92de1caa61ac77505962d56675876c931b1ebc3d687a10f1626345aa42cb8ede1dd4165840b1a82140c27f8753001e00fc55887290ed6353c61a87109563016413683f1156135061f38bb2859713fc3b687530a060b2c6cc84870eca1d9c69683a11ae619624dbc69d0db5048609080088cc7353c66642cb9b420b2c2d2876b0eca1d9c6a780cf0bd50b2e27f8d410a062ecc2e78c1f137e26dc58f840901aa29fc4ce82cb02b6198c0d64bb39b2e0f5a4dbc9bf06260f6c3708bb319560cfc53f843501ba) (ReplayFast.packedGroup 6 0x1e8c1ef875d000210dc2d28ceb0f6e20fc37a86f90df6254c348869b0d62182439a83c708e2096c0fd8a9506da2992062c7530ff6123c24385c50b86000421b80b1018a124c248876d1b6224742f5870304123792248c001138610dc3b28a51091e171424284910f4a1ea42f58d750e01124e30d8d870e9a36c451a44918eea0f7c2498491090e0a842f186f50df21a4434d86b112be23245138471004a2a544f140c5800210dc5df8ceb0eca29442438be309fe123c2e285c3090a2fbc50c80c51a4a1cc2062c4ff07be031439d85eb0b12096c48b870297df14ac2a38b7f0f752f8e66687b0977f186c0258d868ff71dbc3a987fb175b000421b8c0695c31b9c485c04f00111fee0588765175a1cfc48587fb041309ac00089c11b6205542fd817d03162b94104823f0396172c50c47fb816200043b28bad086e1fec2f58d7d0e01242e570800091ab1c6c32fc8d50cbe374a2e3c8290de21a8c48585c6975b000421b8ae119d61d0c2f583a10e062dec30f4b618de235aa570c437199a1dd240cc21515c1186e40c8746863f13b44b686bf11c902c6000831f0c361d4c2078437016233343db40b1886e121422c822b090e123c058810d0eda14043ba85eb0e021bc4598852b09860d6c676877081631db427f80b10ee11fd628187f48c371d4c18f840f0c352b861d089e08c371dd43b2861b0ecd294666687929213047c38d466384062eb218fc00116c21dbc3a989c1091e121c24284370456198c4e1803f063e33343c5878f0f2614042a7846f15c2148a18fc22b0cc600fc2478487063e24242808a350ee1242652887ae863f1d9421b831e8cc7123c243822b0cc6012c6d68503105d198e115803f0a06198c0588ddf12121eea331c6630f6123e6243876c863f1dd4243876b0b8608ac1ef8cc911f21bd4348869b063e0f1a5b0c76f0ea600043b284370ece1dac108825516c12ece137890293e7095447a822f027227ca5d7c5750f011b9614d8211023e1b94385404b89fe012a4adc50312b508a6002800704512eb628185ba92b316ec4ac85be8c370e8430d4b7780920ed229ec53d0282204a09bc4ef026d076e10781da95030c945404b0989e230fa580c4a7191d0cde20a83368c332fbc4b1400b84c6002a1bac3750c311b7605f86dc8b130c742c441d789da075a496c21f12592b9e00b8bbe94af0f7c52b4999843e266250ec49b143905a627781689557005c5d74a818946320a098c225026129c60038bac854f08441534a15841e2dda1b8c33714290d4e1a9837081a70a140694a5f85da2b9a3e5c1d11601186e1088a81121111be2a7861a820b041423787ca888b1114422c10508e504665408cc88003000408c8ba30ea62114000840f14be2ecc1f68c2517c615e42f487090c121dac39f8a3d0e21297e3b78845000204641658a350ee61fee3b68b690ff529466d9876c946b126c2a784c31b9a13124bfc29b11e9247624d854f1a721312313c5e90c4e312a46ec3f50bad176e5fe8c230f221c8460788d4824b1ddc6e987128233000420780010596106420d87eb0232176c41c81cd14e2132c24e88a082332114165811910fa256c65f4119908a0b2c08c88cb1a6504666008845059636ec08c85d107ba21146538c250bd21c0c38087090c5e1b0c3648609184e1a9c18b8c5507b6102403283311626342a08ccb7b024a376c08c83a10d461c04617482f881e20ba422c001081e2112025c5db0ab2012c24e87eb039a07244a68bfb0b81211600082cb105f106420d87eb108e17940e4839b873617023fcc3f50ba104963aa87590eae30743878443123904666e18742809710642ac8a70806f25fc3bb4001800236646e2803704d6049408c804b060b1edc2c188dc809700dc000812502323714135882f009504664228118824b1dd41658119006e371400083050ea609b4092804a806f371451a80370f0a31a43a840378002046416585d107da00dc3fc4a358596046405880010ba20fb43fc8da4916f042c46248459a3e228469a482f9862160e3b984f10e510496006857d024a28d44228cc2824b160c66540378936347c2e68807024a002401c803710760cac1ed47f99ba2332437786fb104a182459e8d0e8c732ab439045fb829e2c222ecc8df0bd1076e0238259105d04463c687910e5a13c43fc400180021dd2058c0b1116d000608c80010222176416585fb0eba1d842bc85e90e06196c361863903b61c9c48cc4f1103705ac12d891911c918e63b0857919c117ee1658119000204442ec85fb0936076c31c87b50e6a08545a8866f0cda35d441289268c73126c10a8ccb0ae615e46ba86591b1117ee5288aab0bf6308c6268579170d17ee5558ca70bd22e1c381852b042a187c6f284851431176616582b90ea6134600684d10afb05541358b090326063c101817c89a326d469782a10ce21bd438182d5166217a40fa852b14bd0ae61f9826d0bb1044631c800102322dec15c81110eba3074268873c82230a8424d82cb022215f43c887430af22e1c553852b0ca2131409988f482230a8424d8b7b0efe1d2c40d810d04aa1c7449b8aa707e609bc032865111ea08bc099803d098a027c0888a7c8afb15f43a78579199515f62be83a116f61346553865b0c3e1344578457d85421e0c2bc88ac85732dec15c875d183a1cf42be875e8573))) (q (q (ReplayFast.packedGroup 6 0x2bcc34244cf87be0e4c1d08c01099e110c40f85ea899f0f7c1d08c150f76216450185370a6a1c0c38087070d361ac41e38a5306362e921dbc991099e23021c9c3a118021e843d88c19103e23021bdc55b119a0dec062813d043e0afc001841b0fd6052c667437b8ab62334039855b018a04f410f83930d0e0edc1bd87d50dce00f4464868d104a110c4c047d586e609b46048ca70d5f27a439446878efa1e0c3c086fd0e550ede1ef87a10f4e1e9437e87308727031409e82bf043e305c0a887ea86f71e8c67787a686e71eac3d7873309e230ca039c0c5027a245c0398093843e12a40d5893d17ee163c01180bd052a2e6415e4073827a031410f8809123a08f44e08917018a04f410f8ceb1012024c48e85a500e62f1c11e80bf05a6008c52e829106f61f2c60d4073847a10dc05f821f01be01cc4cf8a2517fa0a6415e803d069e0dcc4af423d817e24ec3578408812704f448b80c5043e350c48e80bf012627040d48409067e2e6a049c0c5027a087c48b8ceb1012247405f826b0a06175c1ee839305a62f1414884370532257c11e818f0126003211ec485047a00ec03283a1144e1fdc34c4393818a04f410f8917123a02fc13585030bae01cc1fa437387420edc3f788c906e61a3441486970d5a32f42c586170d0e0e4c3ea876a8fdf0e843f749a18f6e1ec44f4873a92bf1dec3c288fd10b10ede464868d0d22209437a85e3076d01ce0278073007524f62c881a917ed245e2ad80c5027a202425384a910ee233246eca9b02b6073459348cd8eea224e5aa876e90ef0afc3f58817917e0022404c0c50f8e04f2357c33f0579024e027809300751a0e1a38c851966322c189462f802a004c2b6455b818a04f46d786830c5e13fc40b86af0ab6127c57c8a7f101121b61d089069013087c4dd80bf139624b411c803a8ab7087c2ad814f18ee20222adc86d0ab62192436c01302ae2022432c2bd003202dc49646af902e18bc27f88dc8ab7156c35748178eca18bc062813d00ae156c27f826d1b5e1abc24285d707ba205c3b5481f8b8e1c0240bc3a110b21c043fbc5c70ee91abe1b384c28c5f1a0c09e8daf0d5e1fdc604862f0ef61e0c3c0872b0f0a110c29784f103fe2332317c62f0ed51fde13589e48c5f18bc357c26d19a21dd43b2876b0742329c46086af0e021ed43dc848f0b8d1abe460868f98261c02341c13d018a154610f886e80af09b402b43398936154419f8cb319da322c19c8409017e33c2339c50104d62c1a317c3df0742110c483871080af087c15e8b0b0482055c02b80188bf7132413e84c48b4f1fac0d28c97191a059e2028292827b1d9c3b7876b018a04f40b385a70ae617ec32086230a8e08243e285ed8fca21ba2d3c0c5027a059c50385731b5213fc62189a10412151c3e2830e88ef29740d7416782ce1cfa171c49d0011059e062813d02ce1bd417143b7982a17b2171ca0712461dd20fcc31b1a39059e39f80c5027a281c3ba83b7027a1d943b5869112be0be40b384eb07420ac4328820f11ea04cc26384850c3d059e1ef86911126257c15886c308ee07e417184ad13c6059c39442e386360b8c269447785f20f7c348889307421404361869b0cb6194455988f50266131c24284d309aa207c18d87f688a321b4004420989fe08221dbc73f027a1dac1db804b0ee50ede1db8774888b098c08584770b4e0b621c7c72b04c212d41a9c20f04910b6e2d5867305b507e629f838f0b5221943e7413d8eda1cfc22880c50c923594295891707ee1dac09e876680171a443178651001504f63b28273027a1abc36586d50ee61dbc27683df088a1dc42ba85ab0b5207f40fc8352827b300435d86910ee61dbc1ef83a116ee24f427684b3112604f2324cc990bc9114648b84510a231d2c3a48b8d0ea1114648b87751ac632bc52187ab0f16369c1dbc92310ee23021a9c38d0aea13b424383df07421f244e786490d0601243478b77076e0d4c3468511102e293c2284a8f868e082a532c3470a51294667b800894871dbc3348dc91ab9278653f8570922f031448b863b8832106c3f3863a9387089c4cf8a5d16ca00ea48bc5a5122e1d2c3a187410e8e1d246e48750922f245c3ba492984aa196c34d8ab315e2092c65a83c6923b26f40044917922e1d9a016c20f04aa20644cb824b0bd2210c0168070922f17f43b689170bf61e8a48bc5a51b921daa40cc20f1b9d041608284728ff70d146a28c468c37007405e840906ba26ac53f8435052a036c36e861b0696001c0d7461b868e06ac00445fd8eee1dec3c285fb92522162268cd5d0f15124e3a9873f092636bc0008459086e13442f587010de21dcc3ba82a11662264c29587711a82126c1ad8cec8b87140450c44d78a02209a268c4ff057213443ba44938926135c20787b689af000421b8ccc8927103c000845908b610dc24987930f16008c5bf85eb1aba14ac29987030f1e196c2c8866312ae1cb2249c001086e124c2438be289271d94000843710310db610a89e085cf05542fd818f8326063c0f0817c8413126c52140c5800210dc05883f70ff6170c06287a30efe1e343ae874b07be0db43da8dcb0bd61c0c38087070e12196c34d86650d62182409d83c714ae294c173806d09221eac104873517962a1c2fc829d0bf912462468a8f0bf2183c31b829d09ae25aa1b6c78d0efe) (ReplayFast.packedGroup 6 0x80c0c8400b80960364281882f00e612ec564800a88ab1bc435e438b841e0ac412a88550d79002e22a84c100161e0438987850e82062415888b680171304269817f00e60f143ba800b0e021bc41c544bb8a0620bc0398ac908aa1d940398503159220bc26084d302fe0f1425d84370eea002c38087070de21ac425f44bb8982134c03983c513561dd400587010de2177c2958d47005a1f946b78008805b089451d400b8976121c005870d1246293401644bb8e3611143a4438b8bbe248c17785330e91002e39f876d00162a9a025c07301b2140c564804b001a15f41c584558efe1c743a584450f6d0e2e03980d90a062b24025800d0afa1304269890308aa1c0438387090de21b243588609071610dc25d44d38eca0f9438844bb8de212fc260438b84a6134c025816707ba12ec23c82d9071607d42e085bf0a5615a42b985df016e1eec204848f1a6d115606c807309a611520b3c3d507ae2c7c0b344d3893608242a3835b15263404691840889831dec3d48719088a1d1a25fc4730977042c38689230e45115606c804b18f217a459e864118861c7c222c20f15590b9e6c5876085c7255c39940e184da34aa06cc0d901c22eb2109c7590ef61c643a3829b023d06de5b08700832f1c043788cc883130974389417d8a0209ac17340e18ed603640708001086e05263b2871107ca2c8a070c0d9000205fc21b807307da09bc69589b109d603844c08ca70e061dbc3618639062e0f64032814904561d943b98ca713021c0c361897718021aec3808753042a1dc43b686c90a5a200c40981970c561a8a0a4c9810e0603b632d857081c313ac1fb850701c226fc3b787730bd61c0c35d876d090e24ac18b83d900ea002407686e081c31dac3b7877316f61d4c2f587030e021c24328865b0d861994304873f0af20a6c31382771166285447a897704aa042401581b701c1036603980d902fa06241f688cd0292084c10f84670b9a2be46b884370bd61c0c36185350a1a2c42109cca704e2174c27582e304261dfc3c0872b192a1d02171cbbb0e8e26d410788e08427329c171873f0426115451f42e38f761d443db8c950e7505260be88cd120609ac0a48437088905260be807301b20624466890304d60fb453f89ab0292000c5e284c1164d052628084bb189e102405b801906d60d9c26584c302920b8a25dc58115f201ec2e6801d01f625e2222c5eb0e021bc41098774831305f40c488cc866b2de4204418981b205f403985d10baa13ac2808253031210dc4c087030e021c2436186f10c12315c6288213043e119c43f85cd0e22127425d8bf1021632ac53b82d68427248c39f418980e6174425f83d507ae2c7c53f8409016e02fc2c0801915f221fc1b585cd044a1fb20bec0d9140e236c19a8ca70ede05f4357837282fb01cc3b783ed07ba05f421b89810e061c0438386bb0d620034600876d0ee21d94562876b14a61dcc5b4852d03122cb44a8417d80e60fb446d841908361fac10987e700be0c5c0be42138eda1dbc5b485c70ee105f61f6800d18aa0f6c03d801d01f60a4c6938aab130a19ac0be8212873f0e2420c839e866b036450380730b060cd421b846300f60f6418b844506e6329c4c087030e0a1b0c36b88f70b4e1eca222cca713021c0c38387090d861ac43048639104e11143bf877d0d4e1e0a222cca7180211143b78b6909a511163d587a10f5e1d2438d84d307ca111231ccc0109d6134c3b7433587ae0cd42c0807b0812007c5bc45d9998a1e0a2e3cc5b1185160e06c8a0700e62a242c145a78f6a1cd4296896c8b4b095412d87248b07300444b85050bae329c129826d0b0610dc4c087030cb61b0c3b78cdd09a616263498a148b070f5c0328583142a35dc1274583994e17622b8ca150e7d156e6df874e8a6f002403a8bf08a6b160c3b7450d99a61dba1e8c41b0fd620e40a984c4867f14042e8433587aa0f5c17881678b02102206cc07301b2087c4df886f0b9a26f443b80091a7e02fc11e883b08c6008c55f81a9164e0af415d833f0ae2149206cc3350bba01cc0b385cb094e12a400480bf10762ca428683ed0a6a118c1e88023007606a406c80628a6b26ac49d450d817e20ec1ea843708c6008c0d48b2707bf0a646514167866a059c1ef8c92899f07940c844b59aa600221efc5dd13c21a0a1dbc1d105990dee0e8857086730da418a43358eea3594324416790de08340b383350efe1d043c187850af20ac412a88e10bd212d43018bb30e250cd619a807310de083419c837b19ca18e412a8b5f162a15e41c9c16b11c10dee4378227044a126c1f6800f0ba2002425f834705ee321453e80d7016e036c20483d301390ce619a886f041a2ecc19c8b150e950ce639f86390af22f4219ac77502cf0ce424d854f0fce169a09ac167192d02b609a80ac86372a6c147407380e61d9a062c9970bd61f2447685f70df6042415a867480e7156c0398393018a04f6679877c818b0e4c2ad813d06f633ac2d28073018a087c1fb83df06361eac19a87b286370f7c5be831b04da37241db43df988626821dbc3df17fe21b438d4393827a254c1bd4335982214cc5c7431b874230041ef8393099e0c6c2e385df0e021bd435d8691119200f41218133076e12ca18dc3df074230543dd88591886162450187030e021a4434d86c913b20f1c286831b066a)) (q (ReplayFast.packedGroup 6 0x318454d81a5118e333a078c21f15fe06fc07882d3178a21b42de840d082231840e78b6e81e3087c00f858f01e2120c206841118c20fcc2e788c716de052c62c458f817a087c52e8c60837f024c2068809057a16f46a38817040d018e005804f15fe2e0402f858f037e16cc169801f01e2168c241839d08220fcc031802d10cb1b7400441bf8b1e002c02780ed04060b4c05e8865118631840e581c9037e0a542e585230715219610180ed009e002c57f8b8100be163c16980fb017a16d4630838b0eea069429184850b962c0414a803d05322064324874090331d9c39f83a11031163e005804f15fe03b41018b8110ee2194011858f071521de02780ed040621dc4628207039607240df886b0715231600588c3072e008a461c00b0b7a22de404838a90ef080c076804f00162bfc5c0862b0715017e101804f001621dc02f82d3003e02f445b85a3073a024c004840d18c20af445f48b7843e2f641cc82bd052a2e2c0e28c6080bf002c02788770572087c10180ed15fe2f1443688b710ca008c1be858f14f2318402f8aaa916f087c1b285bb057a2d242b78a79039e333a43bc20310ee207a445c2b10e7d21de467800a90db081c0df81c9051d219600f862b0b45218e2df885588fa17423fbc1cf02bd080e02787f704060074010800b0a062b3400685d110aa218c5ae818d039e3182431c47f0b7d2156101885500151b1e3c787430f161b1c3c948558a0615723fbc04f12a6002c0278503159a003457f87f705a6008c2088c61040a0df40e281cf076e06345a5828e8fef013c281800b003e1fdc2d1882f08fe20ee2dc85bf03963182417c5030ba11fde005804f0fee20262a68c608fef002c02785030ba21fdc1028c608fef002c2aec47f0b81124e3c987850ea2076c39140ed8016013c27f80ed08b2116c24987f7004620bc4048abf03c607a443185bb0aba2e6a404c809016e2b4c2b48aab00320e6444588629013087c4808297057a077c431480383c616fa3fbc00b1012013a331c0070cf9124e00580ed08b61164331804e81db013c27f800b15fe124c3fb802105a62f144018809081a104463080ed103d200e27f841118c215a4102837c8fef002c02784930fee200c41d840d0822318446380ec90772024417c4ff103f09c42e9480989fe233a401c00b0cc713fc566800d0046080c4318411040613fc2b480190cc6054c5ae818c8fef08242a38d471141124e27f800b003e00742e884930b46104423f85690b71124e104839d1141013e005804f016302c424947d1964e0022027c00b009e116c22c84370806103c3fb80230eea328c3e88299043e01d23fbc00b081e31840278411081a1004201845b08b21fdc535821f057a01d401147f78936069453e85268fdf0fcc54487df8a0a17423eac3f310fd1f4665785eb09a21c0c38083a10de21cfc107861f11f21eac3e887b48d27043c3ef84c28d07083c54c87708ceb14ac2b98c6689a313443c6466b841e047a11ec71d0e4219a438d40ed82ae2dba027c00b081e013c3ba80ed034e19d2076c775005a1a0c11380bf0b9a24ec11e82990cd600f401d80650bc603b437a46838012129c1a3840d062a1bcc3708d85065d013e005840d0d06013c3ea82d30042231c630840f1816002424e85cd043e0a2434984090a020d6c08747d580163184341840f178a302c004849d0b9a087c349850102a6131429586750ee91a4e3ba8ca70d2617a462e86ed0d5f14bc1774693994e1a162f487010de233d43ba46838016103c24d841118c229f464b8c8d18160d1c6bd410f898e073c261404f8016103c0878775009e26cc33ac6ed0bbd013e00f801d0016103c1ce804f081a1044630802d034a002459386dd057a018a027c00b081e0e743ba801f003a318401681a500122c9c36e804f053200f4335c73f0c93083c12a8aa889031204080462b873a02f45e28a50873b007400f8a8e821f002c207810f003e18ac65385e90e021bc43ba840d0822318449185e3118e017c39f8299043e055c122410f80160fcc00f810f073918e613789b08c57007c00e85a1017a126c2088c6114fa06946468d6c8b8f007c30d45a78d8623922c1cd910efd15f647e85e68ae30dac2b6450d805a0022255c751041e1d4439181b784b2239a06cc0b713da1022039c76312ae1cea005c0d900e633ac0058001086e06dc2f5407380e6002c000843701b212ac4178503183d12ae25584c11a3600fc61a8727157a17aa260c503159112ae6d28197832e17aa0a4c21f0b9a00b400480bf047a118c5de80230076051e11c80759ab20a52005c0d90c7612ac0a3800b00ea087c2e68149071512fe2e085b903ca081a25dc2f505e6141a1c5c38b0ed9052624e849f0012052421b8d708957051c03a84bf086e05260a4876a828f01cc005807501b20fb413685d709d613fc0a38c3307171dbc6c986ae828f087c01689bd15c101d60a380d90c7601d43b2414781b218ec039877507da0e2c39f40758eea1cfc2228710809701d41ec400b81b2140c417804b00e6002c10f826b1592173425d88db12ba05440a388650956005417a82f300be090414c84c10a0e10dc651450798aa1022260c7b70f521c8c3dd810b04ba231225dc00d043e17344df89bd097512fe10f89bd137e173411e80088977002469f80bf047a20ec23188510046) (ReplayFast.packedGroup 6 0x13dc31e80d9072617f405e80bf10a213a45f085b68bfb000406c85c70c7a0e4c204835d06960bc42fe84b68c7b000427b81a101b218f405f828b001227843ec463d800213dc0d080d908120d741a389e1086a30b406d88648b8f068406c80010c56141c25d80bd0f8e171c20482f10fc9141e05e85068c570bcc42887ff09c5141e3e3840913560d741a384350012036c11380750db90686000850701b200042ec81a0872707c42cf41a19aa606842e682890812106c1c9800905e212dc0f885fd83da13a21c9c3930011068600485cd0512106c204839305e212ea06cc001034213ec31d8bc50bfa142c44485d901b117f60d0863b178a000427d850b0bfa164c270832316b200222fec00109f603640038225114e008c05e8405852e04a419484e481b318ec5e2800109f60364004840505e2082c2048595016e138c21a81e106c903665e284dd01b22672202c63b14fe000427d84e509c216545ae81af017a1f1c4d5829286370c8c3e643158a1600020f9c7a50f1e31bc3dd41a1800206840f98315178a2784189850b080a1b6418d45d9844a3032202c00103e60c545e2850b03420c4c4f084dd06372d6453f800917c20bdc1ae843515da34a40d74315800207cc0d084190fce0c6c19383db125e142c18a431b88321014250831a880b1fac20c81350b9a231c11287e50bb22f845318405097517662e6822517c231520f9c00103e6172c25184a5001202fc5e28a5d0fd516fe3cd88e0873f1df43c587a117fe1d2431481b083e707cc0d080010b7e16dc18ac0010042007c20c83150b9a089411387e51b0a0c8c5b9839e8b7f1b6409a89e08b23083c3a441f3834207cc4f085910b6f1dd42dac1a70b5f177c37788251a9e17aa2cdc5fd0e81164600084dd8c562b6c01144bb89ca13840f7859e88fb166401141f38002141c0f9431b918e142a0f9c0010fd617343f28225083206843f383150636101426e84db05e2082c0ce81f303961792202c7eb026a0bdc20287fd096d0c6e09a80010b9a1f940d0847d08321f9c18d8a71062e143c25d458f8aee1e022a5c5770ee112ee3b585d919a2152c3c88c230975152e6688dc1074212ea287c7710aee1dca09ac4190fce1fac20d8555034a04d225dc443097511f6000847d0a0f12842858419118d11f600084fd0342106c20c83150b9a08341128227043e00241c9847d0fd60bc420284e10ffa167a23ec00109fa082c17b8175062e138c2b9847d0eca1dc466884890ece353c31e447d88fa1d2225dc871118111f63be878b0f422ffc31488c0885f14b43b844118efa1e2c5ff8a468727155448842f389ca2d7427041a18002126427b81a118161734113800917c21394270850714e205d41c083470b3d068600084f7093206841798021071e000427b85d310460fd41368bb313562c62179c1a1178a048600084f70ba6208c24c83f504da2ecc09080070cfa173418482f2824312641948121100d068600084f7093206841c7802102ce0e4a1dbc38106fe13821c9c4190fce2c621c7c4e3070a13920d0c1a1000213dc24c84190fd6173408782f3861e31145384121824213920d0c00109ee059e24c83d08297364c3b7404f8a062b32000c00b009e115c0008b8502ce0e3c10f85cd05e6002c22b8001043e2e1458f840d0822318420482bd017e333c0a5800882cf115c1f583d7170a17442ea8b1f09fe140c63084090342059c0488483072e16d42db8b291a3217321c7c00b081e29ac005804f08ae00045c28b1f081202fc63081a1081e00b400484bb0fb214a429585730d0908f611e872286c32afc40182d2865f19a44f487388407123c28741e989e2234a0bdc7b10f7a1cec37e87ba82631edc3a8873b1b521694107839281e301d4593898a81db1e4c3a887230b3619644148a388163083c4ef40938f9e1d0c386806387422b0a02fc22710cd013e00580b1009e03b4101805f0262013c005805f00c603b410180f103d20e2c49e8093081a129c15e87d081e30084197800b01e2002c18d82bd073205ea18dc21f12020a3c05b80bf1536333a0bdc021065e16fc2dc81df02f60e2a031c05f0406013c0768063026316441c5406380be080c027800b15fe03b40318437063607b40f487750bd61c0c380865b0de204c41b0838b0a46121440c43618efe0e3c3a0413180420cbc29585e105322c9c1c5840d062a04c21afc97b0bd50c6e031805f00420cbc101804f001603b418d847d01e2174218dc05f00420cbc101804f00162bfc076831b01e30e2c0d4840d02f610bc6b680bf01e10c6e2df85b903be08040bd8a790ade0edc1af8369051e2c9c2e5822519c505ee2a5899d062a02dc5f980f080c7017c101804f00162bfc076806302f607a43ba831b0b6a0e2c291848510321dfc3a08dd5071d0c6e45b8bdc82f7017c010832f0406013c0058aff01da2f140bd836101e20e2a0bdcc61033a08042de81f30f9605ea031c05f00c6013a098c01d00421b842a6800902c212a409840638016018c0dfc47f0ba105ee4c1817a81e31f84370800880c716fc1008c6080bf080c076804f00162bfc5c0805f00c6087c07881bf05a62f142068411057a0c6c5b741bf8b5e09f400f832f0b46024c20686e1057a002445f8c6081e3002c02780ed0406018c5c0805f01e20e641cb8023057a087c05e82950822))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe2cc8528812732dc16a405f8002034c04984a3094a128402f80bd01fe06ba02fc05f01da18ec00084fb0126128425285cb01a6142c05f8369004216544e08075135607ac2738851040107ae1e983cf007608e42eb405f8002034c07684fb10aa11641b081eb0046017c0ef889483d70004285809281db00040f58093044a142c05f84a1094a172c1b4807505320004049849909fa1284069843701da0afc160837a8727196c50a437b8fd626aa112c0d308b200040f584fd0126172c28580bf004601d406980010126126425084370532103c076c1a701d907ae069822503d60e0c23583cf0ba107ae00080930942129425185cb01a607ac0108009017e0da61698176844b000404984a1094a128c069845708b20ca40f5c1eb10a20e4c27341eb83d6008c27380090403079c02f41eb9a4207ac02f8008835f007423b417b8afa1dd209aca9b052902de0bc8cfc8127034c000809309f6036405b8007044a229c0118463017a03fc20240b78002034c04984fb01b218ec21b87c7026a16340b084e3139a058c05b81af0a0e00241a385210a5617ac38187010cb61bc42ef817a835f18ac2068022826b000404987c70c76034c09a801d08b629fc4d581af01f105ee5788750826b13ec06c862b026a0024011819d00bd04d627d80d9000a008c26e859503ca218a06cc383070e1382049c0010bb2000404980d901a610dc3e385cd041a05ec00e845b08c603fc09a859f06d22a7c27b831704010da604980d301b205ec231845b000200742e6820d0f8e10dc2cf84bb09c60c5c0bc83d1040310643f380f9032a33442f5839f0e061c0434d86c904022a843b842018f22308c1e3417b8002034c6a980090046103c2358a8108061ff43f5412186d2235a049c0010bb200043e380d901a6024c27b8201024205ec01180bd0a0e00241a389e10a4209f426d86e08403000404984f701b2034c0908cd502f72b6c2cc81a90a52101c1a3837b01e104860698001012613dc27e87c7086e05ec3128c3b186e04843a7874d0dfa1c92090c17b040217aa076c35f02f5024e06c80d30002024c07685cd044e1374231812089bb11ac5f082f281db024c06c80d3000203b426e846b05e618ac69f8be089bb03b404987c701a602f42838009068e278429085730ba20f7423184370b36137418b8767074217ba283c0fd01fe270a26ecc630dc112de2f18539186d03b606984370bd61c0437880ec88ef1f940bbc477052d03b60d38874812700043e380d901a6115c22d82f30c563354206819d02ee017c00482eb0cfa130c295809301da124e1f98638812710dc24983f30125124e31c8092881b16640d4852900be27b20bbc177034e034c21b86250bbe05ea0f2c1e503c2138a0cec1e703d6138a0bbc0d308ae069c3e38437159a03b4049c5eb0e061c0434d86f101261f3c3a040d981a600040108cfd07060e1c27084fd02561732069c00101a6128406c81770a15036606c840f0002034c25284a3003e008400482d31789034e06c800101a6067427d8593072e20ea105cdc10f2108060d387010de21f3a0cec5b7033906fe2c78782833b000406980d9033a103c0df84f70ace09f418d8c92837f036400080d30f8e00841c783b7081202fc004832302f213842b981630b9a141c10685be833b165c36f8c6081a7036400080d309f606740df8007114e008c0e9c0bd066906fe06c800101a606740bb800918c206fc10582f103a506fe27d8201037e22520e9c00101a613ec27084e50ae6058c2e6820d0ba6094c470419d8b1a31840b0c1a50a9a148a069c5b701a50576592877081a70364207800102c2034c27e84f70f8e05742b381a709d610342e6817b033a0a3463085df03a61bec0fa860909261d3c39c825b1569124e2ef86f70dae152c2d5419d82ee002427e84f70f8e0574207856708120bc463084b7033a326c149440d81b2103c00087c702c213dc27e829902f6143c20640d382c203642078001097605dc5f0800905d60bc4630820b0812137408780d9081e159c00084e303ca15cc630819d0f8e034c0e9815d0a0e124c44580ec892722b4249450784de203a069c01d01a513760ce801d0f8e07840ba867d0ace05740e980d381a617320b0c0010bb20582206c40d09ba1d22206c40d09bb17a43808c5d0de214e42f0440d8b8e1cca0b0c00109ba13dc06c840f081a31840b08507117e008c3e58ada8a0f11f400483470de5137606c840f0002103463081610c562f1426e80090aa60d1c01185990de505861ce84b481b300040b0863b01b21294250850b017e05dc2048a7f00420cec30d40d98002058427d80d90a0e229c0d0800102c213ec28382250c7617f406c45c7957a17a2283c00102c213ec2838593076e138420483231881141e0b0863b01b2000427d862b01f602f428387c70b8e3194204820d044e0cc400482f109c229c427286950ae6166c31e86c7142217a4363839f0e061c041d0861f1522344231ec4fb1122060c2e945078c76000427d87fb0002141c315461b886a06bc06e8b2682c30584010801f05a603622dbc225181a000218ac0210343007c169416180020584250831502ef02fc6bc88c682c30684000861b09ee13f42db822500021f1c2e3817714fe058230dc0d90b6e08940d080010bfb18ac2e3c7c70c3516de0d080010b8e) (q (ReplayFast.packedGroup 6 0x6e43bc843d105a1c1c35884d308e506e608583e5117a1c0438387090de21ac43048b370bbe11cc23c82d906b206e421e84470892183c5a0872e856b1c8c3c2879f02160f940fbc43d01d7214c41640c5847613ec27a817901c21acc02f81dd0d0a1dd432d8691057203ac64f875b0e4e1c3c4da8bcb018907762508c86818b042c1f286ef0df6209430489971086296416b81fb03ee0ad406282fb074e2762075c65b078a26d4150883f128a22b43778215009a20943058ccd01d6210c0ee4071805601c215cc713031225143aa423b806e1daa11ac3fd094216344eb4135843e0afc2f2884718ee035409a41ed83da27545fe8235120e1d5a11acbfd13aa197c10a836d0bd628b438187010b1a196c36341ed93aa2ff438787190e261c6c38a8717042a216458d8703091217f42c6871e833b1e241d0877a82f305e413688b882f300dc27d87f8806f186427d88cb006e001c251889d05e207b42c684e302f2067429441ed89f617441f788cb006e001c251889d046a017c15c883709ea1dd41678323000a01f42e98253047615cc2ca80230902029c0f6875e8477138c0b1817910521d4c0f286f5054216ec29585e0846b13ec41b84f50ba20fbc11d88cb006e001c25180050ba6094c15c877508b608d42b984e302c605e40f283650b7614ac53c8b6f03da21442f0445b89ea13ec15c8837119617441f78037000e128c052823b000a174c129845b0ae6138c0b1817903ca0d942dd856f14f207445b78ccf041a29a4434445b8eea0cd63b687710a66319a11dc03709f6128c41d85d2846b28b42e285e90e06196c1a0894109121c6a0f6c2a10ea5071e1d08da2806f13ec465883703da00dc0e384a516ad071e27d84f5119620dc2e881ed006e174c11d823502b6071c0e7855c83db0ca40a2802110c100de27d85d107de0f74465883705721f74433889d0b960cd402f81ed0ae6165422d817706d203ec004803b007a00dc3b48ac110921a3201bc777006e1de42c9cad5103a17a222dcad3048a1f2c43241ed89ce05e40f081ed03ce0d9468443358c3213ec4658867113a12142e982530ba20fbc41b82b9066a1d4c63882a10f260e8433043358ea613d427d8837119617441f787dd0572174c1298871014e2274242866108b6139c0bc802103c2225442a8335014b2064052877688b715cc2c9859508b61e143c08d9d0ef9116e052802308b60cd2330c2150b92187c330870310d2058c49384e690e321c40b184e70ae61d7e3af88758e0217a2438c8690cb21d7e378866512d61d6c3b188bb0ebd120622d848090d3255463a824e90cf08846064865848a317c15d8863873212fa27ac46709e921862c98bd890a320a437a4819814a25c227ac819093213ec46585d309ea0bac448883b846a1732415c71511d21e22414c65b12aa1d4a27ac499113613d240cc4991a2d205e22f83eb07ad203e281882686c30d8439f43f987f221a400f8bb090130ac4551480394ba2d9414843938bd60e4c38147fb832e10dc406806519921fec37a47ff87860d9c188800505d6274c03d80fd07a91ff633688250ce2196c507405d87b20f5407e805c8ff7196c5bd824a8fa301d416947bb87ce1eea3e6ca150e8d1f0e5048a3c87f30f9c1fc47bf87ce279c2ea830f0a0213f413587bb805e1eec1fcc3f910191eee02e801f01fa21a45e9405d80f600142138310805f0f0c02e802f000a1e1e4068cc107b11cee03583e3159d0e7e1f8839e8aaf155c4b146e987de1742373c15700311b86269876a8c8b179416089628c872f943ab434b876e0d2a220c5cb05ed0c661b5842c814b0e8c1d0878680b7016c13683f101ae0292163c20703be078c147417188460b1a00dc1710c8619142fa801b0756110418c83c68dbf0ac44918aa715761bea345cdd5128106b624d8a7d0992055c0a7882b035918fe31f868a8d2b1a543c1454d8a9a227c2dd46dd82ae131236cc4f914311b1e351888104911afe24c8bec8d3b13f4465469592ea1e12349cc77199d1a1637a8d6a87971a741e5464984b22aa226ec6f10cca327c26e44f5893213d42704129825205e231ec77b0e8228f43894531894a1b9a0fec1fd0a6216aa31dc10b0e2118ae2528173071d18863ac87a90f4a1e842998be48c370a845a641eb894213f40f545fd8742196c34d861f0492291c24288848b8f1e943d087470c421cc21bfc37f081116fe3d8885b0f6d00ce019800886ff0dfc17883348b6f12642e6459f8f7612243d8459b8e9a1d3c4c987508b33126c087409b801e026a26ec4dd0ea1053624f814d098902ee05d83348b1f12641db8947098618bc34945678a161f0c0044507950e1ca226ecc4b0ec50c6e251831b004512d624c82378616302c25a41b5846e01542e68c0d0369042608482d689b7015428544cf89fa1742153c259054d12f625185cc88ef13f42e9446b8dd2142a22cc2b10c91103615887cf041e0954430440787e218e2202c6bf03d10f460118b5d099d0f3e004839f80a20f0a13ec05904da2ee41f8826d0f7e09f42eb437b9bae2daa11ccb7b0dea1bec328860904722f221b0c2a70ea50c3e1f88a8885b712f413e4239856208b2112c1ff02160b6a100c0d9076e10220f5c59915f50566403867d02b2005c18741218002048413e40ed8eae1d5460e8ac30e1d034e29584c3034d) (ReplayFast.packedGroup 6 0x52a0f7c6530e91052e3a187770f121c5451680ac828b04f40e4856112ca1fac2ac8549114605142e883ed027a207a095c1c90ac225943f585590a92228c2e883dd027a04ac4ad816501da0516359842a81db0294076865e825707242a48559025604f42e8856112ca1fac451881f07da02944ea873f041e30040a58a00825704f42e981c9108e03542b089650fd615642a488a304e217441ee85d307da02940a285cb041a04ac2ec8227074e002418b832312b215cc4ea8a010bde28b20a2c4bd0b9a129404c80088257172c114814513fa13840f7812a827b17440e4856112ca1fac2ac85491146211c295812312a621f41ee8179027a108c1068c770266223c600876d0966183c35b413d827a0e8c3ca81f70e2d108e6008d8c8137026c1fa42c98f1a112c3cc42a385461e5a0e4c5e501ba174416480190392170423f839a8593037400b8423084e0d8c25f816512a60b222acc4ff0ab220ec2e985e501ba072400c836706c625340c284be8cbf1c343a2873d0e86112c32f483b8ab213fc2e085d108fe32241cd482992ce1cfa1d3c3a709c11b664168a0914b110e621c890686330c642f242b5856a17aa1b2c4430e8504b609683648327126413581550db2064c0e5882890730c945f6482982aa2a32410c007093e378a40acb0307f918ee31d84728fc7140446541ad93de17920a7c14f0a9e208440a80dd0359014e02980088dbb159436e4159893219f4223815906463112363c26d07e629221b2c49b0a9e208406e8019039a0d94525456f89fa2b22096c35d06ce15ba078c0f100ea04b43f141458652051442b43cb87961b6a331c007094a27f225ac4b50cf916a61c784e513fa3114331457b89da15ec59785a88beb1d143a1844b171d0bf62fa82fd0bed195e10788730cae1fc2286c21f052907b610a8a6912a906862cb89a88293087c0a481a1094217320a4c21f004206a403a828f03e216040f68245048200b42e6814902b61b1c25383e7002e067c02f83488293008410f802d0b9a0f640ad86c7094e052400b8349033d07b610f8075006226f428641a1843e206454d81ab048a1734253800900620a440d08023165207b2058c0b10bd502861f8826d00b202820b8c17114dd206614a828f01ee0b4a215c503151617441ee842b0ef61de422d871288572a2c240876a82cb1d9440c805f0856048c0b288290e7e2a2c3b5876f0ed220e43b348298eca206402f842b02461dac388873f10522a1241cc20f105a2d8c314416589fa11dc2e8826f07ea017c2158765024605943b5482987461da240cc05f0d651f7621e8b90836f083c0db47db8bbe217c560475f8356356a1e8c1d9003a0f423adc4a3064a0bce1ea845d07b20bcc1ea4727898a130c0ab88408dcb15dc38f40b7816e008a363c1cf02b51ace2e287688d5710f43bd45c5887a1daa109c7a1087a1e5a0f6c0ff129504ee1f9884e81db02944ea8bfd0b8a083c11585eb0e06194434d861f042603b4243813b0f3619840f64693842a1d5a346cad1103a2b52342c36701ba10c2335ca290a51198627d84fd0219109632284251071190e53782990aae083c335864d0fa608ac23687530c86374c44c85d08c871f4c04183af1ba622642ea827109fa00043b4876f0746360a116c22b053608b432186e51a19190e484877c8c1f1f4c69645fd975e1e0a2e2c78b11aa1d6a2ddc3110785061e1f1890682771c743c6877f02761e8a091c18702460afe20a805e830f0afc2f2836b029e087c0018187143600644cc803115cd061e00980db15b9048e15f85e506d6053c10f8adf038a259400c869301b6048c56e40a3830e028c169414f843e0afc2f288211072159406a8c77029e24b21d2c7530ece1c441d287648b4f10bc3b64595930e1df22b7c54f0936290227cc4f9093213922abc5570c8915760b585e911c21c0c2e285a68a77084441e413b80d62cec09d41dd8886077227ac44b11c5138e13588b887a70d9c1e1423588da1e4c39183e3046905960b283ed09010596411876d02ca213c3b942f387a603f41794165875e11b439f848107da174427e8729138e1d4c02f8769074610f413081ff027e17ac10788e30e062f540b286bb0ca2187c15682af0a7608c424587da89031cfc1d7846d0e2236e402f8769074610f4542447991de06e626981b90e21116e474843d14561aaa224cbb713a1111e24c89fb074f2eac27243a587c2197a089c48301ae044a0e1c7cb01ba129c0e143658f96037425384c903870d9c17681c300310cce18587cb09910ad6199870683bb0f8c15a40c5802610c202ac0370ed613d445c826b0bba03140ee805506ca12843e343658eda1da441687010de224fc3b843598e761c6a02ac7c70946087c606800900aa237461541dd917209ac2ee80c504da094c01b876b03ba0d643a941dd89ea13ec2ef8c9f0a561f74250858d03ba0bc429043598dde1bec37888250c12216410a83590e2a0e9435e43598bba285c6b342cf96d61daa15cc43d0f3d08d63918c15046a17aa15ac859046b1c0c32d869b046908ee3c785330c8508d64c4894082f305e4062884f07ba33ac27d80e1078a226438881f78ed206e608581f6818b13ec0bc80e10476031415a84f509f603840dc87130e361c5c21e882d07462cfc380852b0a661a8411a871e837313ec07089b50216))) (q (q (ReplayFast.packedGroup 6 0x366267803b009e058c1f783e7017600e41f383ef01d21e6c1f783e700720d4c32c865b0de20362074c2350f51036638182b10bc217ac25c853317fd02ee386874303ba1d1a027c3f104de2aba01dc0e90002013c01d84fd004205d45cf84e7094615bc194403b817603a4137800109fa017c01c8023022e04142718b7b007610dc06c8461090a17ac38187010c3e1bc464f8c808077017c00084fd01d209bc05d8023022e04142718b7b0c56013c01c83130636002409385cb0ade03b4053840906fe0cec273843502c6036c08c803b0e06019432d825081db188426e870101da06c2093c88909c208046688317014e049a08bc26f022d02ee074826f0002045c00080e9029a09bc27e805f0072041427180bb086e17ac38086f1193e167c3b18c8106d904665bd8ca9036217ac2448c15193e046437a819d0cb62bc41b241278c42137434c8701082203b62f588590476305205dc01f0176142c4a48566809f03a4000805f007215cc093804f09c62004076814d87da01dc56c40ed8bd21c043788c9f01d9049e074826f000213f4082811787e62aba082c05f007234ac3ba898d034e041424487b90a9607ca082cd8f0eca2dd43b340e980be0004074811709fa00e409381f5020a094c41b8da5193e1bec3048ab51791049e006812700be03a4000811709fa00e40c8818d04a604cc41b8da50472327a093c05f000203a408b8b7b09fa00e40b188371b4a327c37a86fb0cb618245778bc8820b041445c8000822f03a402f803916f6045c3c287770e261a2c3a04117822e1cf438681ef038e1d0a08bcb7b022e049c3bb868b0e25049e5bd879b0e220ac4023811f16662024328878f04ca1d5a08bc7230b3e1d8c6408da30f25041601c81a701d2017c3ba8105029a045c0938720829b1d540df8b86824f1b945c3870e822f011c1318360820b17fc5c3873c8177001400f80ba81db167c3c2876313fe1d42074c69d000100e620a87eb01d203b4162803902a209ac60b824704460de2060c221020900e6045845b0832106c3f5808b082a000402f84f709321594261814d0b9a00e406c84bb05d6228201cc03905d6030425d40398696002401c840881db103c074841500be03b2074c4bd0fd610540008117058a049c2e580e90a15049e3f58117058a105400084bd024e17344908af708fe318c0b383ed17c20f54200844082cf022c20a80010fd6045c23f85cd041a103c02f816708561a1a23fc4f70db910ae3a9876707421dc4215847f0f5d059e20a83d10001045e207808b082a0004266805f183e05fc2b784fd02ce1dc408b876109021eba08bcb7b0e7e1d4c4f887030cb62bc438086650ca21d9414d8cd711ea09dc23f8116897b103c20a805f04de09b460f404b8a161364025447f890212244ef847e89031ee46078c2309120db223fc9f11951116e3b9842b8eda1dc437e872888470c944dc43d184de11da1e5c9650aca2bf21d3c4ff0ba10c9e26687250c461572191c20f04c3098436f424d9ac21eda10ec66f1415086e386810d0e1d07a60f48728840f174455285d483ef047c38841e58e621e9467d87a683c71c7c65d871c83c31c9454c874c839305140a7c337025b053c09641458f7e1d9428088370ed605142808ac9001a05f424041698a02127c5f44145828a1efc280883702c9051624c850115921efc045816909ca00340c98949028905a604587bf0a0220dc5648499064a201c099815502d20c9c492800d07a2094c0e48b7b03c2078c473873e83c71c344bf870e83c315cc424864c83931d043aa829b0c7a21344a141698f7e12642808325028b201c0c18476820b088c5f083a6811705140458503001e13ec2ac8169020a07240f08ab103c507860fb816982d2157c082c1050ec905a6082816903921d920b4c08b09f61dbc08287650116140c394808b09f615643dd8207090e2dec0a2816b0ece1cfc388806b04ae29a412641358bca25840d64105875e07843b481050e2204d4370876b0b8a116a09ac08b0a0613ec2ac814515fe18640f14105811613ec0a285030ab2041457f87d503c5041604581e10ed213ec2ac8503075e05142e28105026a0792082c76b0ede1db424387290ea6078c2f588ef0e061c1c3b38cd10d361b0c30f86b1056a05a410e821b020905160f0814502790b1e355877884531cbc1d1872a844f1c4c1d18716828b07840a2822703ef23bc0fb4145811613ec2ac81e1028a1d9c2af87ba80bb0f541ec805d01fa2ec41e14227828a1d9a103c5590ed907de2ac808b0a0613ec0f2c76d0e7e1ca43b7820f027e095c0b582490cae1964295864f11a217920f1c76d0e7e1d4c394853b0edd078604584fb03bf105400041c9979a22ba0a5c7570f121c543a187c30bd505161d48768827b17cc3b4412b803e00742d140ed9b721d9204cc65b145d022e0e4856112ca1fac2ac85491146051404581650ba204f44ad83dd01d9022e2ac81c90a9215843f5814512ca04ac3e5852b011604f404c8c01014a1a8c360814b0e921d34392874b09de1a020a5c76d0c2a181439488730edd026610682c716f5022e2ac81c90a92158445187eb028a27544b280a5025616c442380db01aa22e4427817919a2081c0f181e103be07942738aed090a172c2518509062e00ec04c8065029635441e3869f0c6200fc045414b8796) (ReplayFast.packedGroup 6 0x268c3bb424380b2090a0eac3e717a60f6407e81d48693148c293838106910d7e3a587430e8a1c9456888df0fe10d4e4558cf883cb07943d141bf837e30a219fc7890f2a1d1c19f8718869b126450c431b87ce0c6c1e1434b8df6182428343459a7a1ce20a8c7730ed21dc4394876d0ece169c39f83a90912054219fc3a904b2083c58e411589121db202dc26d07e2016c08a433387d62e141ec845f1b3502a627b80a8865713dc4fc41218942173457b80c1068e0c94090844085ef15dc58942438486055c22983c304820c2c57b424384860bdc12343278fca16da17bc5cb06662bda13cc0170ac62d6a048c74b0e4a1d3c278809083e7054c0c64033809600cc20e81f284472d145a98cac806700cc1f58a728067279c111804b04f20bac48d83f9002a1364019427987d6279c111804b005e26bc26c832500672d4c01985cc8447012c1f589e70baa09ac20e850503e6136441c41f387d62e141ec845f03ab2ec46cd85ba81070af40a4404b87d621fc0254071994e167463387030a5e196c36187b312321cda025c77301060fac1e28005106e07542ea87ef1516094c025841f03e61d4c5bd82230e921c940ff86bd0dfa19945ce8a6f05321b8c13c86710cda196c412824b153a17a44218070844719843a941f387d6191415f83390aae324c19283d513ba0bdc22e834c83ab001441b81f309fa144410783eb04aa1af4002883703e613f40ea851109d61dcc1f586f104462e141eb8317163e019403b8a150cba196c362870313e212e40168b43094e0c8401181a9196614a429585730f9e16fa111c6f10ee60fac21b85eb0e06248c361865b0f621edc2c486a683ab1dd4002883703e613f428883eb198e1dcc12a81d50a721eac6d388ac83e731241f585d507d6001441b8505009607cc2758327034e088a193c25307d6324c2e68325041a0f5421b845f17b613a40b188e283e71d44649832507aa0f6421b80650725075610784550f9d07162508c92800b0fac00285d0817f071414940918e961694193400589ee0fac31c800f0baa094c048884b07ae0f645f8843708ba2c7c195847b09ee13ac3b9809d01b6001420f8ba903aa07cc29580be83e713dc27581f283ab07543a941f3992e0c144c08701017e1bc4357409187d6175404881f3086e0cfa0f9c3eb0baa094c27b84eb0c7207cc1f580650baa094c10785eb12661c0a0eac10d03e504463c781d502210cfe53a83d48677366c19543298a722cc212fcde70d45095e12b825f0e190c7e0b581ec84471db439482230e7d0c6e1b38b2086270fc442742e784e222e2162c08b0ee90a9e46f885881eb34143b64035806a03d40014035806a03d406142a587de213a132c04f0101098e2108726833b0ea40ce4251937e365a126cae3085108ee1f384c1101e1e6c3fd423987e2175a11ac27d0001088e45887ce844329f4393421b854a0dd2067c669019d0816243857a835f121c18f4169800e05a20bcc061035d02e6276853c816b138c0bc4009816a0022030c0b9001101460288008806300c40044005800a0182061c005018501f6002807c8007000c061407b800601ea0bac77f0eaa17f434a41318142153c2a3852b00e604c43ba87730bea05d42bc88ab0f9d04c62a78775014207bc102813100e6151c29585011592177c37a86910eca1b8438887691582011c31187dd0e8d081609883eb067d080632786bc83df151c53e84210142153c29587750ee61dac3b787690af21f72098c54f0a56151c03981ee817f04c43b985a5017e07ce193874a817f1f3c49a82b10dde01941af8825086e17a440680be83df1dcc09885a518ce188c2bc820f0dbe1cd20e3ca870e6906fe3c684f10e5906de58b807c83631dac3b48711033b0f8c21c41918f7a1e9c3b089450e4106163c287550e2625143bd41758f6e0b245c740738aa201ca0b3c7b50f321cd438e87a303fe1b62039c54f0a8e14ac3f1807282b310f43cc407380e6177c63386f50df6196c30482e70af21d745a88734817f15e416440738f6e01cc46f824c816734c461740a18aa6057c0508bc3001502862a9815901422f0c27b80b302be05343fc40b3893602cc1a38bd7064a348c69480be8167126c2e6846715e90286050817502ce153c2a3815f02b214ac24d84f7032202cc629803f18fe086c39e85df07ca011c37a86910ca20eec51881b6816714ac2a7815902be059c0ba849b0aa613dc0c28a7d03d6008c059882307ea1734231820d17ae1024403851502662e7c0b1819d0f0a1d4439184ab04b220c20cec5df0dea196c3cd824883231d643a387a90e321dec02382a682eb05d40af8159183d06161a285970cd60e3a0bac3d102cf0284000415f8aa631820acc05f0143154c5e1408180b209b41f8800f00b623fc05080ef02b223bc0408ab104460c3453d888304850566050826d07e223fc077839f07d2020209fca5510ba2bac290411984b6083c09f811882a3083c09f862c829b208c5d984f709320fc443e812782b2284c2d44119954e0ac44d240a9800e0c9422340118cf219ec32386170be20044405843f075a02a208ac0590229045e01d83ef105e041601c80d9119903b6158835e81b313f4465803b009e133c1f783e709fa00e406c866308ee03b408280ed001a06341028bc2820b06143fb815f002e0e6a076c5b501d1)) (q (ReplayFast.packedGroup 6 0x1a743b740678216097410a83a3090e35cc36d81ed0cb219bc356860702de05b412582d7071e0e34033829d053e0bea023c73f0e220a6c3cd827316f61b843b283a3008e18ca05fc775022a02fc162841f0ea61cfc0b880390ee204f4088876f091e27dc59e411182e200e409e87690ee20444236869d0e521bf43b684f7104620dc44c844b0749023604682d4817f04543ba80bf0ea60a6c10881110116107c08f814f146a143c2f487030ca2196c0fb8124829f1404086411f8ea6022c0a2810c817f04543ba82c5083e1db43a9808b017e143c01c8769023e300410885e90c4e1c0c380861f0d920e8c1fd82f70f01047e01c87690422044408f8b1b15a2122438182f50e3d047e33088370ecd02fe3a9811f0eca1d4c14d822b0222190c3cd8715074202fc0ef81da817f022c0868a6f042208ac088800d0cc207ac05f8ae5178206340b184f5081e1da208fc111106e0fac2ea811f0e260a6c11582710c0613f44be85e8823f0fac2ea8253022220dc14d8211029e08b408f84fd03be1c7435e8227090e276a0a7c3eb0baa094c1088200822b1dd404581230aae0afc212841f0a1e1da439f85e90ee21c043b2820f074604543514111881e022c3b981110fde0fcc2ea82530096233c2758a890faa053c2ab8150829f1da43a986610e4a0b6c3a181ff0e9a29bc5688299161d04461f985d504a6022c0258a890ee61f54212840f1046053c3a981110ed202442258a610e510b6e2bb88290e910a9e2b9887b0a1d09a6153804c83cf13b424386a30c2a1aa436d88350d821b4c36681d705be1a944bb820503fa0042094c1e70251002e00584f709320d34339891f0c5e2bdc18484348287176424c84f70969012626a8b350285010e02180490fad055e0508156848f1e8c3d38731080a3142120c21f09ee13f402f85cd05b6136c23585cf078505664698728815702ac1b2857902b108e61908972802315d44e48203140a16ac008830281a317942b58318818714e40ff8aca8007087c120823f153614342158ad301a2000c061890a832709bc11c415585e20d6204bc50102d209ac0aa84d7031e003404b843904d22fac1238af70b86131c0e8830900e615b20c7c1550a0209ac0c9818e86b30c846764337866e0dc21a3c4410fc90c16388876706f61daa17ac65b128106c60d8871084870f9c41142318bd623cc02641f386ce246c0ea41dd9b2a1e320e9c2a11219072e1f8826d048506c61f18c04818b005c062417986b21e5a0b9c4610e85043e38c878900d61f3207fc0ff09e61baa07fc73909de1ed207cc7110ed607743b340f383621d9a074c1cb03e502fe0b98662817b15cc519850e813b007405e810f000e03e404e821f02ee03fc20482f50b99027607c803901f2043c00380bf081602f400e8179046210dc07f80f301fa05dc10683050bd61c04378812f01d2074c1e0809d013e09bc007430581f202f400e823102f210dc20580bf07e203a4312812e8463007405e80f902f2102c05f810f003e10241bf894705ea173410681d301ea04bc3778c67192215cc28784fb1371074e60a875101d21ec42f5825507e21c0c1e18651007a08c45448ca0812b02542ea41799a460dfc5e940f9821e0e741a384a71786069464b81d101f1025604a808f078504be07a85de821f02f420a8bc30fca297408781a508560aec14c840b01f60b440168c6d007a1dd42f186ef104a118c22c88590e8d043e3f280bd003e074c07f8297025e05e205fcbc3017a02fc18587e50bda319452e40bf981602f41828a5d0b96087c087850106ee13240e880be860b102c00f80ff05a20dbc20a84f709fe14046588a1d03a60c14648849d0dde27121b7c01f021e166424e81d283671a8437889150bbe178c1ff83fd0a8214fc06582e506de06ca24fc1230e7d0f1e4ea85eb0e061a6c05287670c3e1c1c358877319a21d943b583c70ed20e3439f87030d2219fc314445b88b61d9a084c2af021112063a183a90e8911fe04585dd0f6a121c23d437186e21404096447d8ea62dec67342c5858a1dca23dc7af01161ec223bc06b16661a343a241db9a26197c0ed871088df206c394411982321eaa233c16b0e51118e3c984590e8506ee0dd87668573134422582b90f3911860ee870c88b7077438843238e861cb4191879288a71cfc3ba844786461ca2130c7490b221ccc13087b082331d2c39a81190f6d0d26586835d069110fe28285d28343068423e443b806a0f6221cc4f710f9014e26384cb0b96127c24e856900a60912104c49b026208242dc839714be14820f2c1e50e8d10ce6a587b68857007440c442997421bca20ec4a109c236045cb86f2883717a438086f1083312dc2ef4411898e0bac40343f9864a0cca1adc46f0dba153c2618d6912ca0d6a1f4c4a7068e325c6304153898613141868153174d09f635b86ef096617840998299182d0166137805914f609f434283c287cb14e43be425987de0e9a12bc22b04ae096438543bb865637342fd43ad89ee126441b8126873f14e43b9439b802e004c219438d871a10ec238438f887e21121c0cbcd08510d2600384a90691055e24d85fb0ea60e04086873f02ae2f0a1c0c15317850de63128b7086eb0a8c38d80630f150ae626882a30592112c334879e8427358c1098365087a0ae4334879886cb1e7421e87a686c3) (ReplayFast.packedGroup 6 0x1c42a88753107e0a8466586fb0af218240e3401d82620ebc005803700021da41d18021074e13fc1ee83eb003a221c2f48573041217ac2258d9505910076098800b004213fc2e983af10421f544a98037090a172c24d849d0082011400e805300f2051c636407995a600242b480830dce317a029c02305a60da443680090ad20df200ec01d02562f641cc8bfb057a20640308053038224b2022c00b026200dc01083a707d60ebc000876907461d4c41f8ccd0dea112c349861e8083008424d85cb001604c401b83a707d613fc1d7882107ba00043b487d500ca2fd403f801d01f605dc3a9868d03ba332a010c00b02621f5401b8041008a0fac03c802100f6007c22f8b29170901e61ec83d708ba2ca2010c131001600dc02283eb0082172c1d787d50bba037c03c8021003a2ca45d883d5048a10dc1ef407987d603bc1cb807881bf00dc4a980010736056a03ccb2900460ccc03c40418082002c098803707d60f741d780010ed21f544a98169026d020e00b8862808304c40058953006e1f540208399008a037c041838a81bf002c0988037008204541cb802301be0114089865b12a634b2089c131001600dc3ea89530bba1bd438185df0bc604bc14c81bd02921d4c2198c6b0bd20aac42185430b161842020c115008204c40058037075e00043b487d512a603bc68a838b026e14ac0aa40418262002c01b85d1075e00043b487d512a615cc2d980ef1a2a17a409b80410e0503be089845f090603bc1eb4113804611740894115803a0084098800b006e1f5402283eb022a10dc5c2833b07ad04562f583af00021da41d181310e021a841ff87c7022a1d4a022c00b02621f5468a83af006e00043b48953026e002c0988037075e00043b487d5008905a60058131006e0ebc00087690faa0f74022c0410e062b443b340418ed20e8c348869b076a0ecc1ba8711095e151402080450c3e085c54141378746177c3ed86f50d761a4434d83b306ea1c4417f83010082011439481370edd05562918b890b7904ee47c876e82630ebc005813b0262055410383eb02f21da400084a109f616342a68c6082ab002c09885dd07e61fd422941318e7e04ec09885dd075e002c3b9815507e6012c0b4805f0ed210640b886ef04de209455782b90bd505a6005813102761cfc0aa804b07e617741d787531892184c1378701155e17ac00082b882ab0ebc3b9879b02aa000402f84a10ea62dec30986590e0209242f48169021905560058769083205540bc41698ae6058c5cf413b826204ec3b9850f083504ee005816907e604c409d87f5071505a609883af02d205e43b4800100be00ec3a9873f04e219842e941698262002c1f582070e7e002c3b9841902ab1bc41f5816c8263002c0c683eb074e1dcc0aa81310dda063a098c155031a002c1f583a700961e6c0988cc916f611520aac00b031a0fac1d383af02aa1dcc4d881690a0212643ad82f3030615cc26f81a3034201e440b41a39156063e48a82ee82ab063400583eb074e012c0aa8271149105560c6800b07d60e9c025847d02620554381859c82ab002c0c683eb074e012c23e813102aa10dc1eb80650cb61bb463d82571169055629a89810d1e2c42098c3eb074e126c0988c9302aa0cca0c6c18d0ed2063c005849302f106761ee85d0832f09bc229418f8bba114a0c6c00b075e00040c683ac824f126427b8126831b002c1d7805f0ea6000427b818f027620dc45c81830ae606342f44183893213dc5f389fb030610420c7c3af00be331c3a980a10a1e21d42ee86f10c26166a0c6c7030e02196c30987431ba61c320bcc3f702f21d0c38683e108ed05e62228ab90e2905c620c86ef104a1774568832282db083c12a86bc829f1dbc3948c730ee1047e4a2870a81a705e43c540cf8dae0562064c96f0ee5002e1d7876b01921da402f87530002002c05a803f032e33246638d4f0dea1bbc37d88ad0982194430586090f36086c5b6400b875e033c06487690142000424c84f70bba143c00580d318cd002e1d780cf01921da4050850f00be1d4c00588ab18f9002e08f8d4f075e033c0648769014200042ee800b0152228208fc3af019e03243b480a100be337c2f540a18002126402f80a08193033c1d180c9023e13dc24c888707ba208a08fc76b01921c0437885df087a0e8c35083fd06aa178c0de83ff0196033c256811f029e032438186c30d221c043b5843d0746033c1d783b307ba134c31c876f0ee61ca429a8579036608ca0a7c0c90e061a4438083a3019e1dac1d785dd09fe053c1d983dd19a2134c31c80e108a5053e37885df087a0e8c35083fd06aa178c0de83ff019612b408fc2e103450326416876a804f009c06480ae8223143c47d812e819f1dac1d780cf023e1da408886fb0de22164304805f0ea600043b3821516d61c441f686bd04b60954394869d0e7d047e41680cf8e021bc408880cf0ed104461d785e30002017c66380b516e1033e1d787010de2178c21e876d1afe1dcc1588ccd0e7e1d4c05a85dd075e1c04378843d07ee178c14c87070d6223343b782b111d6033c39f87110ece130408841158e021bc42f1870304e609d46a58a4518d504461368002814302841dd4067875e003412e89450eea022c0888067033a18d40b48145031e1d0a088c25d128a0b12033c3af0dc218d439f876d00ce)))) (q (q (ReplayFast.packedGroup 6 0xcf41a18019004626bc1f783f101ae06dc232810080c314ac01a81a512ca2ea42d7877480a301c4030829105321f844de803501e21da40d481a501ba25945d480190eea0d9c028802301ee31b409583c300ca2e4c6a783dd020e178a07dc3a9136e0f2207bc03500e206944b28061137a0944401405180e21f8401a80f1034a25943ba80610522037400c8ba90532173428f84a110de26f400f80f7007a09446558051077e03ec40681150a2208f4107864881f70e0c08b40f7825e31b2030c03500e21f842e684a10a3e26f407881a9034a002401880610032008c0958ba906c60cb4232838881e306945e1403580e21f8401a80ed0b9629943f240ed937a310414b403581da00f40388aed01e2006407b81d10aaa267453e828f05261dd42e5821f006a25a42948429111a03ea07bc7e110d6148c15e87e70b96129c018880281db03b4078c36b06ba1492076c07115da00640768c93176a058442e83c307de10c2076c07100322aac3f085cb094e128424d899b018f04c4218407187020c54038828b051226f40168c410062002407b8abf018e1dd42e684a110de0a0445285250a560dac00c81cf048a04c4288821301d9031e4ce8525062a2292038c02d00e1023e3ee8d6280e3044c03889bd094e0a1c06383e705a22afc29482ed05e226bc1e183d90446023c2ea40c7870201c44de8287094e1dd406385290cea149a063c77500e226f414384a7022603c43b482ed018e0f0c01e80fb86621da422c87430902112c40a8ad0818f1dd413983dd07de0fc46a785eb0c4a1c0c38385df0cb61ac4295810f0a4605cc2b9882b056e031a038c381062a324c25084850bda1f9408980f10eea04c407d813707ce0b4403841379a9e0cfc312892302e503ee3f2805118da031407d80e30fa104c63ba83ef006e14441038a6d079d04be095807f07e20f4a095c3e707a5045e6568464822b0e546d54113843e26f401687c70aa2094463680fb02262afc08a81a504fe2b7208ac50d0a4a0dac15e41138a3e14341ae82bc81e302741698abf07021dd42058bc31a9a324c07884a105321f2c2f1819f0dde100441285eb1a9e0f9c58f83d481c7037416640c7887a0ea457487070d4a0ff41ff86b10b2611cc23880c701c60d441d841118eea022c07f847b0f5613c439941078dea1be434d86b115aa20aa077c7670ee2112c4c740df854a00ca067cae90e021c1437886d70f9e36f2022c3170ece011456840c9894e146400482948147028c3b940bd80421dd2053c7a70f421d1c3b889670e61028e067870480530abc11740258052009204bc387196211a2044c48b09210126243827b00920d5c31f839081070434392407b8a06064a03cc16f049101d601b8ab7086e353c1eb8065127101c6011846907ae2ec42c083c30d0a01d2029c7c10bd900de01b8446808b20744ca403780420fbc41780371125010601984d0806f008401b80410a0207bc24d81528083008401b840704b20ac402280410e410116158802104b200dc20380450a1e0d4a022c71f0083180c2ce403b8c26087201bc0210816008415883ef045617743b4892319461bc4225816d064500860018764803b0edc5cb400380160ebc00e80370076012c0108041094200040014041801600742878131007609b401b85cb075e01140208001022e1294251890b0a610106005803b003a012c0208768808b03d4005801d0a1e00ec02583af170e1d4c02f82a3022100ee0058037008a014c3b483af00be1d4c2508021022e00ec00e850f01ea0322029c0210eda002c0108037008a128407a85df0dea1a4400e850f0dde209457486fb0c121bdc36b846d1132014a01dc00b003a00dc02284a10a1e008407a8131075e13ac44b882700760fac3b485df00821bbc3d787ad0546269a022c021003a224a010c03709320082020c041073e177a020c6ef104a2ba43b34037803a04c41d7800b006e01041f5804b008a1da4000805f1096115c582875307aa225c09083250a1e2bdc0388db700ca04c41d786bb0cb605740998b2b04a60132038c0f5112e25bc3d74045803a002c020804b07d600dc02286f50dee1bec34886d70c121db4029c01d0262002c4498b05112e11b438887730e5214e40ff826712da16b4083857f00a60c041c88689056617da029c26703fe0e8c1d983b901120b62022c131003a00dc3e38b70808300dc09883af0016010402283f304da000c0008aaf075e017c3a98001003a014c3998cb704b62d440e984490cda06542958825017a17a2029c2a106960ca2001c0030ecd0096012824a80071da400583f3026209b42eb801d08960de4001870115a1000e10f83af0de21a842f1819b0532029c001823f00ea028c48040459a2a01143b4876718061a32022c037003a0ebc02f8753008a03d42878b86808b0ebc02f8753042a00040208037003a177402285731aea19643378b5100a626d438587f30e59014e27e8bf90839011610a85e9170e1c0c29c865b0e3625043c54041803a1dca01bc01d0ee604c401084f7075e177400e8097006e03042e640378ece002c09880210d8e0ebc2ee801d012e26d41d080370ed2017c05087530a1e17a43818701042a196c378861f04960d041548497092a27d201bc3a1001604c401086c71a2a13dc22588870bd5008600e8773075e1774098801d012e) (q (ReplayFast.packedGroup 6 0x9c015802908161da2015c52b01ea126427b82628053009c00b8123054a002428787751722112c3b38017004e0a9400c808107f21afc01940278032005c040821f0ed6009c3b4809d048217342ec89e709b6128c03f8450804f0fdc00b81230eea00640408009087a009c2f582430e0203d432540278ece0ea407940198d3a005c27e89e70031007e1f387fe803313f400b804f001217441f78d4f0032036400f80288033005c02780190eea13f42e883ef1a9e0f743cd8027005602ec6a78017041e28bc32d869b0492058c5f384f910020c5c04e89950ed100ae3a18b4f0e29009e00c801709fa17441f78d4f009e00242c78499001a1e6c2f587030cb6043c0b9820f0492058c5f389fd121e03a42b8401f802e013c00c877500121da407a85df004e058c37c86b10dea1a6c6a784fd041e00ac1d4861f090a139418b801f079900ae0048017009e00643ba80f50bbe1be43588d4f09fa0674415402780121dd407a85df0df21ac437a8d4f0f36009c014c4810e8e1d0c0c3870c804f196c5a3801f803e32e43c4401f841e1a6c07a876901a6007c38a882b010e103200fc69b07521cec30f84890e3d00660048039002e1efc20f804f09fa0f2c2e883dd08b61da400487a50e8e1e843c48719041e122403589d501f5005e3b280030eea022c004850f0246017c3b483a304e617a43818017087a006200bc76500061dd40458123017e1dcc35d80170012171c09380a9064d005e27e8765000602fc3b5805f00061dd404581230012143c2f487070d621da41d18273087a23ac00f801715921c32009c021017d002600980bf000600243b2402385fa1f22009c013001202f2009c0230012004c091808b0bca059414c85eb00be09cc38486090ee61da42d282d503fe1c9411480168047004c2f2800900be1da421e81230e8e0954107844f089a022c1b282c705321f9c1a780230bd21c0c38486510c12288404640238586022c004805f0ae602ac25085cd05062ed200fc05f014a1da413980198e7e005e10782550bd60e4c05888e30e061c0408e86510d420ffc1fe802b01ce0ba42fc8637004e00a4057401380261fa42aa80190b9a155406a854f0fd2022c01a8517052607c4011802d003e0e1c1c28016805b14543f28009005a1682011c00900be1da401a85150fca153c6688045004500d610680090246022c02f83c70fca004c3f4800902ca155406a805100322f7c01a40518252253c1494035801205942a78123011600c621f85050ba20fb4138402d864a008e19c84408033172c064401787aa0f6c1f688a88027004c3f4855501aa1d7a009c00900be06ac1a44009802e00d42b98071005a004c00c87e50bda324c00480311882128428d828f0046107c5d48aab0261008e14c89d50046109c0bd40238fce10c200cc01300e226f41468aed002626f414684a70032149c19e807700460e042184023802626f414684a70032149c176821f07de0f0c01e80511689006600989bd051a00d42b980710a562bb42aa8c670ee9004e01a80710026145c3e58292802701c401a80b7137a00b4009805300320f0c1c083ef07e2008a00cc30700c20062011c3dd00ee1da400b8d4f094e06dc4de821f006a15cc03883bd086203143f6833d19660d1c18b80230206179c38187070d361ac44ca84730f11014e0168071006a02dc03b8769002626f410f820d094e0b7400b803d168a01441c08d4f00a601f40d2851d00320d3c18383470fda0c5c2b983a90eea179c3818701172215f434d861f0d4206f461b83cd07fe123403680cb0fad01f62538811052501de07887d880a7005c4de821f0e860e0422c877480a326f410f8017006a15cc20f83e908c61da422580510c9a20942f34051883e0fc410f80510b4a0954417804f00a501463b4841f017e0fc410f820d167201441af882f00a718e42884051817e0a94027877302861bfc067401381b601c401a80130a3a2bb2009c01700e200d405b84a700260fc40db83ef0a4e03c44de8cb308ca0ef406b834702022012009c071006a02dc253852701e232cc009801700a625945d480d700a2008e2328101178e008c2cb88cc80a326f410f801700fa065c2ea4017806a01c4016801700a2002405b405187ce26bc009801506160bac0ea83d907aa105c5d48077070e11a200bc051005a00d40388017003204ac04a8097016f1f944788c92812f00b40288017003204ac01a8573137a129c183833d043e0d1c11c87ed1966104c5a2896517520c5c192802300ee203421b80970bce1304381888f0d86098442d8118812b00c44de84a7067a340a030c5cb0fca0bb464b401780e20f9c02880610582069400b80b714ba172c3f28c970fb2070c178843107b2025419940b780e20f9c028806105820aec0d28017005a0a144de886f01da07140634061834a0a3c14985cb0fca325c3ec82f1087501461f3803500e2144c1b585170a2a1f2c2e687c719260a4c57680190aaa267453e877500a20d1c1e18325007a1164288405187ce0bac01983d50806031201ac0710fc200d40d281a900a2172c10f87e500c20f9c06e852b06d600644d7830b05d60f641ea81d501fa259417c8775027e13042ef80b702321bd4130888f090e30e206ec5210f8a0cf44d7801880c300d4028828d0fca172c03880f10352069403085210f8a) (ReplayFast.packedGroup 6 0x1d4c05f82a108161da4014872d01861e2a014c2a108962b445bf87090a7218240494027800a1d4c12d8083010226d200bc0bf0bba00dc2884011800a1d4c05f83eb042a1af437880051a91002e0028753001600444da400b800a1d4c0058011810200fa005c08b000a1d4c10a83e70d7a1bc43fe8d5f01161dd400282cf0ea500261f7882e800f0f9c41989e7151609ac28081f3005d00160028011001600a2002c01100be1da400380a5002e12b400280090f021dfc01385dd0116048c05f850f0f061d043bd85950055009e00480170eea0044002878100be001c2c1836117050046014801100f6001c01380f88053002400b84ad000a0e2a013c011002e12b4002800907de20bc1c54011802e12b40028011083e2332008c0070ece005c01484ad0012009c082877309da00b43b4850f075e001446c8007075200d43ba8d4f0022087c13e86970ed606c41f8805880230ea427685df0dea1bdc37786bb0d86187c36b86cd03ae19dc4098b6703f225dc1078b35040a0124008874c806b005c2568009004e04143b483a900521dcc276802d0a1e001446c8273024600d43d28747041e187c35186150d521b2c36a86590d82075c18e820303fa2acc4bb8a1f033100d60918017095a002401381050ed20ea43b9802d0a1e00a41d7877100561cfa016c773002e002421740278012143c0148005002e2364256800701fe00d401681a70072048c3b4820b0ab60ea41078601004e1ce201ac32f017d00b6002801701fe002428782470ee600a400b802d0cd21dd2016c009002e00a400381af0e5a1cdc1d7803902461da439283a90057083c0f34023811602f200bc0070012005c3ba80bf011600e40918023078e005c3ba81231939008e00380050012005c05f8775011630bc38486090e061b0c32d80390ee62754287849f041e0954011878d0f161e240df80790212101c38a89ad00d2042c15689cf08e9008e0118029800a1dba011c009002e1dd401c8769000a001c05f808b185e1c041d4849f041e097a00bc0170e061c0432d86f1004600840148923001203d400380050e9624c412c874702e6101c39285a5193a1fc2014c0170e06008c010800901ea072c0028007001a05f4015850f0a6a00a407c402b8012008c07a80210396001c12c80f880530fbc361865b000a135c237876e804721e400bc003000a001c004859d0bd231e42f58c1904b2353a00ac7ad03961c7a003c0050012001c00b808b0eea03d400a8c1918cd00560038015000a223c00a8009002e00140158cff005a096c3d985850b0e022c003877500520f9c07a8c010c96196433787010d7a2f2c0fd85eb043210dc4068065049e1b3c25984b103020b6406680e5004500b600a8009002e00140158cff0052001c045877501ea05ac325825b0cb21c0412788f30bd500ae00b808b0eea0024003833480530024003801701161dd40018005002a30042c187810efe1cac3be84ef1a76239200bc007002a001400b83e70fbd005e00a8007000a002400b80bf06e6000c6794017802a0014004877300521dd400187810efe005c39540298ee600242878015000e048c6628015000a0024091805f0ed20e8c00385dd02221dcc014850f18021dbc06885d505321f9c129834f00561c942ad81af0e9100ae10786010c2a172439b87330c0a1b1436686550d5214b405c822f12ee27241728042805300541f583ed0055005600380150f7e00a40168009020a1da4004850f0eea03d4002808e805b00b40028007002a00243df877501ea0f9c407864118cd00b60038009002a1efc3ba820f01ea09541588aa3007a0c3c00f402987ce20bc01940158eca002e00180bf02c9001e0038005001200a400580bf07d6000c1d387810efe308439587830b0614d467488e4801700a400a80070056022c3ba800b0ec900ae02f8769000a00242878535017a048c39f876f041e00ac3c187b90e720e8c54b402b8e7e083c3b283a303ca078c0568035091e1cda014c007028a02f200bc915120a2c2200ac017002a00a43ba83670059005e1f683a70095005600b8015005600b602b83ed000e00b4002808b0ee6002402f87690ede00d62f986830e7d00b604587730012143c02b863900be001439b873504521c94247820f0c3a1b440d6852b03d1005e00b802b8eea00a600180070ec9005e1f68639000e302c00b849d0a6d005e091805f04f210b2003c3e7002e001c24e830b078600f401581cb080e19f427f83cb080e072c014877480570f9c00b830b078626bc24e87c7168900a600284590121005e605801719560f9c1e187e519b2279a00cc0370e7d005e1f38787000b001429580190932005c11b832a80330064002852b001203d42f287748033001400b8009003203d45e68774804f14b439b4019800a14ac0138017093213dc19584c5061a07343f380e2800b001400b80270032050a002c0170032009c002831305cd0016004850f0032225c00286b90da605643b94005800a1da40048039004e1dd4287801900521b4c37884190ee500a644b81590ee21d3c1a287ae800b00242878005004e006444b80a7087a028c2f3400580521da40048017054a02fc1f78027003200ac5248271000a03bc3b9402b8052002400b82a5004e006406f802b09d60542015c6e9002d00a62058016804f005c00481230eea))) (q (q (ReplayFast.packedGroup 6 0x2dec32d824902c6194400387530536003400080090bd6052c38480130c122b5a003c015001e09540028753053600340bf800100162dec004844310b209a438187010e1201bc03688e30ca21994309860902c62b1c13b877505aa046c0fa8013002e00443b483a9004e1a6c003401790b21c24304825505362b1c381869b04d201b4037801717fa0e8400340138a0200143a9826f031604cc4a14011800600140ab8038800f24a400d4001803e008c0038011099a00043b4800b000a2dec00180090ea600843ba83370026143c2958773099a1d941d181e103d20a6c66d8a670da5008e00884cd0006002c018801f9516002400580050ea6001c00884cd0002011c3b440118ede0034005873f000a1d4c00a80070ade36d43b24007803e133400380050ea6007c266800b000600542d2809100220a6c2838772803f1dbc121800f001600145bd875305360954011822f007a007a011c0050ea6193441287d30461007e1f3800b000a0c6c09583c312920c4200bcdd90eed003e005873e800700143a9800b001200fc004808b0eea000c00287530016003c3a086130cde1c0431e85eb1a9e0fb40b6400f801e013c002808b0eea08ec01a400f800a022c3ba800b002a008c006807b16f61e6c01a83e70ffa01d45b6400d8012002c0028c1e8017002c0458775001e0082005c00b10fa005c00f800f000200343b980050ea604f40a7401f8a02005c0078001027a00346008769001200143a985c506d9003e005800900b60c3c007400b802e002c1358033106600da00cc0091a9d002e00f8019001600246a780290bd5006600f87750006003400b8015000a1d4c287853502ea00ac00c883304a6085447087fd02d62dac3854019802e0062015c0170edd007e0028753042a26d40068039002e022c287800911c2119c0b3400d803e0034388825d0059003600f800d0056005c017817d025900b600b801f005600043b48711007600bc00287530746005404582150012019c3b780410ce200b423f831f0e71010632d861f090e0b8a01dc02b0ec900be3ba802f0006062201bc015000206e43b440198012353c00c402b849a00aa019c45b002900ae019802a806b002400283050ea500ce00f883304d6002c019402b800a1d4c3ba8009003e0c12014c775002a00143a987090c121ca452d8710803326d404c8018803f001400a8017003e072c24d80730b8602843b4843d180d007e0028753002e005400f82350ed210f4187813b027a0db200fc01f000a1d4c0048dc7000a005c00f8009011602ca00fc01701c2002c2824017805223bc00b8029005600dc27e808b0a1e072400f8034806f15cc045850f0942108c5f6402b8052005c015814509ee126406085b68057005c045802b0ee5007e1f38867003e01741928d96805700a4477802b002e022c00a8009006e00e434e889701a226d414c87110e52169c11240378052005c045800d0056005426980050ea6128401b826b09fa07ac2e681d915ee17a40b183250e061c1c32d86b1172a01941ed84370c7500de0158035805204843b48479002900ae0148265106606d400f402980521d9a00bc0290ece00ac27b84fd002e00143ba88ef136a00d45b880050ea61bd4377865b104a17a411881210a1d00d600280150ed210f41bc402b8d3a03844da802a80671dd400a89b5001200143a98191023e186c41f402f8eea000c0048005030900ae3ba8003002a00143a989e7128a1c4a014c029017a022c3b983c5005200240158bfd002a110c1fa8b050c761ad43048711005b2f3c394402b878a00a40048cd100561da400a844301d6040c43f83d1005200241e28cd104da00ac3b48015088617ac34687650e0601943488d55013500ae01480b500561dcc00a8443078a17ac38086f1005a1dd400185df029a0f92016cba3007100ae01480b50012005422183c50bd600ac381869b0bb500ae38386b10e021994381869b0cb60f14014800917fa0fdc00a8443000a1d4c09280030742289c0318a5714a61dd41b6806d011200e4242871b09ee0d6a014c00904ca0f1407c402787c61c4200bc0550ee90056004876a802700240028134802300143a982150cda1ff441280011179002e045877500061d940058009802600141f78015054a00242e885d504a6005c13680110032196c38185eb086e0b2c0dd4019800a1d4c10a8a37009a288c3064017817e00541528018802b00540138029017e00143a983ef002e2dec203879b00561af4309873e802f0054013802907de005c557804f04a600cc015c0bf000a331c2ee87530e861c542318613126e0214489402987de02fc2ee8b0509ae0102013c0bf0bba0fbc00a802709ae2c144664027802a0fbc05f80050ea600a400b8aaf009e2dec12980268053005405f80050ea6101c5bd879b004f102c3b48ad10e061c0432d86130fe61c3200ac0050ea6043439f8029004e1ca43b981cb078a00143a980bf054212b44da8215150e19c4336865b104a28dc6e989f115a213dc24c80150ed2057c131402980520fbc0028753017e1dcc015872d0e4a184c0b6402b800a1d4c05f803b0e7d00a601381cb136a00a400887908053009c0e589b5005200443964029800a1d4c2108215004e072c4da80bf05422a1c4f5866d0ffa1e3441284f7093217a4110850e804f1dcc0138033000a) (ReplayFast.packedGroup 2 0x110c50688590e021c2430481090022005c1d789f30756122c4ed4011801e09540028753002a000c14d88590e12182445981030ca2001c4a181410cb62acc0058b7b04922b1c3b98109139e110c0268065045e00f4006826f013e0f7415a40078eda00442f580070e0500460008018800f003c12a800b000a)) (q (ReplayFast.packedGroup 1 0x17a40ca86610ae6143c15384a1003a14a2003c0010ece003c0038255000a1d4c14d8651128604e432d800b16f608bc0128249002a00340bf80010012) (ReplayFast.packedGroup 0 0xf000a1d4c14d800100162dec0018009000e199c3818277185e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821195 : (runProg 6 (evenMask 217) (s1821195,get4 s1821195 0) p1821195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u96 := (R u32 Z1587 32)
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
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have u31 := (R u63 (R u32 (R u27 Z1541 27) 32) 63)
  have good : Claims4 f s1821195 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1193,(R u110 Z2304 110),Z3331⟩,⟨(R (R Z526 u67 67) u91 91),Z1457,(R u110 Z2474 110),Z3661⟩,⟨Z735,Z1710,(R u124 Z2688 124),Z3882⟩,⟨Z952,(R u71 Z2000 71),(R u63 Z2815 63),Z4118⟩⟩,⟨⟨(R u71 Z313 71),(R u121 Z1251 121),(R u110 Z2368 110),Z3390⟩,⟨Z577,(R u32 Z1485 32),(R u121 Z2525 121),Z3733⟩,⟨(R u65 Z821 65),Z1783,(R Z2747 u125 125),Z4028⟩,⟨Z1035,(R u57 Z2067 57),(R Z2857 u127 127),Z4140⟩⟩,⟨⟨Z425,(R Z1318 u122 122),Z2387,Z3498⟩,⟨(R Z627 u69 69),Z1516,Z2583,Z3786⟩,⟨Z863,Z1889,Z2768,Z4052⟩,⟨(R u70 Z1089 70),(R u110 Z2161 110),(R Z2911 u128 128),(R u70 Z1089 70)⟩⟩,⟨⟨(R Z472 u66 66),(R u32 Z1386 32),Z2419,Z3579⟩,⟨(R u7 Z688 7),(R u1 Z1647 1),(R Z2641 u123 123),Z3839⟩,⟨(R Z897 u66 66),(R u70 Z1944 70),Z2794,Z4086⟩,⟨(R u71 Z1142 71),Z2227,(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1213 u72 72) u96 96),(R (R Z2328 u105 105) u125 125),Z3339⟩,⟨Z540,Z1466,(R u57 Z2493 57),Z3690⟩,⟨(R u32 Z755 32),Z1725,Z2704,Z3886⟩,⟨Z998,Z2005,(R u63 Z2823 63),Z4124⟩⟩,⟨⟨(R u1 Z376 1),(R Z1263 u91 91),(R u110 Z2374 110),Z3420⟩,⟨Z590,Z1490,(R u121 Z2532 121),Z3757⟩,⟨(R u65 Z830 65),(R (R Z1794 u67 67) u100 100),(R Z2752 u125 125),(R (R Z4036 u36 36) u100 100)⟩,⟨Z1045,(R u57 Z2076 57),(R Z2880 u64 64),Z4145⟩⟩,⟨⟨Z440,(R (R (R u27 Z1344 27) u31 31) u59 59),(R u63 Z2392 63),Z3519⟩,⟨(R u6 Z638 6),(R Z1528 u96 96),(R Z2592 u122 122),Z3803⟩,⟨Z875,(R Z1900 u69 69),Z2781,Z4056⟩,⟨(R u70 Z1097 70),(R Z2193 u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z1097 70)⟩⟩,⟨⟨(R u27 Z480 27),Z1415,(R Z2432 u127 127),Z3596⟩,⟨(R u7 Z701 7),(R u1 Z1659 1),(R Z2646 u123 123),Z3861⟩,⟨Z905,(R u70 Z1950 70),Z2801,(R (R Z4104 u36 36) u100 100)⟩,⟨(R u71 Z1150 71),Z2253,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z1223 57),(R u110 Z2359 110),Z3373⟩,⟨Z559,(R Z1477 u125 125),(R u57 Z2502 57),Z3710⟩,⟨Z778,(R (R Z1742 u66 66) u100 100),Z2723,(R (R Z4020 u36 36) u100 100)⟩,⟨Z1002,(R (R Z2033 u8 8) u36 36),Z2836,Z4128⟩⟩,⟨⟨(R u65 Z399 65),(R Z1293 u58 58),(R u110 Z2379 110),Z3439⟩,⟨(R Z602 u5 5),(R u32 Z1494 32),(R Z2562 u58 58),Z3762⟩,⟨Z840,Z1852,Z2757,Z4040⟩,⟨(R Z1056 u69 69),Z2121,Z2889,Z4151⟩⟩,⟨⟨Z451,(R (R (R u27 Z1348 27) u31 31) u59 59),(R u63 Z2399 63),Z3566⟩,⟨(R u70 Z664 70),(R (R (R Z1583 u91 91) u96 96) u127 127),Z2607,Z3826⟩,⟨Z882,(R u6 Z1909 6),Z2785,Z4061⟩,⟨(R u70 Z1103 70),Z2203,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R u70 Z1103 70)⟩⟩,⟨⟨(R Z496 u3 3),(R (R Z1422 u91 91) u96 96),(R (R Z2456 u46 46) u64 64),Z3616⟩,⟨(R u71 Z720 71),(R u65 Z1679 65),Z2654,Z3874⟩,⟨(R Z921 u3 3),(R u7 Z1973 7),Z2805,(R (R Z4108 u36 36) u100 100)⟩,⟨(R u71 Z1156 71),(R u124 Z2265 124),Z3317,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 (R u27 Z1232 27) 57),(R u110 Z2363 110),Z3384⟩,⟨Z569,Z1481,(R u121 Z2516 121),Z3718⟩,⟨(R u1 Z798 1),Z1757,Z2733,Z4024⟩,⟨(R Z1025 u5 5),Z2051,Z2845,Z4134⟩⟩,⟨⟨(R u65 Z411 65),Z1307,Z2383,Z3446⟩,⟨Z618,Z1500,Z2570,Z3776⟩,⟨Z854,Z1879,Z2764,Z4044⟩,⟨(R u6 Z1073 6),(R (R Z2142 u46 46) u58 58),(R Z2906 u128 128),Z4158⟩⟩,⟨⟨Z463,(R u27 Z1378 27),Z2410,Z3574⟩,⟨(R u70 Z676 70),(R (R u32 (R Z1612 u31 31) 32) u64 64),Z2623,Z3830⟩,⟨(R Z892 u66 66),(R u6 Z1921 6),Z2790,Z4082⟩,⟨(R u7 Z1122 7),(R (R Z2220 u105 105) u123 123),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R u7 Z1122 7)⟩⟩,⟨⟨Z513,(R (R Z1451 u31 31) u61 61),(R (R Z2461 u46 46) u64 64),Z3632⟩,⟨(R u71 Z727 71),Z1693,Z2677,Z3878⟩,⟨(R (R Z945 u67 67) u91 91),(R u71 Z1991 71),(R u63 Z2811 63),Z4114⟩,⟨(R u32 Z1172 32),Z2289,Z3321,(R u32 Z1172 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1196,(R u110 Z2306 110),Z3333⟩,⟨Z527,Z1459,(R Z2486 u128 128),Z3663⟩,⟨Z739,(R (R Z1715 u2 2) u36 36),(R u124 Z2691 124),Z3883⟩,⟨Z979,(R u71 Z2002 71),(R u63 Z2817 63),Z4119⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u121 Z1252 121),(R u110 Z2369 110),Z3412⟩,⟨Z578,Z1486,(R u121 Z2528 121),Z3735⟩,⟨(R u65 Z824 65),Z1784,(R Z2748 u125 125),Z4030⟩,⟨Z1037,(R u57 Z2070 57),(R Z2858 u127 127),Z4141⟩⟩,⟨⟨Z431,(R Z1319 u122 122),(R u63 Z2388 63),Z3500⟩,⟨(R Z628 u69 69),Z1517,(R Z2588 u122 122),Z3787⟩,⟨(R Z866 u2 2),Z1890,Z2770,Z4053⟩,⟨(R u70 Z1091 70),(R (R Z2167 u105 105) u122 122),(R u57 Z2926 57),(R u70 Z1091 70)⟩⟩,⟨⟨(R Z473 u66 66),(R u32 Z1387 32),Z2421,Z3589⟩,⟨(R u7 Z691 7),(R u1 Z1650 1),(R Z2642 u123 123),Z3840⟩,⟨Z898,(R u110 (R u70 Z1946 70) 110),Z2796,Z4088⟩,⟨(R u71 Z1144 71),Z2230,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R Z1214 u72 72) u96 96),(R u110 Z2356 110),Z3341⟩,⟨Z550,Z1468,(R u57 Z2496 57),Z3696⟩,⟨(R u32 Z758 32),Z1727,Z2713,Z4015⟩,⟨Z999,Z2011,(R u63 Z2824 63),Z4125⟩⟩,⟨⟨(R u1 Z379 1),Z1269,(R u110 Z2376 110),Z3424⟩,⟨Z596,Z1491,Z2537,Z3758⟩,⟨(R u65 Z832 65),(R (R Z1795 u67 67) u100 100),Z2753,Z4037⟩,⟨Z1048,(R u57 Z2078 57),(R Z2881 u64 64),Z4147⟩⟩,⟨⟨(R Z442 u2 2),(R (R (R u27 Z1345 27) u31 31) u59 59),(R u63 Z2394 63),Z3522⟩,⟨(R u6 Z641 6),(R Z1531 u96 96),(R Z2593 u122 122),Z3805⟩,⟨Z876,(R Z1901 u69 69),Z2782,Z4057⟩,⟨(R u70 Z1099 70),(R Z2194 u59 59),(R u121 Z2943 121),(R u70 Z1099 70)⟩⟩,⟨⟨(R u27 Z484 27),(R u124 Z1416 124),(R Z2433 u127 127),Z3613⟩,⟨(R u7 Z704 7),(R u65 Z1670 65),Z2647,Z3866⟩,⟨(R u27 Z907 27),(R u110 (R u70 Z1951 70) 110),Z2802,(R (R Z4105 u36 36) u100 100)⟩,⟨(R u71 Z1152 71),(R u124 Z2255 124),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z1225 57),(R u110 Z2360 110),Z3375⟩,⟨Z562,(R Z1478 u125 125),(R u57 Z2503 57),Z3712⟩,⟨(R (R Z786 u72 72) u96 96),(R Z1744 u66 66),Z2727,Z4021⟩,⟨Z1003,(R (R Z2034 u8 8) u36 36),Z2838,Z4130⟩⟩,⟨⟨(R u65 Z402 65),(R Z1294 u58 58),(R u110 Z2380 110),Z3441⟩,⟨Z610,(R u32 Z1496 32),(R Z2563 u58 58),Z3763⟩,⟨Z845,Z1860,Z2758,Z4041⟩,⟨(R u6 Z1060 6),(R (R Z2138 u46 46) u58 58),Z2891,Z4153⟩⟩,⟨⟨Z453,Z1375,(R u63 Z2401 63),Z3569⟩,⟨(R u70 Z667 70),(R (R (R Z1585 u91 91) u96 96) u127 127),(R Z2615 u59 59),Z3827⟩,⟨Z884,(R u6 Z1912 6),Z2786,(R (R Z4078 u36 36) u100 100)⟩,⟨Z1105,Z2214,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z1105⟩⟩,⟨⟨Z501,Z1428,(R (R Z2458 u46 46) u64 64),Z3617⟩,⟨(R u71 Z721 71),(R u65 Z1682 65),Z2660,Z3875⟩,⟨Z928,(R u7 Z1977 7),Z2806,(R (R Z4109 u36 36) u100 100)⟩,⟨Z1158,(R u124 Z2268 124),Z3318,Z1158⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z1234 57),(R u110 Z2365 110),Z3385⟩,⟨Z574,(R u32 Z1482 32),(R u121 Z2519 121),Z3719⟩,⟨(R u1 Z804 1),Z1760,Z2739,Z4025⟩,⟨(R Z1027 u5 5),(R (R Z2059 u72 72) u100 100),(R Z2853 u127 127),Z4135⟩⟩,⟨⟨(R Z417 u105 105),Z1309,Z2384,Z3469⟩,⟨Z619,Z1512,Z2571,Z3778⟩,⟨Z856,Z1880,Z2765,Z4046⟩,⟨(R u6 Z1074 6),(R (R Z2143 u46 46) u58 58),(R Z2907 u128 128),Z4160⟩⟩,⟨⟨Z466,(R u32 (R u27 Z1380 27) 32),Z2412,Z3575⟩,⟨(R u110 (R u70 Z677 70) 110),(R (R u32 Z1613 32) u64 64),Z2626,Z3833⟩,⟨(R Z894 u66 66),(R u70 Z1938 70),Z2791,Z4083⟩,⟨(R u7 Z1126 7),(R (R Z2222 u105 105) u123 123),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R u7 Z1126 7)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R Z1453 u61 61),(R u110 Z2465 110),Z3641⟩,⟨(R u71 Z729 71),Z1698,(R u124 Z2678 124),Z3879⟩,⟨(R (R Z948 u67 67) u91 91),(R u71 Z1993 71),Z2812,Z4115⟩,⟨(R u32 Z1174 32),Z2294,Z3323,(R u32 Z1174 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1202,(R u110 Z2311 110),Z3335⟩,⟨Z528,Z1460,Z2488,Z3665⟩,⟨(R u32 Z749 32),(R (R Z1716 u2 2) u36 36),(R Z2696 u100 100),Z3884⟩,⟨Z988,(R u71 Z2003 71),(R u63 Z2820 63),Z4121⟩⟩,⟨⟨(R u1 Z370 1),(R u121 Z1260 121),(R u110 Z2371 110),Z3415⟩,⟨Z579,Z1487,(R u121 Z2529 121),Z3739⟩,⟨(R u65 Z826 65),Z1786,(R Z2750 u125 125),Z4032⟩,⟨Z1039,(R u57 Z2072 57),Z2859,Z4142⟩⟩,⟨⟨Z434,(R Z1320 u122 122),Z2389,Z3505⟩,⟨Z633,Z1525,(R Z2589 u122 122),Z3789⟩,⟨(R Z868 u2 2),Z1892,Z2771,Z4054⟩,⟨(R u70 Z1093 70),Z2170,(R u57 Z2927 57),(R u70 Z1093 70)⟩⟩,⟨⟨Z474,Z1389,(R Z2429 u127 127),Z3591⟩,⟨(R u7 Z695 7),(R u1 Z1653 1),(R Z2644 u123 123),Z3841⟩,⟨(R u27 Z900 27),(R u70 Z1947 70),Z2797,(R (R Z4102 u36 36) u100 100)⟩,⟨(R u71 Z1146 71),Z2236,(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z1216,(R u110 Z2357 110),Z3352⟩,⟨Z553,Z1471,(R u57 Z2497 57),Z3707⟩,⟨(R Z761 u8 8),Z1736,(R Z2721 u61 61),Z4016⟩,⟨Z1000,Z2019,Z2833,Z4126⟩⟩,⟨⟨(R u1 Z383 1),(R Z1291 u58 58),(R u110 Z2377 110),Z3425⟩,⟨Z599,(R u32 Z1492 32),Z2541,Z3759⟩,⟨(R u65 Z835 65),(R (R Z1796 u67 67) u100 100),Z2754,Z4038⟩,⟨(R Z1051 u69 69),(R u57 Z2083 57),(R Z2885 u64 64),Z4148⟩⟩,⟨⟨(R Z443 u2 2),(R (R u27 Z1346 27) u59 59),(R u63 Z2396 63),Z3563⟩,⟨(R u6 Z647 6),(R Z1533 u96 96),Z2594,Z3806⟩,⟨Z878,(R Z1902 u69 69),Z2783,Z4058⟩,⟨(R u70 Z1100 70),(R Z2196 u59 59),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u70 Z1100 70)⟩⟩,⟨⟨(R u27 Z490 27),(R u124 Z1417 124),Z2435,Z3614⟩,⟨(R u71 Z714 71),(R u65 Z1673 65),Z2648,Z3868⟩,⟨(R u27 Z913 27),(R u7 Z1965 7),Z2803,(R (R Z4106 u36 36) u100 100)⟩,⟨(R u71 Z1153 71),(R u124 Z2259 124),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 (R u27 Z1229 27) 57),(R u110 Z2361 110),Z3380⟩,⟨Z563,(R Z1479 u125 125),(R u57 Z2505 57),Z3713⟩,⟨(R (R Z789 u72 72) u96 96),(R (R Z1745 u66 66) u100 100),Z2729,Z4022⟩,⟨Z1004,Z2040,Z2839,Z4132⟩⟩,⟨⟨(R u65 Z405 65),Z1297,(R u110 Z2381 110),Z3443⟩,⟨Z612,(R u32 Z1497 32),(R Z2565 u58 58),Z3764⟩,⟨Z847,(R Z1874 u5 5),Z2759,Z4042⟩,⟨(R u6 Z1063 6),(R (R Z2140 u46 46) u58 58),Z2897,Z4154⟩⟩,⟨⟨Z457,(R u32 (R u27 Z1376 27) 32),Z2404,Z3570⟩,⟨(R u110 (R u70 Z668 70) 110),(R (R u32 (R Z1609 u31 31) 32) u64 64),(R Z2616 u59 59),Z3828⟩,⟨Z886,(R u6 Z1915 6),Z2787,Z4079⟩,⟨(R u7 Z1113 7),(R (R Z2217 u105 105) u123 123),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u7 Z1113 7)⟩⟩,⟨⟨Z504,Z1434,(R (R Z2459 u46 46) u64 64),Z3619⟩,⟨(R u71 Z723 71),(R u65 Z1685 65),Z2674,Z3876⟩,⟨Z931,(R u7 Z1978 7),Z2807,(R (R Z4111 u36 36) u100 100)⟩,⟨Z1163,(R Z2271 u100 100),Z3319,Z1163⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z1235 57),(R u110 Z2366 110),Z3386⟩,⟨Z575,(R u32 Z1483 32),(R u121 Z2522 121),Z3722⟩,⟨(R u1 Z808 1),Z1763,Z2742,Z4026⟩,⟨Z1032,(R (R Z2060 u72 72) u100 100),(R Z2854 u127 127),Z4136⟩⟩,⟨⟨Z421,Z1312,(R u63 Z2385 63),Z3488⟩,⟨Z622,Z1513,Z2573,Z3780⟩,⟨Z858,Z1884,Z2766,Z4049⟩,⟨(R u6 Z1077 6),(R u110 Z2154 110),(R Z2909 u128 128),Z4163⟩⟩,⟨⟨(R Z468 u66 66),(R u32 (R u27 Z1381 27) 32),Z2413,Z3577⟩,⟨(R u110 (R u70 Z679 70) 110),Z1640,Z2630,Z3835⟩,⟨(R Z895 u66 66),(R u110 (R u70 Z1940 70) 110),Z2792,Z4084⟩,⟨(R u7 Z1129 7),Z2223,Z3158,(R u7 Z1129 7)⟩⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z1455,Z2466,Z3642⟩,⟨(R u71 Z730 71),Z1699,(R u124 Z2682 124),Z3880⟩,⟨(R (R Z950 u67 67) u91 91),(R u71 Z1994 71),Z2813,Z4116⟩,⟨(R u32 Z1178 32),(R (R Z2297 u46 46) u61 61),Z3327,(R u32 Z1178 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z1210 u72 72) u96 96),Z2317,Z3337⟩,⟨Z531,Z1465,(R u57 Z2490 57),Z3689⟩,⟨(R u32 Z751 32),Z1724,Z2700,Z3885⟩,⟨Z993,(R u71 Z2004 71),(R u63 Z2821 63),Z4123⟩⟩,⟨⟨(R u1 Z373 1),(R u121 Z1261 121),(R u110 Z2372 110),Z3417⟩,⟨Z580,Z1488,(R u121 Z2531 121),Z3756⟩,⟨(R u65 Z828 65),Z1789,(R Z2751 u125 125),Z4034⟩,⟨Z1041,(R u57 Z2074 57),Z2878,Z4143⟩⟩,⟨⟨Z437,(R Z1321 u122 122),(R u63 Z2390 63),Z3517⟩,⟨(R u6 Z635 6),Z1526,(R Z2591 u122 122),Z3801⟩,⟨Z873,Z1895,Z2780,Z4055⟩,⟨(R u70 Z1095 70),(R Z2191 u59 59),(R u57 Z2928 57),(R u70 Z1095 70)⟩⟩,⟨⟨(R u27 Z477 27),(R u32 Z1392 32),(R Z2431 u127 127),Z3593⟩,⟨(R u7 Z697 7),(R u1 Z1656 1),(R Z2645 u123 123),Z3854⟩,⟨Z902,(R u110 (R u70 Z1949 70) 110),Z2800,(R (R Z4103 u36 36) u100 100)⟩,⟨(R u71 Z1148 71),(R u124 Z2252 124),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u57 (R u27 Z1220 27) 57),(R u110 Z2358 110),Z3372⟩,⟨Z556,(R Z1476 u125 125),(R u57 Z2499 57),Z3708⟩,⟨Z772,(R (R Z1741 u66 66) u100 100),(R Z2722 u61 61),Z4018⟩,⟨Z1001,Z2025,Z2835,Z4127⟩⟩,⟨⟨(R u65 Z396 65),(R Z1292 u58 58),(R u110 Z2378 110),Z3434⟩,⟨(R Z601 u5 5),(R u32 Z1493 32),Z2547,Z3760⟩,⟨(R u65 Z837 65),(R (R Z1797 u67 67) u100 100),Z2755,Z4039⟩,⟨(R Z1053 u69 69),Z2117,Z2886,Z4149⟩⟩,⟨⟨Z450,(R (R (R u27 Z1347 27) u31 31) u59 59),(R u63 Z2398 63),Z3564⟩,⟨(R u6 Z650 6),(R (R (R Z1582 u91 91) u96 96) u127 127),Z2600,Z3823⟩,⟨Z880,Z1905,Z2784,Z4059⟩,⟨(R u70 Z1102 70),Z2201,(R u124 Z3098 124),(R u70 Z1102 70)⟩⟩,⟨⟨(R u27 Z493 27),(R u124 Z1421 124),Z2444,Z3615⟩,⟨(R u71 Z717 71),(R u65 Z1676 65),Z2651,Z3873⟩,⟨(R u27 Z916 27),(R u7 Z1971 7),Z2804,(R (R Z4107 u36 36) u100 100)⟩,⟨(R u71 Z1155 71),(R u124 Z2261 124),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 (R u27 Z1231 27) 57),(R u110 Z2362 110),Z3382⟩,⟨Z568,(R Z1480 u125 125),(R u57 Z2506 57),Z3716⟩,⟨(R u1 Z795 1),Z1746,Z2730,Z4023⟩,⟨Z1013,Z2045,Z2844,Z4133⟩⟩,⟨⟨(R u65 Z408 65),Z1298,Z2382,Z3445⟩,⟨Z616,Z1499,(R Z2567 u58 58),Z3775⟩,⟨Z849,(R Z1875 u5 5),Z2760,Z4043⟩,⟨(R u6 Z1069 6),(R Z2141 u58 58),Z2904,Z4156⟩⟩,⟨⟨Z459,(R u27 Z1377 27),Z2409,Z3572⟩,⟨(R u110 (R u70 Z674 70) 110),(R (R u32 (R Z1610 u31 31) 32) u64 64),(R Z2619 u59 59),Z3829⟩,⟨Z889,(R u6 Z1918 6),Z2788,Z4080⟩,⟨(R u7 Z1116 7),(R (R Z2219 u105 105) u123 123),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u7 Z1116 7)⟩⟩,⟨⟨Z507,(R (R Z1450 u31 31) u61 61),(R Z2460 u64 64),Z3620⟩,⟨(R u71 Z726 71),(R Z1687 u105 105),(R u124 Z2675 124),Z3877⟩,⟨Z937,(R u71 Z1988 71),(R u63 Z2808 63),Z4113⟩,⟨(R u32 Z1168 32),Z2276,Z3320,(R u32 Z1168 32)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u121 Z1249 121),(R u110 Z2367 110),Z3388⟩,⟨Z576,(R u32 Z1484 32),(R u121 Z2523 121),Z3724⟩,⟨(R u1 Z811 1),(R (R Z1769 u3 3) u36 36),Z2745,Z4027⟩,⟨Z1034,(R (R Z2063 u72 72) u100 100),(R Z2856 u127 127),Z4138⟩⟩,⟨⟨Z424,(R Z1317 u122 122),Z2386,Z3496⟩,⟨Z625,Z1514,Z2579,Z3784⟩,⟨Z860,Z1886,Z2767,(R (R Z4051 u36 36) u100 100)⟩,⟨(R u70 Z1086 70),(R u110 Z2156 110),(R Z2910 u128 128),(R u70 Z1086 70)⟩⟩,⟨⟨(R Z469 u66 66),(R u27 Z1383 27),Z2415,Z3578⟩,⟨Z686,(R u1 Z1644 1),Z2639,Z3837⟩,⟨(R Z896 u66 66),(R u70 Z1941 70),Z2793,Z4085⟩,⟨(R u71 Z1139 71),Z2224,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u71 Z1139 71)⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z1456,(R u110 Z2472 110),Z3651⟩,⟨(R u71 Z732 71),Z1701,(R u124 Z2684 124),Z3881⟩,⟨Z951,(R u71 Z1997 71),(R u63 Z2814 63),Z4117⟩,⟨(R u32 Z1181 32),(R (R Z2299 u46 46) u61 61),Z3328,(R u32 Z1181 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821195 ok1821195)
