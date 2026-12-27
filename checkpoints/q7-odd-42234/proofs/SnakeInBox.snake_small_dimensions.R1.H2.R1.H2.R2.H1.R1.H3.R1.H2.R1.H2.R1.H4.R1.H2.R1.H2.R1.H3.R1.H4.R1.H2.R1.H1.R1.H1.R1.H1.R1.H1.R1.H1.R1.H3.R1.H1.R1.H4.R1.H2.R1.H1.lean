import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2475905 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 141304224653533) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 14228168788) (lf 55528894308389) (lf 55528894308389)) (lf 4362592303) (lf 53332555817037)) (node (node (lf 1433735) (lf 3547567) (lf 1433735) (lf 1433735)) (node (lf 102266259726498) (lf 16643981329) (lf 102266259726498) (lf 102266259726498)) (lf 13624729795) (lf 1843297)) (node (node (lf 86871620378758) (lf 3522869) (lf 86871620378758) (lf 86871620378758)) (node (lf 434227) (lf 14630551642) (lf 434227) (lf 434227)) (lf 100344827939109294114947140) (lf 9076870068535266394310)) (node (node (lf 2080595991) (lf 3359079) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051482) (lf 46734814781461) (lf 69826438291535))) (node (node (node (lf 303109) (lf 141304358985967) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 1105937) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117039) (lf 123709890978005)) (node (node (lf 1543675923) (lf 3326223) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 138548666662936) (lf 15906218155) (lf 15906218155)) (lf 6912794691) (lf 141302345474209)) (node (node (lf 828750302635278472) (lf 3375425) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33538661834789) (lf 139653412798566) (lf 33538661834789) (lf 33538661834789)) (lf 7449747535) (lf 8121032745)) (node (node (lf 14966841503) (lf 3539313) (lf 14966841503) (lf 14966841503)) (lf 9224227823600260169882) (lf 679959) (lf 1657384043480219696))) (node (node (node (lf 9739988966106397196292) (lf 9445881521099733975230) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10920940892388331929636) (lf 15033171975) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 106115691421881) (lf 9298167940976811344076)) (node (node (lf 14161240211) (lf 3277089) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 119858847760436) (lf 4228243495) (lf 4228243495)) (lf 127557309087940) (lf 811075)) (node (node (lf 120409073868947) (lf 3244363) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571364) (lf 16040714439) (lf 1024109)) (node (node (lf 123708011454621) (lf 3375485) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 8120868889) (lf 17114800375))) (node (node (node (lf 1417349) (lf 1157564759124213952) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 12080021521) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 69825364451407)) (node (node (lf 117110136316053) (lf 3162411) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719401) (lf 116561118134336) (lf 3288719401) (lf 3288719401)) (lf 120410416455883) (lf 56631493189671)) (node (node (lf 6241624093) (lf 3473751) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 5704933395) (lf 15906472108)) (node (node (lf 11208532131) (lf 1089543) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 122610379350171) (lf 16980599003)))) (node (node (node (node (lf 1335429) (lf 1153060609606910172) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 15033475168) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956063) (lf 68725718605909)) (node (node (lf 1695919) (lf 3227913) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 17046683665) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 53332689952801)) (node (node (lf 2214797333) (lf 3473719) (lf 2214797333) (lf 2214797333)) (node (lf 483379) (lf 139652607492186) (lf 483379) (lf 483379)) (lf 15906480331) (lf 9076870068535266164902)) (node (node (lf 6375596055) (lf 3506535) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 12544200348022960848916) (lf 139654017630414))) (node (node (node (lf 1351813) (lf 141304358953151) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 11274616839) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 864796144299262110) (lf 121510733455565)) (node (node (lf 1812127763) (lf 3178773) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 105564391079976) (lf 12684992677) (lf 12684992677)) (lf 15503777987) (lf 1153045214564941984)) (node (node (lf 50029859676187) (lf 3522881) (lf 50029859676187) (lf 50029859676187)) (lf 1387141674136125460) (lf 6375989319) (lf 16712016041)) (node (node (lf 53330676293663) (lf 3473779) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026781) (lf 6376022087) (lf 203416228479026))) (node (node (node (lf 368657) (lf 141304359002361) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 15435874311) (lf 92919941079177) (lf 92919941079177)) (lf 106115691389089) (lf 9298154428528259072156)) (node (node (lf 46731190509587) (lf 3227941) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702695) (lf 136351522422836) (lf 11879702695) (lf 11879702695)) (lf 127557309087880) (lf 126459072495778)) (node (node (lf 981886983818403986) (lf 3440975) (lf 981886983818403986) (lf 981886983818403986)) (lf 846777897163456660) (lf 5436465229) (lf 7315693613)) (node (node (lf 8265006124671624773776) (lf 3473789) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 95509714816837451367415836) (lf 52233044189211) (lf 2039929))) (node (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 12885426193) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 123710025195727)) (node (node (lf 7822230220957683957892) (lf 3326251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362477613) (lf 126456722931776) (lf 4362477613) (lf 4362477613)) (lf 119860593524939) (lf 13208364209916567142438)) (node (node (lf 12684861595) (lf 3440987) (lf 12684861595) (lf 12684861595)) (lf 136902151184553) (lf 6107586627) (lf 909391)) (node (node (lf 11476983971) (lf 1187973) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 122610245066907) (lf 16846119099)))) (node (node (node (node (lf 1597575) (lf 1153060608667254972) (lf 1597575) (lf 1597575)) (node (lf 774711505958748292) (lf 15436128358) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823216705583) (lf 53332555767885)) (node (node (lf 270353) (lf 3260685) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 102264782405656) (lf 7315267629) (lf 7315267629)) (lf 11953868503918561476612) (lf 123710025212113)) (node (node (lf 88520954912905) (lf 3391803) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840787) (lf 138553498501216) (lf 3959840787) (lf 3959840787)) (lf 14832738501) (lf 66527500755045)) (node (node (lf 10805829783) (lf 3441003) (lf 10805829783) (lf 10805829783)) (lf 105015911276699) (lf 120960574963908) (lf 7449976913))) (node (node (node (lf 188423) (lf 140204578824415) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 12482723847) (lf 127005338427555) (lf 127005338427555)) (lf 1144019321196232862) (lf 139103053766813)) (node (node (lf 10134659219) (lf 3162395) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 11275108392) (lf 1433647) (lf 1433647)) (lf 14027382981) (lf 1859683)) (node (node (lf 32437673615379) (lf 3195205) (lf 32437673615379) (lf 32437673615379)) (lf 103916265447603) (lf 14027448523) (lf 7449894987)) (node (node (lf 87045020344130017658339344) (lf 3375481) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860085) (lf 794709) (lf 2023603))) (node (node (node (lf 368669) (lf 141304358969537) (lf 368669) (lf 368669)) (node (lf 128104984289447) (lf 16912449543) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744801) (lf 69825498701915)) (node (node (lf 46732801187861) (lf 3211559) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 116560715481146) (lf 12819226795) (lf 12819226795)) (lf 50033081294923) (lf 13134568226422340206660)) (node (node (lf 1946378261) (lf 3244369) (lf 1946378261) (lf 1946378261)) (lf 170428463464486) (lf 14027448525) (lf 7315693645)) (node (node (lf 2617548835) (lf 3383707) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 12765570287955625001034) (lf 136905775456441))) (node (node (node (lf 647185) (lf 3260675) (lf 647185) (lf 647185)) (node (lf 3959808043) (lf 14630469649) (lf 3959808043) (lf 3959808043)) (lf 5570601027) (lf 140202833862815)) (node (node (lf 2080579607) (lf 3244337) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783085) (lf 119860995244116) (lf 106114751783085) (lf 106114751783085)) (lf 5167996997) (lf 135805726957799)) (node (node (lf 14832378013) (lf 3318163) (lf 14832378013) (lf 14832378013)) (lf 1116998273120764072) (lf 14295916691) (lf 7449927727)) (node (node (lf 15235113123) (lf 11275378728) (lf 15235113123) (lf 15235113123)) (lf 9298023808194401632412) (lf 9224371956933029675210) (lf 208915598770236)))) (node (node (node (node (lf 873787397950718084) (lf 210015244501054) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 16912523388) (lf 1368103) (lf 1368103)) (lf 96114251527134608856825886) (lf 68725718556749)) (node (node (lf 1319057) (lf 3211535) (lf 1319057) (lf 1319057)) (node (lf 90673421238059478307651620) (lf 123155503644696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14295867589) (lf 123710025113761)) (node (node (lf 6789122479188201341064) (lf 3277117) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824099) (lf 16912449636) (lf 12550824099) (lf 12550824099)) (lf 1695823) (lf 66527500754985)) (node (node (lf 12819095707) (lf 3408241) (lf 12819095707) (lf 12819095707)) (lf 9224227824150620029098) (lf 990909030104334484) (lf 1657385143260479536))) (node (node (node (lf 1237127) (lf 140204310257855) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 14227767303) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1441187619047702576) (lf 139103322218701)) (node (node (lf 10403111059) (lf 3490077) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 139649252048936) (lf 7449485359) (lf 7449485359)) (lf 14027382921) (lf 6778806307)) (node (node (lf 10404368998033204142098) (lf 3162439) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447589) (lf 13893198023) (lf 1630363545496010794)) (node (node (lf 123705863954585) (lf 3473785) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977629) (lf 794649) (lf 1859795))) (node (node (node (lf 1286289) (lf 141304224555201) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 10200743953) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728433) (lf 69825498701855)) (node (node (lf 117108257235091) (lf 3408169) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 126456320278586) (lf 16040583343) (lf 16040583343)) (lf 6107553867) (lf 13134568226422339960868)) (node (node (lf 4093911069) (lf 3424597) (lf 4093911069) (lf 4093911069)) (lf 1396149972701069334) (lf 1728595) (lf 68726792429645)) (node (node (lf 2886000675) (lf 3506559) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 12765570287405265141786) (lf 140754200477880))) (node (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 819217) (lf 102815948431523) (lf 102815948431523)) (lf 97322144410151951708749891) (lf 1008928926708908190)) (node (node (lf 188435) (lf 3391797) (lf 188435) (lf 188435)) (node (lf 864788446912544912) (lf 136353669906516) (lf 864788446912544912) (lf 864788446912544912)) (lf 6241787981) (lf 128108608413863)) (node (node (lf 1302559) (lf 3391845) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 5704933445) (lf 7449927759)) (node (node (lf 55528088969251) (lf 12483338298) (lf 55528088969251) (lf 55528088969251)) (lf 4362592315) (lf 9224362949183415074970) (lf 1711436585126035516))))) (node (node (node (node (node (lf 548899) (lf 141304224653501) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 14630469637) (lf 55528894341157) (lf 55528894341157)) (lf 4362592287) (lf 68725987057755)) (node (node (lf 1695879) (lf 3383707) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 16644186232) (lf 1417261) (lf 1417261)) (lf 15235342531) (lf 6510338141)) (node (node (lf 86871553228934) (lf 3359031) (lf 86871553228934) (lf 86871553228934)) (node (lf 3959857203) (lf 126458467762266) (lf 3959857203) (lf 3959857203)) (lf 14027432139) (lf 9076870068535266394278)) (node (node (lf 4228112411) (lf 3408231) (lf 4228112411) (lf 4228112411)) (lf 11584825526706189451290) (lf 6241820741) (lf 69826438291503))) (node (node (node (lf 565253) (lf 141304358985951) (lf 565253) (lf 565253)) (node (lf 6912548903) (lf 1187975) (lf 6912548903) (lf 6912548903)) (lf 140200686117023) (lf 123709890977997)) (node (node (lf 1812111379) (lf 3391763) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 139648178307096) (lf 11879686309) (lf 11879686309)) (lf 6912860231) (lf 141302345375905)) (node (node (lf 828750302635262088) (lf 3408193) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 29140480991253) (lf 138555109113976) (lf 29140480991253) (lf 29140480991253)) (lf 5302214727) (lf 16712016103)) (node (node (lf 8191210140627843104918) (lf 3359091) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 778311) (lf 811091))) (node (node (node (lf 11342651529) (lf 9445881521099197104318) (lf 11342651529) (lf 11342651529)) (node (lf 10920940888539839889416) (lf 15033491552) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 106115691421857) (lf 8265136760400524181660)) (node (node (lf 7748434236364146507923) (lf 3293473) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 123157382692916) (lf 7449468967) (lf 7449468967)) (lf 114362498449544) (lf 811043)) (node (node (lf 837756402579759250) (lf 3293515) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571348) (lf 16040845519) (lf 892973)) (node (node (lf 123708011454617) (lf 3391869) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 8120967193) (lf 16712130791))) (node (node (node (lf 1679493) (lf 1157564758855778496) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 12080783412) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545776) (lf 69825364451359)) (node (node (lf 117110136348821) (lf 3195179) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362477615) (lf 119859653066816) (lf 4362477615) (lf 4362477615)) (lf 120410282221763) (lf 13208364209916567371846)) (node (node (lf 85837127663781805736280084) (lf 3490135) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614280873) (lf 745555) (lf 1957999)) (node (node (lf 11476967587) (lf 1106053) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 121510733439131) (lf 16980598971)))) (node (node (node (node (lf 1597573) (lf 1153060609606910140) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 819205) (lf 99517145063587) (lf 99517145063587)) (lf 4228341807) (lf 51133398294557)) (node (node (lf 927837191354318982) (lf 3178765) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 17046839422) (lf 7315234859) (lf 7315234859)) (lf 55530505150531) (lf 6510321745)) (node (node (lf 10330320810210796666888) (lf 3506487) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 417827) (lf 15033204832) (lf 417827) (lf 417827)) (lf 14027432133) (lf 9076870067985174806694)) (node (node (lf 6375858207) (lf 3539303) (lf 6375858207) (lf 6375858207)) (lf 103916399648923) (lf 121510330785941) (lf 139654017630382))) (node (node (node (lf 1613957) (lf 141304358887647) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 11275395112) (lf 96218610196643) (lf 96218610196643)) (lf 1144019871287689390) (lf 139103053766869)) (node (node (lf 5570224147) (lf 3227925) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 116559507521576) (lf 15906218149) (lf 15906218149)) (lf 15503843527) (lf 9445746397716005126304)) (node (node (lf 32437539397651) (lf 3547567) (lf 32437539397651) (lf 32437539397651)) (lf 1387137825643986964) (lf 7449731143) (lf 136355080093864)) (node (node (lf 35736342732825) (lf 3506547) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311931) (lf 6376022039) (lf 2056439))) (node (node (node (lf 630801) (lf 141304359002337) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 15436144742) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744825) (lf 9298167940976408625308)) (node (node (lf 46732801122323) (lf 3309861) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 138550545711156) (lf 12819243183) (lf 12819243183)) (lf 127557309071496) (lf 57731139264549)) (node (node (lf 981886983952621714) (lf 3457359) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228276263) (lf 6510223439) (lf 8389501005)) (node (node (lf 8265006124671624741008) (lf 3506557) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557187765) (lf 51133398278219) (lf 25233924200))) (node (node (node (lf 918828892453732484) (lf 3195139) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 12886089792) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 140202833862875)) (node (node (lf 1237015) (lf 3457325) (lf 1237015) (lf 1237015)) (node (lf 4362477609) (lf 136352327729216) (lf 4362477609) (lf 4362477609)) (lf 119860593516738) (lf 13208364209366475784230)) (node (node (lf 14832345243) (lf 3490139) (lf 14832345243) (lf 14832345243)) (lf 136902151184537) (lf 6107586579) (lf 909359)) (node (node (lf 12013854883) (lf 10200743941) (lf 12013854883) (lf 12013854883)) (lf 7084401006900703232156) (lf 138003676356811) (lf 2072701)))) (node (node (node (node (lf 1335443) (lf 2089087) (lf 1335443) (lf 1335443)) (node (lf 810740302977712260) (lf 16643981317) (lf 810740302977712260) (lf 810740302977712260)) (lf 69823216705567) (lf 68725987057749)) (node (node (lf 401425) (lf 3293453) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 105563317338136) (lf 4094009381) (lf 4094009381)) (lf 13758931139) (lf 141302345490653)) (node (node (lf 101715631349909) (lf 3440955) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550840499) (lf 139653010145376) (lf 12550840499) (lf 12550840499)) (lf 15906480325) (lf 57731273498665)) (node (node (lf 12819112095) (lf 3457387) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 990909030104334484) (lf 7449976881))) (node (node (node (lf 319495) (lf 140204578693311) (lf 319495) (lf 319495)) (node (lf 783718705347707014) (lf 12483354682) (lf 783718705347707014) (lf 783718705347707014)) (lf 1581121) (lf 123709890928845)) (node (node (lf 10403094675) (lf 3195163) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 126455112319016) (lf 3288719403) (lf 3288719403)) (lf 15637995717) (lf 6913040483)) (node (node (lf 50031738740763) (lf 3227973) (lf 50031738740763) (lf 50031738740763)) (lf 101716973740181) (lf 14027448519) (lf 7449894955)) (node (node (lf 87046200935750735069642768) (lf 3408249) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860077) (lf 991317) (lf 2056419))) (node (node (node (lf 630813) (lf 141304358772929) (lf 630813) (lf 630813)) (node (lf 101716168335497) (lf 16912539772) (lf 101716168335497) (lf 101716168335497)) (lf 106115557171361) (lf 53332690034719)) (node (node (lf 83417800140907063963435012) (lf 3227943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 119859250413626) (lf 16040452267) (lf 16040452267)) (lf 6107537483) (lf 13134568226422340206628)) (node (node (lf 4093878299) (lf 3293521) (lf 4093878299) (lf 4093878299)) (lf 170428463464470) (lf 15101206735) (lf 7315693613)) (node (node (lf 2885984291) (lf 3408255) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 12765570287955625000986) (lf 141303956185273))) (node (node (node (lf 647199) (lf 3293443) (lf 647199) (lf 647199)) (node (lf 3959775267) (lf 14630920282) (lf 3959775267) (lf 3959775267)) (lf 6644342851) (lf 140202699612367)) (node (node (lf 2080579607) (lf 3309873) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783081) (lf 123159530176596) (lf 106114751783081) (lf 106114751783081)) (lf 6241755211) (lf 131407277777095)) (node (node (lf 12684861589) (lf 3490145) (lf 12684861589) (lf 12684861589)) (lf 1116998273120764056) (lf 14698569923) (lf 8523735119)) (node (node (lf 8338730055520019054755) (lf 12080021509) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298010295745849426076) (lf 8191345281055680184474) (lf 208915598639164)))) (node (node (node (node (lf 1089541) (lf 1720444884026638398) (lf 1089541) (lf 1089541)) (node (lf 2751782947) (lf 17046683653) (lf 2751782947) (lf 2751782947)) (lf 106115691405487) (lf 68725718556701)) (node (node (lf 1450129) (lf 3244303) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 10201366552) (lf 11879686315) (lf 11879686315)) (lf 954875284410613892) (lf 141302345490593)) (node (node (lf 720660063086346376) (lf 3309885) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824083) (lf 17046683748) (lf 12550824083) (lf 12550824083)) (lf 5436465227) (lf 8121032805)) (node (node (lf 14966579355) (lf 3441009) (lf 14966579355) (lf 14966579355)) (lf 9224227824150620029082) (lf 120960574849172) (lf 13577299093589848621104))) (node (node (node (lf 1368199) (lf 140203773386943) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 14228185172) (lf 1384489) (lf 1384489)) (lf 1441187619047702560) (lf 139103322218653)) (node (node (lf 12013723795) (lf 3440927) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 102266661453876) (lf 3154468903) (lf 3154468903)) (lf 15638077637) (lf 843875)) (node (node (lf 120409073885339) (lf 3342663) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447573) (lf 14966972619) (lf 1630362445313294378)) (node (node (lf 123708011454623) (lf 3539321) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 991257) (lf 1859763))) (node (node (node (lf 1417361) (lf 141303956119745) (lf 1417361) (lf 1417361)) (node (lf 101716168319113) (lf 10201735192) (lf 101716168319113) (lf 101716168319113)) (lf 141300197728417) (lf 6376087631)) (node (node (lf 117110136283283) (lf 3424553) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 136351925076026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6107521091) (lf 1892455)) (node (node (lf 6241394717) (lf 3359063) (lf 6241394717) (lf 6241394717)) (lf 106115288703145) (lf 696403) (lf 68726792429613)) (node (node (lf 3422871587) (lf 3539327) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 122610379350227) (lf 136905708339384))) (node (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 1187940) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 1144037465621479582)) (node (node (lf 253975) (lf 3424565) (lf 253975) (lf 253975)) (node (lf 864788446912512144) (lf 138552693194836) (lf 864788446912512144) (lf 864788446912512144)) (lf 6241755205) (lf 131407143526599)) (node (node (lf 2214846491) (lf 3424613) (lf 2214846491) (lf 2214846491)) (lf 33539064487979) (lf 5704933397) (lf 7449927727)) (node (node (lf 55528894275619) (lf 12885426181) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244527) (lf 9224371956382669815962) (lf 141304224768237))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304224522429) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 14630821978) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523358271) (lf 53332555816989)) (node (node (lf 1433759) (lf 3178761) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 16912449553) (lf 3288703019) (lf 3288703019)) (lf 14161633475) (lf 53332690051153)) (node (node (lf 1253401) (lf 3408183) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 136354072559706) (lf 3557187619) (lf 3557187619)) (lf 13758980293) (lf 8781695141208057757862)) (node (node (lf 6375596059) (lf 3424615) (lf 6375596059) (lf 6375596059)) (lf 11584834533905444192282) (lf 6241820693) (lf 140203773452495))) (node (node (node (lf 1122437) (lf 141304358953199) (lf 1122437) (lf 1122437)) (node (lf 6912532515) (lf 10200743943) (lf 6912532515) (lf 6912532515)) (lf 140200551866543) (lf 139103322218715)) (node (node (lf 3422724115) (lf 3490067) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 98967321215016) (lf 12685025453) (lf 12685025453)) (lf 12027736546106338197510) (lf 1153045214564942032)) (node (node (lf 1269787) (lf 3440961) (lf 1269787) (lf 1269787)) (node (lf 33538661720085) (lf 139654620758136) (lf 33538661720085) (lf 33538661720085)) (lf 6375989323) (lf 136904835915945)) (node (node (lf 1318945) (lf 3391859) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 778263) (lf 811059))) (node (node (node (lf 6198790635083801870468) (lf 9445881518900173848766) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920940892388331929608) (lf 819207) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 141300197744829) (lf 9298167940976811344028)) (node (node (lf 1220629) (lf 3178789) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 12080414772) (lf 7449600047) (lf 7449600047)) (lf 1044949476048404616) (lf 15504007363)) (node (node (lf 981871590655615122) (lf 3342667) (lf 981871590655615122) (lf 981871590655615122)) (lf 828761849185206420) (lf 8781650092566125297862) (lf 8389501029)) (node (node (lf 7084274890716363292816) (lf 3416479) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95507501207548606221221916) (lf 1794139) (lf 17114783975))) (node (node (node (lf 1417373) (lf 1157563659344150720) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 12482723857) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545760) (lf 8523604047)) (node (node (lf 6641530511650192507012) (lf 3244331) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416605737) (lf 123158187999296) (lf 35737416605737) (lf 35737416605737)) (lf 120410416439491) (lf 13208364209916567371814)) (node (node (lf 10805813403) (lf 3359067) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 680003) (lf 909415)) (node (node (lf 12013838499) (lf 1187845) (lf 12013838499) (lf 12013838499)) (lf 139101174472861) (lf 138003542139083) (lf 17114816731)))) (node (node (node (node (lf 1204359) (lf 1153060609606779068) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 1089636) (lf 99517413499043) (lf 99517413499043)) (lf 4228341791) (lf 68725718605901)) (node (node (lf 1187857) (lf 3195149) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 92369177608216) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 6510321697)) (node (node (lf 84122774184073) (lf 3522871) (lf 84122774184073) (lf 84122774184073)) (node (lf 417811) (lf 126458870415456) (lf 417811) (lf 417811)) (lf 14832771277) (lf 1908841)) (node (node (lf 86441664369572614550798358) (lf 3359083) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399583387) (lf 117112149942421) (lf 131407076245678))) (node (node (node (lf 1105927) (lf 141304358887615) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 12080021511) (lf 127004935774371) (lf 127004935774371)) (lf 1144019871287689374) (lf 121510733455517)) (node (node (lf 3422773267) (lf 3277077) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 119858042454056) (lf 15906349229) (lf 15906349229)) (lf 127007486173379) (lf 1153045214564843680)) (node (node (lf 50029725442067) (lf 3424579) (lf 50029725442067) (lf 50029725442067)) (lf 11363464594523139899412) (lf 7449862223) (lf 7449976931)) (node (node (lf 53330676293661) (lf 3539315) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504365) (lf 5570617367) (lf 2023651))) (node (node (node (lf 237573) (lf 141304359002305) (lf 237573) (lf 237573)) (node (lf 101716705222823) (lf 16643981319) (lf 101716705222823) (lf 101716705222823)) (lf 106115691323553) (lf 1826911)) (node (node (lf 29139004497941) (lf 3326245) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 139650057355316) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 59930162520101)) (node (node (lf 1286173) (lf 3178833) (lf 1286173) (lf 1286173)) (lf 3422871575) (lf 6510223437) (lf 8389500973)) (node (node (lf 8265006124671490523280) (lf 3539325) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557187757) (lf 52232909905995) (lf 141303956300009))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 14227767313) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 123710025195679)) (node (node (lf 1677910035) (lf 3178801) (lf 1677910035) (lf 1677910035)) (node (lf 91880723694654925561987088) (lf 138551351017536) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1679437) (lf 131407277777123)) (node (node (lf 10805813397) (lf 3178845) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 14698586323) (lf 8523735143)) (node (node (lf 15235080355) (lf 10201636888) (lf 15235080355) (lf 15235080355)) (lf 9298023808194401697964) (lf 122610245001371) (lf 68726792364093)))) (node (node (node (node (lf 1597587) (lf 210015244632158) (lf 1597587) (lf 1597587)) (node (lf 810742502000967812) (lf 16644087928) (lf 810742502000967812) (lf 810742502000967812)) (lf 8523341871) (lf 68725987057741)) (node (node (lf 663569) (lf 3326221) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 116558433779736) (lf 7315234853) (lf 7315234853)) (lf 14295802051) (lf 123710025212065)) (node (node (lf 101715094446217) (lf 3522875) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148170915) (lf 15435874404) (lf 12148170915) (lf 12148170915)) (lf 15906611405) (lf 8121032807)) (node (node (lf 14966595743) (lf 3285391) (lf 14966595743) (lf 14966595743)) (lf 102816351084699) (lf 120960574963860) (lf 7047094321))) (node (node (node (lf 581639) (lf 140204310388959) (lf 581639) (lf 581639)) (node (lf 1035920284480454790) (lf 12885426183) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 35738356260913) (lf 139103322218709)) (node (node (lf 12013707411) (lf 3244315) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 136350717116456) (lf 3288719399) (lf 3288719399)) (lf 13356277897) (lf 827491)) (node (node (lf 50031738707987) (lf 3293509) (lf 50031738707987) (lf 50031738707987)) (lf 103915996995733) (lf 14966989007) (lf 1630363545496207434)) (node (node (lf 123705863954589) (lf 3424633) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860061) (lf 696345) (lf 2056403))) (node (node (node (lf 630829) (lf 141304224751841) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 17046683655) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728441) (lf 8523620447)) (node (node (lf 83418980732527781374738436) (lf 3309863) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 123157785346106) (lf 12819226791) (lf 12819226791)) (lf 50033081278531) (lf 13134550210374361710628)) (node (node (lf 6241361947) (lf 3342673) (lf 6241361947) (lf 6241361947)) (lf 170427658059798) (lf 15101206733) (lf 8389501005)) (node (node (lf 3422855203) (lf 3441023) (lf 3422855203) (lf 3422855203)) (lf 103916399665309) (lf 12765570287955624935450) (lf 140754200477928))) (node (node (node (lf 647215) (lf 3326211) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 15033171985) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033746499) (lf 140202699612319)) (node (node (lf 204823) (lf 3326257) (lf 204823) (lf 204823)) (node (lf 106114751766697) (lf 14227898452) (lf 106114751766697) (lf 106114751766697)) (lf 7315497035) (lf 131407277777063)) (node (node (lf 14832345237) (lf 3514795) (lf 14832345237) (lf 14832345237)) (lf 1116998273120665752) (lf 14698569875) (lf 8523735087)) (node (node (lf 1351717) (lf 12080685108) (lf 1351717) (lf 1351717)) (lf 9298023808193998979228) (lf 9224371956933029675162) (lf 1711436585126035516)))) (node (node (node (node (lf 73733) (lf 1720444884026638398) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 17046741118) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405471) (lf 105180088500219139439820828)) (node (node (lf 1712273) (lf 3260687) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 126454038577176) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 141302345474257)) (node (node (lf 828750302635278484) (lf 3277119) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 837768498751226002) (lf 136354877866086) (lf 837768498751226002) (lf 837768498751226002)) (lf 5436465223) (lf 7047258153)) (node (node (lf 12819095703) (lf 3457393) (lf 12819095703) (lf 12819095703)) (lf 9224227824150619963546) (lf 778323) (lf 1657385143260282928))) (node (node (node (lf 1630343) (lf 9445881521099734106334) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 14630469639) (lf 26940786663461) (lf 26940786663461)) (lf 1441187619047604256) (lf 139103053717709)) (node (node (lf 14161207443) (lf 3522847) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 105565196386356) (lf 4228243499) (lf 4228243499)) (lf 14027366537) (lf 6913024067)) (node (node (lf 120407194820755) (lf 3162443) (lf 120407194820755) (lf 120407194820755)) (lf 101716973625493) (lf 16040714443) (lf 1941613)) (node (node (lf 106113677893785) (lf 3187075) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 8120967253) (lf 1728691))) (node (node (node (lf 1679505) (lf 1157564759124410592) (lf 1679505) (lf 1679505)) (node (lf 128105521160357) (lf 11274616849) (lf 128105521160357) (lf 128105521160357)) (lf 141300197695649) (lf 8523604059)) (node (node (lf 99516339658901) (lf 3457321) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 138550948364346) (lf 1450033) (lf 1450033)) (lf 12175256455500821782594) (lf 61029808365639)) (node (node (lf 4093878293) (lf 3408215) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 6107603027) (lf 16913375436)) (node (node (lf 6644097059) (lf 57349) (lf 6644097059) (lf 6644097059)) (lf 106115557138605) (lf 122610379350219) (lf 140754200363192))) (node (node (node (lf 1695889) (lf 3482023) (lf 1695889) (lf 1695889)) (node (lf 95669055742114) (lf 15435874321) (lf 95669055742114) (lf 95669055742114)) (lf 13624713411) (lf 1144037465621381278)) (node (node (lf 87421443301523) (lf 3473717) (lf 87421443301523) (lf 87421443301523)) (node (lf 864788446778294416) (lf 139652204838996) (lf 864788446778294416) (lf 864788446778294416)) (lf 7315497029) (lf 131407143297191)) (node (node (lf 4228128799) (lf 3457381) (lf 4228128799) (lf 4228128799)) (lf 34638576115755) (lf 51132995625029) (lf 8523735119)) (node (node (lf 29140078370853) (lf 12885991488) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244511) (lf 1810525) (lf 139105067180253))))) (node (node (node (node (node (lf 1204357) (lf 139104127525053) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 15033171973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956079) (lf 51133398294605)) (node (node (lf 1695903) (lf 3211529) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 16912621692) (lf 3020251173) (lf 3020251173)) (lf 8338874188302428700867) (lf 53332690051105)) (node (node (lf 13745439023113) (lf 3424567) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187603) (lf 138553095848026) (lf 3557187603) (lf 3557187603)) (lf 14832738507) (lf 9076843046387410583718)) (node (node (lf 4228112407) (lf 3457383) (lf 4228112407) (lf 4228112407)) (lf 105016045559987) (lf 5704818709) (lf 140203773452463))) (node (node (node (lf 1220741) (lf 141304358953183) (lf 1220741) (lf 1220741)) (node (lf 6912598055) (lf 10201653272) (lf 6912598055) (lf 6912598055)) (lf 140200551866527) (lf 123709890977949)) (node (node (lf 5570207763) (lf 3522835) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 102265856147496) (lf 15906250925) (lf 15906250925)) (lf 13893165251) (lf 1013431976714698912)) (node (node (lf 32437673631771) (lf 3473729) (lf 32437673631771) (lf 32437673631771)) (node (lf 1387141674136125476) (lf 139654889193596) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 7449731147) (lf 15638257833)) (node (node (lf 35736342749209) (lf 3424627) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026797) (lf 581655) (lf 679987))) (node (node (node (lf 237585) (lf 9408965512754617893054) (lf 237585) (lf 237585)) (node (lf 10920940892388331913224) (lf 1106020) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 106115691389105) (lf 9298167940976811278492)) (node (node (lf 29138736029715) (lf 3195173) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 126455917625396) (lf 11879702699) (lf 11879702699)) (lf 127556637982856) (lf 15504007331)) (node (node (lf 981886983952629915) (lf 3391821) (lf 981886983952629915) (lf 981886983952629915)) (lf 846776247694688404) (lf 1712209) (lf 7315693645)) (node (node (lf 8264866511433774596240) (lf 3441021) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 95509714830349899919622172) (lf 52233044189259) (lf 139654621749478))) (node (node (node (lf 1679517) (lf 3162371) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 12483436602) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 8523603999)) (node (node (lf 7822122132367603810436) (lf 3309867) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288703017) (lf 12885721152) (lf 3288703017) (lf 3288703017)) (lf 113263389532354) (lf 13208337187768711561254)) (node (node (lf 10537361557) (lf 3391835) (lf 10537361557) (lf 10537361557)) (lf 106115288604825) (lf 679955) (lf 1040495)) (node (node (lf 15235063971) (lf 1089553) (lf 15235063971) (lf 15235063971)) (lf 139100905971885) (lf 121510733373595) (lf 17114816699)))) (node (node (node (node (lf 1335431) (lf 1139548160517701820) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 15435874309) (lf 99517413531813) (lf 99517413531813)) (lf 8523341883) (lf 68725718605853)) (node (node (lf 139273) (lf 3244301) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 98966247473176) (lf 4094042157) (lf 4094042157)) (lf 55531042086981) (lf 12986944728738600452128)) (node (node (lf 101715094462613) (lf 3359035) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840803) (lf 136354475212896) (lf 3959840803) (lf 3959840803)) (lf 15906513101) (lf 7047274597)) (node (node (lf 10805829787) (lf 3391851) (lf 10805829787) (lf 10805829787)) (lf 105015911276715) (lf 121510330671253) (lf 139654017433774))) (node (node (node (lf 73735) (lf 141304358756543) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 12080701492) (lf 127005338443943) (lf 127005338443943)) (lf 1144019871287591070) (lf 139103053766861)) (node (node (lf 82814444134824463330082835) (lf 3424537) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486564) (lf 123156577386536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1035941177349128326) (lf 1153045214430625952)) (node (node (lf 50031738724379) (lf 3178821) (lf 50031738724379) (lf 50031738724379)) (lf 1387141674136010772) (lf 100949364644900102929465414) (lf 7315677227)) (node (node (lf 53330676293657) (lf 3252619) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 1540282755110715414) (lf 2023635))) (node (node (node (lf 368645) (lf 141304358969569) (lf 368645) (lf 368645)) (node (lf 97318121824393) (lf 16644104312) (lf 97318121824393) (lf 97318121824393)) (lf 141300197744817) (lf 6510338139)) (node (node (lf 46732801155093) (lf 3162407) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 105565599039546) (lf 11745452199) (lf 11745452199)) (lf 43435877294147) (lf 55531981545509)) (node (node (lf 2214830107) (lf 3211601) (lf 2214830107) (lf 2214830107)) (lf 4228177943) (lf 12396644407632502292496) (lf 8389501029)) (node (node (lf 1335331) (lf 3359103) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 50033349713947) (lf 141303956299961))) (node (node (node (lf 385041) (lf 3227907) (lf 385041) (lf 385041)) (node (lf 3959791659) (lf 14228267092) (lf 3959791659) (lf 3959791659)) (lf 5033730115) (lf 140202833862863)) (node (node (lf 1677910035) (lf 3211569) (lf 1677910035) (lf 1677910035)) (node (lf 97318524526761) (lf 139650862661696) (lf 97318524526761) (lf 97318524526761)) (lf 5436448843) (lf 128108608643239)) (node (node (lf 12684894365) (lf 3277149) (lf 12684894365) (lf 12684894365)) (lf 864792845361676440) (lf 14295916739) (lf 7449927759)) (node (node (lf 12013887651) (lf 11274616837) (lf 12013887651) (lf 12013887651)) (lf 9298023808194401697948) (lf 120410684874907) (lf 208915598770268)))) (node (node (node (node (lf 1597603) (lf 210015244632126) (lf 1597603) (lf 1597603)) (node (lf 810742502202318980) (lf 16912449541) (lf 810742502202318980) (lf 810742502202318980)) (lf 8523341855) (lf 68725987057693)) (node (node (lf 1187977) (lf 3162383) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 119856968712216) (lf 7315365933) (lf 7315365933)) (lf 117111747289283) (lf 141302345490641)) (node (node (lf 101715631349897) (lf 3178813) (lf 101715631349897) (lf 101715631349897)) (node (lf 12148170899) (lf 16643981412) (lf 12148170899) (lf 12148170899)) (lf 8707854109071898132676) (lf 7047274537)) (node (node (lf 10671579287) (lf 3375473) (lf 10671579287) (lf 10671579287)) (lf 7010609527555859234970) (lf 117112082825364) (lf 1657385143260479568))) (node (node (node (lf 1122439) (lf 140204310388927) (lf 1122439) (lf 1122439)) (node (lf 1035923583082487942) (lf 12886007872) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 11806208975238779502624) (lf 123709890928797)) (node (node (lf 14161191059) (lf 3277083) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 138549740404776) (lf 4228259887) (lf 4228259887)) (lf 15638077639) (lf 6778806339)) (node (node (lf 10404224882845128286226) (lf 3342661) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 99517816152213) (lf 16040730831) (lf 1630363545496207402)) (node (node (lf 106113677910169) (lf 3449251) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 991329) (lf 2056371))) (node (node (node (lf 9887797121271134814212) (lf 141304224751809) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121808009) (lf 17046757502) (lf 97318121808009) (lf 97318121808009)) (lf 106115557105825) (lf 69825498701903)) (node (node (lf 99516071190675) (lf 3375401) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 12483067962) (lf 16040452263) (lf 16040452263)) (lf 5302214723) (lf 13134568224772871192612)) (node (node (lf 2214830101) (lf 3375445) (lf 2214830101) (lf 2214830101)) (lf 170428463366166) (lf 1008921229322190992) (lf 8389500973)) (node (node (lf 6644080675) (lf 3473791) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 12765561280206010400794) (lf 1153058410315186360))) (node (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 15033573472) (lf 102816082665643) (lf 102816082665643)) (lf 6644392003) (lf 1144037465621479630)) (node (node (lf 2080563219) (lf 3375413) (lf 2080563219) (lf 2080563219)) (node (lf 797232803100295312) (lf 126458065109076) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436448837) (lf 135805324288167)) (node (node (lf 14832607389) (lf 3375461) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 1744981) (lf 8523735143)) (node (node (lf 29139809902627) (lf 12482723845) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 9224371956933029609626) (lf 1711436585126035516)))) (node (node (node (node (lf 172037) (lf 1720444884026638398) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 1187847) (lf 3154452519) (lf 3154452519)) (lf 140200686117051) (lf 105181121517887267174711324)) (node (node (lf 1204243) (lf 3293455) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 136349643374616) (lf 12684992683) (lf 12684992683)) (lf 5302181955) (lf 123709890896033)) (node (node (lf 828746454143238280) (lf 3350935) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1482805) (lf 138553901154406) (lf 1482805) (lf 1482805)) (lf 6376005711) (lf 66527500738601)) (node (node (lf 14966579351) (lf 3482023) (lf 14966579351) (lf 14966579351)) (lf 9224218816401005428890) (lf 680007) (lf 1657385142991847472))) (node (node (node (lf 1122313) (lf 9445881521099734106302) (lf 1122313) (lf 1122313)) (node (lf 10920688686960707141640) (lf 14630838362) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1441187618913386528) (lf 139103053717661)) (node (node (lf 12013756563) (lf 3178785) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 116560312827956) (lf 7449468971) (lf 7449468971)) (lf 15637979273) (lf 6913024035)) (node (node (lf 120409073901723) (lf 3195211) (lf 120409073901723) (lf 120409073901723)) (lf 103915996881045) (lf 14966972615) (lf 893029)) (node (node (lf 123705863938201) (lf 3219847) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311901) (lf 6510256153) (lf 1126035161941164210))) (node (node (node (lf 1286277) (lf 1157564759124410560) (lf 1286277) (lf 1286277)) (node (lf 128105521225897) (lf 11275477032) (lf 128105521225897) (lf 128105521225897)) (lf 141300197630113) (lf 6376087583)) (node (node (lf 117108525703317) (lf 3522857) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416622121) (lf 139650460008506) (lf 35737416622121) (lf 35737416622121)) (lf 113813212455107) (lf 61029808365607)) (node (node (lf 6241361941) (lf 3424599) (lf 6241361941) (lf 6241361941)) (lf 136902151184565) (lf 5704933443) (lf 16913375404)) (node (node (lf 3422904355) (lf 1105925) (lf 3422904355) (lf 3422904355)) (lf 106115557138589) (lf 138003676373211) (lf 17114833147))) (node (node (node (lf 1302663) (lf 3514795) (lf 1302663) (lf 1302663)) (node (lf 102266125508770) (lf 15436226662) (lf 102266125508770) (lf 102266125508770)) (lf 15235326147) (lf 1144036915530023070)) (node (node (lf 83573018345606) (lf 3506485) (lf 83573018345606) (lf 83573018345606)) (node (lf 1466419) (lf 123159932829786) (lf 1466419) (lf 1466419)) (lf 7315628109) (lf 135805189808295)) (node (node (lf 6375612447) (lf 3539301) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051498) (lf 51132995624981) (lf 8523735087)) (node (node (lf 55528357437477) (lf 14227767301) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956091) (lf 53332555817045) (lf 139105067180221))))))
set_option maxRecDepth 524288 in
private def p2475905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c64f423f942608fc4ab89f301ea27ac010801f069e30143e18a0f06020cac47e887d12fa1f743868c9a980b03d44f5895713e61f641a7c021003e0dac1b689fb13de0c0419588f910f2236461887d50f861f045078a1b04461014602423f9426255c4f9823f140e216c42a884f13f6285c50d8405184108fe1a7895713e608fc4fd8851143619546088c8d0fb53046010801f0f86283c180876d182132363868723141632345074c959106273c6304c6d938a236211fc34f12ae27cc010801f06020cac47b88f9110621e44e788d9124630ec50d87c1047e31b43ed434f92ae27cc07a89eb0042007c1b5836d0f9e1f4c4fd89ef06020cac47b88f9110621e44d189cf11b2248c11f8a1b185e10142d58c05102e1ea410c82230ec61ac43818a0e847f008400e82eb047e0d3c4248c95087130ee32a8c2e98730eec5eb4c2f880a2062611c9b712bd255e07a89eb12ae30ba5ddc9d112b5255e4ab89fb10b6281c07a89eb06ca16c44ff8bbb1845255e07a89eb06ca30bc4ab8a1b0f82308e3ed8bfd0e4630ec6114c2f86ca1f643ee87c3141e1ca461c8c2292af16942028819139e220c46b8957193a30c44f7495792ae235c2d080f513d60d9407589df0046007c3ed87ab0f5e1f0c5078bbb13fe16c42c48a070bfa30bc42a89ef142e010c3048ca3140530be010801d0e2e30ba651c1210d361a8c2f884c9099611f429c84ae97771ec44f2801b01c22eec1a18ca185520d1264ec70d0e4a32745058a0f069e1acc3b68c0117a9320e5de897698471c343918c831845327e64d8a0e993b1c343928a0b141e2f543b6897d102e21f44eb4c83941e320c5054c9b97aa282a48ec89d132a247264cc3ab192f1d043f84c958776285a649c3ab0701315628f8c54992322044dd48a186260f2c1a0487780ee21dc4504c8f87620e02646c76d17aa322e63d88149913158c32785d2990f220c4e78c858ece2052641cc5f17a932060a083a098ff0f8440648df9102237a5f1cbe30f9531f63c0881491b726dc46d4c7b97be25da63cc7290fb531de1dd832f18eb31bc3f94c738cae20725eac02300422f52638c7ab073531be5a088fa98db1ca44f74c6b8eda31a635986e298cf1acc3734c658d761b92631c6b30eda1c3c3724c618caa206262fcc4d11b131763c2883c98b70b540454c59989e248a62bc58913fd3156290881498a7245c1e34c23804200743868729184531461af87d8989f271447c4c4d938a25e2625cbe3167d31265e68816987b30f43e546eb8eee1baa623c633188b12642c84c43920627444904c41967e30fe43d89b4916326f44584c3d936a26dc4924c3b941e30e611189ee986f1f9c1cd4c358efa205a619c07702722264459c9bf116530c63868021003a30be1758246985b1d3c3878bb6984f309c47b4c2b8eee2052614c7731029309e44189cf103130961eb839a9847090c4f74c218042007c1dd832f11ee23e447d888310f221ec4e78923138e205c21c87930fe1307e4dc8b870dc930762c887b51011306e1d587f291bb21f446e4c198f5223dc4e889a2982f125c2c84c158e4a304e1b487d698230cac47b8883139e2052607c1e304f930364d98c0b938a270a604c85b0fa9301e1af87d6980b008400f830106560d445ac88f696a71f9c20f8b5298071f842fa4c0192f21b945ffc87913052ff63948be897f71ca43ea4bf98ca220625e9cbd311b92fc62b68bf097ef220c5fac9cf102d2fce39487d697e318842fa4bef910224025f6c3e300d52fae42b87d897d30d8c3ed4be78daa2f965bd88fc97c726c444189cf17952f864d88bdf93a2273a5eec74f14152f6e5de89b097b326d44db899a97af180c3f94bd58d661b525e9c99f1371234e4d788d297a30dfc487c883121d2f3e010801f06552f364db89d497971ddc40b4bc9893a1b8a5e3cb8f11f12f161f0846a97871f7c42683e110152f0618183b1064d2efe35e85650f512ef64e8898097771ec43d785950b2e0d0c0bb8bb98a2201aa5dbc6b30da52ed63e0884f0fb12ece1ee806a972b141c5ca4bb1856609d25d7c93d137a24ba5cfc541173d2eb63c3854101152eae35a873f0e6d2ea611687250e0d2e9e3e187be974b1ad43a28734974727045d0c9d113192e7e16c808a973b1b1c00c4b9b8a120a840354b998eca2c325cbc2411302274446b4b958a1220225c9c27707392e464bc8b8f938a26ca5c6c0fb01f22e125c5c3510dca2e264848b87933e261a5c2c225044e2d1e5a38004970703141954b81873606842fa4b7f828217d25bec41d07352dee43e897c96f303d41a94b7784460d425bac87911f20ca2436c86d019621ac0024b5f800a080c5af4b738c5e01aa5b8c319063600625b7c7c1109221025b6c89916d7015c5b4c86d11192d9e3b286e496cb21a40658b6390ce00125b0c00516bf015c43389bd11152d764de886696b726c45acc9d112052d5e38d86d296ab23844de894c96a70c4c1e5839a96a3103c40b4b4f8e9e2d361dd87f09697129c5a4c4e5090d2d1e03b886b137e22625a2c89900ed2d0e3f78b4190f6271a59fc7150f952cf638d87ca9677010c1334b3981c2165a59bc715158d2cd638a8af696672cc458b870f16392cc638d871516292cbe2db8b0a96572cac596c5b30b6e2bca595caf90b622c3a594c0270166059c0a1807900d5) (q (ReplayFast.packedGroup 6 0x1ec03c805b00b236fa6d8c8790fce21fc03d807900b601644238db107320e6c6cf8dbf828a004c13e4d9f8bc605046cf87be9b632a0c2fe8dbf109636c45434dc393662cfa6dfca8306360c643f3887900f601e402d805914ee36cc6df81451b8309f41ce4dbf8c5616f45374dbd8952121a43cc5fd00b601644028a8710f20c4c1fa88511b5736c45414879900a0e8c6d5884f10f136de2d98a6e90f32a1c54185fd0fe6270c43c89b31b6d36d63a786d09b5720143f3887f00fa017402c864b0c8e15b46d587c1108e1efc6cf8da1802a05046904d9f80fa01ec5ce878c92b709f41cc487f9b7a29ac43f8db51506368454385fd0132025c4ad869314ee16e452d8d8b14c60eec18087f3138e21ec47d832706520314091836d14f6080452f4d8b8132025c1b28d8a98db1d043cc495b8bfa36845438db51506367c3e08dbd14d61f543ec895b14b630441b68a6314be0eec175870d0e4629fc53d82230e9e08043fc824118da270a4adc70d1b6a2a0c6d08a8710fe19342fe809d012e03d42dc8a770e46188453f8a7b14e61d3c35985630fde27044e3888310f6256c4bd85af1a7f34fc3684dbd9b3e36d454188510f82368454385fd1b7e0fdc20f8a67061237046dc87f314c60e8c1af8dbc9b83270444189030fb233a61b58ce906a536fe6cf8db51506214404d809908d2119c1af83690746298c52f83011b7e271c43d88fb064e080453d4dbf8746368454385fd0fe536f604d809908c220bc2354dbb8132025c2dd8a5b01c20d740914db987621fca6dbcb3d14f536d66d08db3950e17f46d8cd9d14f536be5438dad8bfa35ea6d5ca771b5316dc5414da790f2270c6634da590f2270c3f74da38e1a1f2a6d0c87f00fa01e431586350cf12d760028b5d117d367e43f807d00f219f4310867e9b3b2cf4665c74f199533e63598cf89b372ef44e04d998fe608044e68bef064d365e3cb8d95939e364e4e889969b231fbc643cc871381363e189839a9b1b0c6413e4d8b81c2048a6c4c87d0fe5361e3f78d8590fa2052620cc41138d360e3908d819aca1f2a6bfcc851afb273c44189c11af71d043f74d798eca1aec3714d7786020c9a6bac761101535be0628d6e9ae71274264437186e203841ba4d71835e296a6b7c4890b2d35b66a387be9ad708045db4d6984021b526b3c73d0da1359664389b09ac7033c1954d618e1a1ca453d8a5f0d66334a6afc72914bd2ffe11187a90dca2ffc4d24d5d880a30bc6adc3511ab327546abc9b7120d35564ea8d53936e26126a8c7230fa9353e1d2838099e733cc1a889a5138a24126a6c9b11a970c044d1c88313461ea26a3c013002a1b225ceca2313d21b145ce487f94de34dc537809710fe02646a381211a7535261d187f29a8f21fc537809d0132025c03e8a2300b227a469c86931a8e16d452d811b01d200546a487d50f8612bc2644d49813a025c03e8a2300ba27a424d8723095e130a6a3c3651a75351620283569a870bac1224d3f891234f269cca6f121716c453b487f94de34dc537864d1a7e34ec53180eb14de156c04e8099012e01e4511805d13d2040c1808013002a02c405c80bb02460dac5358d39121621fc4b185af093a126c2614d3980f6016c1a983f7080a0fe45458a670fce34e269fc099012e01e45118d3f0b662a0c08083650245350638684ca9a7f01e451180b1020534f624e84c29a7716d452d4d3984fa0e8269bc5b3150534d617587989a6717f43554d319a3e2a1a697c575028534b631585f099171ad439f876719161b4a695cc7b0da534a65c886d29a4f1f84692c6251019348e3b0880e9a43139c2fd4bf987fe2fe268fc7df101124a636487be910322044944d1d8eee1b8a68dc3f91a330c245bc4d178fce20fa68acb4119e9344e3b38d118caa2052687c30906a5343611e879896832d044bd4d0b87ee103c23383d114cd34263bb86e49a0f0d4411e84389a0b15944344d038c9a17c2680c7450fed33fe1fc835299fb184c3f74cfb8e7a203a67cc2230dcd2fd62028bf499ef1ad43a3848f0da133d63a287f099e70c243d44cf190922022677c40519db0d44624890699d71f8c1cc4ce981ea296a673c6b50e7e1c6c3684ce5800a2344435c9bf10d52db65b6807699c71e9c1aa4ce181ea0d5266fc40301f63376180835299b72d3c5354cd98352100c21e4cd7819a0ca266ac3a50875334e11186e499a30c0c1d28326999f1ddc6184ccd8e4e1c02445c88b00ad332e5a189b496c7205c1fb839890d321a45b14cc98e8a1fba663c3bb0fe533160678328998709bc13985d30ba204bc09a84db09a62d8240dc3ff103524f64de893c87df11f4282849a87db0fbc03283ec998315b42fa4cbf938232f644189cf16a12fb61f28bec997708c43814cb9907a21042118b9e996f144424d4cb587ca2032659c80910160f8c4c64b738fbe1f845928651160926363188b728b9b1fdc4e08883131a268c39a85cd0f5132c61b381c3024132be1f08342995b12ac3804cab93721f2a648c0e1023924064808c910f951a7e34f859a9953163c2654ca7880a2f8a5c7cb8f12f132964d987ca971f2e3c3e54ca38086048264ec5b313fd326e2078c60991b010c08f4c31880a205a610c6b104321c0a608c3650fb130161b287d692fb25dc3b68883139e207a4abc7ef10fb2f7c4e0434f8e1a) (ReplayFast.packedGroup 6 0x10663b7877100ee247420c498783ea09aa4bccb3d0eda1acc11d89b31372393c4e2899f0ea21d4c4bc899d130e38bc6358219044e127413081f50daa12242368491098624cc2a389af0f3e23c41764903874607d419348f98f960c044d989b1138a274447c890306aa0864134826708be07d45c181229ca70e8c2314d3f863634fa728cb3d1c9f1acc4d989b9138a267c4bc899d130e393636987990dca07d416e821904c138fe24e8e3e9c971db435989d513ae26dc4cf897b130a26743688c6b0f2e13dc23684909c93063c0b281c69c8f2be459585bb152a39160218cb09c8709b45d549818d661db457c8b2b0b76216454a8afb00861d3c4c08c6b093a168c40a8e4193aa275c4db899f12f626743688797091238fe2a384c29303260c4c089c513a225e44cb86d30f3207d416e82609c7b0e8c3f84e3b8e9e38d26c9cd93130138e61e583cf01d138de2b18af09c6b1e64719c7f10ebf302c4cc475d8eba01a43af4d6d818235b249cc9bd127138c636986d90d6e1242717c6b31a1138b638e8d349c570c2420783809c53019c03287609c4f15b4315880d198238962f882ad02d22e54035442d89561c1a215c42d010a10aa711c4171c43199c40c4c499892261270fcaaf16262b5417583ff0871387631f863d00d5386e31c863b00d53866033806907d52f6e38887cb17b61b9a70bc345068205cc0734e158fca1fa456f4e1396121f9c5694e1186120fe41a849a5934a1ea262dc03b18b5383e013802b0b2d382e1008e0b1ad53836527808a890b17d42fb848509cd225e4de88969c172f941934e0988fa139a641c6e319061b42703c027005616626dbc847107a107c4324da990f22a0c4af8da914ee18846db4da990f236a2702c6251b91380618183269bfb21243e08db090f334e443c4bf586022de243cc87914fe1d945fa4daf85d61e825fac5fd10f229fc5438bf51c0229ec359874f1b5e37f42448e038da22d0e5a1897a9b5f21e453f86b317ea38043718983138a270c6d74e018e1a33a26fec09d012e34f26f3c70f0da12fd6543887f013a026402c805d0c961ab443c8a7f013a025c2fe884f151629ec359874f0e1e37c43f7849d138e130c4db848912f61b424acc9b712b121e639187c310f21f52533c5b914b521e63e18d39150e1d044af887f0bfa2fd4537862114ee1f6c70087e510f221445338a6b07561fd44e189c5124637f46f34e0194ee2a1c3a08a8b0caa36425facd39150e1d0402e80590bfa15dc32587ef109e216c4e08a8b14d627443b38bf49a73257c312862b1a7137fe4db897a915f26dc4574dfd87ee0fe4420885114d537ee42887d89bf310146fa4df7835e0bac21e4df5860237b46634df383ce1b226b4c6b30e2635a26f8c74f18d6366c3f74def8d761ddc6694ded938e355c1a94deb81b60d0a6f4c92b1219379605f81429a7f02e41cd495f90fe027404c805900ba29ec4af86430c921ab45e28d3f10b22a2c5418a6b0e3610143b38dcc9b6708041954ce9813a025c511807d0992132c24a84ae92bf257c5418db30c6a36fa5f0cbe110292dc66e58818939f0c743df495f9b6621fc4af89cf151601ec03e87c11b621f54391878c943f367c49349cf9b6618d453b8a7b14e617f432889cf0fc6299c3b3873f0d6a287c04689e5190a274c4e28967131e1cdc2b18cc2939f36cc31a8a7712be29cc3288a7b139e29ac5b88a631bca1f641808d0b103227544db890719d1342e04d80991a1537965b88a630f8629fc18085630d662f363b687a9102a2f344d349cf94e619446f283a3080a30bc4ea89cf136e27444c289211bce1f643ee87c314fe1db46b04de7887610e40d782eb14b60db452f4de580b601746ba4d718e521322654c70f18d6355440c495f9b6618d453b8a7310922a2c328885714d6027404c80970ac637944ea89cf136e27444af8921080a35c424e85af01d616e452d812102361f4c6544d71813a026404b84c30992163c3948a5f05d610f43e981231ae137965398de38ca232126f0cd551029377639187da9b6721fc04e809900b2017432386ad14e617f46ee8db31505377e2fe8d9c9bbb2a1c53d884f15161d3c32e8d909bb708b43814ccb99961f2a6ecc40519b9375e4e889cf1bab1d9c40b4dd3983637464e38dcf936e26d43e54dcd902e372e5f087ca9b631f7c41e4dab93ae1e7c6cfc99f133934fe42a86ac978b212c3564bbf87fe205a5cec73f12e52dc604d809906be2f124b9c6b50da5226e5df888386a62e341a84845913601da421c8430f56211243dc97512e521e62fe805d00b22a1c43c8647109e36aa43cc879109e18846db8a8290f32a1c43c841f14d620a43f3887f0bfa288c02e805913d2192c2b688830f7e0bfc5b883130722298c2fd83bb08fa1fcc4e3887b11f60ca4062859691071f9c02c805d0c962a1c2b6887f0bfa01f402e8da10d622e7453f8a7b0eca1d0404e80970e1e1fbc4e089c7110621ec4c0897b1a7e1b8a43cc7e710fe017402c88791b6221243e08851109e2a1c4238a6b0c8e192c6e587bb1b3e0e6a6e5c7410ada17f451189e90f7e0bfc5b8831314c60eec3fc89c710f623ec19480c51b8f12542cb4dbf8b6e29da6d8c8790fce17f46d887b10f8a0e641cd8a7f04da36fc3b286bb1b8e2a1c4258dc98c562caa6e3c7410fde37165d187369b7f))) (q (q (ReplayFast.packedGroup 6 0x230a448c995112121d64ca887490e32654438486f935e21ba464c9af119122ae4d788aa911326bc444493f937e24fa471c9bf11c5231e4df88c691c326f447048cf937a233a453c9b7114d11e64db8478925b27144d24501938a1402057c9c5015d24ae4e2896692232714488491593a225920c6c92b03192276495889c91d724ac48a416392ea058a44ac975112922f64ba896a917725d44b1452f933e14ba14cc99f05311ea64d687a8917326ac3d448a7934e1ea2452c9a90f5114be4a5852e914725242974501928e140223cc92d08f10a664758298831b22f40c6489f917606320b1c8b902c502be45180ae913b229c0574895914a02ba03bc89f00ed224644e807680af225402b488f911e015a43ac89100ad001643a800490e721cc002487190e20012437c86f000937c63878df088331db420c4c838d66320a5c6c03117192e160198b849adb02fc6b64da18aea368265cc03d1971219e010886697b71acc5ed46eb8d761baa735c7e31019399e3ef880c9cc70db47314e5f86da2fca72dc36d194530961898c249ad71c4c6b54bad807a2eb20d8c091036106ce04881b281ab007c06a42ed81260bb2102c0210409081e0108206845300cc11444a5806a1292248c0230921153e04a854e97531b1c5d44041803a0102069c01f01a5392614e8e5e9c5f215c7334e1586be22824dac09b136932de0158cb6895f00f42574557813a155a072c02701c9039e01380e681d3009c07442f781360bda17dc09b05f50bf604d82fc838b02640e241cb8132072a022c0370089073604c81cc97630a145d841c78132071a5cfc03d173d040601c810081ff00e407f4237807608da119c03b0465040e01c810285f3026c17c42178052085a0e4c099039108d601d8234847300ec11c449b8056126a10ac029042908460148210842700a41094e1381323922704c5051c11349670a8e1287df00ac1f748678d661af435f8005040e219c4de88c493871e9418582050da526d614d82f8930b06bc21d497b82ee192c483c06907e9226e44d89b491f30f44692489b930a2bcc42d8e6b0f862bdc47c841f15fa1db451d8a6f08361074045851907ee29b44ff8a39102e27544db897b120e269c44d8e6b0f862bdc1b488a115ea07d438786b31cb61b4a4c2c985133b0da4731498591f2107c57e83f71cd61f0c57b876d0caa20744eb899f133a274c4e289c313aa26dc4c2897b086608ec53689ff10ae38bc57d489b957e0c0444d4e6b9cd626d657c88f9083e2bf41fb8e6d102e27544db89b5167a2bd2736c8f9083e39b2486c90d1256276c6ea4ea39b2a205a735ce6b1d430da45f94e5b8e7a396c733c7e31ccd39ae57a8e6b11f2107c57e83f715f23a7e3b38e9d902e3a6e4ea89b7136a2cf2735c8f9089639ac74cc7250fb539ae47c841f15fa0fdc7358af915ee2cd45f14e9780861322735caf711f2107c57e83f7086608ec53689ff10ae2bec3b6881713aa274c4eb89b7138a267c4bd898513862674717caf50eda1c3c71786b30e9e2edc63582270da21fc41498e6a9327267c4c94e9584921312749c415102d3a46021812298271eac6094c158f86305272ac3690fb923ee4db88fa91f3395457c8e8511f13a3e32e8af0931f27144c74e5586d223e43868af50e1e395457b4e8d8746325a745c16508c93a263e28d169cfb1f0c5f948998f82345a446ce810efa01dc44c89bf111a39f43a6874b00ad3a1e72e89b29d0b1c6c57a4897912e01da741c2a104f93a0630b8e7f87861fca73ec7f10fde0f0c1e0861500ad39ee16282c306a139e620b8659103139de06683c3065139d66e7899a9127015c4b888929ce7180c5784e71874638d2719ce330f2d39be32886031afd39b63b38afc9cd711b4735486b90d60012735c7990f2e0bb427b88f3092224d64b889349cd3180c6bd4e618eee2bf25b4c2ed00ae2da44774933935e24ca47cc8f906d20d9c7308a949c8f021413e4e398eda344247cce39152a23e47304931937e24c247cc8f91cc538e647c8e63008628045958e391c8d399e1e8880a9ccb070c5954e638e521f72730c5bb15f138e60e181231c721192607c729165523e647c8c0f1c8d397e0f182149cb30e64167827c9c970a7413e4c0f981e08ec3e187c115ee2bf47258af49ae7151c6b94e5183d607a41cc4d3f8c061fba638c0f51529303e47c8e470fb623e43948e46930326dc47d832692f321f43f848f99476260417982f508b234fc081819711f21ec463848f993020bcc17a8459147634fc0818197181e2afc07f804315ea25e407587db11f22be2607c313072e303c4504d3f80260c6c05c827d072d260657a897913022bf47288af71a7e39563e187da9a7f2be451d8d3f1402217472c8e549cbb27144e187f09cb3010c0e1812308c238e60588e389a7f1f8c1e884611a7e06440814e57853a0e62728caf504761db47258af91656216457d874f1caa010c7284e4b8eda10cc53689ff10ae216c57d8af30e9e34444ea89d313ae392c4db89c5133e24cc4bd8985138626744d78bb71c5e1fc43cc88f1044e0a4c176498190a2395a4bcc7270e522bdc4bc82511302396272dc74f15f525e639489791cb32bf472bc853165525e63948af912f239562dd8a9492f31ca457c872715ee10cc53689ff008625e2727c2250d7e1b9248ec5550d4d) (ReplayFast.packedGroup 6 0x3dae2b5856902662d1a7b4cb130b622bf27b3c91312d2330c1bf4f65881e3be2683c30306ee0dac5718ebf081e0e944ea89db11f6355c4408d069ec705dc3214f619eb62c7a7afcc61130a3d7644089da9eb73ae420782231ab23be27accac704463be27abc2eb08713d561b587dc9ea70ca41c089850876053c051817b0272035445588b49ea3103c1a94bcd8d762f327a7c9d310293d363e187d49e9716dc5914f49964a16dc5894f1394562c3a613caff0b6e2c1233bcefb0cee2ac45858ac516362c041818563165e2c5c75c89d513b623ec6ab88a71102309c5738f0787fe0e94683cd071c01309e35d8b150f863cb43a3c5b9153519de33b8377184e3c1c5258efb06061ad47898b09140628f45388aad160a080438f8eef136626c46268c4f17be1b4c1938819102a1df43a38749075e3d1e209841116d93c4e1818563134626c47898eef16493c4e18185631e253c1e77d85771e0e2c245018a3d155a2b0410083030d6a3ae44ea88fb1aae229c2b28567081e0d441a98e010656086c07a83af115b035443888ac9e0f158c7838d51158e1acc5668f0f9e823ae2783c56306063d1c2dc8f0706063c3c7a48aef140a23dc4d186b31aa22c827a4caa30d6a0dac79688a50fba1f0c5c3870d1642088c5b34d518f8635427a3c30316261ad44968f4593a6321214cc1ff074e0b9413782989e87103c6308f4193aa0c244534f35826a2d82783cf0715713c565f6880a984f3c541fb8c271e6a3c8a79fc30112593cf6585864f160129ce5398011001a003c4a94f359e6a2caa79dcf0b13653cd61fb8f351e733c6457a4f358f823cd45558af315e22afc2dc856306062a543ec86b506d6268c57088f714093cde1d289e385d6278a79ac7c10ab616c45578ac306061f5435a8723125a2c344828b769e671aec58a4f31800a24da797cde906a1309e7918c2716553c36181892c984f3bec6138afd15ea2bc455f88190ac63c32613cefb184d3cb61b587d89e571ad44534c279e32156c2d88aaf184e2b0a786cf0d13a53c565958f150f8221043ef8f2995f63c9e2d88b109e4b24545d08cc30e6d3c5678a8f2395aa16c45684f21916604da14cc74905313c5678a8f1f957e3c762d88ac29e371c4c3a489c49e2b0c0c77d8f1515fa2bd457885631e0f3c2c7834f159e2a3c662d88b0a9e2b3c2478a8f178b622aba78ac55d1df6309e18185b50b622a645898c2715ca0dac3ec87c3161a1acc789ceb91e2324b44e94f0f9e0e3c361818f0b8d6a24b249dc0350a461294002893a9e1316c457f4f0793a63ae2782c6bb12593c0e43789409e03193c5604eff95e6193c5784efd91ee1ad44d14c2787fe309c50248b391662d12502c3a514093bee77d86550cba2bfa77dcb130c9e2c225b9cb73161d3be618483509def2c3c3018b049deb14d429f84c89de70fe41d584389de31c745544eef8f962cbc38f85b7155d3bb62a6854b16d93bae6068cf49dd3038c1ef83429dcf066c0a24ee59626180c5844ee3832a071a770c2d305ae07ca76fc2310e153b7667a8b169db714fc29d84869db3018c02f86471c0d3b5e03f80830cf13b560cf81009da706bc3474ed18a7e12ba684c6bb1a113afe75c8ebe9d9f3b14766c74516353b2e5908ec98eca1cd2763c19b02853b1675d8b1a9d8701f403c867c9d831ad46da4ebf985e2b3a75ec9671d771ad43684eb9881e206267ccb1b157233e45904eb7810a19f233dc3150f7d19de33d80870ced3ad6041807f0cf93ace24c84c29d6312542614a539c92294a757c19f02053ab636287009d571c743908b169d530c543df81e706813a9e1a18349062a0842752cb0b0c062c02736c0f5152d39262db8c6b8b762a624e8c9d118d61fba705c59702ea16426d0c3170ae21efa635c7f107622b0c3018ac0984b16dc4d24ba992a6180c4d24a2180260c5c5104a579b721fbc3a78ac494a72c3c527c5b9153d292e56185b71591291e1d8874f144e290e63787f0947f019c0a14a3b8052009c1a44a37807a00ec3854a338d66088c49686e7145f16b41aa4a2b8e421f2a513c2011781288e3878ab29443036c50cc34506860aa410849d193a21fba502c30304020c9a4f4c3f90871278e18483f904460d444efcc430871274656a860315a527160ff8bb693870c044e149bf8e26382a4dec7e91b4126de3878c6a8033280400c49a993fa26a24d3ca19134d269650489a4933f28544cf4995943a26524bac9f512e925c64f6897092d728444b54967941a259a4b2c9f112c9258e4fc896292a728144a949b58fc630924d7c7c31751022e4f4808a929727a44a5494993ce252201bc025006d00b64f0802c923f006c48f49ad805239224d5c2c71369011601280448083023c01780408117278c04540118022022a007c00f01150036006808a803328ec00c49a9946e00624d3ca53003126965218018933f293c00c499594ae00624baca2f003125c6513801892d7292c00c4967948e00624b2ca2b0031258e519801892a728fc00c494b944600624a4ca2100310206040801880ff01fc00c403d807a006201dc03b003100de01b8018805b00b400c491f93be0062041c083003100e601c801880af247c02b4005923e001247ac91f11e923a648f88e8919b247c466407792e201da439c97110e5251e4b88952928725c44a148c392e2)) (q (ReplayFast.packedGroup 6 0x2b1c11183590b4224b43598ac49ea30c247a84f9b857e3c744ea8c3f1f353e8e2e18a8e9f372b245528ee59dca1f2a78ec2bf159a326c5614ee58e3e2b12739cac11586194475c4c33875626124b7ca63001a00440078974857f053c4b782bf15723b946198db89a0f16e455145c98c2639ca15fc96f029e0afc5578aad081e3c7215fc96f0606053c1d882bf15fe103c68388f717de243c5ef89cd070220642e48db89a0f289c5854901876224045874c959df6206215fc96f029e103c78e85b7160a3c745388a3d14063e8415f830307620ddc64a8a971f4620644ea89d3181624444e88f9b06fe156439788a6992b325478e8a71147a280c7d08f9b1fa61ebc68387d89f4b05c409142bf86060ec42078f1d140628f45388af10c2636e44e0890f17be0dfc40b8819186a0afc32c8fca9e3b180c3288db91ad321f440c4bd1830202a409c496f9e3a25bc55c814f17a230ce4e388fb144e2c6a5e8cafd157215b45e88b25076236e461988fd16f62bf42fe85910912354458d8d691641389e35987130da930ce2fe83031f492f461d88e2692df3c742e2814f1f9e2abc2078a75140e290418183b112de271c4e088fb121e2f7c1948381102e206461a815101461dfc0c28c3292df0c0c1d88db90fe213fc5e8861d02aa057c1c0832911f6244a30ec61d10ea25ba480c90116153f3e78e814f081e3f3c7eb4fd9801e25927ebc9ef14ba0c0c1d88fa10caa20644ea89d311f6302c4888e011b720dfc14381d30c2a223c4648cf5040d3f56007899e9f9f3f542b68c951f370c0c1d88db90bfa19547cd88189f430c0c1d88fa09f6f32542e28303076236e430a8fcf1fae20644ea89d311f6355c4888bcf07023edc7e64fd78d0636e27eac30307623f547d0ce81138e270447d890f1f413f5653689ff0b8a0c0c1d88655103227544e988fb1aae302c48883531b720e040c086151f993e8e32b865906060ec47e989c7138223ec4878bdf06520e041bf8817018e3e8a7e9c6570cb20c0c1d88db90fe218545e88b6b168a1dfc40b89d513a623ec4888fcd07012f461818bd09fa31df444b4fcf87622a044808a789f9b0c0c1d6832910ea028c45b81389e3b3c747e4c5b116253c760a7840f1f923c7418183b10cce20644ea89d311f6302c19485851b713c7655785c51f9a29d4503830307621dfc78e88169f9b2abc53a8a071482171418183b11f9630d478ec9d513a623ec60589111f5e0eb46dc83810c323c74458888a9f970c0c1d88891112e22dc7e58db90fe2186430d888b17a30eb41458bd111ed3f2e18189c7138223ec4878f1d07013f263098db9192b32544e0432d81a20cb278ec3031f5e0ca406581388cef2e1c452414f86ee19dc0a78a6315963c747ce8abe87cb1f843158809101a15b41f28e249f8f1f0c3854fc58eda2b1a7e1c0a106a52ca635c86b710d5053e33b837716522c4453b814f1f3a2bca0a7cb13155e29d45208fc315ca053c5028b0a829f0e941ff830311ee313c4878bdf12460e041bf8817103210ec0c282bf0a5a053c44b88bf0b6a06ca7e1ca7714120c0c585820119661cf438e86b50da625dc2ad89a28abf157c2b0886a9e0f2bb41ff8f0718c12ca62d88b289f670e947d94efd9dfa0caa7e0c9a312ee1b4a7dfcb7b0da53ef60478093048d0b0e15c82c3048132ce3f08cb29f771db45744cb58fc218c465a4fb99aa22c527dbc18106a53ed62af86c1114d3ece067898518b20ca2267c3ff099e2062459c3a5035210ea308c0f51519133e4ea88fb1f5e274c488830307fe0e94459838106fe380419480a303a604e445a88b7119221bc43a8207091a184426787510a9a14027d8c55b114d3ebe18183af1d87034419448b393b622044e9891113aa23ec18183ff074a0e041bf83290872028c09c82b311652ca633b8ec316523d2a7d6c19508cd3e9e008800d00753e86194815107012ca63f08b2915722bf4592862b101a0e8c713c90116352ca65948fa08d1f1d442a68796836306c43474b298fc218ac4068809055a15b470383771f4e32143268e27198217c402e807d165238242cc490184021c7c4808e009f57080436c4fa78fc218ac40683a30ada0c0c7cdcfa713a90f961f28bed172a144c2fc8f9b0b313ea63268c849f4f23ec7d2c329018a1652761c6770b8a3b0c5938655156e3ae418189d51aae3d4c576840f1eb60d4c58f87c31e5a03d45504f5393b622044e9891113aa23ec18183ff074a3d4a761c3771d862a2c7ce8afc9d873b0c7d0caab0caa3e827d1c2bf186538963f0880d101238942fa4fa195ea3e7e100871d19153b0e18183771d863e727c9c53b1c113b0e3f0862b101a202415683a306ee016476183eb1982342c0928c611f260e027cec7e10c56203440482ad0ada381c7138f9902e601ac5ca85f91f3702cc7634f998ada18ac2ca4f97844635727cac76716a13e4e47589da875b0c0c1d64f9183c208ca7c7c76d16a13e3624e89b69f172f941954f898abe15844344f878daa16041954f0793b622044ea8d5711f60c0c7834f858aba17fc6614f839eea24b47c0c56b10dd3dfe20988189efb29f45248b6c9ef73d6c58a4f7984023dde6268c4f0daa35bc1954f758d823dce2b4892c843b088410e8b469ee3372c40a4f6f9eae2ad27b6c7cb16390eb61d681fd83fa0c9a49cc939125d) (ReplayFast.packedGroup 6 0x26404e887f0d5d0ebe7b7900b0606053c1bb83af1b062c8c5418a150c9a1974582862507ca2c5c57c855b04021aa40e18a9f019e3bf27a2c099013a1ab25cec2011739360e8048a2a910b225c4428040875f402c1d78d651fe90ebe64289d31b060ddc1818f4515f2156c6268c4f075e24b2809c54f00ae25521d7ca81149a284c58b8eab04021adc35c8fe920250cb618183af0659404e18183ad1f5e0cac5b2cb6511153fa624787511f553d167f48f44a0231cfc3684fe9950628541f28b050ac63fa2807c3ff1dee3d7440c500b829e402c7b7c40f0ece205c4ea89db187e22047b7500d940a2c02805c8591fea40264d88ffb97be3e527b7ca2b15d60e947b74ff594562c8a0a7cff5159a2b0c32a814e9eb3185c443c3b50fe5053e0a788870fd621847fa8ffb159a3d645525007876640163ab87f09eb3103c40c89d51aae3d641848ddd06d6400e1a980f5151d3436631874f1a1a2eda800c3b30fe1221e7fa8acd1586053c5658ffb10ae195455e8ac307fe20644ed8881154a0bac21e81a908720e9c1d48fff13ae367c4ea88db0ece221a776c5b1157d221e1758a61145a27cc800879f0a9a3bb45b588870082087c12250018e3a2b127ffc1af08791d0e3a187989ffb24c45b581ff1c613fee5258ff58a5e3fd455c8a4716353fd62978ab9029e2c9c7fa885715de0e941758ffa93d30bac4f44ffb96362814627892313d13fe62ad8afc9fef153427e87969feb14bc7a44ff381f221ba7f8c6b31641378e2068b448a5f06c40a7852f1bc63fac5884fef91f60ca270fc54f0f39378e1bb885715ca0ffc1d28de31c3d3fae2078feb1ba93fb660589049fd70ec47f541b18362103c32a83b110323fae4e98fdf9816325a637cc6f1b713f5e63783289f6f15b477d4fb385ce1d5c3cc4f858762325a783c0951dd9325606284cf8bfa16520d8c52f029e06c455b8c951556195442b8aa9074a0ffc51489ef14ba0c0c40c89d3122224ac1bf84cf1f0a2ab2267caa9145227bc52e85c506060e941ff881913a624441bf89db1102275447d8e0111660a1c2674c958caa15dc0d8814f0a5e2adc42b8aa907fe28a44f7881913aa274c4ed88fb11023f947838aad06060e941ff8911070204d4097837f1aba0ca40ec8c949ec3158c4964f0786060e941ff89d312220e04092856d0fc218ac67dc5f90bea3e4c2c841b18a5e053c0d88cfb15f63c1c32a85bf15423d847d0c36b1bb93e6e10c8c6299f7215c67d4f7587fe0e9417584391bc7375c4904cfb9a26276c4408f53191716c457044d787fe37520d8c3030aee33ec0d88a51142e2c1c32884d715da0ffc1d2881913aa274c4ed88fb12222204700832907023f940fb812f026a325226bc52f19f606c458384d715420dac3288ddd1ec1135e7cd8de2836314bc0a784d71916276c44081b11ea70ffc77bc3a51ead06c642b89d511f6355c1818ae3081e0d441d6821b0ca228d453489fb13a624ac4ea8563114e13540d84c9581aa22a47ba88689917322c1ff8c949917053c29788571ded289e1ff881889af053c297885709ae276c4408fe5144e322a789c92d0ab23dda645c9db11023f94571865119162b9a32cc5330aad135e42b8f130606206440b8c350ca2196451e8a7115c60e947f28fb30eea249444888fb116e135c19480c702713c4e42b83ff1def378c5714cfb8a5e15dc18185c5081e33ec63089d51ea6355c5768ef715420dac1a88223163e37763e18ddc9def0c0c5bc4cfb881e15b42e2852f0aee0c0c0a788570fc218ac3b3881713aa275c7a988fb1aae367c5138595018a0d441958329047a0e8c67d87989b673e4c2fc4cd79d8e17e25aec3a30651289e38e8ae692033f5c2f8452f8a5e24045878ab516ba3bdc6dc89c711f6289c58b49018a5e16dc4808aae96bb103c7d0840f1f6d14be66b89d5187e14bc7898aae8a5f14bc59545a78ab62f32297ccd71b6616dc58285631fd513563028fde8363158c4ec887b13a624ac4ea8d5713ae103c1a88353043e169c07c80fb1dda135430085d1036211dc5ae44d596d6222c5a288690ee613542974feb93a60c0c7f4c92d1fcf1ad458b4c8b8402322a7f2c3ff1e970e944c24db39e9615b466b89d511f60c0c31585b7156a16540628db3162d3e6e4ea8d570606103c5bc4cd799ae326c6428f9b1df53f8e360892c9f370ddc3268f9b16213f867e585949fbf04bc2e94fdd8ba613cc2ec4fdb8eee2c7a7ebc19b0bf106c677681b09fa738242fc4fcb82ce02cc0724fb386060e944c283811222248a5adc71904461f2c5ad8ef89f3715b43f0862b0b223c762ca8cc10be23b960b380b3028639ce23e8505010e139a66bcc9b161e16cc5794c9389fe2daa26bc303075e335a15fc3031f65053e0a782bf159a2a9456184d71582180c6498e7313aa274c6ab8fca99272a945648e7313aa30fc77244d7857e053c5668a61145a27cc5618aa50b8a3e6c78e89d513a6355c6a98c0b1222263c7e586150c2e0c24207828b16d6222c4588c9306a63be407880ed17a2086c10f838110d22d143f686c10efa135c39a4c938612103c649828b87661fc4145837e99272a3c20786170c2a29844f9888b1162324c3ec87dd0f861c346f78ac699270c241b58353157a2f446494fcb9816306c7e58fcf881e34627e5cabd151e3cb43e18309081e)))) (q (q (q (ReplayFast.packedGroup 6 0x424a84ac3f919f20d4a849ce1d00d6144c40450919f3a18ac406880907b20f6c289806aa11f23f424487c306d222164428b1aa11b16fc57e506da0da2c6a845c5b5154542264539085938e1fc2836cb270e9e41b2841c47b095d41ee7cf9079961241d62b188a699f324b4482488596421acc1808a8914aa2ae411182010e26389c4bb897f177a2d6446f8cf90dca0d5412184a31cf603ec07a888491fb0c043e18b2111fa2c9c83d836d06d62ae457783bb16361d3c4df48fd86021f0c59087d10f9e1eac83a8ab90446420c56f88fd0e7a2c6c4df8d6b074a25dc5778b5906d60d5407a8aa2a0ef260c37248fd957241dc59082230602202c1d18b1b064e1c4c47e88dd170e41e2841c7cf0f562a2c50e9083101620241ec8e1b1c3a3da2841d0750fa21f0c84150758f9e1eac3d887af06d20db483a8aeea1071cf45908ab9044641dc58d87131ad625dc4bf8bbd11be41e667c9079048541de1008b1aa0eb0c0418f8a8b143a2a8c07a907521062b7c842890506a60fdc83b9086a10b2a8c83a831f1516287462783290746202c4069085210f16d457e50858b2e38747e582a1073d420e18083f9074a42061a98b7596ea241283dc7af154641d407a8301063e1f0c5908b2720f623dc2da8b5915fa0d541a985971c16088c1fb8fcb15720da483e907f95de0fe456f507d8f561ec41cd83a1053e0fd283dc30106560ca41dd8aef16360da41008ab8a0f3127401f84c6a0ef165c2c88fcb1c3a41ce1cd829f074141b618087c316421c3c35987af15122954836841915720da41b68aef15460eec83986d1091241d419488fb138e2d3a83ac0c5019e165c57e507392fe2dec5f789c906521fe406280cf0bfa165457e441986021c3c3598d6b137e088c4bb83bb177a2d64372835506a2061c20c506d8f862c848368acd06be0d8c838caef157241be1d589e2a0db0c243e18b21076226fc55c836906da2bbc55183f9169e03d46f6506b9cea1e5a600c223180141a615d81d904e9419e6c7839f05a23a0a832c3bb0402415a831c6b10f7240d43685061880a0c046f68b4c91631c743a782eb13a6275c6058d9f11621e8282fc71d0d6a1d9c368905d9c5a31344cc4b9d8d6a402c5ce4ffd8a9e3ff44a7505b877e06ac21f48b18e9e1fc41de83bf07561fbc82c84f900e6146c28e85210a3e18744458e2d0ac622c44cd8999184624ac2ec8137015216ba82cc7f10fde0efc1de84f92025415e6ff88fb0da61e94193481b9036365471650178c6a202440682ad202e01ac28786a50d5e114c82ac1950389405e0b78173202d414e2788490a0a3402c368504d94ee003c00689a496bf07ec5af504b87821d6c3f84df18d720c144964d0d8e9e1acc387876d1a1a205482586e3190637c44c18d53004613ec6268c0b13362edc3f88f6f0f2e0584149805718aa1a144aa854ea0971db46868817102a1acc825899b1aa6318c2d4834b114d412e3b68d0d102a14a401a88172096062c38786b30e9e3dbc3cb8897129a41343688b7b13921fbc827c4f90d0a153a826c52909ee19542a74d0d8eda1c3c359874f13aa274c4eb8dff1aa6302c6cf8bb70da22f546318d0d0fde1fc47b787990526074427d82b502c22dac44988ef11960bb45a68204a0971db4387874f05820adc63190499b261e62823c35d114141163c28846a087062c5a2504186a60b041aa503f818e0c1c1944bb39dd22eca5b3c6bb16cd40f638f87caa077003c0088038a073070c0915037804e00ac2cd503589121642819c32b17ca389a818c661102940be2ae85d2a05b1c347b8502b8c6a18845834bc7978e0ca2814c71b15613fae0eb820682133fac0844bf797ee2702813c1550c3940963a08e34a047216c352501b90b63cb2436cfb50d8621b280cc74f0f2d23ae306860f1e8d22fe4e089150ba10ebe47589cc8213053c08483af156e22fc326885506ee406c80c865d1559406e1818767081e205c4ea8d5706a62154326865d01ea2ab454686251ef7070c35448bf9ef62aa41d283ff060620644e9891107020dfc4ed888113aa23ec51486810652380421d8439018a054405181d3050e06940bd82e3202e2aac2ad80cf114e06cc43388bf119e08a46ae501790aa18d42cd85950d5e1ebc25d87d49ef70c0c1bb840f190a27546ab835310aa03d4546836b0fb21f0c5599017179a3dd62ad8aaa875f04240a783af1ef6406c7ba8aeca0433e1c573501b90aa0ddc32690190cba3dd457150198c4a1f843548809101a05bc807c2ad07d53e7e2b686210b293dee2078f9513aa37fc6ab8ef904463dec7c3c71d17393dee42d8fb89eb70e8c70043af8212053c1d78f5b201e2bb27adc8551aa2403c7ad8ae8875f04241d7814e91873e1c49643af90b635447cf8f7a8213053c34083af156a406455483ff1baa0e9418189d513a6276c47d8c3f122222046688329167a0dfc1c0843b03a60a1c0a8817b0212081c0d988c3119540661d78ab7029e216455a901b13e2297c55b83770cba2ab41f29018a037406c0a7501f99ce407663d8c84a0370c0c1bb9017203316cc555501790b227c452f83e5155a158c64289d5114e405635a8ab0a0172dec4525009805e00cc5228ff58402090a7b7c09501261e7a208c4111e8b1dd440b4efd9f7a080453c487f90fe3d126c1c0270056280431a859a90ff) (ReplayFast.packedGroup 6 0x2ed284fcf59213e44263d787b51079427e34087eb1eb2437450a87c1107a1f9476c909ea1bb002c004800721b93d660048007001644244ba8853109a214450489a7133e444c3e589b31362302c627891116b23d6470389630fce211c3d78fcda1b635ea703ca090016002400385bd1b7200642fe8ba90ada381a7acc00b0012001c42689a710a6282418089e7004a006c01483f7083e112c227835106a627e410c83b11b723d6413083810c2a180c4b281811f994426198802700520d141a389f10882210a1e2c87512320f124f8c331004e00a41a28455068d20864f8882122224422889c71b14194426004800b000e442486c511193e220840058009000e44244cf842310a619c4420910f8f5e42da884c4230016002400387c110a22104338819f032a2824884910d8b7225c25cec71d17394426013802506d60462410c7b50fbe1f9441090a59db24292883c331004e00a488351059a920d1a410c7e500be20c441087df0f6a27c403181bb22071aa47078648a163021485850ff970e26e459f50f98e2e43e287ec7cb134626c24f8d10905a61e1c16b800b001243f436490ff220628340058007001225ac87d89f1142943fe50683310ab243fc3df4c1f8446307c51550ff8016002400387c121fe267a87ec00b000e00243c3896b141a43f43f389f90612001c004800b220a43ec4cf51098116150429b91089717088c5c5510b8662009c01483e1068d442601580250985441e1af8344a207002c00480070612440c20f896293e31c3c012802921f227c41b4872904cd4416428870f0fce27e418490f913e21ca460951038662002c004800706120c044b189f522030f2c1cc50fd8016002400387e521f943fe2ac802b004e002c00480070ab6158c00c89530b3218ac2fe8d9d134d43f62b18952a1f71aec4d189b1167d43e63b286bb17fd43de16682f691670ff44594c738ee631ca87ac027004a070c08d50f381ea25c20acc43d02b210e2878c84b1b6143be3b98657102943b608c89eca1d7022c3378c24a1d30b8c73d8798a1cf1edc3d8841f10a643963358840a1c7216440650e181f2225286fc4151cf6205a86ec02b004e16f42cb8018a1b7002c00480070bfa184c7038018a1b330944cf50d7880a0d4286acf8309b9434e2be892c8af71c7c2bd50b78056009c2cb90b68af7080435a86d312ee25fc4d18bef0af60caa868c71f040234a669487caa19706840cd839ca133425c84c81c88323001c01380250246047c0c881028663002c00480070f7a0cc4864ce0f00310cc60058009000e0cc4862c5b3133d42de2d98a00a16b16ec4b850af8b76267a847c6b70d7221a251dc76d1c690cc65068009000e002c51d8975216a28048478971019e0cc44d382ff0e9e42bc521ca43065142be85780070012002c19889a7147625d485b87b1077630244d450af800e00240058331134e1d3c51d897505fe431486480070016002419889a7147625d41d88963216e0eec4d4885b07461d3c4f389e11a1a106450e89f1215e107c1b486710cde118c179808aa18b002c00480070e521c8c4b289bf12d5423e004800700160cc44d387b70f62009c01290cb0faa423c0d2811b1d5e040c0ce88410e46431450e508fa11e0024003800b147625d419889a706d627f41dd836d12ca0bfc175843f219f249447d8327219b080450650cb8012001c0058a3b12ea0cc44d3908f06d627f41dd836d12ca42dc4278a1d080a2834855c74f217d423e85b8007004e0094091811f0372040a51dc331216e009c0128a3b13da42ac1b2903894770c4c4fc90b7216a2804003800900160cc44d382ff00c2017c07a908f109e216c50e89fd07e2103c1d58a3b06a60d8c6ab8965124a27a2847c2ff01ea0c4c4fc908f06be27f41fc83531bd21ec42ad87a90faa283435990c98e462842863c85b18a143165068d759a1a25aa198d0b70f6221543ec87b7216e21546ba880d0746202439e87bd1c0e280417f800b0012001c1988975141a16d44f6836d12ca26fc861cd51142142fe100871d05d6415c4928438a17b16d44b84d75a16e21543d8800b0012001c31a86251402254c85e8a0d0faa3544386872912d6259435990c31aea12842da89ed06d60d944fe897504460bac1008b970dcd35d6359855b05fe002400390bf0b6a27b41b5836513fa0c741118d751aba2872861c02b004a002c34890c19da2130a85fc7b70f620bfc4f389e10036196c32e8a1d10820fdc67c8882a17b42dc42a908ea177048c08f8191039142e60058009000e1c343928a0d173a259285bc7bd1c1e429232cc4c70cb2132a85ac7bd1c1d42ce39187029aeb1edc3d888491082018403183871ae942c6043878ca15f1edc3d890ad883e214442050ab80c2017c189836507e228ea854c48f091a2d82853c9a31381429650090a38b622822850c53b0bf1427e2d88a00a13b0c4c4b1509b87c20f4418e50998326210284bc1950391423e3d887d8a10f0f9c40688110f6e0aac1a04973840625ca7f9c2230d7a3fcc1aa506d86ca402e07083429d8b12842518b4697730f9c1f4806a91fb202c40483e707d22ee2442c7c311fa3b14551836d09122212762d06d11fa1f0c59087cf0f56423c57780f50602421c58d86b309122a2c50e90911612158c84a8adf2126202c39e870f20163b12849c3d907b6)) (q (ReplayFast.packedGroup 6 0x189448d88090e7a42fc5064063801600240038e7b13da42040c8836d12ca0c0408c89fd08020b7c10f83511aae24940318a1d086e269c85789530c4a246c21c50af800e0024005811913fa39ec4f6819106da2594180821f0cba357221bc3bb0871018e08c89fd08020c040058009000e39ec4f6908103220db44b2821f06a2355c49282df0562360c02f8027004a018c3e0884f086e046c0818eaf033a1aa442087df0fca192221bc84f0662018402f800b0012001c0d281b9086e0e8c1dd83a5134e258c3ef8d27028a09f41cf4ec387723b0a840cd831402002c0048007218933561fc8cd4986f0c0408c89fd0662002c004800701d6040c0cb8353033a0fe42028963186e28726c1c00b0012001c2bb8d83134e40dc31089530ac639ec4f68191206e17f408c89fd07760c040058009000e420450a8c75064e0db48668964a1030eec66389c711f630fc45383270f961b2c5064e7b801600240038e7b215d20861dd80cf0c262082045cee7011641de16983a09cf739ec2dc8a089cf739ec2da8d829cf704644fe80070012002c4d3806100be0c7c1fa80f5066200ac0138e7b0bfa16d400c85971f3e1ebc3da8df507ee0fe42028963143a0e6c4278ee7108139ee01580270b3616d4500491b8016002400383a307760e944d3896310aa39aa410c32911f6271c6634119801600240038119142a20844d3891b1b06420485e491b800e00240058119142a2824864910c90430024003800b023228544108a1d123600643f58e7b1ff7017c015802700c6165c81b856d0c8d39ee015802710b6165c3d787d51cf6283248dc119142a16c42da891a9cf7002c00480071aeb1c8c6ba491b941242044f64917844641da0d8c85b0fb904660d88331004e00a408c89f507960d1a293c76717550f1e119870a823306c44108a1d00160024003811912ca28341bb8ffb0a4e245c100871f060210cc3e589b3189a313c195832702ba0f1c14b89728a4f001c004800b134e080438f830113ce278400d87cb136626c4627892b17be2d6419583270312246c86887a30d721adc43480a30196028400c8d83208239ec504889712a6194440a85270bb1246e0ae843313ce006c14b83c712361d444494189882e0d4c0c48818a1d71d647d590db89f61fba7fdc71f19960804180871f0f9626cc62783270fda284635a90d0823304645088ffaa00b0f048024ba9882e03c41a94a11801600240038823216a0d9c5084823801600240038a0910462ea27fdc1191b3a283208cc00b0012001c4d38119216939ee01580270c5639662b6859893f3194440c85d307ee04941cd491990ea246208cc11912b7444c3e5411980120d9c0d883d10fc60c041988061004e00944d88b5913f2046472c844d05e6256a72cc00903620f443f1833100c20094014826104320d441fb8e5893f326c45ac836703620f443f18301066201840128009005203ac1a9835507ee08641cc8261058e09f20d8c82113f239ec7fd90db13da002c0048007133e269c2d98009000e002c8858975143a103c1848027004a00646c18a0903620d9c875835301d6047a875ca1d1aae275475c8fb71c1d436e0058009000e42ba7fdc0070012002c73d89a7104228747fd8a090b7227b4864c027004a001c1b58123023e06dc0814ffb93f2103c1848ffb0012001c005908112e2427c852c92d120a2de284fc6b5141942061b58a109ff7156c6c14e7b93f2208473d89f51ff6441c50a4ffb904239ec4fa8ffb143940e630c87ee9ff70cc4013800b0012001c0148ffb13621f2c1a2835b12ca3f3638f8a0c9cf72874207830913ce278400d83b11f9a0ca447b88fb17be2d6448789c7102e3ae461a83531cf60e041458db90fe2062444b84ff02aa222a7e6c40f06123f346dc89c71382355c5ef83530b4a3ae27e6c00b0012001c2fe8585206e00627acc0f5019e4202508c027004a40e2411c00b0012001c30990db0ada0062410c331004e002c0048007005220847ac909f134e208c1fb841f0842108c41c808b142227d4703c345088311041a34a11800e002c004867312a6158c3378ba90a7e27e432683b10612279c4f0801b1ece355c45383510d621aec10c870b1421352629389f188de1372411c0070012002c84f89a71eb22084198805f214a267c864885313e2208c4ba91130f9626cc6058e0712c63f347738ba91a920e6a7e6cf59000e0024005909f134e2084852899f2192208c4298a0913e225d488987cb1366302c70389631f9a0cc401380250bd23abc1cd85bb08b611548764fcda2261f2c4d98c0b1f99432600380090016427c41090a5133e4324887883ea1bb37a41aa50c98f6a002c00480071042427c852899f2192437450450c9800e1ed47ac8eaf1c1e28042da90f513d94296003800900161f04428883f0f6a1f94852911112e216d486450b78f8220fa84fc8211eb2001c42687df00160024875899f216e1ebc84f50eb909a1f7c3e0883f0842108c045866f141216e479689eca13f20fc210842321d53d66410800b0012001c7ac9109213e269c6fe9102a13f3d6400480070016442484f87c1220742dc4cf509fa13e28243f58f592212210c00480070016017c031883d0fca445c4cf911913da070c88151199c1e170450051178fd6017c015802700c6165c3ec8649222b1124354511186d6) (ReplayFast.packedGroup 6 0xf8403f80811296019484f846b06be0d744cf897120863f3463f50438fbe410a84fc3e1089205c40b6880d21331edc1a1469587c2118c233835f06b60d744cf896512e21c8434a81c11f051a5600383e100fe020404181c72132259c5b189950fbe31fc34a884310821f143c650999a4e254c40587df132a42063e58be18ece19745f0506582da119a821c7e3086140de0b881c69ff705ac0a24fcd9c363e0e2e189a49c83147c8214b638ece1cf40168949123e1ad438d8b63190a205c0c587cb20d626cc4dc8c55189a263c6cf86d30da21cd45d5879903a613dc23782bd10ee01dc5a28845128a239c43584dd17620c447c14b63800e1c6c01e80371c810df61be831312c6103c74f896686fb1ff4403873d005a252448f89670d6a1c6c3b387cb20d626cc4d88c4d131e2f7c75e86d317561cd4642881716c6315427b81d3057a11bc0c5896310ee21141be894521a93b9e3b1876d146e25aa76cc343068e0d8c1084b63800e02047418b629a3f212c68f4e7b87761fe25afc48f091a2d7a71ec5550a2d0b0e11082c30dc9383e0ff81f916c1369e0fd8305065531be6378bc09b0714842a74d698eb60ef43f84ce58cba321261bc71d20c9287642a87d4942b212c4204a0d876e080c1974a099b3e38b2500c3a5060626fa4fec663103127d639f87a093db0864133495b8cba2062411c8570fad05fe0be817f10310cc629e84e682330bac1dd8e3480c310e43f8805f9816248a014c7650f3100961608024804f076c0e88326804b0ad421c401b861a1584496400b81422d82004c21906ad001e01280070012002c00d89f50612258c08c89a700be17f481b8a010c26018401383a310462832013c01b13ea0cc40138029068d208e00380090016006c4fa830912c6046467a89a682330cc4013802901170f5c1a3405f803627d419880270016002400380290fd6022c00c8ffb068e0e8c02f87f28117006c4fa8331004e00a4045910500c3282402fc9c7139a30fc440895b142a017c030408b800e002c004801b13ea0cc4013802913da006c4fa8331004e00a48824025803627d408c89fd0662009c0058009000e00a401283f912c6022c1a383a307ae269c41187f30116006c4fa80070016002408c89fd004a0fe44b18331004e00a41a383d71ff6280450489ed868a271c61f895b142a0d942df8970811704644fe8025080a2874003800b0012022c42589a70e82002c004800700be267c4ad89b31816006c4fa8331004e00a471e83468117002c0048007004a017c4cf811913fa0fe44b18405143a1f9c887808a80bf001c0058009023227f41fc8963080a28743f387c1109e022a012c01b13ea04644fe8331004e002c0048007005200946ab8de9124a26ec4ad805f142900960058009000e0d4c0128925187e30dc4cf801b13ea0cc4013800b0012001c014834501ea27b41b089651f9a1f2a61bc353003627d41988027001600240038029068a0d94879402586a603ac00d89f5023227f41988027004a002c004800700520d1c1d1843b034a046c879472d8fbe1efa030c01b13ea04644fe8331004e002c00480070052017e1a2834706c60e8c7ab8964803704644fe8027004a002c0048007060239ec4f6801b0e5a28742028c3706a603ac08d81a519ca276c440805f19aa01844b14ce5823227f43968a1d003630ec5044c37803628243968a1d023227f46ab89d5187501860058009000e1ed43f187e9134e3b644a98d691401017e00d8e7b13da0c0408c805f004e00941a980eb00c2046a0fec3b703f92e2e212839893cf339411449e1876e0c9c48dc28d087101860d281c90326063c030472d800e002c004872d0032006c504891b0b6e267a48dc01b1cf627b408c805f004e009400387c11c1e3fec3da88492132046c0818eaf033a2102396c01b2145018608c89fd0662002c0048007087633541d18060832314a437140639b4e248a030c39b12c500ae16c842e803739ec4f6830100160024003908103220db44b2801b143a1f0442780610fbe022c015909f00c500ae1808e7b13da42040058007003628744278d831402156c0158027004a3abc08d891b0d324302045c11913fa0cc402f800b0012001c1fb83f9108220fc4b1866f0ce219ac0454063909e1f043ea870d1b621d8c5c590c280c3420400d8a1d109e1f0418f811900c2017c0058009000e269c1fa8063023227f4198805f0016002400383f707f2258c3f38841073619ac7734063823227f41dd908100362874427800b0012001c73d89ed03220db44b28301004e0094031843b034a046c0758eaf1bea0b7e2fe86a880c70eec867401b80c6002c00480071cf627b4840819106da25946c18a010ab60c0408c89fd063e018402f840505be269c1fa90af102e1cb400d83508e5b2414605892d0e5a2d3200dc00b0012001c73d89ed03220db44b2821b13ce278408c89fd080a42bc61a8e23168a0eec1808027004a006c1a98c3701f2046c43581a508763ed449250af8776101418089d513b623ec6ab8881064e0d4411e84369ad3182432e8d69198d0b7e08c89fd080a002c00480071cf627b4840819106da25946c18a010ab60c0442a82df12a6197448d896b04460d446ab89d50ece207a48dc7c321721f5216fd08110aa04644fe8405001600240038e7b13da06441b689650fc2))) (q (q (ReplayFast.packedGroup 6 0x27404b84c322af122480b8a7aa2ab056c21d51538b8e1cd28a8c3bb229f0c041944d378c1e18345b5495f99b629bc310895e99b7336c5358d37151621fc42d809aa29b0efc69dc61b0fe5336e69b8a8b19b6026e04d8a8299b734dc5458d3b22522a1c2bb809d013221e4353864d229a0d9466d514d80f601e403e896f00b20db452f90af185d016604c809700b2048c09080b101d123f617188fca2971d5c17487989a6f21fc4278d3696eb033c1dd830116ea44ea8a4c7751d25451e2ba81410fd217d28a2c3ab0fe1450e0738346a2830ef421c513f8a3e14b43cb512990fe21548948a82a27b07d45db513b880a2de289cc2eb087d44de3908d34a26b1c6c6c05133890612ba898c291087144be425880ca25b2e1c655512b989a339a894c84b2245449e0a0839ea24b1d14369512381362a2a890c3bb0651447e3a78e02a23b18243f7511b80be10ea88cc47f093501760a085f880b7016c02e87611011445e2178398a2270c04887c5631e22256a886ce510465441e08d8595017a040a6d4c56d0f7d336e04c809700f236ea04dccdb14fe16dc53b887f14f636a438d809aa1eb0eec52147098f5a1c226ddc121024602c40814cdb8b6e29dc53d90f510fd026e409807d00f2026404e86a70cfe171432687cb13622f7c4d98c0b189a16cc2dd8a6f14b615b46dd809b14c6252e07085948137204c03e807901320274353867f0ada26cc6278c4d0136025c66d8a871f32164406280d9091212544a590eb03ea080452f8727220708b413250eb8daa1e941954dbb8b76296c2d98a6f0d02026c04c808d00f601e44f2807d1b7621644b78a870e9e412c40c87f10fde0fdc1d183c308c218741b390eb14bd43d687a9103150e441c4d98c0b221717f4664510793622f7c04e80990d4e193461551058992420c265510393622f7c8818a6b013a026469c86a70c9a1db4202881c99b726cc6058cdaa20721646868a86a1eb1c443e550f387ae43b61898398a1b31cfc39a4a2f8f4e28ba86acdef15bd433e00a80e6a19b0c4c1a090c987a60f540354f45856e3d12861c7ef0fe61d541da888a853f1eac3d8839b074205dc14f806aa1830d8c1b28044a17b0b6421880870f1d42e61758a2b17b21e62851c51502ee01aa7c0c5691f014286189900a9e4317c42f987e9031e05940a141838bb217440c181551e4142762118840a13721343ef8787084220fa849c8511829424640b8c3502fe0ae45a250878046008436c5043895200f281dc01b061621ba80bcb3d1722339a7e6c0db01c605127d3c56d214233024b8ca5b001e004400689709f070c041a84f1582e6039276bc35106a6088c07a8a9c92a72a945638abd13c62aea05bc345016e254a47ec2e916d9001e00388fc9d6b001c8484e25800e424a5d9c00717652ee60038bb89c3b001c81d4e1b800e405a70bc0071c4932ce0038cb297db001c7d343e5800e0f92040c00701012e6e0038eb480ff001c03f4039800e00e2041c007010500ee003803a807b001c01e4a37800e28da5b1c0071c3926360038e1a92a7001c70b491f800e2fb2297c00713190df60038b9a80d7001c035433582ee05ac1ce40f1800e259c19a80f10e7a1edc3de803d006e16542c8851316c614bc406891f09920df44a9899e86fb001c3d887bb00fe00e401b88571092215439487d3135207244ca89a512ca04841be8655103642740724b63800e03c43de83350b22144c244859512ce1cf43db803d006e037c071817312e225d4406891f09922d8c4bf88810b76267c42b884910aa1ca44d48995134a259417584051ffd2d8e38686d11f561acc4b2872712d5247e00389670106155c42a891f133d282632e8814923f03c448f895396c626544258c24923f0cd407887b7101a14be15687bd188a1d8219ac63521b2001c31a89a501e2200431587b11dae254c327856312ce1cf417f808101061f546a8872912d61e344b287651bfa2e744ca8975190a02ac4eb8a09135103c619a899f01e218d46124335800e03c431f807f0c6a252c31e83350392269404185570c5600e401e8037123e046c8864335800e1edc42b8f1481e31edc404880f213603c44248855000e26543de807f0072252c2ca859102e60cd424c806b039225d407283d91cb614bc4b140f18f6e203c4cf80070f621ef43dd803b007a16547c18c4f13662cfc07887ca9f070e8c17f80c5066a0ca44ba4ee782d2050a609c6bb114d247e0ba86430b1e130a1bec0071dcd02ae055885910ae4362078c70d0e0e25aa055c00707c2020405580f106be0d6c1ae899f05ee25c403282a70546204440587b7068e039c31a8f8281e302ac1f080f106fa1edc40582a70d2b14543b0437d800e00f4040803712960d041a182a302ea0bdc70e806b04b232dc28684c481e3001c05583e10102204440690870f6e1f7c17b8341132a0964609899f16c6259a055c00707c201fc04086950156410c40640ab800e0f84055846b1f9a1a5403f80812086202c28a876105560d041a487b101e2070c0708c51165503c60e3863501cd02ae00383e10d2a0fdc03f8081005a252448f835f06b60d744cf896512e2410c405873d06fa259c4ca841f12c60c2435a8721167a26cc4dc89b1189a24b46cf8b590da61b442388ef906a608f40fc821f01e202ac3cc886f0ed221127e6c0070d2a) (ReplayFast.packedGroup 6 0x1c9438140c996d621ac064812b113947b618d831912e947ae3c38846a32b065c8ca51e982da07128f3c1a10332300a8f2c13b073d478e0218dbaa3c32b146868aca9e773cec59e48cf919e23128efc223044a08128eec3bd05d210e28edc9bb110226cc60583bf22aa1fe28ecc8731195475e0e186aca3ab26cc6058c98a3a7010c26151d1884610844b751cf86da3a428e6c9d316a1472e207830906b1472607e807ea38f1fbc43e8c2ea38b343456351c383523c1a8e0c26d0e6d46fe5df887d228946f61168266a377103c6c2c92d13a6207a4e5cd851991058e3098cc91392264c5d58ba5138224546cf89c71bfe272c3a286b5223e33dc36987970f3212340e982870a960acc7838b4511c624fc2af886b1762137409a80c909aa0ed43448162a3731d9c56651b7861246d679589c6a36745148d8c87d144d46be3bb8a62a35b0dac2da8a8ea35711ec65b51a9861246828d3c309157546965748ae515ce2b8435986130e9e468e2ad91a1a14e1fba8cfcad7154e2b645328a310831467656b8201154d254e55e8abb0756254a8cdc5fb0be205ac0a1519980ca192a8cbc74f15ad465605c8142a3272af45478abb23230fe46194e1d80b2003470e518da31a2bda8c4c6b32311463e3598de6a31b2c342df8a9ca3171d9456351898e1e1b8a8c3c5c915e6182457f44b9896a12e428b51858432460e16e8262a303141c273517f84f60e628bed17b0bf617c40b5850d0c9545ee29885030aad45e61f785fb0be205ac288864a991b069472d46778cee35e20e5c1c9039605b4646517785b21e328bac729098145ce2508882a2e301640078011001a269a8b7c4af22cf131c264850b093545662108d60a1eb0b2c13450f3808609aa86ec04304d1436616b8a8b80b22a2a82fc5c90fdd28ce3898a3288331d3c20c4109847604224b9c73f20bd1e2e40990d88f131d244b9470980b2059c03547058e121c12322c78901121e2a320c64100ce19127fec0951ff940ee3d2903a8213204c0844e0f8042383a5afc02116bd307e38c8c1e9d8b00d476250d9863e042210ec03304393df65078f7ca0a71ad486c4fe98e3a3fa24e2c713138924ee23a893a9a3b1aec68e4e41812a390276fc6c71dbd39ae3f190f29b1711bc82948858f8222126b0c059001e0034008896a9abf14fc39187009a630164007800d002226a2656ccad18b701640068011001e28da5f6c05918b52a2e0078bec950f16c457d4a7f87a239aa53dc6bb0dcd29de1dd8d7694df004c0724a6b96d6390236ec6dd1a21296e1d88a4292bf0eac4f4405980b229ea43fc0e101370d841a240978bfa1fba046c3b10fe101f63e287e70f7d01ee3e287be80f343744c5405b8f822144796405980f601e403e809b1516456452d895f1a62016c4248851150e29ac02c8d8b12de02344e3809712be026c54587c110fd297e1b68c78811b01f403d807922b2296c4af80591b1625bc04d8a8b00b621448b38a6a80b3026c545895f0f82456452d805906ca1f6c0468d5e90f32dec4e48cc8811b257c02c809b1516016c4248a87011a29dc53786131a6221e46d2899890f3257c04d8a8b00b6214453587c122b2296c1b287db1a6238b4391876514fd016604d8a8b12be016c4248a87011a29dc537861310a229ac698915914b601ec03c807d12de016473d836d138e025e61b8a5e80b701f403d80791ac225bc02d8a871a62026c545895f0f8221e48ac8a5b22de3cb404b8a6b0602031487a516f80b62a1c4af807d00f601e46b0896f1a62456452d808d14ee29bc02c861306d60db45358a5f077639ec100871d20ae271a6b0c09b1516257c3e091591822296a698c95f10f2026c545873d1ac21d146984d6192be026c54588491ac145b61d5914500be27a28b5c2011f5645a65f28e00a2cf21245a78a86a20f078c108491987ae203a1e4c919079102665e484c2812f026404b8079220d3a1e07c83549a7303841a34a839d0e1f2a4afc95f1505016e04d8a8b0fbe34e402d4d0f87f2343a8b2c36101c23a428b1c41f107d2fce1b18bf2a2c31f7c4268c7ea2bf12542c8515d86020d528adc6b903a21b4a8acc08d0b7229da6b0c745150d0b063c188170582448a685c4890da1027649a88f28137027404d4ce9989a1b42533cf2d18a20392485c01501c902764858a6f013a29ac5338a7f1a1a1db454388571a1629fc0468a7719d219546b091579aaa2072533c09d14d6023453b8ddd06d6299a894c723104536266c48816a2471acc37250ed842e07ca751c7450d6a33d436983a303ea0d0274ec1e1042136fe3a9888a94c71014359871304463124372409d8ece027452f84050e7e298a6b8c7e921d9336e3b38a639d4638b24f2c651185d257e0468dbe813b10140468a77013a025c4af876713ca2a0c3e18a7f0caa20744ea8d53136e12746b849e5880a3a724afc87f15062cf44d88bdf011a30ec53b490b811a242a43fc08d14ee1ca43ed836d14cd023604e8099011a27943409129150e336c4af887f0d4e19348918a83109e216c5458a6b14f6343453f87c3185e274c4588c0b14be2d3c5fe8a62a247448c8948a870132257c04e8cdb14de1a9c326887f012e01ec03c807d10a619ac5358a730ac6456424e915709961c343e589b31362302c5dd85af0b7603ac52d811b01c225bc5a78a7aa2b3)) (q (ReplayFast.packedGroup 6 0x1fa42fb8389101d4aae18090f8a5532a3c2dd8ac88df31be40f948298ce61fa441483890bee3e9c1f748298ce61fa44148c5d0e5612ec95486a516554aa633983190fd23e9c2b68499072604ec2f8806b0a7a082441e82af0f5a09440f951e9a5522b2212ac7e9041609547d38499072604ec866806b04be0aba12ac20b06321fa41f791790bee1ee41c9834104aa07ca62ec7c518b920a633987e9002e1c344168829119f17c42b6849b0a1612cc2a248299052107c432867306321fa404383f70912138429883ef1f4e15b47cf83930f7e1a9c8f4870901c21b1c0f381a5055e0b7495392a9119e32ae80b8b18919f1d043588cab16f6418c57388cf08794aa680b8ac4a54f2b2458e8b1716462bac1dd87651c754a962708319002e1fa495285f507260e2409d880f10be1f3439487bf03ce4242952c56d093549a693486a5105a1912951c28f0c394a863f78797253f13e430e529da3d21a9a94dcb8506a14a666868966a3cb43248f25297832e02e408152958e361cfc35a9050a5272c7c3048b0287e7019c03483f2a5231c44896912296ff15d45bf4de38816378a935c00f24d54a3e28585110d5d19de35d867681170c4c045528d8ada3e9c7e947fd8ffa0d1a945c493098a140c243528980d60f7c92951bd841646f2943c71b1ba22d3a942c31113454a0e3dd8344a503083c1a451c3a38610f279ac12f1e6949fe1f784c4a4fb3e1c39f905ca4f70ec40469279875e0e02705c5971c16039293bc5fd0b2149d63498590a4e71c9c90e50f18cde43c2938d24106fd49be1798260a43b1e1490e526d877610ea935c00d00222652934c54303420b6400752678a6e130a932d1ff1625498e464888ea4c347041cc525f85d638d292ec16f0389496e134826705460be292ccc0b1a7d495e15182f69b1b47ec2ca46df83a20aec14386de8ffb0c5c18a8994866b14543fe8857066a119c231817106d601ac150839d0732384c0c7831b0c4a051219ac5150ffa0a9c035816b066a0e6c1638d8ca4ab0da4231846505ea05c40354fd18efe3f42929c0dd0685494630485d6a123022403582fb0eba0aba1efc3df07ba01aa649c51300d5233e18083bb124a23ec19480c51246302c4408cc70bfa1ea42ac857f0b2a2bd236fc229119e081a005c4050dbe1af40054291877624944e389d5086e10ec5a68cc7052242440ad8c9285bf0eec49289c70876331c0d282dea49f0f643f187bd10160a847fd80c1073d49362b9857512d5492e21c8c59064d44be31a87df225d415635790550d49057e40588090c7a2ee2005c3bb0602205c4ea89d313b623ec6ab8c0b11020d441a98cc7169a2784194802702be13fc00552498fc61efa923c72120d51a561f087b10f560d044058c7f05561a52894c7c32251378666c8f069a6f1ddc6f08d088827082c1a0437b93aa274c4c788a706f61cda208c9b31362302c5ef84111a6e104c475c7732061104e209900711d6225c8614d3793622f7c20889b31816401c40c8c350cc6225c5a28d372185491602284c2a48718d468f524184da07ca91fc309134548f64d98b3ca4771ef410683e7068d48e63c3883ea46f0e7c0cc8144a46b1ef40718346a4670f3c1e6806aa463203c917c3db07b201aa916c4d316d90dc61a08371068d48ae35a8cf50e8a3712898c7b50f5e1ee43c288470a7e1c2a822c7b50f5e19bc8224297852e44c248dc293123548a64e989111c55489e0a2806b03320f64912c2790731488e06c8594a4434884558871916294886388871f1565428e58c871f156d016602c90a2a1830164860429f80b20a7a866c0592199001e02c80069d6b016475a4e2580b238925dcc0591771386e02c8e1a9c2f016470b4f9d80b23e72659c05919650f9602c83e4801f0164007400d80b20032008c05900212d8e02c8b62931b01644c64cb980b232e248fc059123d14be02c852e975b01645d6437d80b20df2022c05900892e7e02c8b9e80d70164035521f852e0f127fdc39f073206647fd521d89561c1290dcb0712b62c9a90cc05915160034008800f007a1c1290bc6b30e221b4290ac0590c5a18a403552138f7a15bc2b88345041600e2908c0e102de05c480587bd0b292ece0708bb2a41f1f7c3f08b08a24b1ad4892520d85520852905c0591772202c904c2ab068d3f5602c80111fa9383602c86730cea3832903c223161947568ea87caa19301648644bb380b2402c1a28bb3240b0aa40bb83f0a4070ab41558348a403017c8a251ff8c2633227ecc7230981314e02c80111fb114ae3af8796858705ac8ca41878fce10941cc82d3108d057611187130d66080436a897712fe2ef45ac88df17de448c373835106aa0b0c1208327065614ac0c3828f086a057444b8c52a3fb1ec43dd87071d5a0b5c11951fb80b218cc31b806aa3f30bac7ff8aa106ca1c7421c83a302b22a145288a170d66088c8fc8add062642841a08afb03ea090446c88d7189a2ef45ac8bb70daa1b9c1a887510ea611b481d888ea3f31acc66c843902b23be41d389091b3e2e1c37386e50a561dc47838b450f421d445b551f78c9a19cc8ab8b26a3eb20748f9cd552245455e3b6915718c534a638d8d28a3e30164007800d0022258a74cc369113a2b346fd8ac70e523a643ee51ef9a1a2b1274cc85723c137ee3e18e98913b1f046fd412b8f86) (ReplayFast.packedGroup 6 0x1fa4128801707ee1224386849b07de019c034850b097e12cc99081a1001e2fb413d841b084a4c6c12e8729266a246499790eca66b1934994cf33264a4cb4414c81913aa37fc808425d8342003c212827b17da193418c87e900260fdc3869329123203a499781f303ea085c12e8103023e424499888290f964cce2da8a9e90533ccc4d989b1189a2f7c36a882910394cc69328b24a65f1fa43dc880f071217e2994c64d07ee1c345b8d2df16e2499680b8b1aa3ef2c9c58d91f724c94c6e13d864d06321c3439186c70e4e42440f981f5263616cc58b8ab512e62baa98dcb1b164a1ad498d532186321fa41fb870d255a17cc2f8813f07261ee43d7800f17da0b6420d842503e63b7c0fa93210e524c947999329265b2ac458a932b979635546f753298daa25dc5ef8bcb15664c9e4b98ae8a64b2ae45938b211d9e088c4bb8bbd16cd4c8e5708af515ee46bc55553219656217c3525265a07a2ae266bc017002649943d987b909360fbc0338cd70be14c7640c88170eda4b52979c10915914ace3358b2aa4cb094425980170912126c1f7931100ce4bcc0348013001e050c16c85f3256649942fc87af1dbe19f498e8729042e431c215531f95722c9c58d8b2115be2bbc1758765075638ea98ed31d101e202442c872b0416386298ec1f507ee4c7a932c64d001e0b640fa83f70e1a1eac3f08edf1e6610ac9908729042e314442d931d0daa25dc5bd8bdf13923214593926515f94c860078edf03ea4c7e38693179e664b7c98d9316a63b2ac458d92e716294c6e32686d512ee2f7c40c93198b662bf296fd2df16494c5e57a8b1b0b664b7a98ac97716f62f7c4dc88190f962c92959c013028617cc00782d9105e20e43358edf2566303c10b52b384164acc395531386124142979d2f3262306840cc85f38be61ed42fb52f3801e2fb497982d1261f1edc0f952f38026003c5f6814305a217e43de81f284a30944979930d810e02242185307a60e4c2e0a78adf15ae343456c530982ce050a983c14f15b94bce979856d04a2021c00987e51f4e4c160a181670b294c0e6738b18991f0c0c6474fab8e8202345538fab15ad45ae1d8916aa6031f1438581eb0f7d4bfe35284510d4d4bf65598ad915d23bdc563502585d61d9481252fb823e04840b680e8a5f31aec57b5207a40e2aba97bc7e1123e203a97ac55b15a14bce1288089010e005c009849b07de019c0a192ef08614bc636887ef25734ae457a52ef8fca19cc2fb52ed962e3b0459152eb86ba402a974c089010e10ba96fcb17163a2c8c5e58c7b1d8147de5c88ece9d9b205c414c7771629111e5938b2515722c6c76690d1159909463f4831904a247dc2b692d31f4e0e24407813b072620a41bb801309121c3496f864d097e1ca424c859500d6111c0fa820d25c21d042268c8513aa37fc36c8b1515624b9e1118d36a5cb0d8c20952e386c60d0296fc7e9063209448fb856d25a63e9c1c4880f02760e4c41483770112021c00984890be21334270806b097e1ca42ca844703ce08343df80e50f9a10bc9708f7b25b24b7a970cb1914a22a1458f8ab715960576180815ca5bf3ccc3a0844d190a274c4c787670e694b7611191f4a5b34b6496dcb270caa2c4296cc44d25aa343495e52d58caa2c32226ca8914aa2ae458d8b2108322b32223c089010e0abc17d8447089a38546dd80e4a5a71b1c5d352d196422ba45868ab3153a344c7ae8df6a3ef0944414801709121c3424d83ef00ce01a428584bf09661c8c39491f704a94b3669b8b14a5932c9c58c8b110e7e1b44962cc7b1a253cce35a8f32a3ef19a432687e907ee4b240fa821712324b1458c8b1f156e088c8fb52c58e823da440c89d51bfe354c36c92c4a593004c9588089010e10bc7578e1506d603a408f52c5962a37bc55852a7846e07ca952cb271a6e2c7a918cc851ed10956322854484a320a43f492311f4e4b242f6853104a21a9435384512549094641492310ada1fa47d3839307124b242f684e1027601ac25f880f0632122438692c50e56095410482af05ba0bd412892a703e632ac3e5874113664b446268ecf20c64af2962c727258a4b345918b1915962adc39f8a10a59b0fdc386874114a63d2496981f5259a4b5496bc655161d4b5659788cf0d063672969c089010e0abc17d8447089a36ea37bc6f70f7d4b263f492311f4e0e24407813b072615b44148089091217c43268669097e126403592b50c9a1c34964872b04120abc16e825f05ea433495387cb25a326cc4d88c4d259f2f7c6428ecea5931d0432683f70e1a1c9c52992c903ea3d24966c81913aa37fc36c92cb965e2c5a964c013055e0bec223844d1d5e0482963c9d71b3e1d9c3cc52c58d8e08343df86f703e54b0e40c92c198f61b42918d2bb24614afe407880907a2218a918c829002e126c285923116561a94353845110bd4af632a8b0aa57719a459552b98c262c2a95bc341068e0d8407352b5964e49a6591901f1631424657a8afd203e2be2467cb0b202e2c3a414c673246220a43e0841f06321fa44678fa70ada0e4c1c4813b0be21efc27081e70e524242467c0170ce648c441487c106321fa4044849b07de01a428585f10bee233c39187290f720e4c4169269046e07cc10b92b398224ac69588a950b722bca958c5b1255f16d454c52318fd24ab42709230a55b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d4a9bfd35506021e2c97a8ad921f22a9a9aacabb157e2a949aa8ac6a6d32b7c9b48b26a1ab2b6486a8aa6a6fb2cac3348011001a16cc00c537b8f1e316a979cadb164a4bcc55a5115889644529bccadb15920c0c3a0927aa6db2b745938ab702122b2a9b4cf8515994d9e5869357155d4d8e56d8ac906060e02961c5bb1521353e1818d4e9e233c445e550c5a6a22bf2220c0890851094612883f70e1a11042b6932f218a1fa494681410712203c98485f126ce106c20f864d09124b0c9b15367888243143f48251251a05049848389101e0e44997848926d24d9c21753698ada1fa42f883f70e1a10949ae866b107200448b88d31134a259c35a87450da225fc5bd888113922d344b787bf0d923094706906d0e4a25c46fb8c52a58719a4935801125854d8e24a8b9aa613382423e8082a18b110499790c50fc24a342238f98a18b1104997856d07ee43149b4843126c64de49b6885b0b2a111c94687ab0fb212ec984536d8c9a4db29bcd32f26ef10c49bac0890cf946768ce8abaa6e73ccc96f8f49263a27546ff933d0e821b44597537195ae2b6c56a8655203d4d862b69360a6df2b2c58f8aa10eee2fd46ac881ea58745c44b386b50e8a4b0a9b6c48926d71c349765369a18a10aa9b3c49501014cbe043932ea6c711042b68089010a38249b0c5f326bf111c2ca5317877642fa98acad7202e2b6a956c3610685431622087e5251a0664223856d0b2911061f7931108824c5486292ad262e20bc9af8857085d4d7e22083ef218a4ab498b882f0c9a1fa498a8251091242449af83d1101d4d7e9569317105e193498888630cd24d849a853178fd22022862d315088209441fb935f218a4c5c9b153658e4a1f0c1e353178c9a12243869316a6c71fa41f78b7f0be215cc6bac9a7132a35d44b350c5a6be0fdc244870d218a19349765361802200347ea901f12cd43163f483ef16fe17c42b990c500314d7e3f483ef26221224386935d002200348b8801912ce1d1475e8977177a16cc7ea87230e52314c6b0935784462d9a98ac4410fd20fbc12883f7084a4bfc2fc85f10712203c98a534d9aae337298ac4890e1a4c54391934ca62b193484890110b663f9a976d31516e220644ea8c3f0f964bb29a5c7cd0f7d1106128844126960fbc988843107de4d7451f9356a6bb19cc2f8935b8ae615d40415357a5de17cc008800d0cd600642d8904ca69711049a587e5033210c251fc011001a28fc24d534b8fca11041f785f3034210c2811cb190d6a4b22220d02308824d2c9ab8cb2a6b3110c3575357888a203a9a5d02307de094497f85f108824d2c2155011a6a220644ea8dff0b66404458b53518b662c929a7cb1b19ce2c929a5c82f101111061f7902304a24bfc2fc85f10c9a0fdc244870d26a24d5c22093178e464d2a7d5c55b1739110604284bf0c9a0b2c16a808909760fdc244870d0cfa4c24220872b262e07d41304441810a1c9c24492b50e82111c16a82d909660fdc38684410e161ec450c9331103227544e98dff187e302c3e58fab15914c26225934e888f02cc984444187ee122438686b10f761b1488c808100d202cc108844708822862223c447103227546ff8c3f0da21f2c58b535787de4bfc2fc85f108564d4697f870d084219ac41c8b2b0e461ca49a88add15f62c7c55b935586124d4e2ad90f8a6a33ccc24487411ada4d1c23f8080a68f1efc17f91a51e721b448288b7b25ea27248a252ff8ae615d4040502385aa0b6425983f70f661eac3f287e10e164bfc8119346a69f1124357502389121c34811934d8c9a4d2e3949328a04712ec244870d0e524ca4992932d20464d2679992c91a1a4b5299ed01116314bfe3f087b309660b5416c87ab0e161f9416584bb07ee1224386872b097e4d1c96f92ff03ea098422584490f961abc4d8933d17be4c7297fc3f7262e4bfc59553478fca10aa9a2cafb0b7a2c4299ec7e515fa16f458953058b662bea5b8cecf164d20a656e8acb15da281455b43f19e421a9a12ec06700d20fc2128d30504a20974997800f084a1fa49468389101e15b470485f10c9a04ec18c841b05960b441fb848916e24b4c99e8f330e1a4d1458c8829164d4d163a0933f103227544e98dff18161b443f8934395ce0eec562533f96362b345778ecf16822d3a99ec49900d64cde10682aea4d31f4c3e68ea896e34c143f4825d251a0e24407856d04a238242f8864d265e003c21283f709121c345b8930504a20974997800f084a1fa49468389101e15b470485f10c9a0fdc244870d0d8e4c6c0fa933124d220646e58b17164a206463d9124a60b09449979305001d4cbe0d0819926414c1699b82d105aa021412e856d04a2004c244870d1c124cf4982933f03ea4cbc394859526124a343f093250c9a3ccc1fb881913aa37fc36a932ca6830bac573532f84ba021416a82d1267e004c1288e09260a4cf499b856d09124cbc386856d0b2a1f840fa864d1e660fdc96f9341103227546ff8d530daa2b5c58a8d1d0b76167c54d88a701c20c0c562534187ee2c6c98a86d4a67f15b4009932f261f1ecc98753058ada4c142f9533d85b2021412e856d002612cc76f87ab265d4cee3a0873f16314ce66ff9124a66f1f94042825d0ada004c997d30525194c8670485f2a6370c6416a90ed84f607ca66bc425084e003a12eccd70632) (ReplayFast.packedGroup 6 0x1ca4391870d0ae637cc9cd87e90bfa0fdc9f28ecca7d319a42a24ecda64a4cec7998ecd272e260c9c153e59c5e0f64217880b106e4f749a5539b8fd20fdc297806b02764cd42fd4df38ae61fa49cd87c10bf60e443df438784a21444218842b0fd20ddc2fe84890e1a126c2b6858f0c564854394872326764f946f9838725c213343f793e79e66271c4e48dff13261b447648b14a7cb0c4c8649393068608343e889289be74cec1bb83f71d9a4b821c3c7e9084a107c3e082fb070e4f746f987bea7bb0c4c9ee43878fd20e1c3df86c904f2335c1578673071217ea9b5c669002120de16882cb055d10c6218849504a24eec21587e9086215cc9ce8251097611fc23d847d0bfa0fdc244870d26764dac41b93e51e663b349cb8b1f164e274c5e553e58e1a20dc393934707ee4f949985347962e1ad49a353e58ece37348fb48378ae61fa42fd8391084a00442a288370f7d4f8e62693d593321e629b5d36b2737109433980109b6b2c6c6da8b26886309449ea939b0bfa188431583f709121c347a488cf08614f86040842ea7bf10bc9cec1a127394f7618c8212a7af2b2c5fa8aa0a73709449ea86210856107c316842703924854315858f0ada1fa42fe84890e1a12fc9eb93dd27b61cac9cd8213063201f29eec29d05520c4c1078343073e0dd494b811aa7af4f5c9cdc6b127354f5e38693d727b71c9c9eccf3327454f5e20f84250e560bec1c3807ca7270c4c9c953d5996e09421c7c76502310e1e1c78387055d4f4e4a98acaa7a30d041a4831701cd4f3e56693cd998a2a8a9e5c14f15bd4f26313806aa78f156c57d537d81024df29e2c17502ee0d1a9e1c353278303d454853bf85b220f2224c44908961ab29decad115fa1e2c55f53bb8c4a2caa8ebc85323ad4ee656d8ab5163a4ede18490f8a76b10a442986ad2767070c9d6d37726674ccc57c53778b7616cc54a4e07862e381a9b7c3a527614cae1d883ab15792d6e359911e92fb2b7458f8b2316b62ada41ccad718362b9a215c25112fa188441c842b03424dda85ec3df068510c699d92b50fde271c4e08dff17be20645b8442b907209444be92150c56163c31085110bfa0fdc244870d086212543948723217a10ac1af83df14420d24106932aa17b053c56b8add0e8a3b32218d36f04a212cc4be856d107218ac90a858f0c4217f41fb84890e1a3d2424a937327464dc439386b1029e10ac21890bd033a06649ce87b70f56381c061870b041a00ea9b7c97d092a09444be8621011238240428511096615b43168839242a18ac2c785fd07ee122425f93ad0e521c8c21593b3276a1eac3e885fb02864654510811f26dd4ed67968c5126dd4ece21582cb05a202141fb844508a2112c1578dbb26de08345108080a6df4c2c5888b270caa4dba9d6c2d505b23d24215939b1e664e7c39387b126e2053c1ef92eb14a5233e32a88cea7371c349d1483984a225f431592150b1e18b4310856d0bfa122438687e527360684417883b107219cc2598bed273e4e8c9d68011001a45c4007911f12cd4eb63ec939f05a20b2c21081c9092a122438684bf0e521c8c9d686c903ce0abc1d193af27632b745768b1f13c62ada9d7d33b0fde4e5c4e389231bfe1b4456b8ae712be2ac29d6c7bf275a368405d93aaa75b020408183152757046c1b753a99c1a4e9e00893a5801e0034612539f8d621c2c799539b92fa15b43f2939d04a218ac3168621091212cc9cd939f274a1f04391842910a220f429e85fb1ada050a9d2c7e50bfa1c349d186b11e661e1439383c6a7474cec9a38b2f0da22dec4e487ef274316dc5885397a6764e5a1e3c7c526020f1a9cfd39d1c1200349ca85faa73b021c0cc8e090bf54e6e128897d097e1f94315858f0c5a18842b68089010a0b642108e09039217ec0a180b902364e6c41e8d6d0e4621929cdc7c114a54d1e58b911f164525f6128851107de32dc88c80150ae64e544be87e10bf64d1c0d084310c4a06849ba53478fc215cc00b8015105e20e440593139772273a4bec2510a22446465b84b307de122498993470c9a17f41fb870d26d61ca439193251e664e6c99e897d163d4c9e559932716294dae32683f726d54d1e24482510a220fbc25984bb196e446498985fd0e1a4d1c9ce87290e463ccc322939b0a8a2c6459392c9156e00444b9819315da216c356539d8ae600549ca85fb262617f49cc87ab002e0fdc386933b0fde3b344e389c10e4e37fc5ef8b71102e1d8c1e3534784a232dc2b9851109660fbc00a93950bf61eac2449119262617f438682d905aa1c2c79993470e524e6c593933d12ee2ef49c1539ba6760fdc766cf331d994d1e9a3939995f616cc591534787de094465b8573002a4e542fd87ab0a22446416c84b305aa1c2c7998489262617f41fb870d26763b363f789c7138237fc5ef8b710da23b32989c015272a15cc38687e50bf6068441d88390ce619ac5f680110e161084799933b268e2b7458c8afb0ab64c4a9cbcc4d18161fbc99e539582d606640a15393a1920d1a9bec00d26fa3f529afc56d26be17d29acc85b26b14e467f789d4a71f2c5c5928b231a1a2c72995c99512ca4cac4b5538d9aaa2f2a9c5c7e916fe4c242f85389801a14ec02ec7e90aea01729c3cadb16463e145645385888a0aba9c1cb1f1bde2ada9c0cadf15fa2ae45668b210606)) (q (ReplayFast.packedGroup 6 0x10fa951cbdf16a2435205cc741192e35ec3b387990f2e058427c92a2807302e401c542da5aa4a62a15c7af0f562402a14cadd15aa184c568542795b20ffc574541d833e5072a12d2d71649508e56f8b2719322bbaa10cc9915d550760cb85f2a81b19b4a0e85f29a2350345df8d1115a950760c786aaa8370bc415754198fca17d42fc86731c11504e68f8edea80b2a7487c8a8ca7f71f94423941f0bed44e6574913915654e7e1dd8ace9d1705a4745438387020e0c1fc840b081a09cc4fd8a35168d4df625d86a6a6a303d454c53418f7a3b8497f506582e6419251fc67326f90ece931820484ff0ecc3f0939b04fe15d42b684bb07de126c0338a3f27b62caa987d341156128fe1d987e104fe15b41f7939b0aea126c03381430bee193425f88090966203c244870d26a219ac34d88590cd2424470c8a3f0c9a15d42b687bd0f5e1ee462d937b25fe3b8419c8dbb261d4d4613f8edf8ada2caa62dcc5b1dbe28da13fc3b327361f8413f80871c122402999c0f91d892f1e5e387caa61f4ccc98789b10f954c3e5ef92c31d7240462dd8aa2816302c401c482787f22b8213fc3b327361f84244870d27e2193413f866b0cd238242fc940b280242444138a3f9e664d44808840f15b6407c56b48278936019c03484bf0e4e37940a191950026202440788590d360fac08d86ef86ea286213fc3b327364fc432687e109121c3413f940109360fbc03385f90dde42447999351261e4042377c1430fc220244138d6c84ff0ecc9cd87e11e3a09fc1d9939b27e219343f0848921221c9c404880f10c64d441f0939e84ff0ecc9cd93f10fc209443398e090bf2502c7cc84b30f8a126c51f806700d21c9c84d87871bca0bf476f827f05b61bbc3df53db8cda167a9b8c61316194bb65a88ad6a5bf1db494cceb915b13fc600692989b6b2c6c7f88db4a53345c46b0800f253249aa950c00d22e2358400789670e9e485a94ac20903e53a7617a81ef041207ac157845504c10fc63a7808c876712241d9856d196e126c25d83ef00ce0fc22cfc5f70d4e063c0a143f18aea15b43da870d280a1934595866b27f50f1e423941f0be10ece244870d078e4bb41f885771d3a4cec244870d0b8a4dc434087271e664b7c32692b50b3e1d9c40a89d513a6275c6ff8c0b272e367c36887f1141629e456b816107664a822cfd33b16362b7c5928b2106121d9494a859f19054b7e3938f3309764cec244870d27d61334998876725be373c4c88734a6e7083c1a053719d3a1224393937096e331ec5b847c785e6118a22ec08d15850fc674e849b07de019c39383f10be217e476387c71ad90fc674e87271e664cec244870d26e20fc4326909126a21d9c40a89d51bfe1b442d98b1687e31edc3938f3307de12ec99d84890e1a4fdc35385f307e2217c22e845b01660d0c99891a725be4dcc58c8afb0ab641429b9d3310b662bd46868af6a6e31c349b98f49261f103c9b84e9d89121c3474e92ed8bfa37cc9ed4e9da82a504a1e3c489078e3a749878f1d0bfa37cc38692ec9e3b3c7494693ff0b294c3e74e84bb09661cac244870d0f661eac98794191be63e7ca0d870b283e4ff49f5541b89121c349fe84bb27d64fdc3538e0910be070404481c301ca004c1195419a61e1224a0e530f9d3a126425d872b283637cc7cf80e301b601aca0c86f5283e4fac334878f05a60204106930ea83f14f470454198f561edc3d984bb096628dca0c820d0bd64fdc353885f08ba116c1a0541b9d3a122438693f50bfa4bb69a38f49119e4bb274ec4890e1a32dc1f78e9d283617c274ece9d283d4ff632693fd26613a7674e87630f6e0fbc65b933b09122caca10864d256a42449a8881513a6302c64b855b0b662b6c58b86b506f5508625d93f70be61a9c1f8885f08ba004c0598a189d3b3a74a0fd2f30b664ef2a0ecf49273f053c9b84e9d893601a43d987ab0e5612cc3858e9d0f6e0fbc65b84bb09121c34595939f283202cc2f9941b8c9a4fee84893510b664feaa0cc7ab0f6628dc76f83f1282f19b4334800ea73f0d141a3825d08aa114c35743c7896612fc395825109121c343f287c5282650542fe862d0b1e48546f993a30d621efc1e387870f0a464c70485fb232a37940c79416878f1f149d186b10f7e4c0441f939f078e28dc43282cf05920c5c05d8213055e116ca0bc11b14a550563f28f1d251a165433a8446a8271f9465b92b387de4acc2f85411880a2b3a99bc0e301b60f7c035933700fd503e1d88382a81b2bbc6888ae4a81717c49ff85f8a813111c1a351a78602469aa03c6551a6d50162fb8143031e500e3538b2aa8031f849468f9927ff066c22353f18fc24fc29fed2ed27f72b6c58b8b230e8a3ae463d8ebaa5db4bb43e593f3136631345b84d159a2a3b029fcc5bf15f14fce2078adc96e3103c9f9487996362c9c43c8b70a7ef12ec35253f59296294a7c7cadd1f1e2c7a9f9cec115ad4fc62f88f1d07dd4fbe24d83ef00d217cc7908545031e004c006823504fe0b6a9f6cad7233a1ad436a53eb8be61a9c0c79360a7cb2b5c1ff8ae6a5bf2b6c20792dea7530804565539b8c5632da8c9c6730cea4ea2766c00d028537ce3108cb692fb2b7457683f912f920e61fc8ae68863332441c442ba3262b0a1c3c35f0685094621587e9070e15cc9ce847f08fa10c412885110912) (ReplayFast.packedGroup 6 0xe840f4870a8de3519c393849b00d2019c13f87e9123212ec12883ef00ba0c4c386946b25661bc41e5839928de020413e546f86261fa41e5839900ba078c7b646f18e4e122438682fd10be47dc9fb86690de225944b3897313511bc618987e90d8e003c118827b05b60e8437885e90f7d4ace3f4849b00d219ac95986a510a639c2a33d467165551b62f483a0a8d32bdc55591af15c147de8fb8b24a8cf09fc12883ef28d612fc24d806900ce1fa448c84b30976017418984890e1a1caca33946304164cec32293e91fe251a413d822b0f720e6416d85f107460b74862864d0ece38d495a546b827e19b42f95469a1da08ac7f854678fd2246433585f10bee1a9c35287af027e214c42381c528ce082c97f935d0f19519e799933b06c21d8c3dc934105f2098410c94510da225dc5de9123163a51762d98af6a8a32c5ca22c5b315e941161c6827b27f64bbc8225337a5fe09f2812cb2716422ae48128aeea5071d9492f50eda1da003a8a1c7af18b64d049bd50458cea003a738c7c500ba1fa433590450bee211c8f5813f0ec6003c62991711a6209f417587411ce20e627b6c3130796411c8a14f1d992e271c1f9cd53187e2d9c7b6427f84fe0fcc3f0939b1012203c42b92831c323c7424d528387e61f849cd827f101e0fa45dc8505288a0e8c404885710aa1f4c1c784890e524cdc9a5940b28a24a0a99bc7230e52517438685591e664c9c99b8c8513aa354c453830921a951969f2932ca66f195456a8aaf13c62b921f9c27f0e460fca75bc14f15ae2a9c55d8acf0ece49f2688c0891d6d17ae3db944487e717ac1c7827f0e524c1c68883f3093209fc394838f06be0f7c51093370b1e48541a4820d28c70204041807f1fe14cde68883f309320f7c13f835f0bd615b412885951296038c772806b0f6e0d0414e82a308c24cdc0e35461963e2c6455b91af15d951663d887d128b20aa41a1545f9a1a2b5a688c38f0bd609fc3948b5b09121c343b38d111f1e27546ff8d5321aa3b049f74b5b96b62c9a2f5c27f0e4617aa9f6cc8513aa37fc9f68ebb1ab71e2c56245eb84fe0e3c244870d0e5217ac65e8be796362b7c5938ab917ce2b32500cab9159a280457745eb87e6126413f8f9f04a2038c03585eb06be0f7c42d90c708c61ec415183408bd709fc1f98f9f0ada37cc4a5872909760e3c244870d263e4cec7998ee50ece17ac9f5864d102a27546ff8d5321aa1b449f743f387e609fc3918729071e1224386937f264932f68d38d5b28b6467a1f9c27f0e461ca41c7870d07e6122499a933b1e663e3c3b392a30fde50a495c86d1197a25da9f7c40f26594a8e4e389c11aa64a8a99acb1b164e2c8457e8b130b3f1acc309911e87e709fc39187290936019c25983ef097632dc1c782510e1a0fcc394835f10b6431c9fb87af0f621eaca0585f91432004c76343f3891232dc1f7849b264a01a4033825d05fa0fcc3da86451f1e167c326933516e32dc4642459f996e4fbc35343f387e608440f181e100264f6c2cf86450cd20b6c7f8545d95be2c8455c89e315dd356e8d38add163e2adc9f982230eda356aa2dc78b158e2a94111876d081e356e6ad8b50a8b31ec43e88344a8af334c552529d9f1e2c9a772c56d28163b949465071810e111a2f5ce090bd6021c298929c96b72b7c8388b2087e75114a2383470aea502a1c7c27f07e61c8c1c743f38fca09fc4248f9d196e20221c7c25104fe4394244870d07e61ca41c7889d00b60d7c9f185fd16b6512658891f98b722a825adcb5b233f467c55d4b5b96b645ae58a8ab3148e2b1a5f3c74f22d52d6e52b89c71bfe354c760935715610e3e128827f07e62d6c244870d0e520e3c56e8b1917ce2c7a1c7c27f0e5209441f98b5b09124f8c2fe838f15ae467456c919715762b3c6168b411cf50e3ea1c89c71bfe23ec1c7916d962a2acc5748a05158d0e3e386933b1d822ac4573838f15892d6e872872916b62b7458c8b11163e2adc576943b07f2355c49291f89e3b15b478e4b5b8e521224386944927c617f45ad8b1515662ba43a7916ca8ab3fb460d4b5b96b6514e558906f15cd51460f38a18a8931c3456b8aa715b2465c56786b30da231344cc94158eca38b29f1c56d28294ebe17d82ae950f0fe457443f384a209fc87287c10fca12243868cb709360fbc03380690e522a1c4288c51108220fc1f9867521ee118c233836b038d4dc6791937115ea2bec5ad8af6a6e316c4a244a87a6e24394799939713064d9c9d78a86a6e34394a1493e326e22bd457d8af7289f2aac5708abf14031d3c5005371a6e251243098b1917cf2adc5768acb0d6608045f38a04a8932c445858aaf148e2b0a9f1c25d0fca019ca22806927c61ee4a05834703ce3b629f1d0e528521f043f287bf0aea51240fa8f3327c62bd457d8ae10daa0eac5a08c96a7c73ccc99d9371289e184c55b8aed267a0bac3b293e2a89f2c445858aaf15ca2e641d5944d85d638eaa25d37115ed4dbe9b78aeca6e34dc458f544980ce1f04a23825d10a23142a23c34706820d9407354458f7a17e44808de4a1cb1f043f2884f21c946c68d88c1aa8871db45df54418eda3dc2a1fc5b315a150f62d98ae0a877088c70854398fe64cac55d8cc7159d50de995939f157550d66e887f2a8673d745df5431944e3eec40a4f8fa70635547c7542f82b6))) (q (q (ReplayFast.packedGroup 6 0x4ec6ba90e50ce625d418c917f001d25d63868975134e26943a089671d7a1ad488f8b7b0c26272400c8b4d1352016c07285949aeb1fa47c985f90276240432684890e1a35d418c8e51073209e413d81f100d6003c29f85430cd23f1c99d8f3309324b248f487ef25723b044bb8bdf246135d67c9805d1ae9316e20c896495072c6c68a8b26932b27546e78b168deb2c7c7608b1484bf1bd462d827f132a09543f482510e1a2a0c7c985f9120204ec963880f04fe1fa412a82510de21bd44ca8c5b15063e4c2fc813b0e1a240496383d900d612641c684bf0c8a1cac95f80130cd2003c115929705b6097c97d93aca58f193418c87e909124ad48f48c9707460e6413c827b00d6003c24c92baa3d3271c4e08dff259d2a0e18c87e909121c3478e827907320e8c1ec8a83271d316e13f8255283204ec09f899506321bd43f482510e1a1cac62d86730cd6003c13d839923d20f64959c06b09322caa8f4c3190fd2506409f8c5b0ce6003c13d83990746122454191439646345458b4a83a6762a0c6554c5b86321fa424485f1078e3c7426687ad04f20824643839904320e8c1ec933b18b632ac811d3e7192d265637a825504fe1c349c5864d1f2601744cf896b132a09fc12a938b1f260174040866b23253c763f485f10bea141409d806a98b73c745914995a882265237bc6f700d51be609f83a08def0f6440746f584aa09fc3f482510dea4a3409f814118b61bdc37c501fa58e321237bc6c706321fa4946813b093201ac13c839905521bdc64346f989124e2c32686f898b712243e283c70ce612cc8a186c7001e1e1c62d46f584aa09fc3f486f10912126c1f784b300d21c9c02e89010be2085c32686f50df24aec678c3190d8e43b4118800e8df3267c4b3901f13291bd63e286730dea1eec37c46f5a2861b1c87686f518b5321e13c81f2947f1ec418c94708df301f418c8a3e84ab15b424d86f10df212fc03383ef0aea09fc3f482551c5e20243e98855190e507497d92b0990f03a4959415d9512295458d8ab902ba2b322cfd1e9164109562b686f90e46167c24d80690de21ca410b806709660fbc25d85750f7a1ebc13f87e904a2518c6788c870fb2408c1cd813f04a9408e1fa836b2561321e38684890ada1be42cf8cf1204615d4391946326761bc424d80690e52085c03380e9097e12cc1f784bb0f7a09fc3f482510fa62184968813f073617cc1d1864d264a321c3f852d18ada095422d924c99e3167c2ba856d0df21c8ca318645093601a43788729042e019c25983ef09761ef413f87e904a251ac9f482551fe20fd413d885b074217a49fb459f8df215b439484bf093601a403387230f5e09fc3f486f104a212249fd8cf121ca085c2b6857501d21ef43d787b90e1a167c73887d310a24ace0e4924d82464ac28f4d13125a140969558ab884ab1ef43dc87e9073639442f4825521d937163a08dc5192d39c63f48841113219cc770878c8df31be4395827f0fd239c42b684b307de12ec2ba86f104a212248a191e9257e1914a3593e9204a003c4d6825904960b6a8f4d4131ce1450e4cf90fba02e259a822d3a9156d39c637c856d09660fbc25d85750de209fc128870d0e5639c4a318645165651ac9f48ff1204a09ec115825905b539c63d7856d093601a4033848927f639c4799856d0f5e15643f49045204a19cc42090fb16462c5c5958ac910a634541dd8aeaa1f71f2c6a691e8a08b15b43de87e9135a2cac1cc866b07ea214c3524e718aea15644cf8975249a28de18090fa8df315b424d806909660fbc25d827f0fd21bc439382171ce2203c1e88a37257e51ac2ba87af0f7251c48a186690df128de2b6849b00d21bc4393821707de15d43d787b904fe0944822897512ce28dc4b289a90ec649f2738c56d093601a43788727042e12cc1f784bb04fe094473885750f7a1ebc3dc9471256651cc8a1547586022e72a39c56d28e62caa508cb19156e284456554738ada19a435386a52766217aa38c081010601fc9bd4e718ada126c034872707de09fc128870d16561ef43d787e90cd639c44298840a263101457446f9a2621ef43dc87e90bee15141c686f8a2631ef43dc87e90dea150c0f9838d0bed41163de87af0f721fa49fd90451ca244c487650458f7a1ebc3dc87e9208a0e840f985e90dea211aa37c98f0e6d519e57490b58776325a812c7bd0f72409272bc7cb1fbe26ca378c27f0fd2094418986f1216a14442c792152192395c9c950b5a16a1c8c378856d0b2a09fc3f490b512320944a33532d95ce1014996546781b6038c189849928ce432403587c107321efc13c86c8a8cf0c4c24c90c900d64894a31542b86260f2c97550b584a209fc378856d0b2a036c071894b06261fa424c90c900d60e6413c90b5133d1bc665b86f0a04b003c11590ec8de309fc12883ef00ba1fa448c84890e1a126c25d84b300ce01a437887290e4640942cf942b07460f2ca0acf3326764f543688b7b189a27244cc8cf5156e2c7ca0a8aeca8570c4c1cc81e3288d4f56799933b162a2c645588ae725721d94175939727a94fee09f867527f5167e00c896b12ce269c2cf89a4a04b01743f4891906264394a3594631e6619149f48ff104f60e641d183cb204a0bf43b3932705b6086437294611fbe260a378c6f116554ace36387e9010e021409f942b0f1e) (ReplayFast.packedGroup 6 0x41ca4b2caf326a62aba37ad0c90626511a1cac22315550e2e790896517ce05740f685111e421f9412887c1108e1d8c12f88510c5648542c7856d0bfa122438683771d6e1254394896b02824cec1c5934b0d9209e41cc83a31e664b843fc89c71bfe354c76086f487174f7418c838b072a02049d7496b86ee1bdc83991ed06364b844b3896b005a252462d4f219e421fa48484f219e42424624a827e9e432f9c0f685110c4218ac90a858f0bfa0944244870d06ee3adc7998879272e1ca44e992d919093ade9c98313053a48925f3c1ed0c4218ac2fe84890e1a4f622edd3a71fa911f65908ab915de2b7c9ab838f971250ea19bd2330739057623e81ed0bbe176c288815d0f820cdc297884910160f641c78015002e11fc9894a8395562bd4570927d157d0cde0ae825108fa43940f685e10bbe14442fe84890e1a0cdc325806502ea05c40bb87290e462f9c54193711d4e2e4e1b292b095074f5499d8f330da22dec4e4837707360c4c66492e0866f11f4391815d03da485423e82510bc2177c19b8965892a0e3a19bc37720e60c4c37b831b092a1ca48f6802d129225944d38967083225aa0aec47d03da17842ef85db0a2209442448b930a5e18c4312862b1506344400a801708fe12fc394872302ba0a042cf909705f6169c0038bb90fa64d2c157833724993abe2d893228b4f3adc9e5459f90ae32ca0aec7eb0c9a0ddc1ec9073136a38bc40582ff01d23abc3e9811f0b3e05742d393229ce3119c3e98460950707b42f085df04a22a0a5c9c47d03da19342fe84890e1a1c8c43c8f33190a4e5c4e94a8384fe1bdc839831b173511f60f68a830c4a11f45954b7187b22e4a541c47d165611f432681ed0bfa1224386866b212216cc9a3447d892a07b4128827f0a22126c2f085df242a188437b9073063611f237bc31904f20e8223ec08123262e6a0f6c4890e1a07b400a80170ae611f423f86f716e22a0c2f885f327161edc3f284951e421ca43918645266a4c1c7638e71010a4b22763d349257939c60a184471dce019476c4b718fc2203c40485f912024d2c1c58ee6950707b423e86f70ae600541288a8316e21f94872941928163b1c0b284bf092a4a5c08d92b097cf1f04428846721ee20fa5b8ca830c9a07b437b84890e1a12545f387290e464cd49948b711f1d2f9e23e8573002a122425d87290e46193438692c70f5639c48638be6a58f1c342fc8e7110b63b1c0b286ae97cf4cec9f68be6a31b150c3c74a83950607b423e85730fd217e409d89010dee09449689097258e19cc00884950e524cec00a84890e1a12fc249872300d63ccc9ea941504ee1b441d18399189a0c4c9ee8999252e03a4157811b231a0b7401452d183da11f42b987e90bf204ec48086f704a24b1c339885100224afc39492cf802e084c96852c7950607b423e85730fd2240437b92c726ea4b3a968c49325754b3e32680110a861ca4964c47f08f6005c244870d26ca4c94244870d190a27544e98dff1aa6302c9c1933b1e664bc2963c49503d94afe18983cb06be3db2541c1ed0ae611f43f489010cd2004412886f721ca17e409d8a830e5215cc872847f09121c343f4864d1ce21f0c3df8313257e321499f8b26a57f4cec4ea89d31bfe302c75d8b19158a47a685a8ae69ce34c94993932d1ca73434a304a838c9a1224386885b1ce21c941b482f31ca62a0a738d1e91ce13db61cc82c708c539c600b80151ce20c4c1e58f6d07320a741084e718c9a005c109872309121c345418493074639c295dd2331ce339c403551e990b6005424b859523d209dc0354e8b9d163b1a533d06514cd48e618089bea3d348cc53387b107311bde0f686f723d2005423e85731e433c849be51f79dce502237bc1ed08fa15cc00a86f723ee1f842fc89011dce203a918c7c5247147de8fb866b23d207b241cc83915ad47de37b84890e1a4ff237bc1ed09261bda6bacabf04022aaa37bc1ed0fd211f42b985f902761bdc6ba501d962e1cfc80e4d7583da35d433591e9892a2caa6bac1ed08fa1fa42b985f9027624046ba849509261c3424492bb00221fa4128806b04ee1c9c8fb91e9062648968648398a3d3005c10991e8a03b2c5c80e8ebaa3d319348f48ac916462be455a8741190a1d9c8578d8715d6184c1e68e7126d62c3a8f4c7cb22ff26c45ef8fa8a0470f34738c277283535d632684890e1a4e3c4d2cdcf13aa32149984975880a2baa44ccc2f15cd1bc63bb913084bf1f044204255860241420f6c25f04aa09fc3f483770de212243868975074607b42f88f1d099a1c8c1ec933b0e52408c97041ed92ea097c12a827f0fd21bc47c9805d0bf2240409d81ed10121f4c42a83d900d6040c24c80e9097e047c95841ed84fe25d43f482551f2617e41c6838b027624041d1825f0de209444d287231aea19cc0078e7103da3ccc99d83a306ee122438691e9093601a439483f510a245fc44c51e99e664cec1d184890e1a1ca424c806b054a0b6c8bfd2e10ec6325c4e38dff1aa61b4437ac6f51d7b334c5584e718fd21f04391934b1ce20aa439482169aeb097c4ba83a30e461934244870d15073ccc5418767102a27544e98dff1816325c99e49a59f260174244870d134e325c3a08b411d7925d612f825504fe1fa43788251101e25d49c58f1d063248924bac7e909123e4c02e85f91202)) (q (ReplayFast.packedGroup 6 0xf5c86980430c4a1f8426194410a2e1cf44018f8d290e3b442b985eb2816026aa20c4e109c612ba62dc6250fc2203c39e8c5b041e324c7c64c5b8ece0d0418985eb18b649be26689d3131e414a7c6c1f5041e1b4c03589770aaa2ef42618f8d28b9434e1b080dd037e3a42535c557098502e605c8a6b1e9136d6901921494d74e3c6d1868101722c6c593874f16421acc50d8a890e1a17144d98c4d1b6a30b453580b9164e2c6c59089b3189a30b43868db50d021d3c3598a5514362a242e2831f21a610cc60587f10fde0a4c0b084fb06221872869c31f01722c9c58d8b211366313461686b30e9e286c544872b04761c34577885f291a2bf47fc93af205b302c3f8914d125a0ef444781d511920812535cacd0406302c3f887ef07860c8427d90d30c390c4660587f10fde0a4c30d83c50622222a05cd38f01722cbc05c938f051e34349d0428f8b6e2c32003c56d1296038459c8007242902e6147938f16321c343e58a7914161a042e289b31372302c6cf94450aee02e2294c5bb15350a3e294938f205a1c343e58b1f0e9e283c5248a7d0e1a26cc4dc89b11816367c5ef87ef0fe21d9c0b087990f2e205c1478f4509f229aa294d38f0e1a51049c7870d0a521f2c35994808a534e3c38685290f9508ae115926e8a5352146868a85142e1acc4d989b9170e26dc63185290cce128400d8b84a9271c34653549195ee16f4586548f961616f457a548d8c4215b49788f9f0b22038c25d9054a91716cc9c7544395da510c56e548982da05bc1a154878c46155435254859a1a2beaa41c56d0c561642053c0a701a952064d98c4d1ace3692003d203000d4a162de8b249f133e249428868862312342be892d06220c3c4344c878632321a7d6c1a11f5937be18086b3040237bc461898285a30b441cd4d2f8606268a2fbc5f11a5e17daa3fc277073151f60e19244a8f72e844bb535d97424d72826c011209951e6919841b08cd230e6268c4f118551de1a4823928e7004c073546586b6083c130541b9a8e0c6c3df54198ada1642a0acad506062b0a5a0c7891682412aa09c6150eb21fbaa04c3d3041e0c4c1a050018eb640029fec08309cd4fee1b381c308d5479618991e500d54fb624e825096ff0c6c5bf53d98f02128c37153d58122024c21e4c53801a314a9e5c51d0dc54f265dc880ea77729b42de8a74844308843c19122a2ab13fc368509780d6070484b5141937622044d98c0b077e45543f950db981631343ac90db242d1b9e01a80330dcd0b9617291409a770f0c69d4da58ada36926b3c70d0912359c0035107853a441a9d7c48f0eb21b429d4c52513e14e5e75187bd0f6e3f7a751cc4d18163a8a9c1c513000d4df60c7816503894dd610091249fbf263c6058cc923322e921bdc9d306f63f7a9b8c0db1cb1316e5a88c5aa6d7021c3368484a6bb133439a53499326275a99fc61b0c32222a92fc3ab24bd4cd65958b3914a54ca635e86e2967315b459c5325a27e14a44cd8d531a3949362b680e324994c4e1d8830306fd4bc62b6862112951bc640c86f110294b661e682a1073125d64ba8b24a5a3485466052cf84460d5a964c4e700b92dbe5b7935ca58f355c7c152b587b214ba951c2231bde0c045c490d6a51304fc00751278636449a816c7672059255e4ab8816a49b48542cc5225a3321cd28f6c5730bea17c409d84e300d546662fe9193899a17c25bfc14116fe41cc1cd85fb242a380c0bb85070c9543de2b692150b21425e70186a896972d2c0414fd5879a39446434f8f86ba4a22757c00d1fa938163de83a09c07188c9e44da58c4216425f3d07324292dbe2728082919f1394008489980d246622edcd8f073e0b4413e438b90de239213fc2a907e9094668e8b1c82bb001c391815c83db0d7c50c415d83da3814128800702ba0e2c3f287c5108e507c3c2884123d607b42fe85db04fe12543868489268e2cac9cc885317cd176e28889bd10f232dc6f9856d0bf604fc2ed48798ae6004409f85fa871707b4702838a8a8b37443f7438b871607b431085fd09121c3443c933b268e1f2c46789b31b4a4ad2259d2bd11310e2e0f685fd09121c349cc934726761fbc4e38dff1d765112003c15d04a212cc3f0854516de12cc2a2859f02ba0e2c0f68511093615cc39483ef0fc217ec31286310a5e005c00a911909121c347018143010a0bec14085a7000e2ee49a582af05fe07d47638f330daa25dc5de89a326ce3abc7fc4ec7a8ca2c6a701c15d071607b4288849b0ae6151425986250b3e0fbc3f085fb0c6214bc25f83d9027e202c0e492970fa604849584545871607b49dd84b383da14441c5849b0ae605741288e0309661f94872917889670e2c0f68e030e52122438684b31f1e1eac2fe85451e6621e49cb89d3190a3b1c863937e9f1f12cc1c581ed0a22380c394849b0ae6005425d83ef02ba17f4244870d22f217ec3138143031e1ab442d854590f23e3c3b392a3086112ce1c581ed0a22380c394849b0ae612ec1f784b302ba17f412884890e1a1fa48bc85fb0c4e04fc03586450a8a004413b909710b64afc96750978c8a4cec7998879272e1d9c993898313321b9410c82db05ba1e62701c1ed071617f4244870d26763ccc9cc8e0328a1424657583bb15913c86207907e98b72b7c56c8ccf159d2f9ea1f8dd3287925ae3f487bd0bc6) (ReplayFast.packedGroup 6 0x2cac04ec75d02ba1cac026870d0fca021c96b8f33293e0a3c43284330aee4cec11d85fd242a4e8c1418dcf1322266c4e387ef16322b743b287370f32414c13882ed013a362a72cc5fd1cb139268f18e48a5af15b431092d717e152ae03385150bed52a62da8afaa94f1f94213807f16ff15d45bf548d87565232a52c4e100d5141e28385faa9472b441ca8ef8a94325bc1d891f09cb3330472c8199088d527e66084471cb1527628985909a933134605898f1a91526e18483b1137d48fe56e923f15f540b627d829302c20f1430e857d2059526607d8b6ca92f003c0088966a92b05742c84d4999923b0467a8745224a008c27d83a302c20a4c1cc888b04da24f439b8d490e752f9e2f08be6a9273b340088d20a91b0c241c0548195622b9ca1d8ad6a47f156c91f51ff886250a495c8745228a2b848ff8ae4a8cb2ac4a1d8ae6a7f319ac31381c10d554fb61b38468a7a3003c6125383a6561fc296bc4470b312f065e0842aa49b019492652858f620d0a862c4230cea210a05ccae518362b52026c04d164a02e48628b13250a2bf4315856d0b221224932526f970e367c3b89123056a1e627d1cfa3125d464e0658b5ea18b013458d8b25218a369489ec489202d407678184dc9f47337c44b4f4f94fe0f92788cf8d09b923d6315856d0fc2203440483d71772144c284940b1cb1026e6ab913a809b013458b80b9165e2c543b6870d01362b143e58f7113722e1c68e85a9146d026e04d83e121a5026e6e58099999e2b9a026c0b90fc21c3404d8099009a2c7454f876d1e9e23d47888af90ada4b5c80e8c2b0912274c72c898f1f96414c26685f891eb23d45874f4f8132026c05c87e10c4a3e8c7a7504793e23e364a188f29e9f02649d64f118b7e2c3a47ac62b27f11a263598bb716be1b422f5c55b1795013638685c50d121cf40268a490f9626cc4dc89b1189a263c6cf8bdf1e661d9c368906b0f32414c642881709ee31547a289f1127e3902026c0b90136026478887e1009a329c2b685951f365062026c70d0172026c04c872b0d123c443b385eb0e7a08ec34087cb0d6626cc4dc89b11e9e31346cf8b8716b20144023804d00a62edc90b87990f2e1b9c4db8c6303f60ad428e854f08da25344aa8869112e23d418382ed0806220a2f5c7e11f1a17ac7d1cf9f1b4a3e6e7e5928c9e9f1db44d989b9189a367c5c38bd5176e485c7b78797136e080c27b851d2025246e54e85c115ed1a2604c809b01721f8438685c502ba3ccc3b38f4f0d1229245078ac70e7e1f2c80b906b1a523dc44d9891b09ee147c0fd898f0ab2414c49689f108de0c1c78146899c923694344885919653e3655f85c1151d3d3e04c80b91e2318ac3128ca7994e3c4454a4ca78b8216f454c46898d1217046538ae09e23170c2e08af28d13329c54945eb9f462b0a04cc0b90e561c34021809906ce17ac3448b1d284a340a726c52f10020bd42314d038e7e321469b901f13aa086416e8dff227a09825e5cf0d1e9d1a2639580b9013217ac344828e923726cc4d8898f17be414c64284cd1a051a2639580b90132246c35985eb06ce010c3448b2b283212646b3876112ee0bd41558bbd1f36098248dc72b017202640ae85eb0d12506459546898e5602e404c8dc90bd70d9c021862510b2070c354866d1b7502662f5873f163a1d9c3958043013225d45e540998e1a02622f5c7670e1a17ac1d1891b1c9a2ba4586873f0f9641ac7b889bb0d122204898843a9c9b246c386876729262b9432a8f7092371c3479987670b8a1a0439f8e4c8bd71d9c38685eb0f9626c45ef9131102d17ae05c891b10c63c4439e85ea9e231f84405491b8e1a3ccc3b385c50d02246c39e8e4da02e1f2c8358f71136613dc28f898f0a9e1cd44a6893d13e1246e05c86250fc2203a04cc9d513ae37fc6a98d9f013117ae39580430e1a1f2c3b6870d136626e46268d9f170e02663cb85470e1a1acc3b68d6701310946359876d176e25dc6268bbd13321b8c71f8796813702e43f0872b0e1a026c58e876d1c9a09441f0835b2326434c4078e291e2222842f5425181360c7c395823b0e1a171439f8aeb163a1db43598975179627544e989d713b637fc6a9898f1b3e220436886d304a2393c39a879709ee246c28e820513e2250c4654e4d81362c743b680b90fc21cac3868361008639341f0938321a6203c7148f11208e17ae1a08adb0bd649bc7ca4f118e7a2c7435981f50da625dc5ef942519093936395804306c2026c58e876d0d6602e43868aeb0e7e3e3478883d715b62efc4ea89d71bfe354c6cf8e4c9e231cfc0218361163a1acc3f0880d101e218c71492f115f2156c9e8834112ea0bfc78853d1963a1acc0fa820f0da601ac4bb85550a262ef49f684c29f1b1cac05c8361163a18ac317852f0c4a2be45dc820f25ae0d042ad82ff1799026e05c872b01360f848698e4907c2434c1ad87e100864e0c4078e291f1a411c1a08349062e17ac18a80e1015645ec1f7848109853e361078f8d00d54e0e1ad83e10a5e083c17a946506820c5411c82d5059e118c40082aea3270d6c1f0862b0a5e18c410793d0a1a72164693409b8172026c43187e11b9220244068bb91f1b144c99a409b8e1a026c6d28f33171e359a04dc0b90e56026c9d64c5ba326414a04dc70d06c2010c8698f3318b62ee49c18bb90aaa)))) (q (q (q (ReplayFast.packedGroup 6 0x271c9a392d69cc32aac570876524bd245e3f287c126763ccc428835f107a1d8c48b93f11cc24d9a48bcaab272e245a9d1c00d292d49ee93d8b1aa68f1acc8c952d7955641bc570527b8d662bf4589874f27e145ce68690c596164ae46be8d12a08f310ca1d4edf83c200ea730d397130539660fa91249b932bec5708ad115ea2bf47308745237d1d7e2078ad08e57021c033862309c217da064c3090d66156c45287a920a22e1c247848d0dc61b9472784a3044e2e340648b448d1315b43158e16858742c4862409d8be20b0c2fd4005813a2b6c58e804d0fca1c342e2872b04763724002843321621a2459191730f5e15b457c875f0bfa184c58788530d5221040e092d68ebf2c8c6bd875f1cb11a2604e8b170e7e2b6c00284331b921d8c58e86b30e5608ec026870d0b8a21341f28af90612156c4d188a70cee22948288977132e2644251926f091e2edc3cc8311051a1a22002c72b0476027456d804d0e1a171457580051dce3b7c04e804d15b62c5c39f8dc921622c7435987e5208e17c49af84cd15f20c444c8919386123ec2823c5c50e1a027456d872b04762bac002862b274601326e4c09d0e5601343868dc923263e348235193962e1cfc56d8b1d0d662c8c8b9856d2212524457c5173964610cc58b873f0eca2b6c11d87e50b8a3f7c4cc879905ba39642fe85f50be213345d28991132637fc4e48c2d270e325c0fa835b07460d242238423031e118272cc765162e1cfc3cc879716464d1c6bd84f7138e27246ff8993185a0c445d5828d1cb1372604e8adb0e5608ec026870d0b8a2bac0028f8d1dbe37228a1c0d123253726026809d15b61714386872b04762bac0028f8d22862c3c58b873f163a1d945408a4d14261f946e485f1099a0c444c8898f1aae354c4cc87970a9635e41849172a2870fe45754dc9813a01342e2870d15b61cac11d8aeb000a3e346e44005962e1cfc58e87650d662a045268a13164645141d58e3b138e27248a18dc5274e0ba46ff8d9f132609cc6168797062213dc237851b13e22514466805710ee001410283fd024e0c1c93d549190a62c3c9f8c30923454ed621084231d5d468e30991a2a4f30c241d5914507f249e29d3c2e30ee238ea9d1cee716554a863b28325954e34d4567409d813a01341928ee78fca212c3128f8d21624e8c3d785751a4e210477392a122ed4e8e312884b1c2d0c9676f8324a5af45dc29e85f6a54314f42f95155a34e24b2823c84d07ca2caa72cc51b04e21a2682382ec8b7b05940e44325813a0c948aa93f126690c9604e804d0fca1c348aa93f11c2e300c4268125283216f41d1880f0e7a0c9495083a528790c963e589b3189e31348d38f3315ae2aec97a86891a520c9407c80ae8b7b16f43e589b31222469c72c468995ae28c456c8a6515a22aec567873f0d1111060438440a54316cc55f5225894635e22decad50b7a2b42344cec30d1145566e4809ca13b021c00a84e5028617ea0b4c2a902d201aa7c6c6251096442470b4e599cb20e02798c4fb22a93b2656286b3158d3966a1f85b3104d368e429909c86231aec764409d809a1f9404e8da31cb24c14026809d1b461cac3868f3125420c443e54d9b9b36448a188c7630fca396411d870d136626c4605898f06223e3442087af1e664cec816d2250fdd3e3616c842320590c4634085c506223e32816d1f11ac20044007800d0032259c184855b20594a863f28e590a6e15043ae815d23a545660b285f69e6301343f2809d1b463964340872b04761c344218f3122b24a843e551599f1a43148ac52a19366302c62689b10b8a0c448628421002247c4007800d295a4a8400c896706121fbc2be902d8d66268a798c04d0fca02744218da31cb2021c0448553276939663108bf127ee1aa40c792d69b474e84026870d1e6252bc02687e52922368c3c6902d010a4e8a6d1c04d292202743f2870d10864e9c7248da313663134799902d1ace39629d3c42108464e9aa48c7e5010e4d7c2fe902d8e1a4cec2a24f319656013404e87e5108220f48bb856d0fca14f42fd85f11ada4e5204ec09d1e624c1204ec09d1e621c34026872b10a640b43e553458d4636ea816cf8d0d0208ec2e283109f1b2ba48ea8ad8862339244d989b9170e0c42724cad723aa2b9a188cc0b189a1acc5ea8cc90dce0c4269ec193033a0482188cd3d0e9e30b490b9145011a13ec534831115c134f66058cc9159e2d3c3598c0b189a29948cb8c2d0fe240b490b409d9e6202749a24c5b9f1a0bb204ec75d02ba3ccc798809d0e5601343f2870d295e39243c694910ec6316c3dc855925fe4d043e5820b1366329e8d38f0498b74cec8be8ca71322271c3f785fd18b64ae2653cd530dc634f465354afa6761f943d787cb1366302c93b87ef25721d947ef54ad801a003c3a78966a17b0d6c85e5277962a512c6644e498e5601343f28e49108d3cc679985770e1a49dc58f8add0eca294450b933b0f960c244d989b9189a263c4968b8726061cd423885671c9e3cc46c552778eba057499d856d0e1a1f2c4d98c0b24ee1fbaa4fc2f508c14e8e2fe935e9c9321942118dcf88961144724409d809a373c2a98853013a1d740ae872b0e1a4c149d1949f0aa6021c3f292ef0bee0594353549f8a72474e8e993aca74717f421889c71aa651749d691e39af234f60218d3c9b9f) (ReplayFast.packedGroup 6 0x18ac0ddc5951dca1642002c0050e5206ea48bc8811e9506ee064800503761f84424909d122d4bf697e8c5998b245b2a06c30315ce2e7455453ef95ae2a9c55d927d159d4e5e39f8ac4a70335b49b75267958a2a947168abca13b06ec06487e1000a212412f8dfd0f8232e465a91770a7a14dc93387d906d601142618cb70ae642729b7c0150aea0cc42fd52678fc2212412f88091c52499a9a9c7e10c5e14bc5dc82ab101506ee00280c90fc206ec9a988550c4a4d7e6938809055a17dc70c87608bef349c31287e1196a247c5ca850f281a17da9a9c0050e5206ec2f2c5e515ae2b14997c78b163517962f28adf159a2ae47fc92dd86062e727d5d415155e3eac56145e58bca053c5538ad5258a3e1a0ddc0050e52001406481bb15b22c8458a8ab3081e473439f8cdb15d14a763f088550c4a349c4048bb90a12143ca0694aaa4cf4c442fb41bb800a03248e681bb10aa349ca438bb8a39b1f842cf885706be32d41f08c7f0d2a14bc608916b8556480c93383409f2f2b7c56b8aa715aa2b3c32a82eb0e7e407a0ddc1bb15be3dd656b8aa7235e2b3a0ddc1bb197f2c2c5898aaf235e2b920ddc70d037632fc55c8ab11eea1db45df86b31e8132fe65f8b1b257a0c247cb4cbf844650ec4848b8718c63da20ddcaef15ce2aa47dd840f0caa4b72064c00501922c7c56c916b01922c7c00281bb253a2c3465f8ad90e522c543a787e50f821c345598e5315d2497c8a28763139a20f442388810fa60fdc6fb8007153932fe0648b2115b200148e68cbf158d4736002872901922c7c58a874f1642001456c870d15661d9c92f8ae906be4e5c8e6531f85d6492a0ddc0c903762c7c56c800522d71ca48b55317948e2aca933c0b501cd06ee002872901922c7c58a874f03761f9400287c115b21c345599267109e20f4628876324be2ba2933c0c915ee156c58f8b150e9e2b64a258f33235106ee06481bb158e032459080c915b2001465fc7290f1506ee0028729000a032456c8b21163e1d9c65f87410e1a2acc92f81bb15d132fe58f874115ee2c3465f8cfc9acf1d04a4b49df93be3e0a4dfce1d001a4bea2f2c14f1575032600280c90ada17943868729137e2b7458c8ab71596411435983031eee260c9ab49bf8bca001439480c9253a4c1c3f287c1137e384c4288cb900b6097c41e875d22ee01140ae9266937f1794002872901924a74983856d0d661d3c8d3919f137e254c9c1932b138e37fc6b38c8f8b2e031452149bfa34e1acc3f280050f821c34428805b04be20f41fb8c8f0ec617f498b83b1137e1fdc54689c71aae2fd298bd1a7154a515c5c48ed6a53b369484bc75d02b9323e2b6935f265e1642098d36f15b903262f291a7253a001439480c916322bec55b8fab159503260028729234e032457a9353156103260028729233e469c3f287c10e1a1d3c9c0813104be20f41fb876301924c5a098c84f10a24c7a064c74f0d661ca4386855b27de414445389a3125a521c0118913138e25dc4c19097185a1b9c14194570762323c6b587f714ba186c064813116bd4fbe2ad892d13061b948d19206a7032b4455f949b15554c5e976874f26fe2a9c567931715754dfe2ad932b0e9e1acc9c18e35138e37fc6a988a7185a1b94181823d15494c7e3a79383138e1acc2ad88a70b625052976d44f15a14a7600287292539356e6ad945ea53b179494e432d95ba285c5288a8516322bec55b8b27208a49a418186b30ab63c343d489a31306274c5f7897704424f641968fe91e8e222c40f8667112d356e65e8b1b1572291c5664a01a6da517c6ad8a0116354a769bf93809ab734346ad52698eda2c9a926c76d16354916a548aa09d8f1d3ca4d425196322c9c82282508bcb001439485e49d5301fc04180812925245e3e092448bcb245c2b68577000a1c342e285e50f821f943ae815d249a369459c85910b2e01142fe862901b6394c75483a31d8e1f34934924584be20f4824c44122ed3b1e3f2909d0aae130c89984810f7e17ec9ca8de52162211a754d33b1e664ec43fa89c71392354c6cf899326ce384c88f8d7906221d94347846f0a46362c5d784dc9ca70d7c44e4e13a8a62b5a3e6c03d010629aa2f2c917000a15b4386875d02ba49346d28b390b22165c314921501b6394c1af83df0bca384c3d887cd06820a8c231846b0326071a2f2d29d0c52394c1ef92151e6615b43d987b70bca0d040fa820d28c6121c24e87650dc6260c5c38c4d13ae30b4738d2ed1635394e98f8e531d8d384e48b80050ada1d740ae859701b616443148b39008a3694926933b1e661c343ec886107be3aa4a31909d0aae130c24e84810bf6384c9ca8e7105ba1d9482486e2a0df2abc8378ae49a4304040614917922e348457d438f871e334a690c55b15ba52440024917922e00143ae815d248a517c6908b1b0e521c349f75245800a1f043f290e5109e20f48589177173e14dc5f98c11248934860028729122e001438681bb1a1a4c7a0ddc85b06be431ca4387af0f621eac84b83df00ca51641a082a308c611ac98681c30376039c22380151a4114ae29587eea92f2aac92f8ae0a8bf517c56f4b5b9a1a2d6a48bc005122e2b7457d855b29231ca49db8ab6a68f354c6694917922e3c8a96bc5b115a9245e002872926763ccc48b8af527e22c2a48bc00522e649ec386891723fe)) (q (ReplayFast.packedGroup 6 0x38ba8f6c7e923d951f63f48b7ea7cf1c5c9ab52518aba494294dc35301f603e494d4ffda10e3ff21c1c3090705416604a9058a35b0d7c8d653db8e824f9a913d46b27b5002e019800a9c63421c71847cd806e1f320a4d227029136de3f38db6a1731c7485c49c3a10e270aa00c69928f94e9e38793a6a4df1c3c9374e4d80b2393251fc7bb147d3db620d8f6c8bb70c4c2ed4fd586323f529f5d40129054c0631093ea9fe300447f848078d8e4c0219ac8070669482e034920aa81f1c4416050678626419a084c31f02112f9e00894ac8bbf177c5f352bf88364afa5a5d35b16950886389822090f31fa443c4eb780d23ada772c58f1dc943b618c90eca3fb005c8fe4eb58fc23ad29fcc85327f1368e3388da2a3cb1fa48f24b6f8fca2dba5b8c7e316e14e26181940ea5cb4e248a35223862a4b928f5c5712445427e3e291ea88a3114484f4e258fc63892790c3771e413e363358f8ca75313c49d451278fd2449a9a0c7b9268124663f1891893e313c44f8509b8f8a426a02cc2ad00b136e61818613214e36e2a1cc36721e54d7e0488093087d4a763b78b448ef71dec1138c64a36f429ca1c49eda872271c2f5d1a7114d169e181935f15ca19542f542df800a0b7c8db8855253a169c1b289ed0fc252163ed87af0be245eca4254a388fa2c82646cd57234e2b8455f94a319fe33540758c8ca64716c4572523f95c2346c54a4cf995be2a8c5778ff9061233e468d519395b22b5497a923e9f2f14243b049ed85be46dc42a88572996001429788050b4e4a741b294d913da2b6456a92f51f2e19545e6820f05fe0d024f6c36529b21d9c7998b5113aa354c8c98af715ea4c8c631820f008627b2a6cc36516421f6c3d88341041e11f2a16c53909914d7ea168bbe8b4f0b7c8db885510ae532c2d3929c9a071c5c95145a79ed23c8c3b385a706da3ccc8d38b5113aa229c021855b15ee2bcc57a870f0caa340a94ec2df236e215495851b785be46dc3f08625253a4d7a8dbd4cb000a4ac48db8f551cc6169a7cbcad70e1e3e5a23ecb1b0e1e11f2a6bd32315f9427684e8b0ca9ab2b0ca69c5b9151d53465798ae1157e2a54a67cf4b18862fd2a66c3291a5e23daa65c2df000a1f04a64c8490fa90afe57d82bf159537b66f69382a98f1c5c5574d058ace3412a62c6e106b1530e3e088510fad53062da8aa0a97f2b44a5ec5b51521510e57b92f98b622c3291fc655179946de1b287dca08f0db43ee4fe59e0a274a500ca01198d37ce5798ae115fa2afc54a83ff1fca3d746304cbd957e2b841d592f9192e34bc4e04cb98b6241ba619c7412345304e22088469403304c4e3482187f22a4a1d6c82715e62b8454a8c33065b310c68d42df85be2c7c41080051972280442d8b190d662b743ee870f06be0da491f8acb065a2adc47b83ac99730b7c57d855b163e2c643598add19722c9c7a094429973208400294ae85bf208416f8cb91979356e42d8f54997b216c0028a010fba2c841af8369197932e641082df10b600143ee835f06d2356c500c85b0fba0dac1b480450f821f948728cb91b46108488a8449098e154c0088df285bf280458a8ad715ce208416f884f163649343a091be85bf2c5441080050fba2b9c56b8e13061220e41b6836315362b145bc8d5705bd2806410800514022b64a57945e9403411c5008ae90ab61d3c8b9d1b722892d6e1848f2a940345cc41080051402213c5ad804307020db49bf87da87031a741c084caa6ff1eac3d785f10bea0fbc94b80431cb61a8c2654a01a2e6411c00287dd06da0d94500870f0f821f9441e876326fd45ce8b98ae9153a1d3ca5dc3ab0fe252e64e394b79aae346aa59cd0d1ff152be3e0884f0fa945ce3598821208e0014a5794b3109e1f3c8b98be916b552ce3599047000a45cc1b187d50f822d6aa57c821208e00143ee91730fb600143d787b10f5605a42fa85fb0d3a52161f784c1090214e425751738ab6469c45389c70e9e4e0a823c821000a2b4457b8af5290a2b8438786b30e9e2bf41d587c10fca213c41e87f10ec6271c4e48dff1aa6367c36886e30f2e122424e85470981409e799892c8703132423d8df285170a2c8138380904300148b987c1104221443ea4b9395ea2afc5238aaa9043208456e8b1f15f62c4457694af057e2b2c1b18365156e2a841fc90471bed0afe5768b1115ba0e9415f8aa106da4ec215fc3f9057d20864108b93295d4bb68c88a9a922f27344409190904352bc48b8ad9162a2b1c4108a4706da2aca48bc91725da52cc58552ed922e4bb42da8a9b06da384a976d2ed122d52d62da8a92a5db1acc3a791a72345245e5688af515e62b8455f92ed169e0db44e68827122e2a52410cad915ee2c345748ac710422a72a59cae5282a2b0c359855b2963429c5a754af800a45cc3e087daa9570c2467c943a9a032b3c573932b1a0150b67d889d4a4ef2c445858b0d1a1a2c4a8b9d173163e49dc4e08bdf285a2c8252dc30314b545ce8b98add15f62c6459392db24d21acc2ad8f41102945cea2f917324f552a6a428af4a92f229c1485491819e3fbe7f78290a8b30c2449689052275514e2ad8a271e1a274a0b4d44b06860d1412e8168a89f0d7c3ee544b8166059c0734215802e0852410c303104142765858af316262b0c55787131bdd03262df8a90800b03243f080050ada) (ReplayFast.packedGroup 6 0x109c6984cf999f24c8a7a1c70f0d661b8c7a184a31f453d0e38786b30dc61a3c25084909e830c0479bcf33114d33e6359855b19f22d3a791caf715ea1c3c57083bb0d6628e453689ff274e2d3c4e38dff185a07ec78bcd531aae0c0466f88a70aca159c762886f0dc61dbc4224e6191f622b26e4c301080a525a67cce55138d33165ef8c2a99730c048d04c338b4e16c482645eb85be19b433491cd06be216c335864d1fe217ac57b8b21162a2c7c3a7929913a6302c2da87f1153a0e8c0e1846b059611922f5c2b1239a0d7c6198cbd0ab6216c4ce87dd0e1a17aa374c6b31b0917ae7878eb90d661afc4ea8a7914162ac49268d571846354c11185eb0dd203ec9994c3390b63fe4184899d21f22ae24f6c47d10b626749aa447d88fa2aec56782df0cd62b7c56c864d15ae1acc37087e10c4a2154404880d0e7a1db45dc8405180a144c2878ca9154e12748ba46e195b217dea2f8adc8bd71e8c2d786e1239511f616f866b0c9a11f457b8b210ab63ccc787447d85be19ac32685eb0bee3ccc23e87670ab63c847a0881e88fb3ccc42a847d1cc633e22fbc6bb0bd6156c16f866b0c9a17da4b2cd0d15cd17de7878aef164e2c6c1d5874f061242222f5c2df0cd619345708afd15ea17ac3f0862510aa202439e876d190a206c4ea8aab1aae536a2f5c2df0cd637221f8c3f116550b261358267059208e21f8d4430bd60afc35d83f1161a2bdc56c8ac7239a2c7c1848c3287e30fc479191cd1e52394c8e6927724f652a42ad8f4287e30b7c3268abf0ab617dc1f88acc8bef2afc8d6889c8bd7510c35d94431e460afc2f585f705be19344f6896516262b9490383091ab930669f38aa893db0afc16f85eb0bee280495849658b6217aa2fbc7c10bee21242d88ac306122fcc4b245f78f823c9c65c855b17fa2b0c30989ec8bd70b7c15f8abf0bd62bd45708afd07fe19348ab92b114020e522f5caf30f8217ac57d884915ea1d9439f8ae10bee30143948aaa980b1c3c7168d9319a517de4138ae1180a1f5c54a923f06c6355c55589251bed17ae57a8ae107561d3c38787f1138e27246ff8d531b3e30b40fa8e610eca31b463283630e52461215fc5f705162be458e8adb057e1aec2f58b1c9797414c67b84dc8bd719ac592855b0c9a536215fcb2b051717dc15f828b0bd61aec56c45eb8cd617ac35d8b2110b626743c545eb8f4a19ac32685eb10aa349c1d186bb15ee2c84a18878b13aa23ec662872f9cc62a722f5c66b0c9a1aec5908ae9163e509c8d9881913a6244439793128017002c86b428b8bee0afc335864d05162bdc56c8b210ab63c344e985eb10b62f2c60c8b1e97972bdc2ad8ad907622c8418189a313823c344e98a7d141e29240468bcb0fe634ec802881909fe1dcc7a345eb944e2ba2145c5f7057e19ac326828b25ea17aa60cc7e10c4a167c86982ad18313a2e4ea8e558602229a2f5cadf063e0fc63b688150bd62752145c5f7057e19ac326828b0fc2189442a8809101a0ab41f88c19923e3e5c289850f0cd21abc9ac84530fba1f6439487af280217e425780151d150fc642a87e10c4a202440682ad07460c7c1f5816f02e60fc42ad8c189b7336e43ea4c1987e20c0c4d187a9125a23dc6f489d31caa3064577943b1571395618191cf279a3066790876d103d0fc65708afd07fe1db440f89d513b6355c4408f531556473c91f428b860617dc15f866b0c9a32f41458b270ab624b44e9926927e6207a145c66b0c9a0a2c65e885b07e2395460c8e63265d30663948c189cab216c6ad8e5518330ec4181831f0f163fe460c93ce87e30c0ca5989a313820fc26f9c045220932f6a548afc85171a042e28cbd051536e644287dc997b156c181831f1b72268c4e08741270532366628a9a85170c0c5708a6d13fe2bf457d83a523620ffc8d98a2709fe274c605891105150afe15f86bb28850afea2185f7057e32348c98c8d25620c7c500814e991b016c95845a7801a00448d242bf9e4617dc64682bf0b4d280602187291dea19f40cf81951cb5169e7e4876d0b4d0afe2fb8c8d14024ac415f8aed1092156c731940c857f0e943e0831f057e212473189e31e2d0afe15f8c7927613236326831f15c232f457e83ff286237cc4ea89db1102323265eca0115f632f44248f36a34b003c00c48ad9aee0ca40fd88ac9e6f2b847318f371555464e56f831f234e464a6dccaed28a62c9a65ec31f104e5342500c7eb140232f418191a50ab60c0c6dc89a3161627045a74dc58a1e155a65eca3913fe0c7c9958cbd192e271c4e487410eca37fc4c983111b8a09cc682892f1b16379c57a4a01a5ea2b3ca1483011401536e731923e8bef0b7c58e86bb05be2c5ca6f94db05be2b6ca7088590bed32ce4c988a48bef17dc65954e186062be42ad8b230762268c4bb89c116661d3c36885830fed537e16f8b1d0d76536ca6f82df15d62b6c1818af90ab62b6c58e87651dce229c59289d5177d537e16f8b1d0d76537a28fc52d0a3e1e72a6fc2df29be2baa8d5c4c92356132aa6fc2df15f22b6c59183030ab653764d189c12169536e16f8b2aa9b31db45e554cb8ea6080c5db549187765242446c77f11190dee3a0837a9fe71afc7f954ad8ada06ea861d0072185336e39f8cda8293004c0a44e1b90aa386a7acc3011eb128fe18d8a3ea7d718ac9f54335866a))) (q (q (ReplayFast.packedGroup 6 0x96442a8625271a20344048e630c9a0e8c1ec922f0e7a19147cb82fd0aaa144c99b82db046a005c25784c10e1a0e045908b1b159a48e455c43818bb6535a0dac37704b20e041ed8cbd036a1c3439491cf089a4f3c4b28dd526763b6c3b389d71bde367c5ba9266836b09641c083db0fd219140da8ff10cd2154ca3e86a128c60c646c4839b07324df413c8e030d4d362699d8f330746497435385fd1b123fe45938cb9159936263b386a312ca3622351caed080a4fca350c553094e233c9f441b587b61fa4043866d027e51f407f81a3036a41f43ea86a10d4617cc9b58e09292d0e061bb8259254632f41c0937fa39e11344b2855b1e664cec3b38dd513aa275c4538d9f0602499a1c0c2590e52010c823836d07021f6c92d937f282e08e2951c855271a398c334866d12de49ac6b093a318a61c4c95143db8fd22154312880d07b648bc2aa9054a8cf519c5635497a8821302640c31b1901521613682daa66f1fa413d838d266e17e2a35c3130fd2363c1cc813b0282441ca23497992f22062951cc531a624a8c6b054539c0647b2a18c0f5152538163f493d51c0a17d2a06c7af0fd20a7c2fa5407810a02243f482d321b20e841cc8265027609fa9f9cafb15963d6455053d5a28e09ec13b91ed01010bc617894788f8f0da43e35025a04a2b329e7ca9d1a1a2a6a4b2d131080a25929e6c96515d105fe0bf843a98631d9c6184503827e1fa4281946aa7630c041f845038d4e140c9b5538d90aa18946938fa3245e143c352527ba67649ea9acc41f1081478656391e115994a9658f8ab704464a929aaca0b148a29e45b65353847209a219ac85706693afe6ac8ebea66704ec168c2d1073d4ae63f987f10e8a4ae2997c1f504c94ca626484c70a16155a96fcacf154e298c56b481da5be3ae4a08881ca5f3337455f52e79516496a95acae5162242d456151818bf646042fa529995962bb493e8ab6a5071d9c37889d513ae354c6cf9189213a2ba28f2c4c708fe459a78fcd3715d134769c68d1c8bb7176c76d87670de2275c6cf8f1f0e1e4276559903b8e7e38b278fcedb0ece3ccc37889d30036276c440840527aa275c6cf89d511f637fc39f92671c5a1b4c75d83011d8628a45af4def95d22af46f78aa886b31e643cb82e90a3613744a288e920d22ec40ef83589e330c0454745db95d24b9c554459f8552085a1f8cfd70fe509662ed87c907e21fa42cf8e1507960d7c78c8851083e530c95f846304b2495a78cc5db0b3e47342f44e4d84460fdc8fa459f8bb61f241f883770b3e214465a8e4d0b622c345618a4114ea2c2c58884191e462aba726c37715ee29b451c889b157e2bd457d8419155532d620f8851066b0cd453f459f8bd2176c3e483f110ae167c1e88a7f196a14bc1538f19213a0da4726846b083a398c0e34f198bb61f241f885b115ee226c57a8afd072a1c3ca034cf98fd23c7a630c745238d250681d89408bb73ccc3e483f119f2176c630933b23ca3c6457b8ae115ea46b4555527b962a2b9c5588b190e2e4a0a78cd1e50f920fc467c85db18c24cec7998f1925f216c45728b99180a2aba91fc76515da301455b51e599f2176c3e08bfc997f0c344374c6186261fa41eb884910162034714852f26a60a8489394468bb717a42ed8f330f920fc467c831307ae488c76d8cbf1232318439e8b2115de2ae48d6c765180932fe00986310a5e0834a234c618bb633e43e483f107ae488c65f8edb002e004c799831312321cf4714944703ea08340f191e51f2e39ac289850f07ee4c442178c61011227542578dff0da61c3426045db8bb617a237ad1ad164117a665e85b124ed176e3e483f119f20c4c3f483d70bd2351c2ed86f50276511c8838e6b07ee417682e8ae115ea2bf466d8aaaa0bb16c47b48ae514032c2c66d8aae8bb717a436487c907e233e41eb83130fd20d8c9718343041e14bc2ed91ed1402512a2f4c7c907e233e41eb83130fd217a42ba8141224e49242ed9067053a202c3e783408bd333e42f494d70b6232fe65f8b0c9db72c5458d8ab10e2e4cb237ac3130bb60e7c0348065220e1bd22f4c7c907e20f5c18987e906c64b8c1a1820f0a5e46cc2ed89190a26142409f944b0a1e17a42f88edb173517a62f4905ca40f0d8c394925a997b32f457b51cfa8c22c9a76dcedb0cf9472e33a94a6a36743243f4806b0276176a8d6caef164e2ae48d5c741234b1d9438b93e71b2634d28c9d07304f9461620082e308793d0e25093289b9303e48ae4473894211cc371400b8602002c6e44f1f8cea109c420438b871609d267ccf1f1e863c6467c93231e85417639487c907e21fa4021836d2356521267ccf4325f23d0c67c905d162646144ea84052639461635991758ab6395282ec5b11e85407677e8a5c9e8733e457b8af315ea3d0c57e4f53a0ba35aa7a1cae1147229b43b686550e1e1acc39f8d13203e27544eb82e31bfe355c6a98d9f1e861b4267cccf91e713af66a98ebc99f33c7c67c87c907e221247d1873d0b8a3d4c9918f53109245d45868a0714822e64387855b1e462abc1758f87173a25dc6268305060e2ef45d089991af20c443cd84a3094213bc80e51758b623d4a8abc7650f2d422617187989ea721247a98af69f471fa440492b510153d4e3b28a831e47398c9584cf99e3e3ca47918f191e4633e497c4f47884a) (ReplayFast.packedGroup 6 0x26be00b8cb71ca248cc286896b89563f62467c6fd036a1f0c9ad947122f212b45a446fd96e206d2351c217036a1a8c3918319036a1fa43e182310f1e0b4c1d085e325a51a8e0da8259066a51f43e194710e461f0c2548c808bdf0c4c5d343cd90ae305210bc2590fd206d43e19147093627b410b88cf28e21d741e685f10ab21c8c255842d0bde26bc76f8e51091238541d18f69267618c486292b90d6a271c4538dff06023aec38e8aa48c632c6455b9475159517be2168e512466145c29b85330e010f3604487e90f8614f416f84e10a721c94919910d1f8d085e12c849b228e1fa40da87c30c621ef42b994710eba1c8c64082310dfa1e3c166934105a638141cc85ef079648cc1e684b9042e0da4134463184b2451c3f481b50f8617c42fa813f26f618c451f92d328e118c69ea849b0fd247b424083cd17960e649ee875d2045126e42b8a7e84b31fa40da86a304b21eec36286c7010605045bf914720e614ba12cc6a30112021c3f481b50f861c8c2558cad0a6e126c12c947d0c62005c65b8fd88c634d6c8bc8b4a84b3126c0da86a30f8602240438723085a0b7c3f486310a5e09640e4896b0bf64a5c72d92b089371a8c0da87c30112021c3918cad0a6e1d8c216821905be12ac3f49147119e17c40418559135e3f64244849b0a26362448c8def90c21f526c4cd891e8e37bc5774f479e8e1ad47a98301157a25cc5524f53a0a224b4778890521ad3d1e6f98f469b134e5c7a98d8915dd3d4e9cb83010e7e3d1e57392bd1ab9233e04480870ae6233c2f84df386022b126f7cacd1b132ae43ebd27d16351a8e3f481b50d4651f43eb8b718f721b14363917922fa2dc23ebc6a328fa1fa40da87c30fae1c8c64084a9147e51c43df82310bc641dc3c747d78d4651f443087e9036a1f0c39187d7190212a451f94710f7e08c43c793411c0a4f5409d8399067209fa640c7070e020b5c3c74bcb8f861c9411787068d4706d435186c50d8e27b4317939b0aae26f45b8c03d1fb127b60da86c70d8a1ee43f491470be24e2c01e86f5a2f63f62351c6f50fd206d43e186a30a5e25ac3df8a3f0e46277e25491fc935b1e3c9b246f98ece2c4a351c6f50fd206d43e191470e461a8c3de857328e208c43c793d526820e641ec8e6b042d08c63f48703046207a437c92188deb06d439286f50f721b1436388790c5e4e6c47cc557137a00f401b84c490f31fa48a385f1271600f401b917b09891bd60da87250fd21f0c47c852f12d61efc51f84a90dea1c1c117887891f306d439287c3228e1a8c2b99471045a1c0c3c782cd05164ac2351c7e90f7e17c460186a3147d1bd629784810bce1c045b8878e8d47120409f86a18e0e436438042df8a7a14e438042598fd218bc917910c836b06d412c866b05be439421387e50f82213c41e8b9f0ec642b49c687d50fb21ca432285530d4a1ab43ae862702ba071408b84c28c8b109c2128f47274635848b88c530bd71acc3a78c0488fb0d945da42f1884e10941fb896f1e8e35848b889df18a50a2e394836d21b908d63519342836b09643e481b5051611f44f691cd0bd61b820dac259036a216c4ce87e9046a0c4c70a83cb06be4afc92b846b0686441c0e1944b073d08d612c81b510b619144ce837705e2107420d8ff10cd2154c356844903861f74386933b046919163f488f885e309640da885b133a1fa419a875d0c8a19a43368ff10dea1ec417886a102ba1f447b692330c46145c357944128011a8642d899d1ab637ca178c7e90aaa1a6491982f1266601aa322c1b504b2216c19a875d0c8a1fa4a3e948724661bd43d687b1281a0e6409f813b135a01ac7ea902328c61a847f846f5836a096442d899d066a4cec1bb87d50fb21c341b582348bb74f3c55042518fd2320211accbd008a08d42ed844c846b2c7c970848904a106d612c81b5046a2f2c1fb8d89239e1bd476d87671baa1a8c4eb8d9f1a1a42726c4c7e910aa18941eb880c979708d40da946b07460f5c8e78edb192e27045ef86f516eb30c435149418d761cda1edc7171a690bf65938b1915da336c55b4235836a096439483630fba215465e823505fa53042ed908a846b06d418982590e520d8c3ee8855197a1a0411a933b07b62c8450d8aef16361c3c3b28ea3130626646bc8797093a128c2a390590982271c2448dff1d750f6e39483630fba2154189875d26761fa44b28dd513a6302c64b87ef074617f49718d8f2446083c0a094632366124c2aa84e30a2d08d639483630fba21542e28b1f142e2c9c5288b1915da156c93486b30e1e10146ea8d1d13aa274c25084a31bfe229c4c78941179506d61bb8259036a0fdc11a82fd07b637bc5ba844c87b71fa442a8625101a202495183d9245e0e2428482170bf21ee498d92fe846b06d41fb825907b649146c4823526861a8c1dd91c493bf0eec175822313bd37be58f8b2715962adc9348301044633b26c4cafd15de2b3455183bb1eb10bf6021836d1a7a10bc04482fc96eb4cec3b38381102e274c4eb8c0b1b3e1fc49a186a30776499a351cd0d15d10e0658f8b1915da2b2c7a98ab6836b09640da83db197a422c2ad8f330702176e2da93ce87032bb45658e8b186108d665e86a3279e25947ac91ef158d06d60da808501120ddc12c8235197a4dfc17ec7290086411c1b69345220908d60da80890fd2)) (q (ReplayFast.packedGroup 6 0x2d60b78d47016905be44c88510f8215b43f2816f0ce642b45d3416f816a0f945e5889900b621443e087e51dc610840b7883f008a0b34899932914ce3812771c00f1dc50f964288cb507c93b8e00886c89797188433590e5222a2ed2072c05b179502d644c88510f8215b43f287bf016a004c18c80e5001e19cc5d3c83d0a7a466a072c7c110a202d43f2856d0f7e0c647ce83150026016c210883f059a3b8c83280e4816b15b43e08851174e1f943df831b1f3a02d4771c7d51c0b15b46e0d0970b2d2e9e44c87c10ada1f945d3867301061394856919a974f2e9c3e3c369113905be1b488510f8210843e382f3108211a40b78ee2974f1f943e0856d0f7e0bfc44c8851174e020402d84951797394c7054ba798a635843c693e7107e088c4c583f71e5d226642887e50cea108c12f4697a1560b7c2fd44e18f8610b425585531c09096ea5a8ae0807700f401d80810f1e1c12118c1b50f861fa410b8231010e19d4213813f19f242b4872884916fe096c18c839b174e0f5472881cc84b704fc2138675010a021c3f491cb20ee15cc18985f5174e22646e042318462085c3f481b50f86214420f90ad246243943398c32846306d4391823084a32f2c5624231842e138433982510fd206d43e182310d2e005418d8141001a0b4421292311092096c821d2b11ca30d946ee42318d8e0c640078cd70f0e08c24bdc42524611a5e10b84e10ce606d43e1864b00221a8c01e803723c9192e3c3808109523ab2270c251042e1fa40da896b09c21c8c34b44e1836a1fa410b896b002615d40a09147001a17ec3c284e11bfa192a4b5c425213d1a5e0da86970d8e085c3e1800f0f0a32b2483d30f08711a5e12882170fd206d43e186970f721b1401e8037010621e465b84c50df714342ab46978d4612b447c909f002112b63c284ad0e0109460da8723042e06d44278f4c842f1fa40da821712d61b143638251027e0684821425b920e25ec9644251836a1c8c34b8251036a25ac36386c50f76085c3f487c30cfa34445cd853f0a860504972870520ee08cc1b48c151046111444c825a8d2f06d43918e5104a306d439182170d2e094429f867c84a306d44b586c70d8a1eec10b87e904a202240418141085e41da128c25117da2d2438242518df648643828081059e094237dd18d05a609440404697836a1f0c10b896b0d2e1a4c33486c70d8a1eec3f487d50fb6215484586fb007a48640a0805d05a23e4c27384cb2182241a845c4c9098200dc1f7805ca087021403f831b20ed25ae10b9043034206d44b58085010e1e3c3e183192115410e0da8723208517b62f684e3066d410e10b87e9036a1f0c855937b11f2357c82187bd28d9410e0da87e904b206d43e182172156410a86cc40515d942ae29f85430e01422e3918230a0fb1c8c47c496b836a1c8c4b5505d8fe61d3c9a1496ba0ba25ac10b81b50f86320468881b50fd225ac10b87c326f604fc0d084a9147e41de8c983a0a0bb06d43e1896b042e19b4821c8f90d424dec6af825120851a5e34b87d49abf0b3c16987028d271a4c3ea496b836a1f0c10b85431abd096e13e9126842f085c0da825b0d8e1b143dc896b0a0e020403f878f0e4648624b5c1b50106451c65b896a84b706d410b825b0e4639427e3cac51ea72fd454d4f47959a2fd45514e5190b63d340da425b836a1c8c12d45e3a5322c6212dcf471ca20c6400b81b5042e096c04480870fd21f0c216822d03d210bc1d085e30f8612ac2a987db22ce1a9c08b80449e8f06d43f482591ca125ae2a9896a9ca33944770c723036939460da87e904b64d6c04487c3085a0b7c2fd8141010612b4380853704661f0c702c4c904a61f6a6f7cab91c5a2c6a646cae71de23aea191cdff0dae0c8c4534bcb95ea37cc646425b842e06d412d89ed90b6354212dc1b50e4637bc18c87e9036a1f0c12d89ed19e2021409f878f073e07a438149ed863207840f1870316920e6212dc1b50f86085c6f787db00264e343f4825b21920f5419c90c10c46155467892271c12132a12dd33b07461f0c18c825b0b3e33c4042878f04621c0c1fb8219179627b43f891b9258e271a12dc319045a04ac3c782cd1dc22d2412d94069bdf06d43918dee85fb0bf45934def836a1f0c5a58c810a0e410a6c4c76716350bf6576840505f927b64f68acd1b122b124f6c9ed1b122bbc8558ab89b13205c4e98c0b19e927b65738b1b13da2ac25e5cab715962c64576904506024c7a283c7e90282141c8a34ba792f61214483c067120d2dc67c18ac293db42bc40b464b9132192c13e8177224d085e10b81b5137b3e8495848cf8d6a1d9c4d646fd84f20e7a10bc21725d21fa44678b710f721bf44f681410a0f141c4de4b71836a1c8c10b88cf036a1f0c47c841d1bdd2d2e2b985750d4523e63508bed173e1c0a467c1b50e4606d446786c70d8a27b43178cb711f1233e0da8723042e06d45a487c30e062fb420e88ce96930b643c748cf836a085c46783f7045a41724d7c7670e7e1ad44d6c7352692205a467c7c3135e233c2b99470919f1f0c4d788cf0fd249241c885fb28e212044d682d905aa3f1a4d7c57506364922467c7e90f861a8c2b99249072217ec2408c80839b03fc0e681a28d4700ec01e870684b30c6496942178fd206d412c833528fa1bf43e182170d46233c4d787230859) (ReplayFast.packedGroup 6 0x3142ab84cb218204540b78e0515d904063e080cd0e461f544278ddd0ada1f9412c864b12d6141c0438785095648746568ead04661eec43c808314be094c0a08101098e163c06145078ada141c3e6c7cd092a00dc01e93288f9b15b42c886290f9a155c67dc4a90981192e3f2856d019a09643e087230faa19cc33a882f10564864325831b0282177c67d4f9d813a139c8c0806723293cbe0d6843a9e2b0c6c2ef4ee386264e4c1e9829d073d39ee3f28847033246042fd84811d59398604287c10fca211c0cc91810bf6005c362848126c90cb61968df698271e146094c3791ea36ea5c6caed156e2c6456e8acb05d608041d2830324950bc6841932881cb19cc33a8010819b039442480cd109e02d43e08b1105e2297c8fc4b6187764ec24d4c3bb1cf60c047eb43599a0a222a066c0cd01ca213c05a87c10ada1f941ac8ae515ce1d3c57486b30e1e29a451a89fb06ee506c3b28b8d157a10641808b411552297c7058489092a345488f8c8320a226a41e186150942159c0e78b60971b1d3c387831317fa1efc60c8e1313050d6606680e51092213c05a87c10fca0ddc2b685c526762e346da8a5f08e20d645639467156630dc4e343599e660d62238d34324f50d663b28c05155e2a941ac83bb060211c25c6c56d28360ddc2e28e61171a2a742dc8b0c971b4cec7058489171a3b1e3a38b0a971b463c5bd89c9256a0d668c78c4d13322dec4e4897716b22e845de870f0eca42d468a8d7916ce0c443cc868f17563dbc4f984350942128c5c683589cc34cec2b6831317fa1efc7308a0f14922a745868b15156606bc175871d1c26248c4cc9139230a336482d87a1077a3c1a730ce61234a2ac26c9cd9307b539867998e609d6b37fc6164e61a35a2abc72ec5b91519384e6268c0b2216418a6b7c00d002200da47ac1c902da05c42ca44719ade290a109c7651c6504c60fd8d04819b084c06680050f821f6c1b680e5016a21246da93d3026204142bb919f08e22ba45738ec715511bb638e911e84270394424884f289202d43e0856d11ea084c5738bfd15d22b3c359874f0e1e2af49c186ed14b5084e072884f1cba3404072884f019a1f0405a856d0fca397447a8bfd04260fdc4238e6100d215b485893812336507c70542138426469c7094e618ada4b4490a8fe091eb0394424884f016a23d2709ca91157603d40d7833c9bcf11042148bed21e903360728849016a1f040668db51c26379c5678abd14be2aa45238ae69c2736d45658a5f026137b62b68eb49bcf36d4082857714be4f4c238d1a7233e0eac1fc92fd1c26278c359874f169e27bc51492791bda271c0548dff114e39842388de69cc30eac0468a4324f2271c0a88e609b6b15b44a580e106ca36d41b28b3902ba1f6a75ad40b0b291bb64e380c51bfe342c2cb42139a020eac3768a9d1536278c3598a8d17fa084a72ed1970e9e2c2c48b8a9a9a032b54a5d8a98974f397448240cd8f8202d4072884f109219cc5d391a70cea15b499d88f50476340457489fb14d22b3c5498ae515da2b9c55e8d3126561d943878a43056238cc71a8b41019a15345b44d01a676351c6808e0595ba37061fc83909a033ccc8d38d01153a2b6456380f5035e0fe419e4d4795aa2a64a5c92b49a03084c621c5b91521084e8a289c7139a084c6ff8881018a165c2448de725d92e9e5fe88f4922f0cb48c848f5a6760bc447a8ae9159e2a4c554830901ea3064111807885e34cec79982f1163d23d6799891711ea41bc56a4917953a2acc56c832d12bd23d67098765180a2a9c54686ed922e451221bd1a7138e273447d8881174e10aa1c9c43708550e4656e8aed16222a84a678aca82df05bc5678a5b157905be0b78213a34e271c4e688fb11024484215416fa70639ec55d40e5816a1f042b687e501ca021c044867304be20f45cf85370a7a17c42fd921502de0e441c483930f7e084c3648e5f1f9623d2364c3632811084e344875d05f60abc0f382130d9230440228eb085e348fc58c416f81ca19cc3e0816e81cb02d43e087e501ca1e3441e883f0cea310c3768e5f18221fe417846ed8f8235840068765016a1f9437687d50e521912621c0b508510cf61a98c4324d9039619e80e4979724944e3842b1cf634021c0d16d15b10cf62b687e50c4236943358e090be1039605a87c10ada1f94072883f084a3e7419e8e5f182223d48d393d3018a3b9409885910bfa0fc4995939e867b10947ce80b50f821f943ae87d50fb223d439494ad06de0cec19e88372429039605a87c10fca1d8c16c82d3108203941c087f99d6a520a1c0c8f501b21f6408a80c518221f5472f856d17961efc17f933b0eba0e040ae85910bfa18a42f08557098612747688017063a0e741d1927b0ff2271c47d8d53065246245634bcba2661d740ae90f7098601a42ab48f58faa15b47cc8dc081cb1f042b687e501ca1bb447a87bf0faa1f643ae815d1c160ccc2cb4ba787760c9a47ac7e501ca1bb43e08bfb226615b4022875d2652057426186fb0b211bb62b6862b11ea203475a8f150b3103963e087e5016a351c6d08bfb06de1f6205ac851016a03941f2c7e50ce63172072c7e510a202d453383e511321f042b68011001a2a2c007803d0dda1c143ae815d01c91bb6006800f00221bb439186a28ddb1bb43ea4a67884248c20b7c0050fa9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc08a829b08c10bbe39a8ba3192d07be4b58bad001e35bc261416f8ada1f9406185f122f602d4a0c848927163c74704941f04f2022429c8807166605bc6db875d0f5a05740f78e9714a507be99d831900f623d43e592a7136607d42cf8c4d0dae0e6420f847082df02d43f2856d0be25064a0f938b1c1214e44038b33063201ec28c8f1d04f21224702922f0732203c3e583f70e7a26cc4dc89b1189a2e1c5ac86d1141629e45228df3162a220c3b28f4282632a749ab8a8c818702d40618e0d162e1ad4098816f09120fb42fe92150c562c8c3ae911f02ba1bb45998ab50f0e08bc10782ef03de1c121f6cf1502610b6e9e48e290ec23794837416fa10604c605a80c3162e1cfc35a8e0d026212240b785fd242a18ac591875d223e1fbc0ae86ed1666271c55a87871bfe0bbc11786d70e0a07d40f7c4b504c905be05a80c30262122424a84991f261f9494693e3162e19d433987e500ba04ec4cf806b17960e8c91782a9164633c45998d14826302d40618b1715921ad45878e0d0ce615dc3f294190bfa48543158b230eba33244e389c9138237fc47d8d531b3e3e1c55a816f15b60ec409881ef276a0fb46bb81f5106d07be3c387270f8a08bc177883f05b6219414e943914a505be2ee80b51c1a15b4212816f0bbe07bc3b187870f76121c5998bc9163904c61d88b170e7e1ad45268a1316662c7468a86d30eca3fdc2398491026224ba2c9c8e9126d030e33a867301863e72147c54b03cf362c5d789f0818702d43f280c3105606ec41a86750ce615b43c38b33051e164c244849509323e4c0f385f9197717f437bd0971949079e6b68081062a1efc0f391f721922f2a2c9d083051f02d4061878716663ccc3f2882b03764cec3ae86730b2617f43148557051e12240ae908b05e107be2f092150fca1bdc0f7428f8bfa06ec147459381861f9441581bb016a15b465d8a530b2612248314cbb816a030c3c38b331e661f9441581bb0cea19cca0c8489092a12647c980811bda2f2c1d19233194a4cec6268c0b0da24c0c8f48be4991b44b437141bb8c5620244068c8d01cb0ab43b040c38cea19cc7ce80e5037618ac2f086290bfa15b40b78cbb062e036c0618ed516722ecc2448361212e26cc7775097a676427a65dc1bb0c5602d499d875d0bfa425c244849502ba020465d8b330f9626cc84fcc4d18161fbc981509781ca420e05a933481cb06ec315933b0eba19cc3148557242a17f433a80b501ca004c00a800d03de0a3c244815d212e122452992cb14960a7c177822f008609940fa931518de32aa072c6750ce6420c07293d0a10706ec315933b0eba19cc31485570bfa02d48418489092a05740408cbb212f3ccc59991052117294c9658043223e23d265dc7c519ae32ea841c5fd051f294c965829f0086130c265849d0e1a1c9c1478a118f9626e45c38d78853f4cec6ce8a1082df178431480b50fca10940b7829f107d04c635a81311a5d41be9e48bb9241107c60f887bea0cb159c4965063a6764b2c38d8b3d17223aea807c6b516313f5e8f58a5280f71ac403d8f329ea720e47a945ed8e362b120ddc5ed0ada1f940dd45ed8cea19cc2f68f9d81ca4e9278ac0b51d5b15b49fa4e118eca2c5266bc6c50d8e02025f2cc971595164e06c859288b7115422d8dba8bdb02d42f68b3317ca4cec3e589b3189a2ccc799941909121b4496545ed97ca109433a8673016a1f943e28e8910ca17b470284e72466335a702c56d188917b62b6849509521b143858487059e17b26d0c23b06e12f9633a86730fca2f9464684e7245e335e02e8bcb0101323624c948297cb1254a41405fa00e017c8ee438d88062e121bec38d06fa203a5e5c319001e09ec66b8398978338a48074b8d855a3e5a5b7ce25101928163e287e5182523d658c8acb21a22ada43cc7c5010e39ea414c71b16311f3636286c700fd12b655b8d3515d911763e28787213e20f42108864886f212c3444393989e302c218882916310e467088ae484ef117456a41ef884a3c5404041eb863203c20b7d2150c5218ac2f08277066e2192080c7e50be2451c05f40cd8f8a1b1425640bf8f8a0b7c3638b6e81770eec5e340b58202033405a87c10fca02ec60980bb019a15b43e087230faa212499d8101109e377405a87e502de122424a8ee523023e742ca81250bfa48540f5813d017e003447a87bf0f0e427c35883f717da1c1425a811b03de2ff41c88aed15ce1bb45544391865a0e44218432d96222adc56e832d15410e464e0890f291a2b5c3768aa683df0fdc3ae933b07da0e4441b8d7b179607d44e688fb086e22045e08ace83d715b43918ddd267605bc7728595242a17f424a91811f3a38243ae87cd23361b1c96981ef03ca07ac0c783150e0e0fb425a82af02360b741c9882195ca10ae2dc8a928727351c7028d7b139a22042158393077610fc0d78821152102ee066856d0f821c8c3ea8849267604044278ddd016a1f943398675105648640b784950176020436392d303d61c0a05dc56d0e46377499d816f1dca16542f088f50175192e5028be51f0d02ee2ca85fd09124cec3918ddd01761ac43dd80c301d63b547288a5f0c962bb456e83f91719192e6bd89c71bfe355c64691a706a60fe441c919d0dad02ee90c87bf0d421c0c6d080bb096a08bc9d5416f8ada16442cb85fd0c52) (q (ReplayFast.packedGroup 6 0x1bcc3ea4b4b901220345c69310943f287c6fb4a19802e4602119d007267e430a0f4c1e904650916111824483c350e40f08238939f1ad48d148f58d8e286243cc7e5027e109c1cd48658276529241ac159238520ae7a18b84904f156c782474385d21d0a403c765044e448a3e6c7c50e4e21e43dc8ddb16951bde13a873a8cf71b1c65646758d8e08b421646739d5640a455a462da7e22bb22f3cad516222b94585874524f1177e56a83f915c917765c493e68a7345ec93f43a7874e2daa283c07b0ce619d41e38c3289031dc489143c780f61f941e38373036a21445334471891a1c74707912488bb225c1de888a875b2b441d68afa8897340458844459de22b9a1e3c3c700f60dcc11881b520861f049588a5f0b623eac5854437957a102e8108aa8878f01ec1b98231036a2b4482187c115ea1cfc5708abf074a209c85f94d114be2aaa1c6c5670f4e0e3494d439187222b521b9c07b16550cc63cc873705ba521218ecb0b15863e1c55742db901a2f04404429f88ce044c2314281a4421f2a127c0430235093612685fa8493010c1324213920a45720f2c3011485059680e8a6081871d3c55b40bf80b2482205acb1918d22c7a04ec37304c501ee2b687e500f618843358bf1086e17c43ae809d1c12057404385530a721a9435384c910a605940e281111f3d02766d2807b816a15b43f280c300f6027412481e50912126405f8b171e662ccc1098b1d0e7e2c8c3b2911f1d8217f44bb935d0be1092605a81e5018601ec04e80bf16661f9424c8213091232ec75640bf8fca02d424c821308ba1f143ae815d1dca12542b680bf0c5a093c8bd85e7283e382418e824d108e304c90e93090992381c1248232849f1f142b687e50bf6093c09e87cd0cf601fa127c7e50ada17ec3e2919b1d9a37940098c13243a42f411940bf8f8a1f942f883c7283e38249ce8429107a02fc1ef844b062e0d0a109cee50ada18ac60185f11ce60b6a0f7c311163d0796841809d816a07bc061809d162e2b24244873f0d6a01ec1099387138e37fc3688b330fca11743e28f87156a1b5c10181f51382243c4e48d9f0eba05745918adb06062c3c24c84950ada229c2b3856503ca04942fd92d1049a46048bd941f063a13243828c5d1826211c140824f270907be04e8489016a084c14f85fd03de2ccc37b41ef81861f9405a821308ba1f1404e829f242a18b42fe875d02ba01ec24c84950ada07bc1988785292646049ce813d10821f3475488650f7e08b474e84b50e0d0cc605a809d053e17f4109807b018607bc3f2845d0f8a1d740ae856d10f2211c41e8dcf08510a7e03d8213013a4cec24480c3016a15b43f285f1099a32ac14f8b3327b616dc13b429f8fca15b406185f1013a382405a82130eba05747eb80be8427027403d87e51dca3e6204ec07b016a15dc2e294190bfa18ac99d809d162e2b245918adb270e0ec44e48993053e2ccc58e87650622084c28d8470853f02d404e80c3162e2b24a0c862b00f64e1c4e38dff1f0e2ad439387c51382243c4e48d9f0d6a2b6c5918b0f26764854141856d0fca34bc2b3856503ca04942fd824d22f613020f2cadb15922a045268a1326f24e2493c83f708161034139884710de1d8c478884505da152c3ce409da83201ec061856d0fca0794002809d22f6179c260824d8a7212048c0409d818615b43f285fb049a1f942b6807b018602742fd80b503ca506431585fd23364e54858818f108607bc43281431c15079606187e50ada07942fd917b016a5064315845d0f8a01ec3ae8629242a17f418e8281053e00549b784e7107a211c29c886503de113c22292730e4e3a54157431d802e139c1988539100d0a7e06187e50ada07942fd87c500f6506431493fd0d8a273a0f2c56d03ca0936059859683cb50642f380c30f8a01ec31592150bfa02d42b687e523361f349ca87bf10820c7443281e503de1c9c17a94391c1507be14f92ca82df42c40cc884682870d9c651411580ce138c03f814280f7045418980c3016a15b43f2807b0bba2c5c0b784890a0e1d74591824d03de17f4599911e8bbb1f9408a80c302de125424c85dd0eba093490a858f1dc64e4c0a0820d1849093624c90c9092a0c4c05a856d0fca17c49c58f1d08e6139c29e8279041a36dc1cc82af219a1eb420f824d05f5177608a8507816a15b431593f4849b093494a44738fca4f545c5416f816a4cd408ac0c3016a15b42bb87e50b8a04545878b170d6a1cfc0b78b2303de2ccc58e87651fbe26643cb854b08e217f42f884cd174a26446ff8d0b283111c635a8d7b223e27244c981e7174907be05a8b230ada1f943e2896b1b6e1d8c3c28eaf027e17d42fd85fd099a35ec5d18ba482df02d458b8ac90e7e1ad45408a130ada1f943158c03290617c48a38e050276122424a938b1c12507c1be922f03d6146429c8399100e0fdc5998b1d06021b443b2897719062d64250929a822b02d4061816f0c5604543ae815d03de2ccc2448cba83df02d42b687e50f8a25ac6db941f0f0a17ec9448506822b045405a8a52822b05bc061856d0b2e045405a816f0c5607bc59985fd19964b2a0f7cb33163e1d9499d81ef07db151c83541ef963e43fc799933b11ea478c58f41158c5618a490a80b50ada1f943e28db70f0a155c0f78427027e33e42fd918110ca120475883372466) (ReplayFast.packedGroup 6 0xbd410793fb28ee098a1f7c0ff034603a41f283ef07110eb629b853d010e03fc33587e525de456435540e9875a061c0d180e900f650f42d9807b0586169a1d6c0e90fca01ec07f81870f8a16cc2d38da315c103a61c480e900f603fc34087eb08660eb2074c1870712068c1e385b30fca03fc33587c5107a210403d8ad10b4e06640ce819323aa4ddc39094870d522aac021936f0c4e048408d836101d1209607f866b0fca21921e3c1870712068c1e347cd81fe19ac3f2902c878f0f1c3f280ff0cd6209c340807b0e8220943e6841f21ce210442187af0ec614f42f885fd0c4635ec91989c90732264c136894117562c523e6c7eb07590f1e413807b07ca20920d1c1a300f603fc429943c83470f1c07f885300f60e243f581870d020eb40d180ff10a619ac50241a38e8203fc335807b26ee16cc56885a7228a06e44e38d57187e2cfc5158af715561f34416830924f233fc09280eb034521e63aa9038878f0f1c1c480ff10a60fbe3f5868100f60eb21e3c3c707121e143f280ff0cd61f1442383f710a601ec34085c50b6627fc5368ae10e8212ac2a993e915ea0fbc59e90171b3a474c4dd91db09f62aac44082e50c39140e82c8dae878f03fc03d8389030e19ac1e393770372140c2fe85b31b3a2bd2316c13f01fe19ac3f28c971af60e8c2fe88790f7a17d21e3c07b10490e263168389078d219670185f110ca17d2413c0ff0cd61f94213813f19f250343d786230be920962d985a68713061c2d9882486e703fc33587e506e621043128f8d0a7a4bbc1c48d26904b03fc33586f50c4a3e3403d85a70a6e1a9237ac0ff0cd61f941b988410c4a06649888b9526d518b603d80ff10964c122f3c9c306164762225c92d18420d4215fc6bb01fe19ac3f2839924660f2c3118ac90be20c0426688a713220c420c3c7e501fe19ac0c3850700f6112c2f3862d15f22c7415f8adb0ab61aec564830913462704184874121f2325c8a28ab507462bac179835b0842118a316c18701fe19ac34087e50a0e112c3f5807b0bce0eb4210884305ae0b34002945d0b6601ec31686bb0ec6307c555835b04d2010c9d6462d8e82469c2fd88271b8517ee5688abf188202322f3c07b08961f9407f866b030e141c212884110861ebc3d882d307320e8c2f38af9163a156c3a08c970d7627244e089a313260c041888ac9099a432431185f08bcf061c22580ff0cd6109442182d30fca21043d883990a0e12141d18c41192d121603d945c889701ec22584852731141e3e287871079121607f866b1f1a1e1c773444b830e03fc33587e5084a21041b98b23078f01ec98243738f5e03fc33586251c2d0cc69958aba830f0dcc03d80ff1096214c1e38af9163a2c8c575855b0d761d040c38adb0612429c8a2418786e60f1c58e80ff0eca212c59187410d76214c575807b15f219ac3f2842516fe0cc441284730896061c4e389c91aa63ec44c993e706021cd455a8ac9099a43241e9862328a617c4040820b268111ce58e86bb05fe0c4c7d88ac9138e42d2198c42506e62c7407f876510962c8c3a086bb150219ac3f285c5108e2ccc58b87b11a92112c4c18999139231944c982190661112e07f866b1af6325c2fe83a308e50f1e03d80ff0d02214c4258373075b16cc4ff8afb15ee2b8459a87410f961d941c9c9b3137241ac6058b87244a41621b9c07b01fe212c429866b0fca25ac99d837315f22b6c5918aeb162e156c8b94373a60a16cc5688ae115ea1c6c8ea432d8d6a2b9a12ec1b727d9073650c907682d32e4c5684115a6462b8207fc37300f606d46a8862d0aea1ef412e882d0ec617ec1b9933b022a22643e0807b046206d428387e50bce07341c98e51075a112c07f861302d20d8c1964393a8524cec2f3839314be273c2f185df16162b0c557932b217d0e4ea1483ad1a8e184c6e041cd80f60dcc0da904303990cb656e83f90659073603d8373046217ec99d862d0ab21bd408a88990bce15d412e882d0ec61f0428387e5234e0f1c09280ff14be0e4c2f193ef124635ec4e38dff063a468c4af901481ff021c07f81cd0346019c0b88484939f297c7288a830c26178a316c3730a0e01ec3f285fb22fa45e412e81151132021c11881b5139e4604092813d00fe4b4c99d85e705fe0c541e345e78c5a2b821e3c76326761f041e38a5f0bc649e49f743c78bce0eb41e392791b81273e3918cfa878f2b5c4e78adc84bb0dcc03d81b50e46045444c80870bf608c43e085070fca211c1e387cd07ee06643dc85590f7a15cc2ba870304323b7c5a585fd28521214033825d288e18c48ff8fed1df118b65728acf15ce1ad43164b4ba0860e4c4828ef91f062aea37acafb15a22bd418486b523411bce6b38afa8a734f14a2343c78f82021c03d81b51cc239ea08ac6f30a720dcc3e0807b046206d41e385070fca3174008800f022a1ee483e46f38a720dcc03d8231078e21442144115801a46048cd800d022a139a29cc3730f8201ec11881b5078e141c3f288470f0a2eb429c45fb970a1bcc03d8373036a141c3f2884918ba097c2fd8573169618bc9cd85571fb117ee28387e506e6212412f8b8503321bcc03d81b5273a1bd42fd4b858de601ec1b981b50a0e1f944248c5d0f8208c41e38539801a2a2c0078d6f0e4614e438387b923351bce03d8373036a141c6fe88490f82))) (q (q (ReplayFast.packedGroup 6 0x520c7cc84890a0a12547728f1d01664bdc0f5873d25b20fdc99888cf2595009e03d88630c561f8403d8da51f32382428284951dca059c0598087011248bc0f5837d222d0096012864d00f6009c5928b23162e321435a87e113aa03fc3128859019a31fc57c855b1caa2b2207fc07b164a193421985c5161e040407f8b2a82031d9c58b8c8513a6263c5d5905313ae367c4ea8d530e7e2ccc58e901f0d1e1e5c93789b727ce0a14176854b08ea3c4207fcb1700f62c943268c8513a6171407f870d0ce615b403d8b250ece263c82984cd0fc218ac4808d110cfa463429f8705045a18aca4184951fae020a07fc577161e1d9c64289d3131e414c4eb8d9f0e7e1e5c2a581e7030d009e326807b004e03fc5934027804e0094066864d037644d4a2240cd90b218947a74027804e1c6c59740278c9a360403d8f48804b0094326807b0b8a2ccc0138a13149a2a04592897515d62c5c58e87650e7e1bc468e91f5203e233c4e989d7044e0ba429184751222263c6cf8bab0f2e13bc26e894511d221dc02b9069024e0ea47154027804a193403d81010c9a009ca2881bb1d361bc2013c07b16661934a41848903450096326807b02020334326807b004a19a43369451004e3aac33982bf06e50b0e4668954857f1c3438d8af9164a3abc35a873f190a1d9c2ad822f13a624b44c783010b6a1cdc5648a9f04da0d8402190f51cd5009e326807b057e0334326807b004e284c5268af9164a25d457586b50e7e32140c38cdb0ab6407c4ea89d3003624b424682e91bfe179a126d1d91385009e066824c804b193403d802505863aac01383738db61c6c5098a4d15f22c944ba8adb0d6a1cfc64287671e1e27544e98d57131e1cdc13882730abe23441148ef8858701ec32682bf00f6193435a824d15f22c9456d81870af23c3a126c64d1b0206ee03d9318804b01ec43187e10db619347d1873d037620341d183d7049a0094013d48f162d0096755871b0d6a284c5268af9164a2bac5648c85060227544e989db1aba006c47d8fb51102009c01289e6849b218c40683a30346093415fcb17163636247b8424d8d6a093457c8b251592321418089d513a624b447d85810651093635a8b3d1a5226cc4d88c4f17be32149dd8afd14aa2b348a1914e83771f8403d85e10a5e016415090cb073a344421740cd8c9a01ec06693eb02010336066864d00f6040431087e903762dbca4141bb8cda19a431087e90ada01ec93a8f93251a3e7c02e8495093228fc9178709101e0a84155839919e24f820d1d331190a26540c3c6b50e7e4b0464240cd8c9a01ec0668101964e2c8c07fcc851052372a066c07b10c61fa40dd407b80f603fca5780cc80f7033403d8ee081d30a9c1568466819b01ec0748af90ab6068c06683e5049a2c8c3a08b1d0eca1aec07f866b02022b6c18488a7234226444e385fd0f9a0eb4884410180f603a457c855b034603341f2824d16461d0458e876501fe19ac3f2810115d6107c873884110861ebc29e85f1057e17f41368d7b17462502080c0e914262a0403d8af9034603341268b2307ca2c74080830b061a0ddc526818716660b0a0c3c07b0346033412680e915f22c8c1f28377163a2a045268a13030d09361f280ff0cd60dcc77341cd84da2502066c0e914262a0403d8af9034603fc4298aeb10962c8c0668b1d02020c2c18687650e82146452685c5039a271c4e48dff1aa6264c188824d162d0b0e3a087651392264c4a08d9f138e354c7a1877b22960e2a126c70f231e3d0c78189f0839b03a45098a8100f62be40d180ff10a62bac4258b23019a2c74080830906160c345268187992e21e48a683bd1116238443484a116661d943a08d791306354c4c7899b12822ec463641018eca1aec2ad87410a3203fc3408f05114e46844cc8991138e186c30c8941192e45143e69059077a4d6c3ce888b039e23845d840cd8f8a068c3c28087030e073433d81a3019a03fc42987c50fca19ac3c28847088203a403d935b133e2094080814100d21a741268697223213020e6c0e90f8a1f9407f866b03461e1442383f700f62be44258b2310a62bac5408a4d0e1a1c9c55a82eb039a0c3418582c3138e27346ff888102b22c5c172c74119ee11c475d42c381d203fc4298aeb156a0bac0d1807b15f2212c5918519150229345098681192e21e48a683bd111e21bc58b870d0e82123475d8c4d20b226643d041cd81d203fc4298aeb156a1c343e287e50cd6068c3c2884707ee212c591874100f6146457c8a81149a284c7f3855b114e24b48d089251336241430d861905ca0d4c8749498834703a40c38eaf0346209c56d83090dea01ec57c855b039a2c7435d88a7138e2c8c1619420839b01ec0748af90ab6061c75781a3104e2b6c18486f5164603fc3f287c51b462bac1d587410fe207344e341a381d2068c56d80e901fe214c575884b16461d0403d9145138e2be42ad8309039b3f9c45341a380f603a457c855b0346061c0748eaf084e04fc07f884b164601ec4298aeb15f219ac3f2878d08e6211c3d781cc834703a407f884b1646061c757862d1392264c4e387e50cd6109c09f87c5108e1d8c58b86b51756229c13682ff074103a60c3838903460f1c07483ef07ca12142d986bb01fe1f9433583e5000a1cac03d87410eca17ec60f83df1556154c1ad93f900d6) (ReplayFast.packedGroup 6 0x3abc007800d002203c43da8c250b6600642dd8971006e00f44d3856d0f7a267c70e814500d628fc2618a5b22e202ec34f811a81770314070896f06022f1c05d83a3294234c420f839a94b744bc31a82ad1a3d28fe007800d0022122487d49a78aaa3aca078ceaf001e0034008899f006e387461285b30b7600644b889a712de03c43e58a3f038626cc629811b189e0314180832b04024e8a4d3c011001e00344a585fd0c6a45c46ce896681e334c4757800f002200342d98019184a267c18087cb1366302c4b380f112c62d3c8b849638c6a1652078c0c5178e02ec1d183a5134e258c0788635225e1f8c407842f1d060e6251fc011001e003401b8e1d184a16ec6588970933f267c6b0870f2745267e0078011001a28fc4cf87c30e1a0044006800f007a1f5401b803b109e4ca251fc71b274528666ad885b289e3f2a502c65d0eda36ac40a46f58aca3f8a1cec6f516210e5e1ce87b7072d2476319891c93cf2bf43098b26939f0bac1008405185e0c046ae89d52496086c6ff88fb114e0edc1dc8fe906561adc5b249959c52119a4aad2011de524062888347278a163c32146ad8d4a1ab40b881c48ef313643bc873491d3216c4ce48cf86b65022466ca7100f62a2244cc7e726b122160d68153087d2196289891e8c8f1444323482da0ae4212413c0650c8d0ea6138837e874f0ea41d34825964e194458347e584622c223e6cae51532346c56a472b8f862ff237fc5b9152d1bf62b69309173601fc9c593608deb2a842df8afa8d3b394454c46978d6a443a344cff900f6179a196c405065900ae1cf8399033200aa33dc3f7073219e683f8f21282119ae77c93c106ad18b65808745160d17ee2028ae28bcf156c71b45e195da182457045a7964e49a440a458194b64e7c52145798cd2154c352455f8fc618d45b74551985e10149a689d48a7f1fa4660453d95ae26dc56c453796a2504440b452f95863764572450b86321bf2282c4832695139e9b9806a89831d446df44b784021c743a79056890b0c044bb897f16b2237c5f7915d0486041c19544759266000c248423d976e1e648ad828d047a0eca239d187160e2c442ff8afa87b31f8c1ec44718fc621541ecc80b10120f644c6445f989e24b46f8832f060e21a41dc888a88b71b0c496445787763fba1f7d00b129601640af433fa0da03844028bb9051712642cd422b9b1239c20f0c2df09cd050e1b3804303c209a2058c0b106ce010c08f8cb101c20cfc0a18c0f2651050e058804306ce047c0708cb1181e02c40a1804306ce047c06b8cb101c20a2c19f81b7045600f42548456867f0fbc19f80430e4e12ac264855100d6083c17a943887df02240588143036e0d9c02183ef0e52398c22d845f24464d4a1f7c0b100860d9c08f80e119622caa115c20b0456003a164c67900f619f2145c3ef0162010c1b3811f01ae038419f82c90156050c0db84a700220bcc658847117da0a2c59544718162050c0218367023e035c070833f059202ac0db84a700220bcc1f08cb1053e215c59543ef80860d9c058811f01ae038419f82c901560f8465883ef00d6083c17a8c0f28710fbe24984c30aa245ec6e2850d07dd119e28a8642867f0d9c06e8239837a3a4207ecb67163902c61b380b122ca038490981b70b2e252c081851108cd02c611c872906ce010c0588e651b75013603d804c816308e439480fd06ce010c0ce81b7033e3a4406e847300d202c425b833f165626348eb948b19790cfe0cf9402816306742398729067e02c424984c30aaa2caa1f7c80f0f661ed4243433f833a11cc0cf8729002e2cac2aa84c3196e1a9a164c20b062a0f8495b423981fa010c11c8087036e4594164801722dd0b261b38239036e3a4406e916501fa010c04391050592083c19f806b0aaa143428783ef0f56203c22bcb2b298617a21f7c23906ce06dc748804301fa037404391050592083c035855522ca2ff4595423981fa0d9c02184751d22115c1f781c3037a2ff411c8e1d0a66040c26580130592083c959423987de03f41b3804305e650e4134820b047103f61b380430e4e11c407e8e1d09560fbc23ac0d7020503f63938367008646f407e819d036e01fc74884a901ba1324263850b08e70f7ca4f806a88e308bc179826888cf0c5c85e43ef86ce010c74884c9098e06f428583df250201aa11cc239011202141f7445786ce4a14021846704d2115c748446786ce3a4402183670f6242f41a2820b038606dc08f804308ce08bc37f8a8b0aa21322233c23901124ca41f7c4af07db005408143e5989a44940fd878918161ad46648cf51e620c841e1892d111e3e0430e43c79012143c35743ad8a6e150c356412381c60d9490881228717088c5cb8cd287131574584437d87c2215c405437390aa202c40482bf8c722ee20f7c1ef1bf606d20f7c36903de085c83f8aef06c62b3457e836d15462b7c1d28f5883df0d8c566888515fa0db455180cf06d22bbc58481ef1626287459383bb0c124ec20f7d08d154507ae1898343219a038c155806a83770eec17580630871068e202913b024f355c14840ff95a6023456040278fc23b92012c02500f6009c593933b10521d9c0668aed01fe3602080c1e703dd03fe03d92db0c4216ec55081c307da1a9a066c4051b99009e01287e10ada18ac2f886891982009c06684cd00f6)) (q (ReplayFast.packedGroup 6 0xbee100863512c616440628489206506c61af81b082eb2b8c8068aac828f355c45386b32901020e83686db0102020c3ef87c11092394c5fe880b101a011428a8b632416162c2c7872d01ce155c89984c281cf110441f85431081020e8368081028e020c3d78fb717fa05d41af80e683e32d8c2c5923a82eb3edc3d7906d01022fac073414781021eac3f08bfd1df6039c098c35f17d5039e36d94a31db620743b389d525be355c6a98c190e1e346c0984083a0da1b6c040808301c6039c04381c7088e051a073c6db0106038c0ba806901b641b42ab81f100fe039c1a093730556011440591050a0a3ac2073c6db0106036c071817500d2155c0f8807f2182039c88284830fa21efa0f8d06d002e488c10684af008a0d0426184c90b1e1f4c40641478db6020c071817501b641b40408089028e01fc9118045041a0d041af82fb094e18ac2c78efb0832202c15787cf03e1106636d873d1db6528c9418e3f0831129e36d880d101e3e9c3e9873d1df63b6ca5192831ae6106636d881d0ece275c6cf870f0f2d05d65b1806b293a203a0a3c081261a022436d906d092a129c2c88b6301ce0d049b99257008a11842638eb10e1a151c76d8765294614dc4eb8d9f0e7e455a073c4950db602041af83632182131c758870d0fa6151c405873d0eca528c6cb8536810741b40408343068e3e642ca859721822d8c31f8495241608343e9807f05e2021c0a38d20810325c442a884900ba020404183d70fc620840ba83f701ce09f66838b1280bb02044b88849042e26fc8a3805d1f264dc20bac08100260c4c1eb87e3136a02cc75b8ed881cf3bec9588013062615c406d83431db20d8c0348ee30b2a04942fe8a011a26274c4ed892b1102039c55685630ba5039e66d8df715350206041831307ae020448c817504fa0d0c71480e684fb05d4118808112320c4c1eb836304fa38a4a23427da20e38a447f417582ea020448c876112e2020c289850f290609f40228419129107ae2c885950a261c220bac081123225c4424885710aa020c18983d70fc601a403282a10d9207ac735839f11fe01143e987cf027e15b4a41842f2492022466b82f0810325c4424885710aa020c18983d70fc626fc7fd817516c618fc364863d053a09e40228341068e240403f87cf0b1602049248087090629aa0bac53903c60a740ba80e71db125c61eb87e3101a267c4b8807b137f18ac10b499f87ae1f8c405880d0a2a0c4c009817500d6419c059920a82eb01940ba8ed892e30f5c3f1880b101a14541898ffb05422d8c035853902ea078c76c408386260f5c3f1836521420d041a1823101ba035c47f829d00d6020c40585151019020e18983d706ca0d0c06b8341214208c406e88ff03c60a743f188571092391c040c313028a0b442178d8e80ff020c040807f001923fe18983d70fc623fa4b7c39f12cf0b440f18e4a9043215c42a83d715ca20841b290a11915252618983d70fc60d041a18a21220e038c47fd2371cd509f618983d70fc60d8c91193730686036c0719067028a02140cc827d1cd5208642b88551041230e77a932888331f4c26543db8e9e34fa1c5c3e710150afe39f8af483471d941ed40f19096347c15f880a81770c0478240ab8536099201ec3011ac500ee111881719da27543d29346806f1f045fd402d8606158c09a80ef018e40fc44a88fe8033213c6a840118602068a007c4050602115a006c0bb001e0044006803d006e02ac07880190fa64ca450e884f00763fc200cc0ab01e202ec008800f001a2fec6a8896718a6358400c917128c62f9c1c580bb0022003c0068949005a394c4b7949b08310e2e00c9171015603c405d8011001e00346a8896717ce35843598bfb18a646b46984019815602ec00c800f0022003401e80371c3a230c3ef838b134e44bc52d8e1b245e2ee448f81bf07d50e2e46180bb1aa23584008800f001a02ac07889670d662fec629899f209a0b242dc8dfd12e21d8c79683651a6225bc17582010715230e00c80bb0ff235446b080ab01e22fec6298011001e00344b387d524d619fc3b688c3209a16e44b88f2d14c634c2461c6350d524fdc2c8859b0f6a044c70d40f1803202ec0078011001a00f401b87af0f561f0c3e887c10f9e4ca47f887f90c6a258c70d867f02261aa2055c0bb00320044007800d1bba259c46180f10e5234c4629889d1fe2215c05587f912de29cc34fc30102db158c5ce40f18022003c00680bb12ce37746b0843302da314c07887c10d3d230e05d8ddd001e0044006803d006e1f6c3ee93290f8221547f8416d8022003c00680370e524b9a078c011001e003405d89671bba35843ed872918a60bac11180f112e205b434fd1af24d505b605d8bb50b724132078c433003202ec008800f001a00dc70e8121023e06940b680e1039225bc5da830124d6435c2028d57124a10f200cc0bb001e004400680371c3a2a2c00c85b10b6a41344b880f1024226fc0d281c3240e394469881b508fa314c1758a7324d619742028c2f1eba10f2078c00f001a004405d80190b6a25c44cf836b06ca0db4698896f18a60c0417580f10e46259c6b0820104461acc12088c311b103c60078011001a00dc01e9166817703c4007800d00223abc4cf80371c3a30942d985bb003225c42b68a73037e02ec840926a837f037c0df811a8177) (ReplayFast.packedGroup 6 0x9c7cc405da90618ac24d805d0fc2398442a8ae500f62bbc68989d51bfe04342b6848915ce1cfc8c78ae904b2125403f410d8c561f84009831a80bb34443f08e6110aa18ac24d805d0ada01ec2c88f9909124a3409d813f1f96072437e810d1cb63b6c39f9327080a463c63d8dd4821b3e6402e862b0fc215b42c8928d1f9604340878e6110aa04fc24d813b039236ea37ec7e10c5615b42c8928d1cc221540a0807b04b2125437e4d118fc20174315856d00f62b342c8928d02822c6c13e8ab924fa1d9424a8b2104b201fa33ec71d1f163aea18dc56d00f6050418d91471f4e344433e91e720ed39863fc82309c970db473e450784be31742838427001900de42480369c8f43e45524e3f957a0c0471f423785aa08da71fd0f9155133be3b68cee80771b6c55e8aa5159a3f14202803a9c6f0c04202924a896f2d3c1dd84b7138d14e629c85d29c3b4f345764e1b957a336c562433186622a94a268ac48bb7176c5514a3b8eae0ef451d4d49a5562aba4cac2db132a352270ccaab21f22bda064c0c915a1385e26c922c9c1b386c3ec4e0b860622e2703caad0cba2ae2702c639123d35264058e191a912e4e5c98af09c072c0c2ae8af69be32c042ae8af49bcb2ab42ae8aaa9bb3158c584475f8ebe2bf26e7c563160137363288f0e9b9739b466e4dc58d6a2b126e1c83f034236c21c4c38915f937063e18301158d36fe1b183429b6f197458143818cba2c020a3d1a711f6051c1c048ff8fce1f04428916282cf0c4c1eb87e301160e7c059816711fd365e2028cda9287149413a88e7128601dc33193a89b1f302c49587f30ba60e8c092839682d7145402c816a9b03070c3574bf987fe2fe47ae8ffe9ae70f846b7c859102135b628d901288cf2034233880a98a70fa46294d6784e63cd26b1cf010caa01ec5664d6181ba3e926a4c8091ec6202a18bc315062e01fa6a3c98d1a3d342e3378d0a9a630d7c8944d2f8fbe2124632c25f18ca20fa690c543059134761b292529a2b119423582cb05ed342e338800c941b0c6c03f44fda642164222fc2010e261acc6268c4f1ad61b54506832b09fa12343d3845e917f22fc3f7476f8e1e1dbc9e587969a031acc35c822899ff39b48308ae299f721ac2458b6a99f30c4c1cf4cf3861233ca43ec81710fa4e0a675c9c71382355c5ef881f1e8d335e7458c2e999730b462f824099831d041758e2d0e3a33243b487a10c1218347fe433b8f72432419d85950a2314442cb417781be05dc2ca424185d61c74120480586d62faa13ec729100a2b343738cc115fa36e442b8ccb1bba1f6c3d7827d008630dc04386fb05e2164213ec729100a2b34373827c9997201456687290dce0db413e4cc18aee1ca44028acd0dce3da2402c72906c61f741b1885519822bf46ee8bfd16421ebc3d88083100a31145dc4cc190aa3f220e5c0430e524bec72d80150396021c25793288dcf21546dc41db8d6612340118d530aba318c3b688a70dce20540ed89d313ae24ac4c78d9f205e3dbc056886f11ca1cfc80f8bab19862ec265dc70f030d1cbe0ed870f0d66181c305823d21521cbc36a423d8e1e532c3a9823c8e5f076c18083b28b7b4ac41b68ddd04621904791880510921cbc3f18a5f0f6216f265bc39f0732066421745bd86da1ca402186fb010e02242178dbb0b7a0e6a37dc6fb220932ae3b68a089947398c9574c658a8642c41644c539c52202a620c427084a0032397c23111363c2411886410102226c42b8c151c5e14541e8925507ee107c397855d18822c4c561876d06023bec7f2881e9883226c2df889b0aba08c4320808110ae3054717851507a2495420f872f18822a3c55183010ca22f32620c2310c82215c731472f961a16fc3974c338ca2361a0b5c39b25b205ac0354c2587a233aa29fc6210a7d08d61dd82348b4f169c58f4c21a912071a609c603117e34fa607ceb915a9300e35e8f7297e3108c210800c97cf110c92e40ab841202ac94a463781c618dc2ca4bc98ece2a8a5e0c73f261d2ebe287876097471d3c3048d90973732dc34884c28d4342ac35040b78f7a02da5cbc71b16012e563f78b26972719445794b8d96362c2c3288b009717421c5054b85883a0e62125c70104961c2a2ccc41d0019139e05884e68aeb01ac32182f527f515ce381842d0f1d14262ba857300fd139e13193ad0f861c94351426386b6098c16f85130a1214542cc875d07c2139c1a046a390ae301a2ccc0db0ae21662273c20b00fe1b142b78dbc85bf0d6c77483df09cd098e39387b1062e0c543dd86a30f7a0d6c24a82df0ec20aac13142df8f7a1eec2848dbc84c71d8417a8263045e12a46de870105be1e3c03d84e896ff144c2cc4b6595fa18245844b4b95f218245824b358cba2c1a4e8d33b13a12a2e42c891f08c929ce27c8dae94d72b5c81e8aa694c716d454d4a3f95b22ba468d8a9c94432c2c38e8aae94032c0438e8aac937f2c6438e8ab6936b214c533409d8492027214dc29b05ed267e3d18035006216ba4b8c7b50b22165424c80e300d525264e08bdf19c924065ef8b591d7216ac7a8418386160c3443784db0305208607089628fa715748d047d1a42a252a3e7c9b9170e26cc4c78b670eca07645d5472d95de01ec5714539922a2702282c03100664572253c6351019120e40a82c5103110661ae83e108c9)))) (q (q (q (ReplayFast.packedGroup 6 0x19cc35a835900f62c142b187df16461d040ef83770f6e1ed418491a1114e17f44e39145270e1644575849905bd0d665828563169646a20f0c1df03c22be458b855b0612103c34b8b050fc22c8c3b386b506f6205a0f0c8130e1a077c1bb87ab0f6e1ecc3b383590c9a509432e8b050fc23e7c6d28621166619cc591933b093212548df81e115d64c049b085f305be12f4a0e8cb11f950d6664289d3131e302c4ea876703be284c5268a8106122d6c58287e116461d0458b8d87200e1fc435a8527174a0ed4453827309e60d625adcc8513aa2c5c2b18b5a83bf284c5268a8115b61f8c3f387e916462c9458287670e82158c672865d13aa274c605898f162e361c3f886b50a4e2e94307860d0512229c26d888f061a077c4374949929235ea11ec8490fbe42da02ac05504790e362b2838c9ccb1acc91f433d86020cf2730c7a51fe51dbe359876e980b1acc60247cf8e1e1f3a0b7c19b02dd1de635d87789cb7354459548078e1e532a3e8c509271515c62b687d0828b1c3c40340db8ade051203fc0db00fd036606c807e81af035c03f4141828201fa060c0c100fd05162b8807e816702cc03f40bd817a01fa04fc09f00fd005600a8144829700540a5401380260512719c0130295040e00981028de72bdc56887650de5169e41285a69bd743645934d9995662ba44f48ad89a232adc555911d155933ae38b8dae820f355c46d8243020e0d524b2c46b12ca11924f3c9e7162517962f28d50941b1fa403d82d127bd0c6618c8a0c98eb070c3534c339302202a60ac7a30fde15f436849818a2a11942318171054e01aa4bcc7df22c2145440549658596495a0afc7df01c245841ae815f24062d8a43ec60318651dde18086b30e263de2382c2230e263fd2350c3cb11424afc92b846a8d371d048e34127824e3e0a003c007036918a62d288188bcb3e8443045a9860208047e0458187760c046cc453198ea0c9a27ec29107762602264c1a111f112d6497893711c2225c43480571762194c2b584d4851f15b490a85910b2a4a3424c870884ff038485d4209961a1ddc58941ef8b722a720f2c729004e07bc99d812b00f607941b6836306d2478418082091f3e369431080c51f961224946827f0fd21602104c027025601ec0f2836323c20db42ed836903de4cec2bb927710c2512407a828f1c3a36e20f2c7db03de04ac25a802703ca040403d927726763ccc2bb85c50f561f7443082090bfa1fbc4e389c9138237fc6a98d9f13262f7c6898b2109922c6a080c02726763ccc08042098ada16442ca8499251a125438480b31f9601fc17a8043041209aa147c3bb20c20a3a0f2c7dd03ca01ec01381ef096a21845fe92230ada1ec494282df01b618a460b807e896b07940f78f9f1b4a18843ee87db0f621eac772928d016612d49b992232366125c03f44b583de3694310928d252e3e7c2b68fcb096a17c434d8e5a846b259411a8978896b38242988043285909fe99d8f33164e2c647ed8b1f0e1e061c64185a920a1079603d8027025607bc25a8da509124cec79981e5164e2c647ed8b1f0e1e09fc8f08187190616a412a427f83de12d4013875d1b4a05747cf8be90f560fd477241e5804e1d740f784b51b4a05747cf80c507464cec095807b03ca1eac772827f07eb1264864427f83de12d4013875d1b4a05747cf862100f604ac99d83a3018a07943d5928d143205cc7e5827f07ea0db415290f283cb2fa40f291e0896b0e8c03d812b004e4cec0f785770b8a49dc25a87f113822f7c27e431b86361f6a147c7f11392264c4e38dff1e6601ec2e28b211d962c6c3b2870f231e0a3c71944fda6763ccc27e8d13163513f63f889c7139227046ff8d531b3e264c5ef8d1316421326765918f0ede079a25ac02702564cec79981ef02032c64013807b164e15dc2e292db163e1c3c642818713aa274c4eb8d53131e367c3b78100821b1eec6f5810c84a72af42028acc825707bc10b87250f86009c03d872b1bf61f541b4812b0f66218409ecf9f1b4a18847cd412b8e4a1f0c3ea802700f637ec1b4886102561d8c0f787250f8637ec1b480270e56085c2b6807b1f3e369431080c51f96507c2fc85f326761fa4326918d0cda1a8433c91a7045e0b3425a8ceb04ca4da40fa8c8513aa23ec6ab832b182a4f5a095c1ef1bf60da401387250f861f542b6807b0256094c00685e50e061c0411684a900fe04f426486210cda13f2264c07b0faa009c430425389561c1412984c90aa621822f2c7b30e56085c43e85e4825707bc39287c30faa37ec1b4872b042e009c03d8089045e04ac3d9886110fb15b47cf8da50c423f2c7e945e5804e01ec39287c30faa37ec18dc36910c107be0da81ef042f0db46ee41ef863606d4392807b042e009c2f281ef267634447328e6110f939968078add278e51645764e61a34e305406785809a233444550487d95c22bf4568876707fe21f2688caa317922a448df8a92982b2af48dc8acd237e2aea2f2c5e510b64ac22f2cc1503690c6e39581b4804f0c6c01386250bca4ac263dc46b08c6064c81b45e5863618942f2431b804e06d43e1807b042e1f8418d8c7b10aa1f64608836b05b531ee18d85e5804e06d43e1807b042e394452f85e48dfb215c6a8431b804e4ac40da810f90aa3542086c6c50d8e01fa02ec0671c524f22013c05d2906) (ReplayFast.packedGroup 6 0x2b5c20c871d0a961dcc6d58c72883310140648217154e0bac1928abb234e27dc5328a3115ae467471b83b7004e2b4c4f2865113ae276c6ae8d9f1102087c25e432581923944192896d08320d7c5678363154e10a430f8ade864b25b420c835f06c62b745538acf05d61a04548857705e22b5c8cb871d0862271c4e489cd1bfe355c6cf8881064a36bc82d85210d0e3ff417884f70dda1e949e146878192006433c467d8806069c21e44fd8b722b5220ccddd01910bc6178841915a203244fb8a65146213f442a884f10b62b7456f8679159e19f455d800f018a0a447cf8d5715a633744ad93c1215e085c553467d81920bc43958aa709fa213c56f885b159e187e33c8cdb15ad13f66a880c885e32b5430f8adf0cfa13f430a860105e119f630b860505e30bc456e461f95aa032403d8ad30c062b742fbc8491aa113f606484fd159e17dc37e8adc8bef17dc27e8acf15aa1064568860315a615b4553841915a217f40648ddd0b2a16441af8ad7232e03142448abb234e467433e45f789fa2b3c064857f86d2377227ec81315aa03243e184330e461f544308c43019210cc40982171ca22a9c55d91a70cf20bac27e857f0a961dcc63989d71b3e1e7c38e8ad68aff032420c8217154e0bac3f589f714ca28c42bf843d08721a1c1db8b6b168a087c6ae457f924a24846ab8bdf21ae279410f861e89fb33644928d5719bd10662bb84190d0217fc17894288833032420c8e5129791066064872315aa032420c89ed159d106606487c3143a106456e44858cca30a220cc60915a601ec56f8433157603243e189f714ca28c433c91a7001e049c14884fd292215fc10c88a703ea2a4435887030ec6205c8578aa706da2cea17dcadf13ee29945188acf0cf2049a064c485159e0bec06487c115ae17dc424841917fa2aea2fbc0c90f822fec17d448585f61f1c0644429909e1f043ef8e0c85f70bec3498ad885f72b6456b8aa70e2603243e0885100b62a446288abb233a3e1c111848481932b64a2f8add01920bc60138ad281932b64a2f8add15be1db456b870f01922b5432882f1102a215c4ea8d530bed0bc656f8ad928be2b740648ad50eda2b5c387842913ae367c4b682f105f525b66218ad485f71cfc19240c9819218d442a82fb0f5e1eac4b18591101a20240b982ad19250bee56c80c905f621543ea8ad90e521a4a17dc85515ae207455d91a710ca406c5f58e0d06d21ed417d8aa690cb215431a87af0f56164440688651011207642a90c70f9f0d7c34a45f7933a4352064d4bf15b22b440da80c915be17dc1788f748193032456e87cf10a21f04628899d233d1f3e0da8ad315a2032456e86090f822b6456b87cf232e10c438789c91b3e2ff495047cf959e106455d40c98f8206d456c88490fbe0924064869317e62652349cacf0eca2b5c39f8c05154d032656a87c1100a03222fbcad30aba2b7c56b86b306d6517c387876d15ba2fac42b86951cc6469c5ff8aa68a7b1f0452f42f195b22b7c2fb8ad30d262b5421489d51aa62b5c29e8c63093a0864349836d00861ca426382f10112496a349cad90d26517c56e88551cc51a4e1b68bb48bef2b6403d80270bed10a6328881c88332b6456e919728be0eec5a784b70f824e9c4e389c9139a2a9c6ff88fb1aa6367c44082cb15aa297c40383bb063e1c3c4fb8a6514622a444c2903f234e100c73b876f0be62d12165c7c1109e2fea124c07b15a6092456b86b50e7e0b2c84d8ad90e1e158c20c8adb11d22a9c72985a91575106612482cb21362b64425807b15a6158c56b870f08421cfc35a85bb1522070c20c869315760bcc2144693838610642348abb06ce10a62d48aa68597092468582cb08522b6c2dd8a910aa6475a214c7df109644443e08a911c1a16d456842cb8fbe212c1658d0b17e21e3442142cb9a161f1462e8da323e1092634982490596151c6858adb10962b5c38d873f08521f146d8876320d510a603d8ad30d0229aa165c2490d2601ec569868114d6342c42587df0f8a210421481931789092604280890d262b6c03d8ad310961f7c340896d154e2b5c39f86b516aa2fb41658d290f9e07d456c87270b7609245484b5580f62b4c9188a6b95b21f3e3b28ad70e7e2b6c38d9315167a41ac4d989b90f9e13dc4c78d9f0ef22eac3cc854f16aa2ec24b6c69310961f7c3408acf05d62b6c390823b13ee299456b931514d61cfc35a8d29137226ec85c81ff1b3e22043b287691b5e2b6427b854f2462253c1fb815916d51a4e3e0807b15a6212c4b68dfd0ac62f9c31a86931aa21ca456c8aa721f2469c23e94be97cf25b411e87df0f82212c6e182db101a2ee423e8be7078d25b642587df1c4238a44b682db101a2ee423e850f20a925b631a8ad112da2aec23e94bc92db18d43e0884b0fbe25b2710c7df06e62aec42588090c6a1f044b6c30101ce354403d8ad315a215743e08ad922ee43e412f8aa70e521a4a30fc89712da187a296c2931c610ae629682b9112d37866cf88811b5e416c6f04b6da1b6503c5b64cb1881238825adc775080e205a5a5c30701960caa41acd0b10811a5e46a82288be72ca436986d103f633ea25ec71d05d633640ac8835112e13046d743af811a0ebc98943a98eca25021acc8531b010786184886f10d621146f183a883bf078459287df16461d0403d81df162e)) (q (ReplayFast.packedGroup 6 0x64198884f1aa24124198801905b215043c694af0e1a0b2c4278d510f821f6403c807b1026109c23883af22ee3ccc1b78b9f0e7a1a242a983ad0d4a045c4c686390986493c88c848924920bfc8284541a95e1c34165884f1aa21f043ec833100321d8c03c89ad06ee19142138f330aa60eb42a086a50d5a045c2fe8c110986122488f92e0935b213c6a8801920920cc21c7caed163e2adc359838e866300643b18079109e1f0403d88410fce1f7ca578d510596031c3868f33066211f40ba8aed163e0e3c55b433193ca0c0c19845dd80f6179c2148563160d006600c884f0f821f641b194af08fa431c4b680c700f21c8c0ba89ad047a2bb458f8ab707f217724d6c84f0f8225b400c90c7295e1c8c23e8079018e01ec18489ad160628fc2b19027120926b635987c1109e25b4a5787d906c61c8c23e83f713590cce34884bb0b36164419987b903e6036a4d6c0c7061201ec2ee8aad151a20ae2b190a48bbb031c18485dd1dad10365c393e682eb01ec0638175150e0fe45548ae30ac64eda0bac17515522b8c57482230ac61acc679417582ea084e3a7914482eb0eac4e389cd1aae220421c82eb1a322a3200cc84f0f8252bc38689ad003225b4063807b10260b2c10987df047a43c46d88dc307ee003432684211e660b6c2fe86350d12268c3d49027114e25dc46b88f71bd2260c4fb834f02ca05d48b6850518320e947b34213909e1f044d6801912da00b616594af0e1a031c03c807b13ca44444fb821326763ccc2b189a3114e2294828897711ae26445c380230da60594100904515662a341d890a50eca2d9c3bc802d081a20aa4fbcac71582158c72349e5a6763ccc4f2833186622b2a4f2c9e50ac6084e1098aac93cb279498b8b1e93cb268c4bb89c10da635ac8228b4f155126b63e0884f234e25b63f38d17107a10946854331957a462c19842518d6a16a2109ca47160d01e642787c100f62c044d68ac504a2279403c8d17018e0c0c3ec91110ac60da454d8ab101ea354458a90270446084a03cc76313ca09444d6884f0f8252bc3ec91110e1a0da454d8df3156227dc4b68b151e6603d4111807919a527de128884f0f821f641b48ab1135a37cca57870d0ec601ec5808ac50fce1f7c0638b190e820ec46a88b151e66334c4c18c0b131e3c143fb85cb0e69279612884211a16108c006884f0f821f64283c55308910ebe31a87df109e129c21487c10fb2157c089d22f0b36044c1e3425193ee26b46f982510a0e2c5487c82cb1561094603d8b0104a20ebc58c87df13ee26b46f98ae7158a282c5228a79109e1f04063883901ce0e9416d85fd1ece19344208db1021e45da128c9f7135a37cc12885071e6d09466ab88fb075e2c644d68ac515ce213c3e080c7074a094472f9465021e2c52128c9ad085209421d7c9ad158a2b9c427934313ca031c41c83af0e82325c4aa89c7261e355c39290471ea50ebe4f280c7135a2b1403d83af160127de03d8dce875f2c5402f8a0b148a29e43a08f330eca0bbc1d7927909b6134c6b349e5935a01ec5808df30a0e3ccc64b9075138d26b642787c1218e1f645738363156226b458c89e50a0e46ac58a49e5935a2c643e090c715ce213c3ec83631562031c1d589e31f7126b623e842914c62bd23c6c081109e1f0486387df01ce342c6d8810f0f1925ee232846907ba0bda4b6c84f12d9033e54b80cf15e125b69188d0b04bd141e42787e70a0e25ec68545eb8fd625b48f08ac71d9201eca578ac10e52462c2b185ea8b3f167c87645eb954a2aec03d8ac10e1e213c3e0874f14c227cc2f58abd083e226447f94570c9a342c16989831b1e3134605860d0c1e3c6c1e287f092db1f0c3918c09295e2af44b68da51582158c566865d0e9e2aec8dc8dc51412272c6cb89d513a617f455288a71816263c2c8859b042e0bfc3f88bab0f6a3f2c1d1826d073d25b656687c30e46302455e86db0e9e27cc24491b91b8a25cc55281e5042e094c5608a8f12b626b432e8563221e03d44ea830d0616308c3e3c93b0b5d1cc6301856318261cc48d0478186c209fa3a2c60f286905fe204817e8d27446c3f9468782ba369230fcd0b113116063078e7e8a5747ec7bd44fd9f9e356464d44bd829e031a22dc30b08b510663a28b0a832f342c42140398072065c00940398072065c00a43258f5e16420c8cc7d0f020642026c72700990c8e180818885f70a4c89242f18cc6102440c4107860243f2064c54f0f41031e0648723018e2b44a5e80c9020e394455d4107818e2b4406487c3020e2b7450e92d6820f0c0418f80c715a20bc406486db13ee29945188ad7232e041c5679437169e12dc4d48531138e272455380cb228607ec6ab8d9f25ea16c41918ad50d962ca416590e911a208a417d41079f420322063c0c7159e10645488325157603244fb8a651462041c39284bd15ba13f4a57801115bd13f620c896c897b0324083872508322a443e18a1d09f9041e20c8325018e03241b78ddc818f032437e80c90afe2b5c1928aa7233a469c38e841915220c9455d8add0e9e0bc406487c313ee299451887ef0a62271c1e083c31bfe23ec36c86d306561ac40638107211e086444584f70a561d8c85944198192085c553832515760bc47d08acf08322b742c08ad6883303247d08acf1aa2085c553885510922b5456f867905d6) (ReplayFast.packedGroup 6 0x1da46bd856301ea271c4e089cd1aae308c48a88810cfa416c2eb83f7108e1934461849d0b5d175e2b191dd16f20c342eb472d8fce022404282c912d51ab617580c71af627344408ef28cf7191421987eb03ee08f44308f4c8c8b1d9c322867180f6009c593464583ee1f0c3b3823d0c8a37642b194c9160d191611e81f70f861914a6481f70ece1be413e8d8915721ad439f871d0b522b34337ce511a0d191658881f70f8637742dc8aa114be0d9431845dd86d61f6a0fec7bb0d8e1b1403f88f483ef1d9c32281f70bba1f0411e94c883ef1d9c322801917321d940f787650ece191411e81f710a23d520fbc7670c8a00645cc81ef0ece19143e0823d03fa07dc1b687da83fb1d9c32287c1047a462c1b287da83ef2acc3b4876b149229f433787670c8a00645cc807b0ce21f043b183bb198e06ec4e389c1139a0fdc47d8915110244e40d681a9108a2acc5248a7d141e01ec5818d99060235dc3f381fd03ee211c70b8f810c9a1742338cb990c061d9458145d79122385c45b81370bad17ae2ae8f048abf0d7ca61454186be3772220c2d904ff1b14363807e822721543ec86350fc6157c25381131c1908f63b385eb004e1d8c2a080190fbe21243e08dfd047a370c39182c90eca2c0c2b18671088202048c583010e5209fc5ce8ab28ce31c8c3b285eb0a82006458687c10b72201454e466f8eca2ba2128caff155e2c2c56185630e7e094202ccb6300b20a9c63d427f8e463842091c365024609fa322c765164117ae99d87230bba1d9c394870d0eca1dac5908b15156601ec00c8b0317320f6c4e389c9139a37fc6cf888126ea44948c581ff1ca62acc5248a0f15d20bac6d78cd91e0e06b41df91388bbb1d9458f45418eca1c8c59044e9a4d22c7a257c4af05a217d42fc853b001912be09f8b8088fb1d9c82944718f7a1642229c3e112ca0d02214c35d19210f563e2885314ce20d21e7c2f1112e3f4481843af9aae3f3a1c7c64f0caa1cb219cc65b0cbe2112199ccab1aaa318a16cc7e904621f0c6d442d78ee619847b8413b85ae04ec4ea42d780f61bc4577413b836a04ec6d28ae5167210aa09dcdff15d201ec57781b5091204ec2fe858f0c4218ac5728aed0caa125457383170de2274c60587f3074636fc1a38aa903ea389a09dcae9036a15b44a58d570ada01ec5778a93092a165403f813b1f9e2b3a09dc7e9062615b403d849921920b5c09d8a0d07350b5e18990c900d641b4911827915262aa433d80f5259d0b2e5738aed00f62b8c1ed89c71bfe39445738ef115522bb49ba8abc82eb4aa41b78ddd154a2b1c111836f151e2af4562871302ea1f04566825301ea0d5c4848b871f8a448a0bacac50e26088c4f98a2d0fb20bac8d78acd00f600644248ac115862b2c1ed8ccb0e9e27244e681ff24de37820b2c5bb151d045e5c48b7680772b1c55288130e2e00ea060cd0d096e2aca01dc03b158d01e63b8929c805b005418c4019803201ec08b8d0b0f0e3ccc01682cb01820594063807915822af45638aa50ac652aa03cc165018e213c3e087d9295e1c34165802d0032045c68587871e6620c433786710ec601e403d847d218205d42ee838f08520dcc629873d038a0b5c406898d0c7213a416c90cf017e1eec3de82ff125a41444828489090e28fc24e867685af2ee402c83c682cb213c3e087d9005a006408b8d0b05a61e1c418883b0cde19c403d816505ae11f4860831307320e8486483d524ba00542aa86af05b312bc5cd42d78032045c685878701820b2c016876300f22af45638aa5272e30120b2c377018200b400c81171a160b4c16b8831107601e41d781650bd62b2a0b2c84f0f821f64a57847d06260e641e9833907aa47ec1999054818352bc3868019022e342c3c38f330ec601e403d80c1040205942ac87a70bce3ddc4c182d8875b18d416d4165818201e40b292dd018d0596060884f295e1c3400c81171a161e1c79980790b521cf41ec933a818305944c88969018201e418f94af0e1a0b2c0168019022e342c3c38f33056220c43268763109e01ec55489ef14ba28a45568563216a414c5d5873f156e136426d84d3075a0ddc1d78301114a22e47df83010ac60c7c0fd820304ea35d4473889310e601dc068812921c10eb606382db0bfa330a0b2c079109e52bc38682cb0032045c68587871e6620c403d816504022ab4198c5631ca9030642794af0e1a0b2c00c81171a161e1c799883100f201ec4e3816504022ab42b180c082cb23ec6ff86d30e7a4cec1ec880b1eb6031a060c9c70032045c68587871e81019e1d183b10732031a016c84f133a1f048638019022e342c3c38f33106201e403d94af22221c3401687eb196a10a42ee80c7234e229449689a31c32237448288f702ca27dc7d7850500ce1cf440583e31a8d019e4528b7b11724144369914304022d7c5568a8d026a03bc44a402d8032045c6858787109e1f043ec94af0e1a44444ce90c705a60b34418883b0ce21d8c03d881326761d7403391a70059019e0228f3301821ef417f831927ba0cc403381c128f10cc600a890b25760e5c2aa84930746114c35784c30b2e17f424e8689114a268c5c389c10fee02d2060c39907420f3c00a8013018224a216cc56319a62c0a08bc019109e1f0408b90c711321f646a891a705b221043ef802c85b311242a99176822f))) (q (q (ReplayFast.packedGroup 6 0x15dc0f384b51b15058e5898b270d6a1cfc5448a1b14aa2bf44f381630fb61c8c0da8b090712194c79240f381e602041268241021e0b6213ecd3515dd09365fe8241847a27244c989c71aa637fc50d8a5503ee1f0c59086bb27ce2ae413e8b2726762c6c0f28ba5128230b43878b0920f2136c14381d3061a093211ec1f7047a2bf41208b1b0d6a0b94593875d067611743e18b210e1e11e455c844d19a606c44c18687189a376489293b703ea38540634479848223a411e8afd04820cec22e87af0c6e0b945938b1b0e7e508c3f78c970d9217f41d1806b064a1654911849700fd117619d8241218e2ff4226c2e5164e2bbc64b83bd16361cfc3f781610d6a0904340823d1512286c52a81f7157237bc38e899b133237fc4c791251e622e940fc888b0c3a136c2e58869061a229a19dc2e5164e2c6c1208acd216a2bbc42d833b0fb20da455c8a471aa2113219dc2e50eba08f457e8241159a2c9c85a8aef10b636e434387c316423764394902485cb2c6c39f823d15fa090442a833b159a114408982e5018e406c72f8aef0c962ae2228c63510aa1eac432832516de0b6a172c8551b721c3431a87d90226383417280c70f6a258c2c880c509123aec4bf8bef06520cac1d2820115de0da455c433b848208f457e833b06e718d442a87ab064a129c1b9851317710cee1208855103a02043ec8363021e528a16cd0c72945090611e80f3164e1d045898afd1512286c0fb8b1b0eba0f6c6648b090bfa185c30a856d03ca2ae438e85910912057475d8977189a2e844cc8ba517563ecc63687971c5a133444980570a962bbc473894509ba000c5d8837726d237b41af87ab0fb503ce13e8ab905b22c840138b090476158c12040ef81e603bc5a3419390ae0d7c1f0846308d6064c22881c685b307dc37e827d15722bbc589866f0fae2b3211ec23d1f91090655c9025276e0204063423d8aee08f43388b2707120b64120833b0e461ca48128b2086770204391872929450b662bb838904820b62172c309018d0b6608786e704fa2b3404094a284830b6458d873f04810b66386872916361ad439f8ab90b52207456642418d6a23a455c81b10e3a16a4566423d8e821fac2bb87ef0c122c240da823113da508a0fbc767015a006416587eb0e8219ec1208afd03ee19145ca41f7815a00643b38763047a07dc3b58769059619ec57786ad159a0b643958ab885b3273444080ad00321d9c1208afd0ec608f40fb82cb0cf62bbc3e1895f018e08c4584860905b21c0c10c8b1b05d627246cf89c711b61d0435a871d0dda1e846a184890a8e00fc26542d9815a00643b3824115fa0b2c4e688810cf62bbc17589c71bfe1d8c11e81f70ed61da43568acd1512295436386c51b12027c38e82e51ca2416c55142418ece02b400c8763047a07dc3b58769059619ec57786ad159a1f0c5f487db1572133c18480c704821b1c362833b08fe362403f87fd138e1c740fa933884831d9c0fb80ad0ec608f400c876b0ed20b2c33d8aef0d5a2b34267830905b20c2c18687a70f4a1f0c3ed8365154603d45f48ab905d61d045448a1b14aa1c04381849d043211744e389c9139a236c6118993110216bc33e905b06722d1443784db08f2362439d8cfb050e090222ec0f50e8235ec3f8860f0c1a0ef422e8b6b18462d1432f85ae899f1d9c05680190ec608f40fb876b0ed20b2c33d8aef0d5a2b343e187db06ca2a8c5f48ab905d61a0437c89251336271c4af905b05b211fc381821919c224146268cc1163511fe3dc86c70d8a362403f84cf19910b66063831300322c246928da51f3e15b416c847f25a601fa37cc0190f861f6c1b28aa31aae338410c87030d621b1c362807f20f51ab600c87411512286c52a87c3216a0eec18089c71486355c0628cdf168a1ab47cf90790d621b04361870310d608646e446ad943629543448afd10da229a33dc0ad03ee1f0c11e8c088c8b508c30487e485971d9c056801903ee043c59340ad83ee19143f582cb015a12de4308d50815b07dc2bf80ac85971914056867b06c60db403d82cb0b722a5c54787410c9e12da33dcddd03ed0b2e056864503ee1be43e1807b21262b9416585d797fa2b0a165caff0ac642d418089c7114e1ad458540ad83ee02b416586f90bae2b92165c645015a07dc3b382ca8baf21446a8454d95e216d454b42cb8fd635442a68851059610aa2a6c7eb10c23e8468340ad8c8a07dc3b380ad15722abc03d8aad0c9e1d042dc8a8d1ca22a9425bc3010e6102b632281f70bae39440568ac3096e2c2a056c67b00f6175c32287eb03ee394499d86ad096e2b046b18a61145a37142b186031826136c38e82eb0fde271c4e489c1139a37fc6cf8915110236bc2e991250a9a229c05688851c1d1ab65808f3d1be61cc22ebc67b00f6191402287710d5a175a3b8c6450fd61d8c11e81f725624cec022867b00f60bac3e18a75140e290457f8a99161628843b587690ac61ad42eb89550c1a183c063845d0e5a37fc45387710da21b4c186830b168a07fc67d47718e8205e433e8cad12462c2c5108e1288bb24944e3867d08ba1fc2356c6030dfd175e175864503ee1f0c11e86ad06ee1f9c2eb807b0b7229644f58a25152e1dac3b487411af6158c3278c13139a1cc426d8881061a0c2c66c8b468baf01ec3b18a75140e290457f8a990ed6) (ReplayFast.packedGroup 6 0x1c402393550f9626e46cf8093012a27d22e1c7150eca41aa295c71b0e7e41aa12ec04306ce070c7228dbb033e067429582f504b905ae1e887ab0f6229fc0b5880a87eb1eac3d8885907a20f640b5880c8217042c122c87f0416036a085c0e110fe083c6c6408f848a2a04036806f009201c4023804b02163df438c87cb13722374036806f009201c4023804b02163df41228a810e32023a122c06d00de012403880470096042c7be871707ea09144cd447f87764d7a1fac093012a07dc3cf424591b601b4037804900e2011c025810b1efa023e049808f0489042e0858a610d5a1c7453c410b8b861a8c085831314ca024c04883f508fe29a41fc8c3d087911fe2e1835d07ea042c1898a650f6e11fc54283e10cf60fdc2078a8922c22134619467b8f6e024c04a83e10cf6202c39e8e750f4119ee4268a890ece1a522e1c10b062629942e1867b150a0fd433e8a69109a2a243b3840f0d2b37546ca8f6e8cfb042c1898a6514b2170c33d8a850cfa2a04049809107f210f44928c3f207a29e233ec093004e215c424885514e229a45448bf914e919ee2e1810b0626299404980950cf607dc3a0879d132e19f45ef8a6916a22144544467b88fe2a022e1c67b1502170c23f8a848b8719ec08583170f7a2a0452c85c322be4eb21fac10b04760fd233dc10b0476024c04a81f70cf629a4366867d0f360fd638683f48cfb042c1898a6514b252dc4cd467b8e461a522e1c5c30b8229d431a8a6c821719ec540810b03ea0124025806d00de01c4023867d26a919ee024804b00da01bc038804726aa042c0fa871d012602547de88db133607dc39f879a88ff024c04a87210e8211fa085c10b14c219ec3738a808cfb1c7c33e46e78e421ab6038806f00da012c023804926aa3bf462f8f868cf7042c53086e7133637fc7c38a78821719ec540810b068a0d1c1af83a314d24d7c4938d9f0dcd042e33d8a81018a1ab452c86e7133622bc047809101ea042a373c1f7012602543ce86cd8e7e29e2356c67b0d47394454046a186ba0d1233dc67b0e421a84542834707460f845348c3d26bd1a863e589b318163a341a346958f86301a23fc47f145519f65158bd31f7919ee2dd85b314da038452c46719e8a0bb205acb271fb602d2337c51d1949198e1ad88a08cc31984307860d112519863f987ef077e1d64449465385ea01aa325c7af188d192603591fb1889191e8fd806b09320c92322c97713821b4c3f881f507464b8a2f4c59702ee191a1eac7c510a60f542788785276915e65268a13168d13c641f883d0842342a14ac29524c613c2264d0ab099114766058f8489e31b347f544ef80d2019432444e9892a242c2cb44d18a121fa46d987d0894b1fa409f8b7c88ff2f643d04479894a24e4248446f861e268a226c6b51126223c473886f08de414c39d876b04e90e762c88559134504265568ac102122b4a119c7e10c56203a110c6b7026a3cd459484d1168904a609485e9044204a477d847301e639441ce876713964312110c1b101e606d47288767044104a60798767025239440d8868101e64914110840704b608cc53689ff155622c457a4407902a113440b423393a6275c6058d9f14c61d3c7168d10844303cc9228231018e19e429b89d313b6302c440825b04260eac48341298d0206c407981b51c3a32f41198767102a27544e989d71aa6302c4958d9f080e285c5288a85156e2c645838b1f137e02d41758d3504421e7c3a887530a3a153c4a6894f112e2dac3058129205d101e8a68879099e29e45808b151562282c9878df10c121c5c51d879f1ada1742110c2210f06101c62442d58eb22d0c9d74233997a03cc0d88e1d036a1a0411982d525262acc5818a0f14fa292458a871d0cc619843a784cf138e27244e089591b3e245469a8daf0eea225c5a2894d0a9e123c27792511c0611fa16ac0f3036238743b68d0d15621c5c2028223102e33bc4ea87a51d7908ce0799461036303cc1af847910b627b40d890c7036a1eac34a85e705aa32f40638233069f0e046db865d1a1a2c1a119c30901e6103c1198b19163e13a4374423386121c3475c8f0f13aa274c6ff8c231aa6302c495834f133e133c53c8b01162a08cc30485d30eda393c601813510d1133e686874f25261fba23fc6ed0b12028c594447981e611e439181b508fe133c2399277197a1c3499d8d9116322c1c58f85a7030f061c0ed89d4899f49dc5c68651104a3434581447f86be0f8442b8695100a064c23f87b7092f314c233447f87c2114c1a08c21010a495a23cc479137a17a223cc35f0d46215c34a445d9afa2052226c65d0bf50cee19d83da87eb277c18b438981c2402c1fa8596870f0d940da857101c23284805433b9d6a271a172c0d90b290b5662887b106be385495f83cb0d42441c1c38cf9170a070ca258fcd001a18842bc4119960e2b8c556874f023100ae1cc802b196e0b5438142d98ff206d213ec089010a19fa126c40517ee42d2120c609129108f66a48b0c82c71ad472a40f381e62b3411e89c102c62ae458d81e506021ad46ec89a282c703cc566823d138e37fc7c38b1a81e708f44e089151392264c6cf89c71bfe2a2450d8a5503ee09041268ab916361cfc5d590530e3a03cc593827d224a3b3c1af81f503f207fc23784f11c2a031c13890c7162631b43cb854b02c6)) (q (ReplayFast.packedGroup 6 0xcf463a864d04fa0bdc0a980330179054e1ae831f08660a5c4d8817717be0ddc1e5838508c2054c1fb881916c90e1614b89b117be2c1c6728b2682a70a5c4d9892b1816054a19ec031048613b408180b1063e10cc3e485fd0c660a5c4d98177181624ac1bb939902a7054c131c5b304c5054e98c80370bce50d43f785b313fe3a3c578921f02a6174a018c8590061090e1ef809b020602c41218b09164e2bf458d86091b39090e2d9829713622f7c6728af082ef26c45ef93190b661d7c4ad8af08207070c0bb824301624bc408183df21a60cf400685530d4e0a5c4d98c0b1b5a4c1219ec3df02f20cf418984a4867b0a5c4d889b3287e00dc0038b5917be24442e2830926323d4486f840f067a2d42121c1770386040c97880b1263200dc003835d07be090c158829713622d645ef89b312221714a1f83091ea2103c5a88189067b30d44488901116e268c399837f070a054c5e841778c9a4bc405881771aca0a5e2d987cb04c71c845554243883635c4163846082ef4bc498c409b80664baa018c3e101620d740e180310f6e026a081c5550c461a9a05ec1c301c24bac21483dd033e0fb46c681030179026e405809788d60a9c68a4035834219fa019c3170f7a03846e34031838602c41ae885908a500be058835d01c250ac9758caf068a2a9c1d182a907be2adc184857109322ab42cd85630bfa1fcc8da8ab0800f00c451481771372237414b8a35013600d45268033005e291427f871f145a090c0fa8007012e0cf43de8a2501c21a82003c0070e82294204bc177137223740188a2909fe28b44d98c0b000e294404d833d144a025c4a54031852e28d401a8a4d148a1c6c0188a2d01621a520bbc03502ee2932018c035149a1f2c4d88b590a09001e04d8297146a291423f8a4110b218d453f8a31000e28b418182630e7e00c2131ca45006a1c6c52640318d6a026c019803106aa2414626892d1d76156481a400788b228a404d847f148218d414b8a35000e29241318d7288b311645228035149a1c7c14b8a3508fe290442c809b0c6a29fc51886b50a7a28b4181820109fe3c4c46c453d813611fc5208635052e28d442c81c30d5e35cc070835d24062eba27fca45006a293438f9008852f00d4526829714562f4c14b8035149a00cc01787211a85116619e8a24852f0a5c514433d806a16ec5264297806a293434a809b006600c419e8297145a1164528847f1482042c4a582ff062617f41aa9455146111fe01a85b71499116614b8a2d067a00d4526809b104214f214bc035052e293219ec035149a026c3de8245145a0a5e2828de9137605de59e8a4482b7212c52d8635225e20842c881771c4a0faa04dca39006a16cc526403581362eec018803502b6295403d8a3d0ac619ec2d7415b82b6290404d8bbb16b200cc01880350caa338c2d7415b81362d640038a490e461f0c0198031003229546048d451469026e0038a490e461f0c04d8a351812026c51a8a41000e292439187c30bba16e4512409b9382001c52480330062026c52085b9144a3944516830106aa355c4ea8d5102b630ec52a415b80f6212451e8c3914a1026e46b800714921c8c3e18033005e1a0400c8a1d14aa294404d8a2d17fa28a46a1871d1489026e01b840511ee24844e0803113ba15446638b4d06020eec19e865d02b60a5c27f83290b0a187204ac9b91455001e0188035013628f42b1809508b2295423f867b00321f042d78a4112ba302c003884910a2294451a86030e2e331c5148bfd1459001e23f845914aa1f0400387d48d2b16ec5124459813628f42b18033006200d432e84590b5d025604d8a3d0ac600cc0188035012a293433d85af12c22e1c53d467b8cba193c0798019148114f62db8a408137026c23fca4d006600d45ed8a4485b3215416c445992c22e1c375409b80f629540138a511a1a2912003c03500661c345228c67131222ec04d8a4d0062001c520801914aa3434528802708fd001e01a80330e1a29146338b8713ae262445d8459145a026c52686db006214f42d785b90c9e289451e8365000d14f62b18a3d00f638e452a4459813629343868033006a2914633898b11be1ca422c447f947a158c32e85ae88b329140178705145108f607091650216010c1b081b9062e0fb408f409b8e1a025601a8a1081270c2c65f4091847a2b0a047c5b115e101c66b18ac280df021465b406d88b209a4135822d2419018e17c932e809741743f74049880e08c429b404797fa478201bc047012219ec5408019006e2a22023ca590cf62a040478a5d006e14f45444037806e2a14036806f009201c4023804b00c63df46868a78806f19ec5408037004e29c201bc67b1502023c52e8093006e2a22049c06d00de012403880470096018c7be80930e1e29e2049c06d00de012403880470096018c7be8093012a2812048c5b914e9018e0478a5d0cf62a046fd8063011e297433d8a81012602441b1836d06d2298452c8a69080a0c0421e809b1249018e0478a5d0cf62a04544801914ea018c54288491c9616e452c40638d2a29a4544867b1502006453a88cd0c061a8c33d8a81011e29741b18a6100c611fa351c67b1bba2a0234aca890cf62a04428867b15021f0c0478bfb14b919ee024804b00da01bc038804726aa1c6c33d467d80f60d6431d85748cf70124025806d00de) (ReplayFast.packedGroup 6 0x44ec6ab89d5009119863e080f30182131c267876d064a179c3e18081018e14dc184902713a5131e3e080f30182133c58382919a1a2c0212dc2911aae002a0edc4cf064a03043e080f30f86076c20286791c3a10142f38855010238fc731825a83b71f0407984cf01820c942f387c303b6197426386471f762af440f83011fc9131e3e080f303b61f0c70e41db8f8203cc267832501821f0c33081db098e0d3c304933b238d131e58c80f3166a04a465492450e52010c24e84c7091232ea34dc45305ed198632381db8f8203cc26780c1064a1f0c3b6881713ae367c4ea8dff13a6179c79988a700360c046f989f3272e386c199870f231e197439781da8c8f1f0407980c1064a179c3e18081018e07dc79983090cba3612267c3250f8203cc3e18af715d244c42da8a9d099e21547318ab319b62c52267c7c101e61f0c0608b0315ee256c4e98c0b163e133c58a445787da0bda1c4c5e7141e36dc57b8ae90e0a2aca1b9cb1515ce2ac46818ac486632c7c58c8b0715961acc198432581821f0407987c30f921ebc3308373069e3874378840513a6302c19291e10f360c042a885fd047e165406284570ee10c9619286610f820dcc3e180f301820d3c37889d51aae387420287af0f5a18dc1c485951296176c07a8d1b06ae031c10c8647092a01fc1068c86871319843e083730f8603cc060834f0de227546ab8e1d0bfa47ec1c485db1a36031c34d86c928c10e2631987b10f5e0d941c48bb28d371f0434d80f2864b19843e083730f8603cc060834f0de2274c60589d51aae38743d783250b2e17f48fd879b01c2176c68d80c70d921a6ca30479b880a47841808cc70ee32c7c58c8b070d66443a228c7af23f65274035437386e61142330c66106d221943e080f30f861dc43c6cab31562343455b47718cc221941af87c10f8647841b585db01ea03043b88b1f162a2c0c3a7871d0ac63ccc2d44771860203043e080f30f5e088c1aa89051aae1ddc4ea8cab160119863e187c101e60304432834f1e6607dc42d87dd0e1a1ec464289d513a637fc6a988e9254a024c6698b151d464dd48f04093956634345584007800e024a01bc0370cc115e601b8578852b00dc14a444d806e001c2264221800e00dc1104339800e00dc19c475f806e4a7a077c007006e03ba1e7c007006e0f3a03cc007006e01e225ac007006e12d20f0c007006e07823a9c037000e385a2f9c037000e17ca15cc037000e0ae23a8c037000e2db2093c007006e049a399c007006e250a02ac03700a9060e01b800703050e9e01b83a68e5f001c01b872e898300dc2604731806e001c67d445f800e00dc22f4719800e00dc854400f800e00dc0074457800e00dc22b43e5806e001c1f24011806e001c0084705806e001c4e743b3806e0eca1c6c03707191c060038d048dfb001c45646f9806e2da2376c007006e3c5a005c007006e002a375c007006e23f2374c0071f111b9e01b800722850f1601b83c48d9b001c01b8882870700dc1c146ad806e001c6f146a3800e00dc79a4291806e001c14846a1800e423a34ac007006e3f42208c037000e10421e4c03707911a1e00380371e4919ee0038f808c3b001c01b8e0e8ae3001c720453d800e3982282c0371d8913fe0038b2889df00dc30e44af800e3c1a252c00710e5125e003887088ff001c435446b806e001c7b34465800e00dc7b54459800e21ba229c00710d1113e0038037168910a6003803710890fb601b8007112d0f7e003803710ed0f760038037112101de003803700ed0e3e01b8874871700dc4494057806e015a1c3c037111d0cf601b8b6a85ef00dc445421d806e087211bc00710cd07ae01b8007111904060038037198503063e181b50f561ec43d787ad02020bdc7cf8da5251a3b9406081eb055a0aac15083991b4a079411b8c87092a0502060c7c3036a1eac0808da505ee4a347cf868714321f0c08082f705b21f0407981e51c3a0bf476d80c1067a478209dc23502750cf63e181b50f560a3c03487af0b22165494684951dca02cc8648279041a0cf211ac38f15c904063e181b502021f0407987c3004e06d493b8655190a274c60589d511f61d7499d81e5015a1eac14780690f621ebc1c391e1260e08d46c387f1060248cc2fe85910b2a12bc0ae8495018a3f2c059836b04f21f74033844f055e07d419543878f821f0c01387b1070e0e162dc85da8107020c1f38bb916c6311219ec7c10f561ec43d68cb7263635c217bc62103690b1e9108544853747ec4b84243833634820dec30915b5040e03d83e10fbe213424b40bd83360e5a018c3e108a6345404b87b7071500be058835d017a01ec017810307c200c43ef884d08ce202c0de8096820702f401787c902062caa0a9c2c70535040e01780b106ba070c4298297020626cc1d183df181615541ac85fd0fe64c12081c07b1a2a259404b846509de20dc68586a8805f03841ae8033195e026c1ef84990b2e166c31985fd0ab20e8c01781771366302c081830902a505de3e4903d2595040e605892d0fe6403a05ec103017a15c41ee809a817b02f4596415387460f2c3f98adc820702f408183dd01362cb2081c0bd1df61f2459580b106ba1f240708033013632bc7c783a31e9212642cd85fd190a27544e98c3f18161f2c3f990a2817b02c40e181030062090c03484ed0aaa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148c18840018e2a1db414882b5190a00044c9898f139226643f7904f0f2d000638a80831896062c1ef8945089e1db418889411ba21fc43f78161051213cc2e3833d0002137215ac71513a6275c605898f1b3e1fbc188879709e61a2c2a742918e2a020c3b6894d1ee2199c1f640838d761db414889d71baa3d1415e808318d90a463b68d9f170e1e6415a8d0884b7050426841e38416198a0d8c5bb153905ae0b084ee81a73b7459140c1837a268a05cc74d0e960bda056cb0f284a193c03d8b04810751bc4cc40118bb2175433d8605070d003e426841f02d5002e180830915962d4c56e40098362020c0048f29010600243e181b1162203043e080f305222bb461d89d501a60cc2004c291036203043e080f30f86003c5038aff161a2b942b184050012034c12d8ac280131f0406081b11df6020c14880f3001e2b9461789d31256302c4ea8d5715fe158c3e18b0d140e00243d587b10f5e1eb42398641238e002c05c87f30ba6174439e8ac30746049426683651a3a0e6c168839f250a0d04217829d03c6035c69e806b092612e4243400f8522003c6458291001e034c55e83010649003e3e080f31876274c605801101a6003c3018cc70159003e06987c1018203cc3d78a031582331c64a800e81a7002404181b101821ec43d7838880231f040798c3b13a6302c0d8808301823bec23991b1238e1fcc66383bd077e023c0d887c101060a4406089d3181611cc3f983a3018e179c49589d512b200240828efb0f561ec42e985d1024a13d41cd82d1085e05e40088137116a22dc455838f01a6008c62b40118362030404184730bce274c3e1830d01f224b42d883ef15ed00260d892b103621f041488083289203cc28880090b72281c561801115c914460d887c10522020ca2480c101e62a5c5498a991876180c4e98c0b19922a6a004c7c1018206c414885a10ac603d477d80f30f861ebc3d685e90a2217f430185950b222c3457280e3092a12643598405185e01fc0358f0f13aa08340638d570012321a2f4c5b9161516862dc8afe8a2316e45728c6116150e2683680e10bd2252a148c1b101060a445888389063e1f0406087c30b4e0cc44ea43ef8ac61f0406081b11df603cc1f7895d13a61b742d743ef8ac61f0406081b11df603cc3d587b1181624ac3f985d3074604944fc839b13aa0fdc6ab8c230b410a461c483ef0521133e5e680f285231f0407981b10f862c34148860301823bec58a874f1b210fbe3e080f3018206c4148856306023bec5e642918106030458387c101e61f0c1488b02871302b40d880830f820d7c1f78b110b722a84058838902510fbe3e0808303621f0c26783ef0b7249da267d2b1016204a21f7c0830f820d7c07987c3279e0e263d887af129650ac0708511176502b63e080830f864782041c7c1018206c477d80f30f86020c3d283010612031c0408dc115863f1440a89d51aa616e454780ad10ae0dac74c87dd0e1a515a056c0830612031c040830103622b0c77680830612031c04083010f8203040d88dc1158603cc3e1803b0e522b042dc8a8f00860db43d78c37158a0214199821924b5020e3e080c103623bec07987c3015a1bc44ea80830bce0fbc45341cb81e63bec37889d51aae179c24b80eb114e03cc0e5803b06e61acc1c444978a5e16c4570840525f1072e1b681ca87df06c43e1944303621acc79c4083815a1f0406081b11df603cc3e186f113aa355c24b808107de020c51f43ef8f561ec43d783ee810706c43d887af01050fbe19f836507dd125e05683258f8203040d88efb01e61f0c37889d5064a229c24b840522621acc57344978f8203040d88efb01e61f0c37889d5064a229c2bb89db1102355c47d89d3092e281c5868ac315ca14bc3308bf51a0603e445489e1046e35dc19583b901a9125e45387c10362030477d80f30f92133c24b823f0aa227ea24bc8a71aae23ec3e081b101823bec3e184970cc2337407c86a1162919866118d570d7e1af422980f90b4353142d744cf8f863b2224bcbf50aee24ac1a8835303ba03ec07c84971e0a2ba224bc8a913c2076c17b80d506520cac1d284cf160618047ee85d1026e11dc24b88b6899f2ddc11b43258de227546ab86470ac617ec2d08cdc83b70ee479740ad8f8203040d88efb01e61f0c42b8325015a133c0fb881f13aa274c6ff8d571aa6263c0fb855b0f46076c2b18b030e1e1cfc75d905327b2079a323c5631581133e42b87ce83b72c547e3836b27ce1f743948ab0815b0c940d880ad03b50c9642b87c101e60fdc207816b018d076e3e080c103623bec0798d850f863cca0d8c0c10f8203cc3e183250bce076c0fb8f3311d206c44528e190b6a2e1ca028d5b0e1a133c6c28db719a6381a267c4cf03b61f0407983f7081e0fd406341b1899e0c940ed88e90f8206c40fb80c101e60c046e08df3234e2b04552870f07ea1974726409790b60dac0e193fb012d133e3238661099e1f0406083250bce1f0c95591e08cc3076c3e080f30f8623a43c646478f82030419287c3160603cc57b8b1f1b6e2e8c58a44cf83b60c943e084c791d204a20edc3250f8203cc26781db29521f0407983250182076c5788ae1080a3a3c26788550c8e2afc68185511556398c63841db899e0c9406087c101e6076c57184c710aa1db43308ac10602340c5568e63152e) (ReplayFast.packedGroup 6 0x4840268b0b15fe158c58686b30602268c4d88b3c8243010c37d80890285047e03480430e4e023c32c8b0b043212242c78301023e03ac1aa912b120900e63e48b2b14a605c402185b72176163c0c780390242072404380690cb2155c386872709861f2c5858b0d093a26e45c38b9918d100e63e48a5300862cac0b890bb0b1e063c03480c502ee292c2db8ae50bfa03ac0c986590e1a1c9c02687cb16162c3457f803909ea26cc4d886b30ac62d6449681c705fe505415289ab0295071e130821922b9064e3e48177149616dc59581f5053a0aac1548b0b18ee4e84119803903260cac17f814b2829064e627923c831f1f240bb8a4b0b6e2b942fe8b2b16c601ac9d0850d07763504a1a417181be05c474841778b6e1f245298b2b02ee2abc0b3c04306c202c40b3833082ef1f245958a5301c200cc2db802f031e252c2cd87b90f6a036c244849916161c7c0c993a11772203c1a3873d03ea05dc5c886d883272c2c38f8177136631340c981f508321b620c9c9b116b226cc488834727260e8c1c885df15aa08641849270831f1f245298b2b01c216dc0c7859703e24e846ef8b0a831f17f42db87c914a62cac070803309121264585871f031e4e845dc834703ea1ad45c786d4831f2c2c38f84190a89059e6b0878082971f8c1cf41038eca0c444a0868f0f3212d46c5408f84ce0a8c134406780ce2b8c030802f1609019e5568061160a2c045788a2b136626e44dd8c4d1b3e2204047806702060e8c1eb8f5707f22b4a081caff00c22c1438f8a03101a202c4c6873d05560a8469a8daf19ee1da40b3854f15a6253c1d389e880cf2ab40308b05145626e46cf89b318162c0438f8a03160e1d3c69a8daf0a424162030c067160e2c0435e8aad02062b8c00d801915fe0b2c93e8ac10102031c030873f05d61e644d088811336354c9f383f9160637dc7288a9682071af45568b010036019c5838103158208040e380c700120b2c7c3897712fe2e845ac8bef1756201454b8e0106f22fd208cc80b1c52119a081c7df00320df40c9810280cf2c043a7801b0032018457f86bd155a07dc0338ac102322b8c92f8d35018e26641898ea306ca1bfa08cc0671582394c00d4109811a0d7c4288109010a108c0c7897a8213111c719814b062e07b2046c851003200245a98899048623fa033c1f716021d3c00d80190fd6018457f88130d7a2ab4004831f1f0e04644bb8b7b10a22e844e48bab011a274464b905f1af609b4692841f0746019c79685fd072e1ef47f0409780121f52030c6bd1401006e3a58aff0012006c863872e8037006c07986bd021100f63a782eb00c1006e3a58aff0012025c560801b218e2b8a00dcb010d6a00f43168b0706ee1d2c07986bd155a280c0fb8a0105d625cc7168e3b133626641de83bf1bfe302c4c791250fde07e4798816b0036113204bcb01007a2c1c1bb80f30d7a2ab45018a010ece3e1c5a0897716f631345d089c913322eac23e8d7b192e31b480c84f307860b8428d82f711c224f413a800309b900f63a58aff01e61af45568b0100122154040811307b22b0457882011f0e25fc5f7870515c6126c1e8898d054e025c01e8a968e971a040798b010e962c1c6868b03096e1dc456080f316021d2c58386bd14022ab496293748ee303cc580874b160e34342a08b028e9b1dcc227474b80121cbc42b81c7018e314434086bd029d1c1635e870515591cbe35e80f3155a2b8c382cd971601071e3e481c68dc700241b4872910451af637186bc8de3222421446e38b7204145808aff003203cc36e885510b62c1c3a78d0d16061cac67f8ac08dbb00245fd46c986d2002463c46bd952e17660048a5e8a2b00245fe43d5a3e6205a19bc66507d9071e5828081196a2b04079833507ee37544ea8d57160a00244028dca82df0c4c88040e98fbe2134074816f07aa1f14406880b0a2a01ec7148fe70ec2119c14182a71f5a348441f841f15b606f43ef884d07aa01ec5828563015a2c3c2fe873d038e057c52941c794262b2470588a5117a264c2e884d50202174c39b81330ed61d4a0b7c7c518ba4ed442040e9909a1f7c406880b0e7a03a40b7841f037a2b6c58e87650d7601ec58285fd142602b42b188a5114e264c4b485d882df107c0de8b1d17e21aec03d8b05225e2c5c5998af90aba4ee433b90510aa6127424491d281d321340b7898d225e4ecc074416f909a2604587816f15920d74527416f909a260428a8b17163a1d9435d873d0e1e38a43b082a701d205bc0e38367156a30046b5416fa1623eb4421402d8fbe01ec0078337073205bc016411b8372472408d468b9f9e35647ca42b985720bda343c91f1add1986138826f0ea51906498844e8c0b00246324117822e4f9a2ecc101128116863438996867f00246088033067d064e00488571e5a064a291c009003234bc424825f22ee370a1fdc3fb0ea5144624c8e3c83e307c406d44f580d2209a0c9c19318fe0a9c5b14315862a1b1c3df44d186c24a02243c07f0b290fbe42b836e87bf0f848714389906e51fa164ca9901ea14ba12fc009059200349df825e866303841b080431296484c08f43258d8a36f2122c7bd04890b46486913a856b2c3c326865116e634b458242918e3a288a077c93f089d020e138827301dd000638a80010d761db4992881513aa274c6a9898f0dc6)) (q (ReplayFast.packedGroup 6 0x3ca10ac10f05b2002450e8729026207b410a8df3022d085608782d90032002450e872910aa1f6409881ed03ee1c3407981170446469c8fa83350c9a106c20e84490aa600320f6cb1515662b1c18082011f0e2e744bf85591c0607a65f78b8312c5023e00c810f10aa00243ec8a1d0e520b6400d80f306de020404780c683cf2ba45548309022d023e79985630cba3c3a041c6b317fd002e041808f0462002c0f2812926d9023e0418afb011e079c4748f2683cf020c0058129278e18c2047c00b164e006c0418afb1632285c57681e713aa274c6ff8d530b6a2a840f48b1f066626dc10c849d011e2adc09490451596389c2c3845e811f00243948bfd00860db4133808f042a459a0f4c00b164e2cd4576808315f616d455093c71ca22b2c8078cd683cf002c00d8b27059628220e3c1c70365020e0f381e913da020a0e3c3dd1181020e04181e903ce071c550800b00121c943958c09159637ac5fa8d5713aa079490d41e9838e51220f3cb1900162c9c58f81e7003607a455b8223066507a600581e700362c6458f86b3164e002436480471bd6444a0f3c00b0012079c0f48bfb0e520c6a0f4c1e700162c6458f870f25b64a920f3c00b164e00246d281e50eba05746049460838f002452f8ab71632002c5938009038e2c7c11181e720362c446318983170e275c2d3856d1b6a1ddc56541e7838e002c8e741c78e4600242ee808385fa002e0058082831f1c3c359892d114a19dc45c9051130626644c9926f08da22f4727876f0e86040a005c00b0012297c3ea87db03ee21441b285e282130b3c0f4408380325122005d33b0e462c7c58c8729156e4f9c4c18c4d131e0c4403d806109b63e1c56581f717561de44c58de90446285c0048e6510a204240468c110016031c550808306a905160a2818f1ca600120c7c071000a0024326818f1df6214444c80c706060ec403087411e7a1ad40fb82ef0b8e17320c7c07b028b03cc95e8d0d25aa1d3c4098efb000a19340958177028a031c3f482310ada063c0388f8712ee2dec5d089c908fa46643f7418f86be07f42f741459a1a4b544098efb0256053c2a080048193238c2274005800a03240bb8061046a07dc3a08f3d1c5a1ad44cc8c0b131e454c3f740c9800a3cf40e3818f046a1acc06480710e1e2d3c1dd89c7274e37fc6168bd503f61bb2064c1e703ea071c0c7823b000a018411a864f0ac6197c32d8a070e9e30b4064897716f60ef41df8bbd139205143f783ed0c1a0bda0f3c363038e063c11d800500c208d432785630cbe196c50380c907460eac1a08313018d0326387874f0d661fc49d389c7139210a41f68dff114e367c4648007129a463c61689c309160a3406441c98dca452c8ef41c78e5607dc36d823b046a01c43a083bb216a271c4e488fb1aae264c53b915106022f3c0e390530e6a1ce436f86c10d860a1c1aa82070142114c46241c7800a07dc03085c70b9a1ad479e41958196034434d4005800a1fac0c9c07b10c1063e0a48b0c82ef05245574097894a1a5a002c005012d052632a864f01e601ec0304005800a052432a80f28293001403d864f00c1001611a80050fd61c8c93b87230e1a002432687e7107a1d8c3a0872902872c345578d9326cd001632681431df61c8c0024143846a031c1d5807b00c2158c0a48b0d02ee050c561941529b905de35d8b0c829301ec3868725155e3cf417581f71c75050e386823500121d043b2925f17fa2aba090c9b31362300c5ac86cc81bf037c0a1411187c2139c40740358ffe200c31a8173055a01ac1e3850f0d4a065428985910ade036c228803524ba458453740358d4a06540b9806b06b2038408883eb134e25b45d68ed0804b03140128039225e18d43e48233101e20443da87e310b216442448095262a20849329017158a2c04573830319ca0e949c84025807244bc31a873d004a369423885910f72156406d8e29006a03840a48b1b02422b320a4c03500721f240a483810ece3dc43868b330ce608b402180ab0996155403541498aee1c6c59e89b3136231344c78bdf190a199432e876720a6079c75d40358b7614a454b8aa317921c6c32e8f70804b1254289858d091200e401a87fb10b244bc3e48e29012a1d8441080d9054e0aac0128ee5262a052438685ed166649943c58043220505263e487cb136626c46268bdf269e1d9c203402581b21fac3e4850b063200940a440358e7a00e489786350f92349c40687b30f6a1eac3f185910912144c3b082a7012a05dc01a84bb0aa612c46408b331e661f2c4d989b1189a2f7c9a786d127ca37520bbc09500721f2435786a5032a193413e800d02223bd438689a4812b405c29440359b023dec14f8535006900e62db8039047605dc18e8b7b012900e62db8039227a2c2a0b8c7b90b2900e62db87c916562abc01c8b0b0d6a05dc5258b3d136616442ac8f3e82870d9c11c411f87ca3292026c3ff221d00e62db87c91656294c01c8367009a047c3158aff0ac62c2c0bb8a4b02430c0479d411f8b6e2b942fe87c902ee292c9d084f500f6331c7a489c1080a37e45ef8628809b1f240bb8a4b0b6e294c01c830106ce2b942fe8b2b242a2d8c57f93a10ac60eec66394350a62271c45386cb161500e62fe87c90b6e2cac01c8b6327423674585403980721f245958a5302ee292c2db82f5023e) (ReplayFast.packedGroup 6 0x280c40a881701fe0cf4153894f00ea3d1470f40ff80c22c1427c8b970f2d03961ec8ac101fe0e444d98c0b200a325c6bd83c30bfa0392153c18b05ee0cf41f688ef0ae2147c923867081ff1d041ee83d915822c2442982a7072226cc605898f0a3a325c07f8d2507463a241cc8b0304da0ea2072c061160a03943408a0307221d9c4d989b118162f7c6bd8c850c9a1a9c0e1854d0aee1d7c20d40e5872203941e38b0900c22c14583854707b22b0421989b3137226c46058d9f17be40143b387411baa32143ce924703160adc338833711d90f1e0308b0501ca2c1c2a383dd07b22b044298391136614745698e8916061d042e140e587ba216420e87df10861a4434c8d1f21c60f1c072441d9612018458285470ece106e2958b00883326cc6268f871601070642c891f1516118c0e0865287c7216431a863b131a18e41f1857487bb0f7458483f707f701845828e9f16010fbe2aa891e87d7106c2cc43dd87ee0f64560841f084610841808ad3001a0f743ef82cf1606045c556855310a60fac31a898d0c722bc42da83e30cfa2a5a1f5c4211a16214c35584431ccd0f761ec8ac1160e14744d9839087b30184582802f074f16ec54b42cf8f8a214c4da8da3059e13c21cbc7c510a61edc15389b51b460b3e3c2800c840f2bc42e08a968393036c60b836a803b0184582871b0e9e1f2c4dc8d9f03921e6410390191b3a13e400e420780c22c143e589b116b226cc6058c4d058610d467a41c98ed2081a00eca0300c22c1438d91d515a61f2c4d98c0b0e9e2d3456083130fe20ef41d18d9d02c226e46cf89b116b207248748c4d067a234400e8bb7072e08a41a8843508061e6416787a0872f0184582871b0f9626e46cf874f1c5a36bc2908206803b10cc00e41c980c22c1438d87cb1366302c62684330e9e280c17f87a5060236743f886d31e622b040b083a3077a07d40e483b31b42417a103c061160a1c6c3e589b3131e302c6268a0323aa3bac1df83bd040d0b0e8ad830b06a1081e3a78d7b224a3aec35a876b09f60bdc470893d13e21cec0e98274803b0ecc0fa823b06e200720e4c061160a2cf44d98c4d05261d3c38d8a030f4a07541868d9d0da21c64798816a82f71acc80c81c909ee0b0c2a741578d662c0209cc3f9074a018458283911376220421d83031366313c19481571dee10e44f08cd11222280c1bf8d4f03a605ec05182b3027222d445b88c9071e0f7410385490ed214aa1c8c061160a0e0659e8b0086fb1afc22c4373891a1b3c00389a2858b0eac0308b0514061c8417594350f9600744d989b9137615dc6058d9f1102401c16c82c509dd0dbe590807b16050dae06d848686b348c4685433b81ce148a198cddd07de35420f0c9c71382243c48a85d30ba204cc09a84db09b2229c36181e08657229c235431b95920c0c5098e0b114e22f423584d507f6174217ec5eb15f10bbe556807b15710b86113840106a101e63c9807902fb10e40be843e80e71704578401d8b921c8451582eb137226ec6cf88dd1102007416c82c500e610e48ee87ed067a34d46d7894f1b0501ce1758a2b137622044dc8d9f0e420b140398c6c858b0efca1740738e4228ac4dc8d9f05b20bac46e801d137622044d98c0b0b920b14039817d087e1fb428142d98eaa29ca00ec01d0042091a162c2c5145626cc605876907da0bdc1de8c96859f1e4429087f107da0ef417b41b3836610fa154c9db11021a3421d42a78f621edc27842a586024102151c07711e50a3626986070ba109461348ae5279a2bbc03d806115ce09441008aa915ca002452f842a84d309a400c93cd01e509a600c80f30ece0932093c405024d07b647c8d5f072d012e3f5857703da0064134804b018e03cc151828d158a2af43a78767237d0a362bb81ed0032012c15180c70a3a274c14642a38fd615dc0f6801904d2012c42d88e905460a7e063878b01e5012e2bb823100960a7a151c0191aa2478214fc1ed003201840798a630cba2e8a025c1ed00960a7642d80091e59012e3f5857703da0064134823100c2182402589c117be0a3607981f7009109a60048bfd025109860fb8d9b1af50946573833b15d1090e0518151026d08e60fb845c842b16fc54741ed8b6208e42bb81ed0e4606d4030855d16162c348c387eb24ee394c10a42398aee07b439181b500c215745858b0d0d661ca4557870d0e9e16a456141ed96161d3c2bb87eb03da06d4586927700c2461c359870f0aba08542af8851158616a46518aae842b1c3c359874f140e2b943f7911f2342271c4e4848d091e0c2c18680071bfe354c6cf845312a21dbc462854f19d61e8417489c283db2c2c2bb81ed230e01842ae874f0d6a085451082511ca24aba10ac72b19722b0a0f6c07b01e615dc1188b0b0e9e051460789d3181616d434e82768077136c269826f0d35006e00c80f300162154004810f143a1f6439481ed18220dac1b9801901e60b6401d82150d3e006a10ac01905b203cc0048aa915622acc20283010d661db43c5881725be27540898de5114d07b6005808f803203cc04781ed07ee0cd420780c683db043c16c801900122874394808f026207b40fb8f330e1a006c079821513de2a945588a8d06021cfc11c881f1b0a47d44ea89d30ad215ac11382251aae263c23f8ba90ef2113a11cc10f05b2006400d82338cba))) (q (q (ReplayFast.packedGroup 6 0x9c20389d51aae0b24a698115860200743a3808d8ac63caa024c08d0096002c00d8129011a012c00587e3003608c4024885707a20462024c049011a012c0058081046200742ae8115157a2aa41808b9d15cd0456046804b0016012407981f7010208c400e855d06ee1f24202881713aa04542ff86510152386c5524115811a012c0058081003637fc18e804981e60234025800b03ee020400d8231003a15741e680491df627544e981151aae04dc0ee86070c1617fc5038ac30a5e03e422d8301076e3ed434d40d58462012c0058081003600742ff865102290236118808d15c20354005801b01022afc0a880f3172615440eb8009032d075e0fb8a8282a30354005801b0253212472d40d5811a2b84118801d00120354094801915e607dc3a08e691392367c69a8aab0b72297c54a412981e60234570840501aa07dc40b8741049a275c55f8d9f0e5634d455540d581aa2afc180808d15c242d44e08af504621ad42f389a281ab03543958aaa81ab1c7457a408d9136023455f83010462179c5558b9d15e90236040808d0251028e0a880a303ae11dc22c8453116a22a412180d5080626120eec0f3003a04dc61789db110227546ab88fb080a077456182c916e20c046bb81cb06da08640fa84390e4a460a0eec01d01e604dc61789d51aae125c00485ff032f297c638413795c217fc57241158462179c00e837700121f2408a80a9157e2b0c52f821481530c04617855119ae35744ea89d3047e077447d892b0ba61744054818108ee116445a8243032e04da1c9d0d728620d521c8c87d24ed0e366fa825085cb036c1724333870203cc1658c851e3e4b344eb83331b3e42721c0c291162a1c5c558436b9a7e1fc456183bb15c90cde50489d313ae302c6cf8b4d24cd0cbe5728b0b158649f455743078096006c58685bf153a002458a927d059b297c55942c58352102421d42b7803e008419742538bfa126c04087e310121cf46a887c9054607dc2e2840713aa354c4e98f33056e101420a84172262094c57389fb0e1e26dc0adce4f02b50ade79987c9054607dc2e2840713ae367c36e911324cd0aa60638ada854703cc592421189b6134c34d42079ec226ca0d0c76b2111065e1dc832882b714141839064814b02947e1415787fe0aa43418a2681ff1c8412340cf860e1162039d149089d00b63f183d1109a107c53f880b16c618f431f82a10059019e20689b880c30f2c189834706860d6c108401d803a0184613401d80c22c142d98af1003a2c0c3b2815700c22c1438a807315c62cfc4dc8b8713622d644d98a03191a334c3728aad09460e344968301019d00760308b0500e62b8c5788b0100ce0fdc00e8b3d160e26c44dd8bdf1102065c07f8aad02b63d5c58483a3225d065e0308b0500e62b8c5808b3d13622f7c00e8b0720560fdc68f8dd5161103fe0308b0516022cf44d88bdf07ee3754580807315c600748158b071612483c897884b006a03fc5b7859a80cf01cc5718b0100ce0074583406780c22c145808067167a26c45ef815b1612483c3e28a1482b701cc2fd8dd4819f2b0411e83a680eb036c8af836a80cf01cc5718067160e00745804067819e2c2403380751096483c41f87af00e6018458285b30b762bc40ad8a96819f0184582917f0701019e0d080cf011219fc06783f7106620bc2128ad300ce2ab407f8b00827315640ad85e681ff0184582807315c62b4c09c8ac106122cf44d989b116b2346c54b823d0bce3c2a033c061160a01cc571813915821a0411d82c5160e2c0459e89b113762d644408d1b1eae2a5c1d1912f00cd033e0d080731a1610ba03ac76300e62b8c3408061160a280c03a8b091a161e1c5818715019e2c1c3a083930f95033e0308b050e2a1aec0398ae316021cfc85c8aad202e14ac64684890a8e12748e9912f0c6a490c01a859a80eb204c07f407380ea033c03980ff8a8609f43c7407580c22c141d380cf00e6342c3c38b030d76018458282cd1076214c3b181c308d20d9c60f8aac80e7018458280731606033c3b183d9158210cc58086b5167e26cc626880713722e1c6cf898f0e2a3e1c39f90170e6a1e643b7926f18b627c2039c0731612018458283d915820b3c9078d25160e14744d9838080e701cc583874100e901ce15183d915822164039881107460f445698303032d01ce0308b0501fe070c54b863500e503fe0308b0507b22b0407f8061160a0adc31a83e3040d0ade42c82a30d0e155435542a387221cf40308b05019e1d8c1ec8ac1086626cc4dc89b1189a367c5ef8b01172e3e1c6428dd50f121e6489f818b056e0a8c338407580c22c14067876307b22b042198681172e018458285450f9626cc4dc89b11816367c5ef90050fe20f0c03a42a78a860032072c30121bd033e1ee8061160a0f6456080e5160e216406783770fc60fd42788b01172e2c2435a873f03831d9c6949017167a3dc40fd8203136626c44c78dd720a62eac15e8732819f018458283d91582033c07fcaad083228aa067c061160a033c1b383a6819f0f645608ad3060603fc067419780c22c145808b970d6a1cfc80b8b3d178e34a424489b10dce0e7457840cf81ca2c1c1ee81c10c7221641ec8ac100c22c14584920f032e20fc40490e3172e0bcc3d7851307462f1c23485910386033a07fcad3081e0fea03ac061160a) (ReplayFast.packedGroup 6 0x1f8c04080bd003a179c00280a90d6a0ddc00480451a5e148c42483f70a32046491784ed01aa0c0456181098b72297c54740d58e1e19dc4539051125a229423689911336260c9378bab0f2e1d0c5b38e4f20d2239c4a384a500ee0e2c2a780f9025a197c0d4889e8177011c118801d0bce02a400289ff15ee03543f58081003607dc55f8af3057e02ea06ac047000a2bdc4ff8231003a179c05486b500161d040fb8cbd0e1e00645798eff08e600ac92c8c13031e447c13089c91382248c4cc84d909b60c2c1a58227132624548ee8102817b011c11880a90866001405e801901aa2bdc55583950e260424005847304c1042604081d681ab02f400c84330096002c04081f70b620cba05ec0470462007400280a90d6a10cc079840528d2197440c910f00962754005801b0666355c040834d092d012692c8982808f10cc0028009017a012400c801b0226011a024c0a9009202f40f280d5003a07dc2bb86b5001204240058bfd0ac61c3c219836b138e27244e08dff1aa6229c6cf899324de24545ea8bb7231e3d0c727830122961dbc081817a8193032413a4109817a10cc0048a5f010200240948bfa81ab1cfc05440bd809202a406a873f0179035600c801b1a1a03ca05ec00501520a440fb8143009215dc05486b5180a05dc4f780bd00163434177856307b649646098603031e27244e0899909b2136c88f830b132649bc48a914b020502f60548049180a27bc2bb802701020074552856301770c040c74049815200140fb873f01762c3405e836f01aa2acc84e927d13322b1c92c804881ab001405d8b0d0012297c0f740bd800a02ec58680a9001210142dc8cdb059a2a7205dc0a9000a1cfc35a84330012006400d811304d203cc5ba91e1080a2f7c1898cdb156619143868be88153001458a87c901520a8c03d801d003202ec00580090e822c2c92c85e913062a6c9f38a5f156102ee00c800500120204697884907ee37cc08b8bfb156102a60548005162902a6054800b004e0074002801b080a4c744e985630176020456240a98e8210cc2028dd513a6302c5a680a9000a00249968bfd158902a64e98c0b169a10cc562870d00121f6c1b18813000a3b6a051c1f700161d04002839101e5011e13480468093020400540458096002c00d85bd093608c400e855d000a3ccc079804506022f34496865113a6333c57240458096002c00d85bd0936020406a8ac2805739a45794005808a00ac39e80bd000a0ddc3e487410016006c01387e31c5e203c40581f7272e00742fe8849065e03cc328881513aa37fc2b180a908150116015874100161f8c39e8049245e18f4404884901e607dc013801d0036001405e8e2f065e194440a89db110227546ff93970746102c2028bc1087100ae02285f7008a009c00e81f7021202f4002837700121f240798efb102a27544eb8dff1b3e0cc439185dd24ce158c20580a9021201140138efb03ee03cc40a89d71b3e275400e87e3017a00142fe8253093604a42b192670602229c358832d01e607dc05e8005009200243918ced043210b43838573095202146af831905ca167c0154045821202f400280490016051439180a300f61fa42b6828f01e6179412c806900ca08e4022865909d217f412d40a39aa204240058145017a07dc00e80a310a203cc11c881510fa3a944ea8ac30ac6058a051c01d009204240058145017a07dc002857706ee0cbc1b5860324b2158c4e389c11246266460988fb122a499c2e98301179e229c0958445077626a40518a7682571e6435a930e822b15b400494950bb904263918109003a006407981f7003602f400280091812101c4ea83371bfe10da084c0490012044c00c87e90ada18846d282590fa2096c3ae86690d8a11ec0ae8c80817b01240408313001604543a080bd003a11047cf40bd810200240248115218e0064079812b190a275c6cf89d31816171400281f700160c7c1bb872304721fc42fe860d0c1e0e8c03a86c702a204dc13e84c9215615cc00681090179054655489fb088a3ecc1e241378102002c0048049022a431c00c80f3025632144e98c0b000a1fc41de8405047217f403a81cf13b622044eb8d9f131e07dc1bb813705d64c3c4f78527006e239c5d841378f3a10f42a381a50d4d04ae08a8019046504562a08081096e045404081f700f6007400580051ca21d0492c89990e8e3974716842a822b02040fb807b003a002c0028a0715ca2abc3a082eb1616288471a8e2d0d6a158c1df83bd1332367c452845b131e0c341088ba4800b00245fe857f1aa2001400c80f3009207dc095840713a6263c60581370016085c3a08d7b0fe217f41d181150d621ecc3dd81711f9647041cf4115800a0064079804903ee04ac20389d3181604dc00587410fe20e8c3928009022a1ed43de80db005608b413d8572822b001400c80f3009207dc095840713a6302c09b800b0e821fc41d18d7b0bfa27546118d57003a085c39280090b2a3f2c2b1865d022a021c0428c810ae6127410c85af072603d478c41158e4a002408a808903d9045639284e10019001609b8193042e535410b8137001600743a0836b02a208644e38c23000a1c9400483010ac6229c3588707093a04542d74151801600743a0836b138e53546ab915d022b04549a841378092085c00481131aa204a642480f303ee)) (q (ReplayFast.packedGroup 6 0x2af4554816d15cd00f60228005018e006c03d801d008e27cc0388ac50c8e2a9401e800b10921f7c0fb82db1b8a17f40514047808a0014063801b00f600ac1fc801d234e0e9402388b313d210e40bb8ab113de0ba417185630142002c0618603236e49e445f86b90441028603d801d0ac627bc5588045003605dc00291a7018e21243ef82db0bfa1ad41954047808e001406389230a3a17dc0054047808e011400280c7158e2ba45438ab318b23bda023c045000a031c03d801d017615dc01586db008e002c9e98251122e028205dc0bb017a002a05dc04900f602ec00e40bd809201ec022801b000a21243ef89948177012c05d8ae0807b001406383f9008a50dc01e40a18056011400280c707f2469c3e494370c062f5c4a9838d0d26278c5b089c7047e02840d68ab111f6051c2b486fc8177001406383f9008a00ac0258603157e06ec55540a3957a2b149cb85a12075024e1ff8f5e80231a8c0084049800a031c00d814f008b0114024833f01250126004804500923044799802b000a031c0da801d0146012c2ae800b1092373407940a3809206d400e8009008a0d943ed870d14be30440fb802b000a031c57086f315ea0afc555884901e6194440d408380f60072022c04900560014063804515d22c5454e8a870a2a2acc0fb8a1f207501160228083003901160248009004e2ff4022408380122ff400280c706120124799808315522a341fc882a8107088c00280c70612012405183f910720a440fb912301061cfc4c185690ad624444c7905317561de42e783790705028e00280c7061201240158b77120a24246058b870146002c3018c1b03cd028e79987eb05960e04669408395ce020c554404580560014005804500f6007430180a3138e10c2051c02b000a031c6ab8a3f1cba16e4a1d8a92808b006c0a280f3000a19e475f8044812703841b280090fb6006c0918005006612fc8058345240a166a008c0110c021752046c7370cc21cd2024c049003601ec01384b68093394400e802b0b721cac5498a8d00922a6a040c30907561d0430181e10fe9012600280c706121cfc0fb8e2d011a266a015c01b000a031c5728049020a024c55787cd1aae24944af800b010221246a8802a8127024c00d8049020a00142ef87cd1aae2754051931d01e5028e0248105000a006c3e689050126028c054c02b0015028e00280c7001214742eb409380120204049884917f5024e00d800b0092041400287410f9a2414605872b04ed020600d80f3000a031c57283ff009204146ea89d51aae1f32024c01b00122a6452f80810092212400d80471aa22c32040c01b0102001425e4081803600140638049155e2a64572800918222c2c42480f307fe336a024c01b15ca002c040804912462abc002895f018d020600d85d91531012600d8ae5000a031c60582131615011e36d802a808b001406383091dae18447a8401b808e00245fe8047003203cc00d8005018e011410b8679234e079400e895b13aa274c6ab851d2005011e00d87eb003203cc0238ddd1c3a001406383ab07fe024c01e82eb162a10e49269432808f011c00280c700360064079836500920eac3458a928093006400280470cf20d94063801b01e602040248a8d15623f3c7f6821281032a4c5738fcf0e9e2e9a024c03d12be2a6c1d78924808f006c00c80f3000a031ca1b829f154a2af456283ff0079011600d87eb003209a48f0402b800a00243ef88490675001604080a90016051402280a3000a011c0798c8513aa354c0158b0d298e4d9a015c0810152002c022804701e6051464289d31816012474080bb0bfa1854301801d0152002c0028081008a011c0798145190a274c6058049200a00ac4ea8d5711f6028c1808f330eba024c45381150ace15942ed8bcf01ea0e1c1aa821b08b102ee04080a90016011402380f3028a35fa054c045014602040248301000a00240138857196a0cd40fb801d01e63bec1fb881f13aa355c2b18bf51e5a5012022c0a3010201241808045000a0024574825115ca2aa40058c19022e2e1c1fb89d71a5e344c07940a381020114051800b0dc62b94054836d085502a6013801d008a1b8c2b1800515d2020411a8049060200243ec8849099d028e0248045000a1b24128408180920014004801b04d2216c750808100920c7c05180a90fd204f2054c01d0ac6001400d8049003203cc1808f33114e27543f5834f1909028e00d804b000a012418082310bce3862040c0490036001414e82688093012400d804501021fac00c80f3000a3872040c0490036012c00c80f3000a002414e8081158e2afc6048e990e1a2a941118d370c9a197400e8f9f1f9614fa040c009218d012602280050012028c5748abd15ca0204005874117fa04ec60c80490039028e00480a301022b0c40294d28147011c05480bb0146079400e40bb8016051402380f3190a274c605802b06be002405d87da8057012c118802b15e102ee002800b028a011c38680f3190a27546a9936728560e12054c00523c1011e00287e710a2107c3024045886600140238231017a02ec025800b003602043f185bd0152011439e939710120c0442481cb025102a605d804b001607dc0408005060e2b1a022c047046202ec025800b0102179c05486b50e1e0114011825513e5011605d804b001607dc02382310036) (ReplayFast.packedGroup 6 0x15c1c58937119638c410289c30d7224b2027c00f157a020c0388ac7158a1c4476489f323164e5c59e92911a5226cc4dc89b103a231344c78d9f24de2d64027905317561de469a820509b6231447083ed08a609d409983fd0ad60c3405280f7015d04866e88cf481e735e464189831aa63134495898f13361b4c39a8bab0ef21a3c3cc84db1b16074c02a400f801e03ca033c5b700e1003e0bd80830ac6214c4f9815d136626c4007806718162d6456583f70842107c8e88d0b1576469c28c8ef9125a2de409082190d622a3c56381c30f8a1e143858d7b0a6634ca0aec7cb00e1003e0ae884d0fbe0bfc0b291a7001e30941e8839b107e2104169819b054d059620f91a702bb26cc0418dc51ec1019e4dc8b871366019c3ef8269059e05ec7648165158e462ca2b406790a610cc041856300ce08ec0b288430ec609dc563815d159626e45c38d9f1366263c60589f30e822f946bd877b128231b40b082890c1a1be213bc85313621f1444c827680cf2a9404185631362019c56382cf0fce09de8d38dc5134509a604185630fbe0b3c563885310820fd465341659a1601c4179826906ce0592134cd0b0842214c0388469038605920f3c2a90276158c67941838606533202ac2b3030501461848054809f01440274035806a490a0f2c16d03cd016631a805880cb01940f2426180d241ba000c7410001097e11e8166836b21340da425b8b8a190a009c5c5002500562e2801484b31714275401d8bf2007212ac5f10039094e2fa801c8283050400e425189ca007209fc13f0039090e315801c847f138c00e42398c5e007211bc66d003908d6334801c8467189c00e42318c4a0072110c6230039086e310801c842f142400e42158ada00720fbc7e1003907be3f4801c83070a1425a40558f4e060a027c04f00a900d601a912e80db115403641eda10e17ca0f3d00f26790166400805883cb0ab48b541e19c92012a09cd265054501ee03d813883bf15741464195803e06520eec46d08f101be5c2806e83af008c39841cb80461c620dec021076506ee0108294836b0f844bc415f909a057a0d4c7e7179506963f18b6e832f14a402541938362016a0c7ce85010105ee2f6807082ef50f4051416d905202420b4d3050121058e64e80a882bb2cdc03841518ece016c0258c2b26922eaa002c0050635052600282fc815b00140564147800a0ad2074c00501d1034e00280d2818300140604145800a1bba0a1c005037904f60028578827700147f34137800a077a04ec005013903f600280fc82630014339412d800a25d2095c005212104a600292ca824700149c7411d800a4d8a08cc00512f9045e002934e822b00149d64113800a0dc2087c00525e504260028eaa81e7001452540e7800a294a06ac00516e5031e00283748187001442f40bd800a2ad205dc005161d02a60028a128147001457540a1800a218a049c00510b902460028b22811f00145954081800a2be2038c0051591017e0028a9e80b7001458e404b800a2c5a024c0051665011e2c88489242d01162b191a0807b00141f9402b800a2c8c9158b16804f1554262401b8c12151200cc48919d100460028a1315b604d40978210801700e4151400986124252002c011004e394c00d802700561ca400880190012001440292b0800b0014022800a80570044428803d005501160258168807b3d54008402b80324ac2013c01b00220014013802b0016012c01e88e9098e4ef201ec01b137a0042015c011000a031c08783cd1a62053a013c0110012009c402808f1e6606d477d85e701e6001478780c6804f002c0258cbc8037006c0088005004e27b46a88ddd10a20da41af84bc804f0044013836906be00ac03d801d0032158c048402b8022009c002835f234e0da4063945b01e5009e0088009113a1f645f5885b24ed006e0a48011000a031c00d805b01e6103c40c89d31816004400485dd100a002c02d8681000a3e84394930b013636d41d18bd70039006e0088009003600ac0138131003a0014063830929a616e4546816d153500ae0088005018e0c24340800b005600f403d801d1ca6158c3018a57138e229c2dc87470d662a7201ec005018e03cc27e85da8057004400280c71aa23774428835f029d006e364801180560044038842a8023011c00280c70022355c01580450f920124151807b003a0fe401e823b234e00245fa856306a603e400d8071153a1ca4a64800b0c06017c6378237114d006e3e48049054600f43928005018e011c008807b003a158c0158149074a23ec15b80090102532400540118056011400280c700361f2402482a300f6007402383a507f200f48d38009122624944b489c706fe3d2c45981db08720ba41718bd7001621243ef80e704be05242b18dc30ec6024c72589eb02021d4c13984af0c020044375849f1145024e3e48049054600140158047018e0e9403d801d138e2f5c05440718bb200f2024c005018e01244ea81f7177d01260238049000a031c1d288fb07f2355c02291a70652029415b802b0036024c64d89d313b622040ed8071256215dc37e85650d6e3c32038c047000a031c01583a51936276c4408cd5034a23ec6ab8045234e3d440758329018a00f41b6811c809300f400d80090bd2297c54d4047808a00f40158009021100f6024800500f6007402291a7007a)))) (q (q (q (ReplayFast.packedGroup 6 0x740208025009a028c07380ad001e0c04041813b00f6158c05d804b01521f7c45287a9114e2e745bd888112d202f43938043010a122424c84950dae05cc18c820303f601f436380d9013e05c42fe8c890ba20494108907307ee076a042c5910c7a196201ac04b00b61acc02480830ac602ec054807b01e61d9425184a106023c1445288a720a2260c4cc8b7b132649bc4b480fd0e86456c08140258082013401a80250486051a01ac01d0016010400e80351f6e00e403880a30ab204ec66b4035803a002c026813b008201c401a8563003a02b466b80a2806b00741218034809b007401c40358fc6311491780a0804b028c1518071055204ec181804c803b007431a8d1f14b600d42cd84990ec10076020801d00e20c04151812d01461d9c6ea8ced13aa355c66e80f91baa274c37a898f13aa02a4025813b19b62eac45382bb03b216b42d58ca9012d00760208635003a2c6c38d8138803b0074020863502f602148d38679028e33944ea88fb1aae30fc3e5870d02620d441a98043043203ac0df8025051616540b8806b0f7a02ac06d4025818a2d740124085808205ec00e87e303561ee42ac87af0f7a085406d8ce513aa274c6ab8c3f0f961c340248131060208b433a80430ae60214196892c810b02141a9844b01d62d2416981bf00260e820d5c63512c63114917802482f746e455e817b019904e65668139063640d200ec041003a028c09682a300e20c04168805e803b010400e81a713622f7c6729010834f1f2c38d8196803b18d40fb82150b22258c7e5801c810f03245d5404180822ee431e832f010d063621c843b034e06aa043c08701cd051e10a81470b29021e0208bb90c7a0fa41f384990c9215540e4821520aa005c401851704b214ec04381c5123905765c786d8828b1b4c3688205119624d46c585d10ad615a42524041828a03840ae8039008105160a2815d01cd007600e8f9304a5057631a80750b2a166c3da923b0932348a050c0a1101901be3f182790a1601bc009414783ee08540ae81470b210516012804081ab0d1c10680d481ef2c4c5728209019903561a3820f0289005600b9067002a0214741806e811b0944153405d93320fdc4c78e431cd501560e4806a8083015415187df008218d4921912f109601745dc85130a1e4154070859a808301ec02580a3017602345b181f107ce09ec08280e1063a02f409882eb006634e42cb81f509121b644bf8c4d11be22044cc824719b236bc0d080410a961bc2046c05505461f7c02e80e701c200cc145826100d5015602580a3080a1d9c6ea89af19b627544e989db017a355c611898f1756015406a805f011a1f8c0a1913a81ab0914410408d8c6a09b4266840500be44ec07a87a702860c34185835707ae33e415d8125011a193432e821504a9023607a80a90b5e24ec28281a7031901563b3804b014610146ea89d3131e2eac4ed888113b221ec49589d51aae37fc66d80bd135e133403d8813027602a42bb80bb0142023406a880d0bfa090c5b1865100aa017c07084d080ab136c26c84d3035e3b4c21e879500aa3aea06ac0bb0ece37544e9898f175624ac4ea8d571bfe01ec4d780a903ee035409b84d309b2136c75d901f00ab0b0c02a8490811b02ec20280a907460f5c21d82c5055206b404680f6865f0384145431d87ce134218dcb1b0d6a0a8c2ac8106835706ac37540f18fbe03c20b9c76102e503ce79980a90176012c03d805b0eca03ca0b9c06b16c616540b9880e807701ec054873500761cda0b2c16505510c3e2d480bc82230c3c31e806907c20d740708ea721320442187c63d00e2311424c85590b3604ec062830f01d20e8c1e8818305510c3e1518e8b1a250c1e24a832485fb0c5c209807e85e74bac3de894a85df1ef420980da85cb18243e942e396921e3c169816e844f10543c1822707a90b6e3638dda80db037c3938043038601b4722419d90b2067470283ef1b010b369478c1c833f1dd43a6419d90b24fec40882f5131901b66dd819f033a2474035825d00da527a165c6d10db21ae414981bc81f703ec07c813c85931dd4176429d83860a743ae42b7827624b214ec85905661d84287829c856b0fac23142b385ea0ab49fd42a7846a095214fc7df059d0a7642c898d0d5d0a264d88bdf1372367c4d9898f189a15dc3b38817190a062c95e86b50e7e1b4423e8bab227e362c15e8640829708c40fb8288814b1574054892b014a40bc154812502950a5623786e88467120c1e74221844208cc03540b3802a02ca148c23112310a3e20a83ec851b274c5044289842e095213ec26d02dd032615e80c884f702ec13bc5b900bd09a60fb815c8473133412a41a5802a004c06b419b92ce33e20bac1f71016202411c891e82cb050c8dd415d84aa4ffc00e41479f263824838825281ef090c10a81f7003a051c09292291031036636386c501b1029649580a509b61742052c92b125a40bc18786a280f71cfc025406790961f141ac8840801f2b14038800f157a019c561804f0f8a1c6c9cb8b3d136626e46058d9f014a2a949338daf0ec6148407b884b12da37140338ac3001e05d403d915481ef27cc82c8aca814b08ec9cb80671586003c55e807113e6020c2b185b3157e029456587df109618d401a83ad034a166a052cb3d1366302c626871b1b3a1fc4306860f077a) (ReplayFast.packedGroup 6 0x1c5e6404d80621d94359800510b20132032c0ab011d01660188059017600140478065054603a448f811101cd0196018804b00b201ec09d808f0e4e02ec0028d1313aa37fc07383670086044406f865900d6122417a89870dad01660508031000a0a7c151885902761d9c08a804d809a18d42b1865d14fe0592018c0050062213406a916100b200e431a80be80b3001401880d5036a2f0c8b0884d01060d6c02c80d904b601ac159806481b3001401880d51c522f0a02cc005178645840af805881ab001401887df00720b3c06c800f1026035434483010b66386206cc0d5015600e206ac031000a036401691a71e66012406a808281b300c4002829f0071035610387ca813b251404e40b39baa1d9c1fb827d175500c60188038814b159c23f4031814a00c457e85c11546028455c8005005e2b341808b1b0e7e15ea050c0a1000900c605280b31572001442c863514fe2b7c58d830901aa070c0188acd01af2e747c382010ab207a44bf40d5814a4042059c0a501664042018c031000902ce31a800510b2070c14e82cd0d0d00c61ae8030814b029405940cf800a216405fc11506ba070c01840b38262001442c80b3022a070c3e589b117be33941188fa90d5102ce09890810099029605280ab800a028408a40a5800a21640268ce513aa30fc12e81a681430a740ce4087800a07dc11883de80cf321423e864d0471013600288590c6a29fc0fb821502ea129c1568f97123e09a45bf400999661cda002c0050012023a00ec01d00b500a603d8028803b0c040a4401598060df44964009802a021c00780a10602020c00280810aba012c051807b0276002402d814913462294482897711ee264c1708ec3014a1de402d80050102028c0548015010e003c66f804c8013021c00280810146005400787df0106019c00e83f705520e94180855d015200240c185a50b0a0caa052c203076e35da050c0a1010e00540078813000a1a242d98a3715ed02860438015003a469c2d98005002a204c34480aa810f00540418005016602042ae8087027602840a188a5132622e445e805b0292260c0608977055201ec02580a900921d948c78d791756160c2d181008143001400a808f0fbe212c62980a0810f001404780b3014602fc15483f90286001408a8015010604ec03d804b0102157405489a3117222944968977117a241405280bd0262079c68782c30532414467b821f010d02fe0028015011e00763ef884b003a019a043c0f9010d029600a87df1096314c05080a500cd02ce00a87df1026001404786891096314c0508249061216cc055cf3b15e902963938361008634f46f340a181e2212c3ef808307ae0c4c406898d054202fc7358cf9084e004c0594015802a0014047409f802224b2010c6b50e9207fc369401f8046007c01090eb13e502764c78c4d19ce27c423e408b9a262c2a043c48d03961164351860b067240ba042c13f046e094a037cb4b09fd013622783ed067a1304247918e802b001400a93190545005600a8005009a028c040876702760aa42ad8bbf13aa050c453404d800a013402ec5b3031d01363b38086808304b440b40278d6a2d5a00ac015000a009a01ac65d0465009e1bb8027010204ec038917513aa0a8c0968dd4804f4c64a22871b0b66010200ac005004e012403780a300f60a8c04087670096016c02680bd002a246414885fd0cba061c50440159c52005401a404d99b601740d140359c52012401a8f97010a07d41058bb712ee2f7c6428a09009902161eb83130fc6021201ac3d706261f8c155803504c1021e066817680df00140379318810b022c01ac34106c200d2037c027000a05dc3b380490199009e1eb8313000a009c48c82910bfa2634141806f054602043b3804b0276339432e89d31256263c0ef8bab04da0292037c005263200140bb806f000a16cc15f808680df0f5c1898005041e0d041b08114804f001403780a30546012c09683d70fc6336c05e8027022901be0029319000a02140bb401587ae0c4c3f1898d046202fc037801501ae00d2042c73d000a02142d980878ece2bd485c8aaa810b38a41eb83130fc6001401381a7006a26c404580d517be066c105806b1f2e33940a08513042e0c92013c72706260d849568043068246f40cd82ab01ae1c242548493004d018e11b800c809b19340a54041857e2bd455f86b5038100ee6428dd50ece44fc0c58086806b51cca259066804b2b9c6188b1a803b1f14620878512d9004618280ce800b013409d801d009a02ec0208025001e028c01a82a90022248c45983a501060fe466a843905d20aa41d282a9017602b42b1868d000900460208025001e0134025803505520c0c05183a5189e0c9c0fd8203027624440208025001e0134051803505520e94041830307f20dfc08e801d0176012c154812f026a04cc4c780a900f60044138803b095e1da422781d7067a18042804035804a0104007801d0aee01340518035004a013409d807b010a007406d87bd0f5e15643dc8041001e1f7c39680630e1a04c416d8675045a1d8c620830101ce22943d4804313262fbc055873705f209b404e89030731018e042801d004a1cb4026813b00f6012c06d87bd0ab21ee4020800f01ce0c042d488a5017a2dec393822d00861b4c0558062810b0094020800f003a15dc02680a3006a)) (q (ReplayFast.packedGroup 6 0x748f085770d0201243e589b3189a327c1f240778eb61fc414986d2803f1c443e589b117be26e45c389b3003e0ed43a2401f9816400438886b303221d4420789fc803b00140068b1f0d661c445938acb0f9626e44d88b8717be0b040028b1f164e1f2c4d88bdf13722e1c4d98a171fb602d47b888170316056a006c039000a007c58c809d0f8a003c0418df30e8202fc06b890513661f2c38681a70156158c0218ae72686007466f8a43138e272406288fb114e264c19386b10d8601dc16d8ccd0e0612a4255822f0236003203bc23b01061b6c3b187850f0e00340dc824f01d60d5482086df04521ce446a84d900ed035e0028b191816147400e80c915ad02fe0028b1902621f2c33789b315ae302c3f382cf0039007e04e800f010601942bb871b167a26cc6268c0b189e007c05f83db07c903263f382ce817f2cf404e800f000a020c80785631a990286002933a813b0194050809d163600145938b3d136615dc50d871b00161a041f2409d8142019405f80d7019215dc597800526761c6c6ce8b3d01ca18544d989b10c2e31346058bdf1716401487780570139032634080df01ae0284032857701ca03244ea89d3187e302c055801c819300140328577014202fc06b80df0d0203946c4933b043608546428dd5090a1934333822b06ee07bc12a84cd01d226cc605898f0e6a1ce43619005019103a6055802481cb001499d871b167a26cc6268b8b07c9037e06f81310f960a2403240df81ae02fc0508681000a04c43e589b31816401462680650aee4cec64b8d7b17160f0c0b5875f09f641ac75d8d8881af001405f8b19167a26cc4d88c4d131e2f7c067c00516320794293847d190a375415e85252752062c07740bf814202fc06b80cf1cde2c2a067c71b1b3a2cf406c86030c1e26cc4dc89b1140e302c6cf8bdf16b2401419e80ce81b31d543068544817f028403280d7017e15dc34080d915ce362412640bf80ca15dc050868101ae036405f806d0a51036638d80d881af001458c8be1167902fe34080a100ca15dc09880d701b21f2c002933b017d03663e589b3181640142c089b91b3e313416b92870e9e3674843860d07160cf41c388f3129e24cc2a78e3120321e8410082c881af001458c81310f9626cc62680a11f0e2ada042c1ef010903560fd86cb01970c84380892c817f001458c89b31362302c5ef8b590b021fbc80280e50646183447593548157069c036c06506ce01b2050c0050db601942bb8acb13e62b1456680bf04760284219817a814303446ce874f167a26cc60587f102c226c45ef91491372367c626871b0156185473c80cb01420a4c4988e3081a336743a78b3d1366302c3f8816113622f7c8a489b91b3e1c6c30680d1067a032c17880a081a32cf44d98c4d0e360bea065c7cb13622d645ef89b3189a0cf41e288d10612103c7b290df058608a205fc005159a2b144f98acb00ca15dc552871f207a26cc4dc89b11816367c5ef874f1b3a026c3f88161017e35a46d78c2f0d0a1d7a05fc00515963674552903d1366302c3a787f102c227cc566809b13622f7c8a48c4d0e3e02ac340861521de39e40a78429078a24cc29640ab8e9e1ad4039409b9b3a1d3c59e89b318161fc40b089b117be1c6c16b841107b6183404d83c505ee2d6c17883ec81372cf44dc8d9f1366313438d82e71ffa1e82047c5cb0e7501ce0b086d31e620a4c2774065800a023c048804b00e21d3c04080650156020a037c13b1a950196047806505460204038804b0136274c03989c711f62414054855b090a0c040c49149114e113c365806e81570c0409d82e480e7001404880a91a7602ac711848500e5026e00280910152302c6278d3b209621e417b855b060224b435086cb16950196002809b13a62664482808f0546012c048874f010201c405480d1138e37fc4ac80bf060206248a4806501420cf40f68619091e1584065858881a300141518091015234ec05580cf860206248a480a0817f0f0410190568157412c43c833c8143113c0cf8c552031026e002808f009602443a7808100e231346058c1506020ada047c08f0b662bd40c7800515f62afc4ff8681023d021e30c82d480cb0f0c30d80d107e101661e08203105900c60028168805b1acc0c88750803b001457390b516310016002802d10b2026c1f08087006204ec03282a3003a18d41798a7f00be0aa40a18058803b00b404d801d019d026e002802d10b2007404d863514fe035405e807100960aa418180d6813700c4025808100e20074098813b006201ec2ad801d061d00b601880bb011e001401683e1013609da02cc40f1055013669586d328f602ca016c01d000a00e405e8071009a00b402580e9055208047c383a322d1013601c8071003a02f40258201054602ec03d813b026234ac689402d800a0f44074401d8062012c02c805b0d660124054800500f61d9402682a30106158c03280710602007433b892d114a41442bb802d09461284482899305521b3482986ad1262362a00ec03100ca01c418080830ac6016c3b286b3000a020400e8677114a1ea4828898309422dec5f7848f1c9e1e240ca8329074603a2032c031000a0f84074404d8062016402d876500f6012402580a9047600142198065009a02ec0568d131a6e089c80f815113aa08941428d5305da3d0c47688f10e02) (ReplayFast.packedGroup 6 0xcf41c388c90d5a00b2023c00100921f2c4d98c4d193e302c00284330aee020c01780d9003e401c0238b15153a1d3c6ce83090fe217f430783a3020e0bdc1c38017039e24cc18b867b1c6243f40fa86b70d420d1c35180ed018a02ba023c00100921f2c4d98433003e00bc62685bb15361acc02383090ab243f200fc049000a020c06c87cb1366313464f8c0b15b22b5c8cb86b31b3a1fc4307801e80cb0ed43fa402da3be19aa00fc04f15ae01dc1e2401d805e0002002c01d000a02ac0068079002a032c38887cb13622f7c0374005803a00145908adf01ea2c6a002c001003a001458a93e517c648842d98197025208f457a4005803a00145078ad915d2509c00f922128ba000412f8192803f0eac3e58dd3012e26cc4d8801f02ae302c5ef9001228a256c3ac84ee800b007435987110f9626cc4dc89b1189a302c5c38bdf193e01dc002943f01aa00b407e8ae1003f0ffc8a0401d803a00c400e801501561c4403c87cb13622f7c00f80eb1411007e000801d002a02ac38887cb1362007c10a821b129602fa00fc07917be027a00ec001003a16ec077401d809e007c5908a1b15be1acc38883090f9626cc4d88c4d181624b45ac8077003a089438088c523be449200fc01f28ba007c35987110f9626cc4dc89b1189a302c4888b8717be327c03b8191013a03543a883b500ca1fca00fc001000a16ec052400580e21c443e589b3189a327c00f800480e3000410a80390436252c0d88039042a086c34087110f9626cc62690db193e01c4000894b2585041e03a800081fb186c44340f595de1c441d5812081df00bc54d40a5805e2a7204ec00115a217040178a90812f0eac3e58dd3136626c44dd91410c32302c5ef88812002289c5df817f057210e2038c7410e221f2c4d98c4d0d66302c03b89b10a8a1fc490b83b502d6123417b8c15052901be0758bbe80ab0004107820b23f60152023cd9d0e9e17f4023406582aa38aa02ccea30001013e18f800180ca000405180710122012c5a789c1009e0a8c0378082809f00044098065014601c40548091009e1b6c025805902122d3c4e389c111f62f7c658848516b610a4469812701de29da027c107009e0004180805b00ca028c04880830ac6012c35994b080f71d943a089410ef6393c13a40678d66429c109406580ce020c000807b014a019404882cf0fce0aa4038804b0ac604ec1d887b506021d046478489026e414203dc00100b6019c04180710122019402580490aee1acc3a7807b0602158c4968fc1114a41444c18203132603f43b28009062241a42c98d8a80f702443a786b301060c0c1d88563114e41443d489c709122fbc3fa83290bfa03142cd406d84820202033c001054601c4054809100ce1d9c09d807a80cf000405480590262019404e82a3020e01c4025806d00be0c0409b81090db6085410d8767027603d404b881500ce26442ce88a6812f0c044ea89d31aae229c4c786f5054a45742b38bab03b2025a083c00101d103be0e8822881ab199c7bf40d38c1214e43f740bf8b7602fa05cc0b905ee18343f7409f815603bc615407b813e0a3202cc001054601ec000804b00e2028c048812b0e9e20b40fd8b4f13822f7c4e48d9f00b2264c26b803a80f710cc00082a3014a1a04038804b012202a4032857700f601641f2899913a61d9c6728c85090a1e6410a821b0cce3d141f688ed0ce208ec7c3810f12ee07bc5d08066814f06142e8406f8ac601ba052c0010176024404e80830c0601c403d813b0602011204ec09d000202ec038804b012202a4032857700f604ec05289d513a637fc60580d32096504c740805705ee24dc06a86d706021bd424840a58002019404880bb054602b4038813b009602a42bb8483102a1df405289c711f60c0471188a7022210a42b28567115211640fd8da7064e0f0c2dc80a6814b0a8c0568815012202ec03880a91c4607aa04ec001015a0a8c05d807100960244054813b013a271c4e08dff17be4494241881503f61df41808e231346113c2b280a4813b012c0388091168204ec05480d328263a0417b810713aa274c6ff809d2249041e048804b282601c45a080a91d02041c17b41118d2a3a4c1f641079cf207ac40a88170cae0a3a002c0050dc100ae002802a81a700140694103800a37aa080c0050bc103e6002900e81e7001425640f1800a05b2077c00525b503ae0028fda81d3001409140e5800a046206fc0052845035e0028a16818700140614093800a024a048c0050121032e0028aec817f001455040ab800a2c7a03cc005164d00560028b18802300143ae400f800a2ada006c00515b90006002800d001e282c58c8ac5162a012459f89b3137226ec6058c4f170e22048028001010603642c08387071e0cf446080ab0d0202fc5739343169a01e42b18f43002243f41938015037640fc175817d036502fe00280010106003c58c8ac5001a2c5459f89b30156158c4298a0b1816401402480d90b020e1c4d88b5900ca37cc87e853d156209740cb4001800a003c58c800d162a000458d40b5800a2c6469f8b0a813f1d04605898f0b0235ec80287350c1a0e1c26d85cb013d02ae0078b2e813b07ec065400f801e00e200eca2f17b5003e00e8065001a003c04e80830ac61acc3888107001d027600286810aee2c7c5078049023d0076002800d00ca))) (q (q (ReplayFast.packedGroup 6 0x3bc0fa86d3032d00c63a087f1000a003c1bb8433021201dc0cb40198032003c0c990110f9626c432e8cc4803300c410a8f330e82003c00c8196804f009c018c00f0229009e01380830e8208ec0078f330f9615144d989b1189a302c4c78197005b183c30686d300ee043c0ea81d3011e268a013c01b0e8208ec79985770f9615144d989b1189a302c5ef8c9f0fe205840168f3100ee1b4c08781d51346009c340856300e500b658a80991635009e00787cb1366313464f8c0b0a8a3ccc07b86151d8e00762a287f102c215dc03b814b0da60e1c23a810e803700140528095028e02c407281110c9200e200cc5450f9617f44d980190b2100560888060801f006c078801b0062006c00e80cb007e003c3e589bb1102035c00a89b1136624ac4dc8d9f014203cc6d78521020a2f7c1758c4d00d200143f380830ac600b405587c500a23d5c1d180b1004d0146041876307ee100420188470852193435a8051134500b600d801d0f9626cc62689b11376220401f800f0142032c4dc8d9f1b5e03cc2908b59170e005406b8223176e01745198c6703f2100c186802c80d3032c03c810316b632c461d8159038e10f202ec9c5231e13dc00e801b01960bac06b800506ee3d5c0ac80ea807f006c091803080371d0401f801b00ba063c304809a807f006c01c80050162042c098401b80ba1d0401f801b15ea017400e8741007e006c57085450c1e058c06c87cb1366302c3f883bd070e234c46482f71372367c626856300721a0403491371b5e14847fe40698f9626cc60587f1077a26c45ac89b91b3e31344e190fd21d21a846808e86807f1d0402e8039003a001405880df02161f2c2a289b3137217f460588dd01f2166c3f887b501b612241d1813903ea441c0ae811907324c3c5589297033203fc009803f037d017601c806900ba098c01c801d00ba01bc2a28069052e26cc60587f10d0226e46cf81630b6605845708aab05b20ef4277406f803a020c01c806900ba0a5c2d987570eaa058c4d88bdf15c22bf42028b5b090a32c48a0845680bb00e40348083003a01bc02e80d193622f7c38d802480df16cc050823b007201a40418681003a2b844ff8af515fa01bc3e58545136626c46268c0b17be2d6416187f11ad2205c658816b033e13ec46380d50db1026e3f789c7187e0172013c13903ea009a027c04f0135013602780d08003013400040b3816600020a5c04f059505261718000828b013c0a2414785de000209fc2fd000104e669c8000826b0724000413382ce0002030c061000104be0f18000825709fc0004129862a0002093c16f0001048e12f80008217042c00041218cc6000208fc1fd000104765a9800080ff01fc000410d821a000208dc6370001046667c800082270b7c0004111919e0002087c04f0379042602783c482034a1400040fda856000207cc94b000103d69c9800081df044c00040eda46a0002075c04f07910396774800081c7228400040e181c6000206fc0e1000103761a0800081ab013c10240cf868e0002066c349000102de1a1800081630c4c00040af87a60002052c3cb0001027e1068000813b083c00040978416000204ac35b000101d61b0800080e348843a08f3305020b1c4d989b90c1218343078c4d125a2e1c5558af515ee0e548928ec1061a319c236861c80df101457040698002086c10a894a80cb013c35a87ef02c200141bb90871d763cc403b805707160f144a288e7080a30bc06693a905861dfc37b406380020d741e580830fce2d4c20f816f220e054c1a4846101ba06dc0d24033846a018a006c0b1000100160028015167a26cc00680330612020c2b180f9125900ce0198005002a2cf44d88bdf19ca01e2019c005002a2cf44d88bdf1366263c62680cf00f100be307806480472f745c54005804600bc04180050066063c304805d181a10c2019c0050e8200bc04180230a8a18240198100800b00043a08023000a04c40f087cb1cae15144d983a30bfa313475d9125091207d42388112800b0004002802f0f8a008c393825f034e26cc605898f086217f403a80170d8e08b410582db062e07cc3b1826d1756065a019d1d515a100be0118741006601744d98c0b005d00ce000802300d200cc12f813103c21f2c72b89b30746313472c8d3880d3069c4d989b118162f7c06f87670a6d017602e87ca805f05dc8a2943e80470004017811500020014011802f00d204c43e589b3181600e416787b51af617f40374069800200140118039059e0e5c14d806905bd008e00e8115009e00742bb80712022025c0cb80950046026a04bc04f000a1b6c0cb809500460342038c01d042a00e410d806f8b22122404a40478002085c10580b6803f00048fd832f00d50016002801f017d00b62508505043a120200fc0050062000401c8005003a00cc000810b01c9001602380050106012400f87cb1366302c218860902022b441098af4803f10cc0248047000a020c00e80d9003e1f2c4d989b9136231345ac8c9f1236302c8038c4d005a18246ce8196805b00b457a4047800a020c02380490f9626cc60584310c1e18342fe8c4d193e26e45c38d9f00721a0408381cf03c201bc8038213070e2ba433d86b3061243f2037c04f0092327c56c8ad7159e465c359876f185a01dc28181bc805b013c5c38d9f0e9e3674616876f0c1e) (ReplayFast.packedGroup 6 0x6e00280a10016009400185630ed61da409d804b017602b4734860324b2304c4e0911f12ba134c6c5891503ba24bc64485af03020fb200cc019138e000c0028001002a04ec2b188a7028603240164019800a002c0018001002a012c1ed8cc9017617f416787b50fce04dc0a18013800a000c050813b009616442b1848920a1003600087c50029000e0418001800a002c151800100da0014050800b001e00041518767009604ec00180a3025a01044ab8013135d000e002800b0142009c154804b05461d9c000887d0176006405e81310006271c4e489c11bfe367c4c98bdf004244940fc803a8007002c00780050142009c15482a30ece000443e80bb003204c4219813b0096332464b860f0c1a04241498d2b19c90006002800b001e02841518767009604ec01382a9016207bc00080a3025a01044ab89af13aa274c2798dff1816263c6b48c9717560e8c1df826d0716015c65b88e7126e0ac413a800308b6074c36b857d09210006002800b0142009c15481ef0276012c1518433005e020400680bd0262021c00081ff003627244e0899317be02ca00dc0050016003c0258cc9192e186c084400d8142001401382a9014a0a8c0f78767027600bc00d80bb002a025405281ef016200340238121013a025c4b782210282512c362808d095204040a4824a805f005400280a1004e0aa40f7813b0022012c15180fd007204c400081f501ce005410a821b010a02c405280cf01c204ac06e81ef0c92041c1c48cf11faa00cc28340278016003c05080050276012c15187671f2a103c4e9837b12ae26bc605898f09e6325c8008bab076a0bdc1398700804b1b6c00ac00f000a002c01280a300b6012c07480490e9e1acc041802706ee0054040860905ca447c3f7830d061612344e389c9094a354c6cf899311ce1d943a1807a8053002c304855d014e494200ac0150016001401280270162012c3a780a300b61d9460280bd00921ee406d81cf012e00a44e389c9007a264c10c9241128100a6002800b001e03a4041856300961d3c01280a300b61d9460286b30092332464b860f0c1a0ef41c3810f0da63f044bb8007177a3d0a00ac0050016003c025874f004a028c02d8765180a02f401780e90106158c3598049023601543248283002a3134605892d138600dc4654015800a002c0078027015e012c3a780250146016c3b28c05017a00bc34080110d6601244c189990ede00a480c82dd20b20abc00a89c8805f001405d813304ed009e002800b001e03a4041804b0e9e012401280a300b60aa40a1821307560fe493c8067138e27244e093a71bfe354c6cf890f176e1dbc1bf81d308c90096005800500b61d0401280830092158c0178027017900be00287650d7643e4669814313061f9c20f8127131e0732013c005004a016c35d802d10a608ec04a8027005e02c43f380a51eda187a017c0050016009404185630092012c02d87650d761d0415481430182229c0048fc113822644139826f005e0c44269810e805b001405d802d0b72003402f402d80160014025874f010602ec30185b9008a017c0318142804f003408a87b10c96044a012c00501d1008e09d814305c90076002800b02760aa40a190a71931006e002800b016202043098cfd12ae27241fb899324c100564c991c0802727544e9860f0b96229c605845b061a35a4108400f800a02a2005c091000b004c00281310015001600781150016005400d87c5000a1f9c041870d001e1d0400881a71366302c64b87ef074617f400e8107002e1b1c04b822d025219d464380ed04b21444035401d80161c6c05a4015801e0454005800f002a03440d340158016006c386800501620294088812f012a048408980e5002a036c086864900fe024c25483072516137c12b82b480372cc40054019816204bc08986330269002e0058013801e02fa005c00f022a001400580190fce020c00780b10036395c1d1801d0476031c077811f016e441c4b7807d01c20e6400980da803b003c0cb800b0e82151404187cb136226cc4c78c0b189a007200dc005001600643a087e70106003c16785450c0631aa009c4270025002e0078115000a0ddc2bb87410016006c21980310f96151472b8b1b143626cc307860d0d6a04246268c0b00ed006e00d800b0e82003c00283770f96151472b89b31362183c3068c4d0046009c1de82f720222f7c01a401b80161d04007823b0036069c2a289b313623134605898f17be009400ec6b50059002e0078005016200743e589b313622f7c00580c700b20092005c7410a8a0064008804d007e002a026c5fd042a00140f7810702361b1c324809f20463f540718033222900fe3e589b117be395c3a0808b0f9626c45ac8bdf1366263c6058c4d00c9007600c87410aee003c002823b0072030c0d385451cae26cc0b08c4d00460074577811700160ef427d868109dd007600781a713622f7c3a085450bfa085400281ef190a193400e825326fa1aa201cc2150162029404a812f0226005409f823f060d00c600c86db001e1f2c4d98c4d004614a4027804c804f2aa40138ae6803b1d043e589b3189a2e2c4d88bdf181612cc2a28ebb0d6a13ec00e40278042042200cc0190106009c018856300e100c600c8741004e003c00282811366302c3f883a3189a327c04182c70c1e183479980b10062)) (q (ReplayFast.packedGroup 5 0xc2418589c71392006c6ff89591b3e264c0148bab20a6123424784d9000e23944a88bb10f3a16c42a740018006001400a8001001204c409b85630246017c2dc80bb059e028c00e80b1001a47ec319809d01ea04ac2c5807c801b00040068015000600140048563026e04c4091805f0b7202ec16780a3003a02c438680190022041c00b86c7004204a2004c003001600140078563003204ec0258009010218246bd911f138e27244e08dff1b3e264c8928c6d1756074c009837717620dcc4724013800a028400580030012008c0404009800a0284001800b0ac6006409d804b0026006c051801f0012229c8d08fc1050e266c307860d03a640ec087401f800a002c00780a10006004c00d80a30aee006409d804b0616007c6bd89c7139227046ff8d9f122a449481d87430342051406a88c90671007e000800d002a000c002801300361f9c0588019002217f408380170d8e04a400f80bd0e4e008611680970cea07cc3838c8704b209b44d5802b04ca0e8c25c80ed00d5007e002800300160284007860d0c1e0c34185801b01460ddc00c804b1c5a0bac4cd89991c7637fc4c783bd089a3aea00dc005000200543f3813b059e00b2009c003000a158c0138003000a002c0508001002a158c09d8143005a468416785fd0f6a004a00cc0a100160014001800f004a04ec02587630ed21dac00c80810aba18246bd89c7138237fc4ac8c23122a00843868131008a050c185830d003600a424680fb000e007c09e4029801600140508003002a020402586090aba04ec36b858903ea0454062807500860334133826b015e08bc17c40218142002c0028003001e00940258019010204ec304911f091a35ec4e38dff224a270448a8c230aba1dac3b482e503aa0dcc18680fb0852007e19c87c70051006e00680010006028400587e70aba047420f8125108e19340694019801a000c0008005002a1d8c00c80a300361c3409882db01b6048c2b1805f003a16e4058807d017604ac083811b0c66015407a401b8006002c0078001000a00540068019014615dc3b487630276012c2b1801b0042271c4e489c1139a37fc4538993122a220489282ff03ea075401783770fce0144186801f00620a0c0ff91fb017a041c39382da803f002c002800f0146014c0a683bf003e063402f401f827202bc00f4031800a003c00580a10006012c75d85630ed61da409d821103ae11342278f310cbe22fa017c0050006158c00c8027803a028a010c005001e002c0018001001a005400c80a30ed61da43b1804b0426332464b82a90bfa183c1d183bd0162041c05c86c707da05e40d48089095633343858f9101dd) (ReplayFast.packedGroup 1 0x16001400780a10006006409d804b00121c340988001010218241728d7b0286)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475905 : (runProg 6 (evenMask 217) (s2475905,get4 s2475905 0) p2475905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h43 h44 h53 h56 h58 h59 h61 h64 h91 h100 h107 h114 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475905 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3198,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z860,Z3918,Z860,Z860⟩,(R u27 Z1539 27),Z2331⟩,⟨⟨(R u71 Z309 71),Z3339,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4009,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u65 Z1679 65),Z2435⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3570,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4133 u114 114),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1926,Z2641⟩,⟨⟨(R u7 Z697 7),Z3784,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1451 u61 61),Z2126,Z2823⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3239,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3941,Z905,Z905⟩,Z1569,Z2356⟩,⟨⟨(R u1 Z370 1),Z3390,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z4030,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u43 Z1760 43),Z2477⟩,⟨⟨(R Z578 u108 108),Z3614,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1274,Z4157,Z1274,Z1274⟩,(R u7 Z1968 7),(R u56 Z2665 56)⟩,⟨⟨(R u71 Z732 71),Z3832,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1480,(R u44 (R u43 Z2174 43) 44),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3260,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z973 u28 28),Z3963,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1614,Z2376⟩,⟨⟨(R u65 Z412 65),Z3472,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1127 7),Z4054,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R u100 Z1846 100) u108 108),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z625,Z3665,Z625,Z625⟩,(R Z1317 u122 122),(R u71 Z2003 71),(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨Z781,Z3873,Z781,Z781⟩,Z1499,(R u44 Z2239 44),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3314 u120 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z3983,Z998,Z998⟩,Z1634,Z2396⟩,⟨⟨Z463,Z3517,Z463,Z463⟩,⟨(R u56 Z1170 56),Z4091,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1880,Z2610⟩,⟨⟨(R u6 Z653 6),Z3721,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,(R u57 Z2074 57),(R (R (R Z2802 u114 114) u117 117) u120 120)⟩,⟨⟨(R u65 Z821 65),Z3897,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1520,Z2306,(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3205 u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z3924,Z872,Z872⟩,Z1544,Z2335⟩,⟨⟨(R u71 Z313 71),Z3353,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z4013,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,Z2444⟩,⟨⟨(R u44 Z540 44),Z3577,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4139,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1941 70),Z2645⟩,⟨⟨(R u7 Z704 7),Z3791,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,(R Z2142 u58 58),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3244,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3945,Z921,Z921⟩,(R Z1581 u91 91),Z2360⟩,⟨⟨(R u1 Z379 1),Z3412,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4035,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1775 100),(R Z2484 u108 108)⟩,⟨⟨Z584,Z3619,Z584,Z584⟩,(R (R Z1292 u28 28) u58 58),(R u7 Z1976 7),(R u100 Z2693 100)⟩,⟨⟨Z749,Z3839,Z749,Z749⟩,Z1484,(R u43 Z2181 43),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3291,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z3967,Z980,Z980⟩,Z1619,Z2380⟩,⟨⟨Z428,Z3491,Z428,Z428⟩,⟨(R u71 Z1142 71),Z4060,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R u100 Z1850 100) u108 108),(R (R Z2537 u114 114) u117 117)⟩,⟨⟨(R Z631 u69 69),Z3683,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1321 u122 122),(R u56 Z2014 56),(R u53 Z2760 53)⟩,⟨⟨Z789,Z3877,Z789,Z789⟩,Z1506,Z2280,Z3052⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3318,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z3989,Z1002,Z1002⟩,Z1638,Z2410⟩,⟨⟨Z472,Z3525,Z472,Z472⟩,⟨(R u56 Z1178 56),Z4096,(R u56 Z1178 56),(R u56 Z1178 56)⟩,(R (R Z1902 u69 69) u117 117),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z667 70),Z3737,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1419,(R u57 Z2081 57),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R u65 Z830 65),Z3902,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2315,(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3210 u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z894 u114 114),Z3928,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1549,Z2340⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3376,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),Z4018,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1715 u36 36),Z2463⟩,⟨⟨Z564,Z3591,Z564,Z564⟩,⟨(R u57 Z1235 57),Z4145,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1949 70),Z2649⟩,⟨⟨(R u71 Z717 71),Z3805,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1466,(R (R Z2164 u108 108) u122 122),(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3251,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z937,Z3951,Z937,Z937⟩,(R Z1586 u91 91),Z2365⟩,⟨⟨(R u65 Z396 65),Z3441,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,(R Z4041 u114 114),Z1110,Z1110⟩,(R u100 Z1826 100),Z2488⟩,⟨⟨Z592,Z3633,Z592,Z592⟩,Z1296,(R u71 Z1988 71),(R u53 Z2712 53)⟩,⟨⟨Z760,Z3858,Z760,Z760⟩,Z1488,(R u44 (R u43 Z2224 43) 44),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3297,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z984,Z3975,Z984,Z984⟩,Z1623,Z2385⟩,⟨⟨Z440,Z3500,Z440,Z440⟩,⟨(R u71 Z1150 71),Z4079,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1854,(R Z2562 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3691,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u100 Z2038 100),(R u56 Z2765 56)⟩,⟨⟨(R u1 Z795 1),Z3881,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,(R Z2297 u61 61),Z3087⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3323,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u53 Z1019 53),Z3997,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u1 Z1649 1),Z2418⟩,⟨⟨(R u27 Z480 27),Z3547,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1191,Z4114,Z1191,Z1191⟩,(R u6 Z1912 6),Z2625⟩,⟨⟨(R u70 Z674 70),Z3756,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1423 u91 91),(R u121 Z2100 121),(R u56 Z2813 56)⟩,⟨⟨(R u65 Z837 65),Z3906,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1531,Z2323,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3936,Z898,Z898⟩,Z1558,Z2346⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3384,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1079,Z4024,Z1079,Z1079⟩,(R u100 Z1730 100),Z2470⟩,⟨⟨Z574,Z3602,Z574,Z574⟩,⟨(R u121 Z1260 121),(R Z4151 u114 114),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1958,Z2656⟩,⟨⟨(R u71 Z726 71),Z3827,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1476,(R Z2168 u122 122),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3256,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z950 u91 91),Z3957,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R Z1609 u28 28) u64 64),Z2369⟩,⟨⟨(R u65 Z405 65),Z3456,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),Z4047,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1832 100),(R u57 Z2497 57)⟩,⟨⟨(R Z602 u5 5),Z3642,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1306,(R u71 Z1997 71),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z772,Z3862,Z772,Z772⟩,Z1493,(R u44 (R u43 Z2230 43) 44),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3306,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z3979,Z990,Z990⟩,Z1628,Z2392⟩,⟨⟨Z451,Z3509,Z451,Z451⟩,⟨(R u71 Z1156 71),Z4084,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u53 Z1866 53),(R Z2567 u58 58)⟩,⟨⟨(R u6 Z647 6),Z3710,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u27 Z1348 27) u59 59),Z2064,Z2770⟩,⟨⟨(R u1 Z804 1),Z3885,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,(R Z2302 u61 61),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3331,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,(R Z4001 u114 114),Z1035,Z1035⟩,Z1661,(R Z2430 u107 107)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3564,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,⟨(R Z1213 u120 120),Z4120,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u6 Z1920 6),Z2630⟩,⟨⟨Z686,Z3776,Z686,Z686⟩,Z1430,(R u44 Z2119 44),(R u53 Z2818 53)⟩,⟨⟨Z849,Z3912,Z849,Z849⟩,(R u27 Z1535 27),Z2327,(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3199,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,Z3921,Z863,Z863⟩,(R u27 Z1540 27),Z2332⟩,⟨⟨(R u71 Z310 71),Z3341,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4010,Z1057,Z1057⟩,(R u65 Z1682 65),(R u44 Z2436 44)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3572,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨(R u57 Z1223 57),Z4134,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1935 70),Z2642⟩,⟨⟨(R u7 Z700 7),Z3786,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1453 u61 61),(R u44 Z2128 44),Z2824⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3240,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z907 27),Z3942,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1570,Z2357⟩,⟨⟨(R u1 Z373 1),Z3403,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4031,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u43 Z1763 43),Z2481⟩,⟨⟨(R Z579 u108 108),Z3615,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1277,Z4165,Z1277,Z1277⟩,(R u7 Z1971 7),(R u100 Z2681 100)⟩,⟨⟨Z735,Z3833,Z735,Z735⟩,Z1481,(R u44 (R u43 Z2175 43) 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3261,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z975 u28 28),Z3964,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1616,Z2377⟩,⟨⟨Z417,Z3473,Z417,Z417⟩,⟨(R u7 Z1129 7),Z4055,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R u100 Z1847 100) u108 108),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R Z627 u69 69),Z3668,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1318 u122 122),(R u71 Z2004 71),(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨Z784,Z3874,Z784,Z784⟩,Z1500,(R u44 Z2242 44),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3315 u120 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z3984,Z999,Z999⟩,Z1635,Z2398⟩,⟨⟨Z466,Z3519,Z466,Z466⟩,⟨(R u56 Z1172 56),Z4093,(R u56 Z1172 56),(R u56 Z1172 56)⟩,Z1883,(R Z2615 u59 59)⟩,⟨⟨Z656,Z3722,Z656,Z656⟩,Z1416,(R u57 (R u43 Z2076 43) 57),Z2806⟩,⟨⟨(R u65 Z824 65),Z3898,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,Z2309,(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3206 u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,(R Z3925 u114 114),Z873,Z873⟩,(R u27 Z1545 27),Z2336⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3372,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z4014,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1699,(R u44 Z2446 44)⟩,⟨⟨(R Z548 u28 28),Z3578,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4140 u114 114),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1944 70),Z2646⟩,⟨⟨(R u7 Z706 7),Z3792,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1460,Z2150,(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3245,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3946,Z925,Z925⟩,(R Z1582 u91 91),Z2361⟩,⟨⟨(R u1 Z383 1),Z3415,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z4037,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1778 100),Z2485⟩,⟨⟨Z586,Z3620,Z586,Z586⟩,(R (R Z1293 u28 28) u58 58),(R u7 Z1977 7),(R (R Z2695 u114 114) u120 120)⟩,⟨⟨Z751,Z3840,Z751,Z751⟩,Z1485,(R u43 Z2183 43),(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3293,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3968,Z981,Z981⟩,Z1620,Z2381⟩,⟨⟨Z431,Z3495,Z431,Z431⟩,⟨(R u71 Z1144 71),Z4061,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R u100 Z1851 100) u108 108),Z2545⟩,⟨⟨(R Z632 u69 69),Z3684,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1333 27),(R u56 Z2019 56),(R u53 Z2761 53)⟩,⟨⟨Z790,Z3878,Z790,Z790⟩,Z1508,Z2281,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3319,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z3990,Z1003,Z1003⟩,Z1639,Z2411⟩,⟨⟨Z474,Z3531,Z474,Z474⟩,⟨(R u56 Z1181 56),Z4099,(R u56 Z1181 56),(R u56 Z1181 56)⟩,(R (R Z1904 u69 69) u117 117),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3739,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1420,(R u57 Z2083 57),(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨(R u65 Z832 65),Z3903,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1528,Z2316,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z895 u114 114),Z3933,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1550,Z2341⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3378,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z4019,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1720 100),Z2464⟩,⟨⟨Z565,Z3593,Z565,Z565⟩,⟨(R u121 Z1249 121),Z4146,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1950 70),Z2651⟩,⟨⟨(R u71 Z720 71),Z3806,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,(R Z2165 u108 108),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3253,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z945 u91 91),Z3952,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1587,Z2366⟩,⟨⟨(R u65 Z399 65),Z3443,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z4042,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1828 100),(R u57 Z2490 57)⟩,⟨⟨Z596,Z3635,Z596,Z596⟩,Z1298,(R u71 Z1991 71),(R u53 Z2713 53)⟩,⟨⟨Z761,Z3859,Z761,Z761⟩,Z1490,(R u44 (R u43 Z2226 43) 44),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3300,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z985,Z3976,Z985,Z985⟩,Z1625,Z2386⟩,⟨⟨Z442,Z3501,Z442,Z442⟩,⟨(R u71 Z1152 71),Z4081,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u53 Z1860 53),(R Z2563 u58 58)⟩,⟨⟨(R u6 Z641 6),Z3694,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u100 Z2042 100),(R u56 Z2766 56)⟩,⟨⟨(R u1 Z798 1),Z3882,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,(R Z2299 u61 61),Z3096⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3325,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u53 Z1022 53),Z3998,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u1 Z1650 1),Z2422⟩,⟨⟨(R u43 Z481 43),Z3550,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1194,Z4115,Z1194,Z1194⟩,(R u6 Z1914 6),Z2626⟩,⟨⟨(R u70 Z676 70),Z3762,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1424 u91 91),(R u121 Z2107 121),(R u56 Z2814 56)⟩,⟨⟨Z840,Z3907,Z840,Z840⟩,Z1532,Z2324,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3235 u61 61) u64 64),Z35,Z35⟩,⟨(R u27 Z900 27),Z3937,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1562,Z2348⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3385,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),(R Z4025 u114 114),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1744 u114 114),Z2471⟩,⟨⟨(R Z575 u108 108),Z3603,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1261 121),(R Z4152 u114 114),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1962 7),(R u56 Z2658 56)⟩,⟨⟨(R u71 Z727 71),Z3828,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1477,(R (R Z2169 u108 108) u122 122),(R u56 Z2882 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3257,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z3958,Z951,Z951⟩,(R (R Z1610 u28 28) u64 64),Z2371⟩,⟨⟨(R u65 Z408 65),Z3463,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1122 7),Z4049,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1837 100),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z616,Z3651,Z616,Z616⟩,Z1307,(R u71 Z1999 71),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z775,Z3864,Z775,Z775⟩,Z1494,(R u44 (R u43 Z2233 43) 44),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3309,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z991,Z3980,Z991,Z991⟩,Z1629,(R u43 Z2393 43)⟩,⟨⟨Z457,Z3510,Z457,Z457⟩,⟨Z1158,Z4087,Z1158,Z1158⟩,(R u53 Z1869 53),Z2594⟩,⟨⟨(R u6 Z648 6),Z3716,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1412,(R u57 (R u43 Z2067 43) 57),Z2771⟩,⟨⟨(R u1 Z806 1),Z3886,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,Z2303,(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3333,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,(R Z4002 u114 114),Z1041,Z1041⟩,(R u65 Z1670 65),(R Z2431 u107 107)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3566,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,⟨(R Z1214 u120 120),Z4121,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R u6 Z1923 6),Z2632⟩,⟨⟨(R u7 Z688 7),Z3778,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1433,(R u44 Z2121 44),(R u53 Z2819 53)⟩,⟨⟨Z854,Z3913,Z854,Z854⟩,Z1536,Z2328,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3200,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3922,Z866,Z866⟩,(R u27 Z1541 27),Z2333⟩,⟨⟨(R u71 Z311 71),Z3351,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4011,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1684 65),Z2437⟩,⟨⟨Z527,Z3574,Z527,Z527⟩,⟨(R u57 Z1225 57),Z4137,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1938 70),Z2643⟩,⟨⟨(R u7 Z701 7),Z3787,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1454 u61 61),(R u44 Z2130 44),Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3242,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z913 27),Z3943,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1575,Z2358⟩,⟨⟨(R u1 Z376 1),Z3408,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4032,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1769 u36 36),(R Z2482 u108 108)⟩,⟨⟨Z580,Z3616,Z580,Z580⟩,⟨Z1286,Z4166,Z1286,Z1286⟩,(R u7 Z1973 7),Z2682⟩,⟨⟨Z739,Z3835,Z739,Z739⟩,Z1482,(R u44 (R u43 Z2177 43) 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z188,Z3262,Z188,Z188⟩,⟨(R Z976 u28 28),(R Z3965 u114 114),(R Z976 u28 28),(R Z976 u28 28)⟩,Z1617,Z2378⟩,⟨⟨Z421,Z3488,Z421,Z421⟩,⟨(R u7 Z1130 7),(R Z4056 u114 114),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1848 100),(R u121 Z2528 121)⟩,⟨⟨(R Z628 u69 69),Z3670,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1319 u122 122),Z2005,(R u53 Z2758 53)⟩,⟨⟨Z786,Z3875,Z786,Z786⟩,Z1502,Z2276,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3316 u120 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z3987,Z1000,Z1000⟩,Z1636,(R u43 Z2399 43)⟩,⟨⟨Z468,Z3521,Z468,Z468⟩,⟨Z1174,Z4094,Z1174,Z1174⟩,Z1889,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3733,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,(R u57 (R u43 Z2078 43) 57),(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨(R u65 Z826 65),Z3900,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1523,Z2310,(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3207 u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,(R Z3926 u114 114),Z876,Z876⟩,(R u27 Z1546 27),Z2337⟩,⟨⟨Z315,Z3373,Z315,Z315⟩,⟨(R u6 Z1069 6),Z4015,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,(R u44 Z2448 44)⟩,⟨⟨Z555,Z3579,Z555,Z555⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4141,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1946 70),Z2647⟩,⟨⟨Z709,Z3801,Z709,Z709⟩,Z1462,Z2152,(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨⟨Z88,Z3246,Z88,Z88⟩,⟨Z928,Z3947,Z928,Z928⟩,(R Z1583 u91 91),Z2362⟩,⟨⟨(R u1 Z385 1),Z3417,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),Z4039,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1784,(R Z2486 u108 108)⟩,⟨⟨Z587,Z3625,Z587,Z587⟩,(R Z1294 u58 58),(R u7 Z1978 7),(R u53 Z2701 53)⟩,⟨⟨Z755,Z3841,Z755,Z755⟩,Z1486,(R u43 Z2185 43),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3294,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z982,Z3973,Z982,Z982⟩,Z1621,Z2382⟩,⟨⟨Z433,Z3496,Z433,Z433⟩,⟨(R u71 Z1146 71),Z4062,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,Z2548⟩,⟨⟨Z633,Z3689,Z633,Z633⟩,(R u27 Z1336 27),(R u56 Z2025 56),(R u53 Z2762 53)⟩,⟨⟨Z791,Z3879,Z791,Z791⟩,Z1509,Z2287,Z3083⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3320,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3993,Z1004,Z1004⟩,(R u1 Z1644 1),Z2412⟩,⟨⟨(R u27 Z477 27),Z3545,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1184,Z4100,Z1184,Z1184⟩,Z1905,Z2621⟩,⟨⟨(R u70 Z670 70),Z3742,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,(R u121 Z2096 121),(R u56 Z2811 56)⟩,⟨⟨(R u65 Z834 65),Z3904,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1529,Z2317,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z896 u114 114),Z3934,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u27 Z1552 27),Z2343⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3380,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z4021,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1721 100),Z2465⟩,⟨⟨Z567,Z3596,Z567,Z567⟩,⟨(R u121 Z1251 121),(R Z4147 u114 114),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1951 70),(R u56 Z2652 56)⟩,⟨⟨(R u71 Z721 71),Z3823,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1471,(R (R Z2166 u108 108) u122 122),(R u56 Z2878 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3254,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z948 u91 91),Z3953,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1589,Z2367⟩,⟨⟨(R u65 Z402 65),Z3445,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1116 7),Z4045,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1829 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z599,Z3639,Z599,Z599⟩,Z1301,(R u71 Z1993 71),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z769,Z3860,Z769,Z769⟩,Z1491,(R u44 (R u43 Z2227 43) 44),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3302,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z3977,Z986,Z986⟩,Z1626,(R u43 Z2388 43)⟩,⟨⟨Z443,Z3505,Z443,Z443⟩,⟨(R u71 Z1153 71),Z4082,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1863,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z642 6),Z3696,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u100 Z2048 100),(R u56 Z2767 56)⟩,⟨⟨(R u1 Z800 1),Z3883,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1513,(R Z2300 u61 61),(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3327,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z3999,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1653 1),Z2424⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3551,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,⟨Z1200,(R Z4116 u114 114),Z1200,Z1200⟩,(R u6 Z1915 6),Z2627⟩,⟨⟨(R u70 Z677 70),Z3763,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1426 u91 91),(R u121 Z2109 121),(R u56 Z2815 56)⟩,⟨⟨Z845,Z3908,Z845,Z845⟩,Z1533,Z2325,(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z3938,Z902,Z902⟩,Z1563,Z2351⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3386,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4026,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,Z2475⟩,⟨⟨(R Z576 u108 108),Z3610,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1263 u91 91),Z4155,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1965 7),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z729 71),Z3829,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1478,(R u44 (R u43 Z2171 43) 44),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3258,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z3961,Z952,Z952⟩,(R (R Z1612 u28 28) u64 64),Z2372⟩,⟨⟨(R u65 Z409 65),Z3467,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1124 7),Z4050,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1838 100),(R u57 Z2502 57)⟩,⟨⟨Z619,Z3661,Z619,Z619⟩,Z1309,(R u71 Z2000 71),Z2753⟩,⟨⟨Z777,Z3866,Z777,Z777⟩,Z1496,(R u44 Z2235 44),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3311 u120 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z992,Z3981,Z992,Z992⟩,Z1632,(R u43 Z2394 43)⟩,⟨⟨Z459,Z3512,Z459,Z459⟩,⟨Z1163,Z4088,Z1163,Z1163⟩,(R Z1874 u5 5),Z2606⟩,⟨⟨(R u6 Z650 6),Z3718,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,(R u57 Z2070 57),(R (R (R Z2800 u114 114) u117 117) u120 120)⟩,⟨⟨(R u1 Z808 1),Z3895,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1518,Z2304,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3335,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4003,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u65 Z1673 65),(R Z2433 u107 107)⟩,⟨⟨Z501,Z3568,Z501,Z501⟩,⟨(R Z1215 u120 120),Z4122,(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R u6 Z1924 6),Z2639⟩,⟨⟨(R u7 Z694 7),Z3780,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1439,Z2122,(R u53 Z2820 53)⟩,⟨⟨Z856,Z3914,Z856,Z856⟩,Z1537,Z2329,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3204,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3923,Z868,Z868⟩,Z1543,Z2334⟩,⟨⟨(R u71 Z312 71),Z3352,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4012,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1687,Z2439⟩,⟨⟨Z529,Z3575,Z529,Z529⟩,⟨(R u57 Z1226 57),Z4138,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1940 70),Z2644⟩,⟨⟨(R u7 Z703 7),Z3789,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1455,(R u44 Z2132 44),Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3243,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z916 27),Z3944,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1576,Z2359⟩,⟨⟨(R u1 Z377 1),Z3410,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4034,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1773 100),(R Z2483 u108 108)⟩,⟨⟨Z583,Z3617,Z583,Z583⟩,⟨(R (R Z1291 u28 28) u58 58),Z4167,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u7 Z1974 7),(R u100 Z2683 100)⟩,⟨⟨Z745,Z3837,Z745,Z745⟩,Z1483,(R u44 (R u43 Z2179 43) 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3263,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u28 28),(R Z3966 u114 114),(R Z977 u28 28),(R Z977 u28 28)⟩,Z1618,Z2379⟩,⟨⟨Z424,Z3489,Z424,Z424⟩,⟨(R u71 Z1139 71),Z4057,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R u100 Z1849 100) u108 108),(R u121 Z2529 121)⟩,⟨⟨(R Z630 u69 69),Z3672,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1320 u122 122),Z2011,(R u53 Z2759 53)⟩,⟨⟨Z787,Z3876,Z787,Z787⟩,Z1505,Z2278,(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3317,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z3988,Z1001,Z1001⟩,Z1637,(R u43 Z2401 43)⟩,⟨⟨Z469,Z3524,Z469,Z469⟩,⟨(R u56 Z1176 56),(R Z4095 u114 114),(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R (R Z1901 u69 69) u117 117),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3735,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1418,(R u57 (R u43 Z2080 43) 57),(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨(R u65 Z828 65),Z3901,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1525,Z2311,(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3209 u122 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3927,Z882,Z882⟩,(R u27 Z1547 27),Z2339⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3375,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),Z4016,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1710,(R Z2459 u64 64)⟩,⟨⟨Z556,Z3589,Z556,Z556⟩,⟨(R u57 Z1234 57),Z4144,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1947 70),(R u56 Z2648 56)⟩,⟨⟨(R u71 Z714 71),Z3803,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1465,Z2161,(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3247,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z931,Z3948,Z931,Z931⟩,(R Z1585 u91 91),Z2363⟩,⟨⟨Z391,Z3434,Z391,Z391⟩,⟨Z1105,Z4040,Z1105,Z1105⟩,(R Z1798 u107 107),(R Z2487 u108 108)⟩,⟨⟨Z590,Z3632,Z590,Z590⟩,(R (R Z1295 u28 28) u58 58),Z1979,(R u53 Z2707 53)⟩,⟨⟨Z758,Z3854,Z758,Z758⟩,Z1487,(R (R u43 Z2196 43) u59 59),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3296,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z983,Z3974,Z983,Z983⟩,Z1622,(R u43 Z2383 43)⟩,⟨⟨Z437,Z3498,Z437,Z437⟩,⟨(R u71 Z1148 71),Z4077,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1853,Z2551⟩,⟨⟨(R u6 Z635 6),Z3690,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1339 27),(R Z2033 u36 36),(R u56 Z2764 56)⟩,⟨⟨Z792,Z3880,Z792,Z792⟩,Z1510,Z2294,Z3085⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3321,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u53 Z1013 53),Z3994,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u1 Z1647 1),Z2416⟩,⟨⟨(R u43 Z478 43),Z3546,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨Z1190,Z4101,Z1190,Z1190⟩,(R u6 Z1909 6),Z2624⟩,⟨⟨(R u70 Z673 70),Z3746,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1422 u91 91),(R u121 Z2098 121),(R u56 Z2812 56)⟩,⟨⟨(R u65 Z835 65),Z3905,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1530,Z2320,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z897 u114 114),Z3935,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u27 Z1553 27),Z2345⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3382,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z4023,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1724,Z2469⟩,⟨⟨Z570,Z3598,Z570,Z570⟩,⟨(R u121 Z1252 121),(R Z4150 u114 114),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1952,(R u56 Z2654 56)⟩,⟨⟨(R u71 Z723 71),Z3826,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1475,(R (R Z2167 u108 108) u122 122),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3255,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z949 u91 91),Z3954,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1608 u28 28),Z2368⟩,⟨⟨(R u65 Z403 65),Z3446,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1118 7),Z4046,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1831 100),(R u57 Z2496 57)⟩,⟨⟨(R Z601 u5 5),Z3641,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1303,(R u71 Z1994 71),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z771,Z3861,Z771,Z771⟩,Z1492,(R u44 (R u43 Z2229 43) 44),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3303,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z989,Z3978,Z989,Z989⟩,Z1627,Z2390⟩,⟨⟨Z450,Z3508,Z450,Z450⟩,⟨(R u71 Z1155 71),(R Z4083 u114 114),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u53 Z1864 53),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z644 6),Z3707,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z2061 u120 120),(R u56 Z2768 56)⟩,⟨⟨(R u1 Z802 1),Z3884,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,(R Z2301 u61 61),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3328,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,Z4000,Z1032,Z1032⟩,(R u1 Z1659 1),(R Z2429 u107 107)⟩,⟨⟨(R u27 Z486 27),Z3563,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R Z1212 u120 120),Z4117,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u6 Z1918 6),Z2629⟩,⟨⟨(R u70 Z679 70),Z3775,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,Z2117,(R u53 Z2817 53)⟩,⟨⟨Z847,Z3911,Z847,Z847⟩,Z1534,Z2326,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z903 27),Z3940,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1564,Z2354⟩,⟨⟨Z368,Z3388,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4029,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u43 Z1757 43),Z2476⟩,⟨⟨(R Z577 u108 108),Z3613,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1269,Z4156,Z1269,Z1269⟩,(R u7 Z1967 7),Z2662⟩,⟨⟨(R u71 Z730 71),Z3830,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1479,(R u44 (R u43 Z2172 43) 44),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨⟨Z141,Z3259,Z141,Z141⟩,⟨(R Z972 u28 28),Z3962,(R Z972 u28 28),(R Z972 u28 28)⟩,(R (R Z1613 u28 28) u64 64),Z2374⟩,⟨⟨(R u65 Z411 65),Z3469,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1126 7),Z4052,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1841 100),(R u57 Z2503 57)⟩,⟨⟨Z622,Z3663,Z622,Z622⟩,Z1312,(R u71 Z2002 71),(R u56 (R u53 Z2754 53) 56)⟩,⟨⟨Z778,Z3868,Z778,Z778⟩,Z1497,(R u44 Z2236 44),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3312 u120 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z995,Z3982,Z995,Z995⟩,Z1633,(R u43 Z2395 43)⟩,⟨⟨Z460,Z3515,Z460,Z460⟩,⟨Z1168,Z4089,Z1168,Z1168⟩,Z1879,Z2607⟩,⟨⟨(R u6 Z651 6),Z3719,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1414,(R u57 Z2072 57),(R (R (R Z2801 u114 114) u117 117) u120 120)⟩,⟨⟨(R u1 Z809 1),Z3896,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1519,Z2305,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3337,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4004,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u65 Z1676 65),(R Z2434 u107 107)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3569,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨Z1216,Z4132,Z1216,Z1216⟩,(R u6 Z1925 6),Z2640⟩,⟨⟨(R u7 Z695 7),Z3783,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1450 u61 61),Z2124,(R u53 Z2821 53)⟩,⟨⟨Z858,Z3917,Z858,Z858⟩,Z1538,Z2330,Z3193⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475905 ok2475905)
