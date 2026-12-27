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
private def s2476681 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3195163) (lf 548869) (lf 548869)) (node (lf 783718705347707014) (lf 138552693194836) (lf 783718705347707014) (lf 783718705347707014)) (lf 7121298999747529801888) (lf 123710025113761)) (node (node (lf 270353) (lf 3375445) (lf 270353) (lf 270353)) (lf 7449485359) (lf 120410416439491) (lf 16712016103)) (node (node (lf 101715631349897) (lf 1105925) (lf 101715631349897) (lf 101715631349897)) (lf 170428463464486) (lf 14698569923) (lf 679987)) (node (node (lf 14966579351) (lf 12886089792) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 68725718605853) (lf 141304358887615))) (node (node (node (lf 565253) (lf 3457321) (lf 565253) (lf 565253)) (node (lf 101716168335497) (lf 139654889193596) (lf 101716168335497) (lf 101716168335497)) (lf 14161600707) (lf 811075)) (node (node (lf 14161191059) (lf 3490145) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 15906513101) (lf 6644391979)) (node (node (lf 120407194837147) (lf 14227767301) (lf 120407194837147) (lf 120407194837147)) (lf 1116998273120764072) (lf 778263) (lf 139654621749478)) (node (node (lf 123705863938201) (lf 98966247473176) (lf 123705863938201) (lf 123705863938201)) (lf 35738356244527) (lf 139103053766813) (lf 141304358969537))) (node (node (node (lf 6198790635083801870468) (lf 3424567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102816082665643) (lf 5302181955) (lf 15906414757)) (node (node (lf 86321931657363) (lf 3441009) (lf 86321931657363) (lf 86321931657363)) (lf 864788446912512144) (lf 14027448523) (lf 1957999)) (node (node (lf 4093878293) (lf 10201653272) (lf 4093878293) (lf 4093878293)) (lf 105015911211163) (lf 52233044189259) (lf 17114816699)) (node (node (lf 11208532131) (lf 126455112319016) (lf 11208532131) (lf 11208532131)) (lf 106115691405487) (lf 69825498701915) (lf 3260675))) (node (node (node (lf 385041) (lf 3506497) (lf 385041) (lf 385041)) (lf 90673421238059478307651620) (lf 127557309087940) (lf 128108608643271)) (node (node (lf 2080563219) (lf 3187075) (lf 2080563219) (lf 2080563219)) (lf 12550824083) (lf 15101206735) (lf 140203773452495)) (node (node (lf 4228128799) (lf 15436144742) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 122610245066907) (lf 1153060609606910172)) (node (node (lf 12148088997) (lf 123157785346106) (lf 12148088997) (lf 12148088997)) (lf 1441187619047702560) (lf 140202699612367) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 136354072559706) (lf 1384489) (lf 1384489)) (lf 9445602264933327044768) (lf 141302345474209)) (node (node (lf 1319057) (lf 3424599) (lf 1319057) (lf 1319057)) (lf 4228243495) (lf 5436448843) (lf 136904835915945)) (node (node (lf 828746454143238280) (lf 1089553) (lf 828746454143238280) (lf 828746454143238280)) (lf 1396149972701069334) (lf 51132995624981) (lf 2023635)) (node (node (lf 35736342749209) (lf 14630920282) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138589) (lf 68725718556749) (lf 140204310257855))) (node (node (node (lf 1613957) (lf 3326251) (lf 1613957) (lf 1613957)) (lf 128105521160357) (lf 1613893) (lf 1859747)) (node (node (lf 12013756563) (lf 3424615) (lf 12013756563) (lf 12013756563)) (lf 35737416622121) (lf 8707854109071898132676) (lf 1630362445313294378)) (node (node (lf 120409073901723) (lf 15033171973) (lf 120409073901723) (lf 120409073901723)) (lf 34638710399027) (lf 1540282755110715414) (lf 141303956299961)) (node (node (lf 8264866511433774596240) (lf 119856968712216) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4362592287) (lf 139103322218701) (lf 141304224555201))) (node (node (node (lf 9887797121271134814212) (lf 3359035) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 102266259734699) (lf 13893165251) (lf 129757540286628)) (node (node (lf 99516339658901) (lf 3359091) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 13893198023) (lf 909359)) (node (node (lf 10537361557) (lf 12080701492) (lf 10537361557) (lf 10537361557)) (lf 9224227824150619963546) (lf 12765570287955625001034) (lf 208915598770268)) (node (node (lf 12013854883) (lf 102266661453876) (lf 12013854883) (lf 12013854883)) (lf 140200686117023) (lf 6376087631) (lf 3416479))) (node (node (node (lf 9961593105864873607174) (lf 3342661) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218155) (lf 127557309087880) (lf 9076870068535266394310)) (node (node (lf 87421443301523) (lf 3416479) (lf 87421443301523) (lf 87421443301523)) (lf 1387137825643986964) (lf 696403) (lf 131407076245678)) (node (node (lf 6375596059) (lf 16912539772) (lf 6375596059) (lf 6375596059)) (lf 68723839311917) (lf 9224371956933029609626) (lf 1153060608667254972)) (node (node (lf 2751782947) (lf 139650460008506) (lf 2751782947) (lf 2751782947)) (lf 106115691421857) (lf 1144036915530023070) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 10920688686960707141640) (lf 136354475212896) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5033746499) (lf 1153045214564941984)) (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 7315529805) (lf 1908905)) (node (node (lf 50031738724379) (lf 11274616837) (lf 50031738724379) (lf 50031738724379)) (lf 101716973658265) (lf 117112149942421) (lf 2056371)) (node (node (lf 53330676293657) (lf 15436226662) (lf 53330676293657) (lf 53330676293657)) (lf 139100905971885) (lf 123709890978005) (lf 9445881521099733975230))) (node (node (node (lf 581639) (lf 3211569) (lf 581639) (lf 581639)) (lf 8560118005452542083208) (lf 1614019) (lf 15638225093)) (node (node (lf 29138736029715) (lf 3211625) (lf 29138736029715) (lf 29138736029715)) (lf 4362477613) (lf 6376005711) (lf 892973)) (node (node (lf 1286173) (lf 16643981317) (lf 1286173) (lf 1286173)) (lf 11584834534455804051482) (lf 991329) (lf 1153058410315186360)) (node (node (lf 1335331) (lf 138548666662936) (lf 1335331) (lf 1335331)) (lf 4228341807) (lf 9298167940976811344076) (lf 1157564759124213952))) (node (node (node (lf 1286277) (lf 3522875) (lf 1286277) (lf 1286277)) (lf 4094009387) (lf 1035941177349128326) (lf 61029808365639)) (node (node (lf 6641530511650192507012) (lf 3539315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 417827) (lf 16040714439) (lf 8523735119)) (node (node (lf 12684894365) (lf 12886007872) (lf 12684894365) (lf 12684894365)) (lf 35738222026805) (lf 12765570287405265141786) (lf 1711436585126035516)) (node (node (lf 29140078370853) (lf 123157382692916) (lf 29140078370853) (lf 29140078370853)) (lf 1144019871287689390) (lf 69825364451359) (lf 3547567))) (node (node (node (lf 1302663) (lf 3195211) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 6107537483) (lf 9076870068535266164902)) (node (node (lf 86871553228934) (lf 3359103) (lf 86871553228934) (lf 86871553228934)) (lf 103915996881045) (lf 745555) (lf 7449944113)) (node (node (lf 10805829787) (lf 10201735192) (lf 10805829787) (lf 10805829787)) (lf 95507501207548606221221916) (lf 53332555817045) (lf 210015244501054)) (node (node (lf 6912548903) (lf 126456722931776) (lf 6912548903) (lf 6912548903)) (lf 141300197744817) (lf 53332690051105) (lf 3391763)))) (node (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 138553901154406) (lf 97318121824421) (lf 97318121824421)) (lf 13624713411) (lf 1859683)) (node (node (lf 82814444134824463330082835) (lf 3277149) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11745452199) (lf 14832738507) (lf 7315677259)) (node (node (lf 10404224882845128286226) (lf 12482723845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184553) (lf 117112082825364) (lf 1126035161941164210)) (node (node (lf 106113677910169) (lf 16912621692) (lf 106113677910169) (lf 106113677910169)) (lf 9298010295745849426076) (lf 121510733455565) (lf 141304359002361))) (node (node (node (lf 1630343) (lf 3424565) (lf 1630343) (lf 1630343)) (lf 3959791659) (lf 1679557) (lf 15235326117)) (node (node (lf 46732801155093) (lf 3457387) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 7449731147) (lf 8389500973)) (node (node (lf 6241361947) (lf 17046683653) (lf 6241361947) (lf 6241361947)) (lf 105016045559963) (lf 6510256153) (lf 17114833147)) (node (node (lf 2886000675) (lf 105564391079976) (lf 2886000675) (lf 2886000675)) (lf 69823216705567) (lf 9298154428528259072156) (lf 3187075))) (node (node (node (lf 1679517) (lf 3375425) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 14027382921) (lf 13208364209916567371814)) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 6510223439) (lf 7449927727)) (node (node (lf 14832607389) (lf 14630838362) (lf 14832607389) (lf 14832607389)) (lf 33539064504365) (lf 122610379350171) (lf 141304224653533)) (node (node (lf 11611185315) (lf 139650057355316) (lf 11611185315) (lf 11611185315)) (lf 1581121) (lf 140202833862875) (lf 3178765))) (node (node (node (lf 1695903) (lf 3457359) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 6107521091) (lf 7047274537)) (node (node (lf 10330320810210796666888) (lf 3473791) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846776247694688404) (lf 6107586579) (lf 1657385143260282928)) (node (node (lf 10671579287) (lf 12080783412) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 51133398294605) (lf 141304358985951)) (node (node (lf 96218610196643) (lf 119860995244116) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728433) (lf 12986944728738600452128) (lf 3227925))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1035920284480454790) (lf 139652204838996) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9445602264933595545776) (lf 141302345490593)) (node (node (lf 401425) (lf 3424597) (lf 401425) (lf 401425)) (lf 3154468903) (lf 113263389532354) (lf 1908967)) (node (node (lf 6789122479188201341064) (lf 1089543) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 170428463464470) (lf 14698569875) (lf 203416228479026)) (node (node (lf 14966841503) (lf 14227767313) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 68725987057749) (lf 141304358756543))) (node (node (node (lf 1122437) (lf 3162411) (lf 1122437) (lf 1122437)) (lf 101716705222821) (lf 15235342531) (lf 811043)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 14832738501) (lf 1630363545496207434)) (node (node (lf 102814874558611) (lf 14228168788) (lf 102814874558611) (lf 102814874558611)) (lf 1116994424494424216) (lf 581655) (lf 2039929)) (node (node (lf 123708011454621) (lf 102264782405656) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244511) (lf 123709890928845) (lf 141304358772929))) (node (node (node (lf 237585) (lf 3473719) (lf 237585) (lf 237585)) (lf 102815948431523) (lf 6912794691) (lf 129757943185604)) (node (node (lf 99516071190675) (lf 3457393) (lf 99516071190675) (lf 99516071190675)) (lf 864788446778294416) (lf 14027448519) (lf 909415)) (node (node (lf 6241361941) (lf 11274616839) (lf 6241361941) (lf 6241361941)) (lf 7010609527555859234970) (lf 52233044189211) (lf 16846119099)) (node (node (lf 11476967587) (lf 136350717116456) (lf 11476967587) (lf 11476967587)) (lf 106115691405471) (lf 8523620447) (lf 3293443))) (node (node (node (lf 647185) (lf 3522881) (lf 647185) (lf 647185)) (lf 11879686315) (lf 114362498449544) (lf 131407277777095)) (node (node (lf 2080563219) (lf 3219847) (lf 2080563219) (lf 2080563219)) (lf 1482805) (lf 15101206733) (lf 140203773452463)) (node (node (lf 6375612447) (lf 16643981319) (lf 6375612447) (lf 6375612447)) (lf 35738221977645) (lf 9224371956933029675210) (lf 1153060609606910140)) (node (node (lf 12148121765) (lf 126456320278586) (lf 12148121765) (lf 12148121765)) (lf 1441187619047604256) (lf 140202699612319) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3244321) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 138553095848026) (lf 26940786663461) (lf 26940786663461)) (lf 9445602263833815416992) (lf 141302345375905)) (node (node (lf 1450129) (lf 3473751) (lf 1450129) (lf 1450129)) (lf 7449468967) (lf 6241755211) (lf 15638257833)) (node (node (lf 828750302635278472) (lf 1187973) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115288703145) (lf 6241820693) (lf 2023603)) (node (node (lf 53330676293663) (lf 15033171985) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472885) (lf 68725718556701) (lf 140203773386943))) (node (node (node (lf 73735) (lf 3522861) (lf 73735) (lf 73735)) (lf 6789194545579406164104) (lf 1459208065340948484) (lf 15504007363)) (node (node (lf 14161240211) (lf 3457383) (lf 14161240211) (lf 14161240211)) (lf 3288719401) (lf 1695823) (lf 1941613)) (node (node (lf 120409073868947) (lf 15033475168) (lf 120409073868947) (lf 120409073868947)) (lf 33539064487979) (lf 794709) (lf 136905775456441)) (node (node (lf 8265006124671624773776) (lf 123155503644696) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8523358271) (lf 139103322218653) (lf 141303956119745))) (node (node (node (lf 1286289) (lf 3391803) (lf 1286289) (lf 1286289)) (lf 1417261) (lf 15503777987) (lf 129757942939812)) (node (node (lf 117108525703317) (lf 3391859) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 14966972619) (lf 8523735143)) (node (node (lf 12684861595) (lf 12482723847) (lf 12684861595) (lf 12684861595)) (lf 9224218816401005428890) (lf 12765570287955625000986) (lf 208915598770236)) (node (node (lf 8338730055520019054755) (lf 105565196386356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866543) (lf 8523604059) (lf 3449251))) (node (node (node (lf 1302673) (lf 3211591) (lf 1302673) (lf 1302673)) (lf 11879686309) (lf 127557309071496) (lf 9076870068535266394278)) (node (node (lf 711652314142883974) (lf 3441021) (lf 711652314142883974) (lf 711652314142883974)) (lf 1387141674136010772) (lf 6107603027) (lf 139654017433774)) (node (node (lf 4228112407) (lf 17046683655) (lf 4228112407) (lf 4228112407)) (lf 68723839311901) (lf 9224362949183415074970) (lf 2089087)) (node (node (lf 56627600613411) (lf 116561118134336) (lf 56627600613411) (lf 56627600613411)) (lf 106115691389089) (lf 1843297) (lf 3260687)))) (node (node (node (node (lf 1597587) (lf 3227941) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331929636) (lf 138553498501216) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 6644359235) (lf 9445746397716005126304)) (node (node (lf 1812111379) (lf 3440987) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 7315628109) (lf 16712016041)) (node (node (lf 50029859659795) (lf 11275378728) (lf 50029859659795) (lf 50029859659795)) (lf 136901614280873) (lf 121510330671253) (lf 1859795)) (node (node (lf 87045020344130017658339344) (lf 16643981329) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100905971869) (lf 123709890977997) (lf 9445881521099197104318))) (node (node (node (lf 1122439) (lf 3309873) (lf 1122439) (lf 1122439)) (lf 8560118009301034123400) (lf 13758931139) (lf 15638225061)) (node (node (lf 29139004465171) (lf 3359083) (lf 29139004465171) (lf 29139004465171)) (lf 4362477609) (lf 7449747535) (lf 8389501005)) (node (node (lf 2214830107) (lf 16644087928) (lf 2214830107) (lf 2214830107)) (lf 11584825526706189451290) (lf 794649) (lf 140754200477880)) (node (node (lf 2617548835) (lf 139648178307096) (lf 2617548835) (lf 2617548835)) (lf 4228341791) (lf 8265136760400524181660) (lf 1157564758855778496))) (node (node (node (lf 1417349) (lf 3277117) (lf 1417349) (lf 1417349)) (lf 7315234859) (lf 14027382981) (lf 61029808365607)) (node (node (lf 7822122132367603810436) (lf 3252619) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 417811) (lf 16040845519) (lf 8523735087)) (node (node (lf 14832378013) (lf 14227767303) (lf 14832378013) (lf 14832378013)) (lf 35738222026797) (lf 122610379350227) (lf 1711436585126035516)) (node (node (lf 10773096719422698307588) (lf 126455917625396) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1144019871287689374) (lf 8523604047) (lf 3383707))) (node (node (node (lf 1433735) (lf 3244363) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 50033081278531) (lf 9076870067985174806694)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (lf 846777897163571364) (lf 680003) (lf 1657385143260479568)) (node (node (lf 10805829783) (lf 11274616849) (lf 10805829783) (lf 10805829783)) (lf 95509714816837451367415836) (lf 53332555817037) (lf 1720444884026638398)) (node (node (lf 6912532515) (lf 136352327729216) (lf 6912532515) (lf 6912532515)) (lf 141300197744801) (lf 6510321745) (lf 3490067)))) (node (node (node (node (lf 73733) (lf 3375401) (lf 73733) (lf 73733)) (node (lf 101716168335525) (lf 139653412798566) (lf 101716168335525) (lf 101716168335525)) (lf 14161584323) (lf 843875)) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 15906480331) (lf 7315677227)) (node (node (lf 10404368998033204142098) (lf 12483338298) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184537) (lf 990909030104334484) (lf 17114800375)) (node (node (lf 123705863954585) (lf 17046683665) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808193998979228) (lf 139103053766869) (lf 141304359002337))) (node (node (node (lf 1122313) (lf 3522869) (lf 1122313) (lf 1122313)) (lf 3959808043) (lf 1745093) (lf 15906709701)) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766697) (lf 6375989319) (lf 16980484301)) (node (node (lf 2214830101) (lf 17046741118) (lf 2214830101) (lf 2214830101)) (lf 103916399648923) (lf 8120868889) (lf 16980599003)) (node (node (lf 3422871587) (lf 116559507521576) (lf 3422871587) (lf 3422871587)) (lf 8523341871) (lf 9298167940976408625308) (lf 3195139))) (node (node (node (lf 1679533) (lf 3408193) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 15637995657) (lf 13208337187768711561254)) (node (node (lf 1677910035) (lf 3449251) (lf 1677910035) (lf 1677910035)) (lf 12148170915) (lf 6510223437) (lf 8523735119)) (node (node (lf 1302559) (lf 15033171975) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 121510733439179) (lf 141304224653501)) (node (node (lf 12148056227) (lf 105565599039546) (lf 12148056227) (lf 12148056227)) (lf 35738356260913) (lf 123710025195679) (lf 3195149))) (node (node (node (lf 1695919) (lf 3178833) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 12175256455500821782594) (lf 66527500754985)) (node (node (lf 88520954912905) (lf 3506559) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163456660) (lf 14698586323) (lf 1657385142991847472)) (node (node (lf 12819095707) (lf 12482723857) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 68725718605909) (lf 141304358953199)) (node (node (lf 127004935774371) (lf 123159530176596) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728417) (lf 141302345490653) (lf 3277077))))) (node (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 1035923583082487942) (lf 123159932829786) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9445602264933595545760) (lf 141302345474257)) (node (node (lf 663569) (lf 3359063) (lf 663569) (lf 663569)) (lf 4228243499) (lf 119860593516738) (lf 15638257833)) (node (node (lf 720660063086346376) (lf 1106053) (lf 720660063086346376) (lf 720660063086346376)) (lf 170427658059798) (lf 981901281160872082) (lf 2056439)) (node (node (lf 8191210140627843104918) (lf 14228267092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 68725987057741) (lf 140204578824415))) (node (node (node (lf 1220741) (lf 3195179) (lf 1220741) (lf 1220741)) (lf 97318121808009) (lf 14161633475) (lf 1892579)) (node (node (lf 12013723795) (lf 3359079) (lf 12013723795) (lf 12013723795)) (lf 8781505959783715651750) (lf 15906480325) (lf 1630363545496207402)) (node (node (lf 120409073885339) (lf 14630469637) (lf 120409073885339) (lf 120409073885339)) (lf 1116998273120665752) (lf 6376022039) (lf 25233924200)) (node (node (lf 123708011454617) (lf 105563317338136) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956091) (lf 139103322218709) (lf 141304224751841))) (node (node (node (lf 368657) (lf 3506487) (lf 368657) (lf 368657)) (lf 102816082649251) (lf 6912860231) (lf 129757943185572)) (node (node (lf 117108257235091) (lf 3482023) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 14966989007) (lf 1040495)) (node (node (lf 6241624093) (lf 11275395112) (lf 6241624093) (lf 6241624093)) (lf 9224227824150620029098) (lf 51133398278219) (lf 2072701)) (node (node (lf 12013838499) (lf 138549740404776) (lf 12013838499) (lf 12013838499)) (lf 140200686117051) (lf 69825498701903) (lf 3326211))) (node (node (node (lf 647199) (lf 3547567) (lf 647199) (lf 647199)) (lf 11611234469) (lf 1044949476048404616) (lf 135805726941383)) (node (node (lf 188435) (lf 3375485) (lf 188435) (lf 188435)) (lf 1387141674136125476) (lf 1008921229322190992) (lf 139654017630414)) (node (node (lf 2080595991) (lf 16644104312) (lf 2080595991) (lf 2080595991)) (lf 35738221977629) (lf 8191345281055680184474) (lf 1153060609606779068)) (node (node (lf 6641602578041397330052) (lf 136351925076026) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441187618913386528) (lf 1008928926708908190) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3277089) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 139652607492186) (lf 57727112241189) (lf 57727112241189)) (lf 1597507) (lf 1153045214564942032)) (node (node (lf 1712273) (lf 3490135) (lf 1712273) (lf 1712273)) (lf 7449600047) (lf 7315497035) (lf 2040041)) (node (node (lf 828750302635262088) (lf 10200743941) (lf 828750302635262088) (lf 828750302635262088)) (lf 106115288703129) (lf 12544200348022960848916) (lf 2056419)) (node (node (lf 35736342732825) (lf 15033573472) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472877) (lf 105180088500219139439820828) (lf 9445881521099734106334))) (node (node (node (lf 188423) (lf 3457327) (lf 188423) (lf 188423)) (lf 8560118009301034123428) (lf 13758931139) (lf 15504007331)) (node (node (lf 7748434236364146507923) (lf 3539303) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362477615) (lf 5436465227) (lf 1024109)) (node (node (lf 837756402579759250) (lf 15435874309) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576115755) (lf 991317) (lf 141303956185273)) (node (node (lf 8265006124671624741008) (lf 126454038577176) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823350956079) (lf 139103053717709) (lf 1157564759124410592))) (node (node (node (lf 1417361) (lf 3440955) (lf 1417361) (lf 1417361)) (lf 3288703019) (lf 15503843527) (lf 1892455)) (node (node (lf 117110136316053) (lf 3424627) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 16040714443) (lf 7449927759)) (node (node (lf 14832345243) (lf 12483354682) (lf 14832345243) (lf 14832345243)) (lf 9224227823600260169882) (lf 12765570287955624935450) (lf 208915598639164)) (node (node (lf 1351717) (lf 116560312827956) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 6376087583) (lf 3482023))) (node (node (node (lf 1433745) (lf 3342663) (lf 1433745) (lf 1433745)) (lf 12685025453) (lf 1663051) (lf 8781695141208057757862)) (node (node (lf 83573018345606) (lf 3473789) (lf 83573018345606) (lf 83573018345606)) (lf 103916265447573) (lf 5704933443) (lf 7449976937)) (node (node (lf 6375596055) (lf 17046757502) (lf 6375596055) (lf 6375596055)) (lf 68723570810925) (lf 9224371956382669815962) (lf 210015244632158)) (node (node (lf 3154452519) (lf 119859653066816) (lf 3154452519) (lf 3154452519)) (lf 141300197744825) (lf 6510338141) (lf 3293455)))) (node (node (node (node (lf 1597603) (lf 3309861) (lf 1597603) (lf 1597603)) (node (lf 10920940892388331929608) (lf 139653010145376) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 6644392003) (lf 1153045214564843680)) (node (node (lf 3422724115) (lf 3490139) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 14027432139) (lf 7449976931)) (node (node (lf 50031738740763) (lf 12080021509) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280857) (lf 120960574963908) (lf 1859763)) (node (node (lf 87046200935750735069642768) (lf 16644186232) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 7084401006900703232156) (lf 139103322218715) (lf 9445881518900173848766))) (node (node (node (lf 1237127) (lf 3375413) (lf 1237127) (lf 1237127)) (lf 8560118009301034107016) (lf 14295802051) (lf 15906660549)) (node (node (lf 46732801122323) (lf 3391851) (lf 46732801122323) (lf 46732801122323)) (lf 91880723694654925561987088) (lf 5302214727) (lf 8389500973)) (node (node (lf 1946378261) (lf 16912449541) (lf 1946378261) (lf 1946378261)) (lf 11584834533905444192282) (lf 991257) (lf 136905708339384)) (node (node (lf 2885984291) (lf 98967321215016) (lf 2885984291) (lf 2885984291)) (lf 8523341883) (lf 9298167940976811344028) (lf 1157563659344150720))) (node (node (node (lf 1679493) (lf 3277119) (lf 1679493) (lf 1679493)) (lf 3288703013) (lf 15637995717) (lf 56631493189671)) (node (node (lf 7822230220957683957892) (lf 3375481) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840803) (lf 8781650092566125297862) (lf 8523735143)) (node (node (lf 12684861589) (lf 14228185172) (lf 12684861589) (lf 12684861589)) (lf 35738222026781) (lf 122610379350219) (lf 139105067180253)) (node (node (lf 99517145063587) (lf 136351522422836) (lf 99517145063587) (lf 99517145063587)) (lf 1144019871287591070) (lf 8523603999) (lf 3178761))) (node (node (node (lf 1695879) (lf 3342667) (lf 1695879) (lf 1695879)) (lf 15906349229) (lf 5302214723) (lf 1908841)) (node (node (lf 1677910037) (lf 3408255) (lf 1677910037) (lf 1677910037)) (lf 846777897163571348) (lf 679955) (lf 1657385143260479536)) (node (node (lf 12819112095) (lf 11275477032) (lf 12819112095) (lf 12819112095)) (lf 106115557187765) (lf 68725987057755) (lf 1720444884026638398)) (node (node (lf 6912598055) (lf 138551351017536) (lf 6912598055) (lf 6912598055)) (lf 106115557171377) (lf 6510321697) (lf 3522835)))) (node (node (node (node (lf 172037) (lf 3408169) (lf 172037) (lf 172037)) (node (lf 101716705222823) (lf 138555109113976) (lf 101716705222823) (lf 101716705222823)) (lf 15235326147) (lf 6913024067)) (node (node (lf 10403094675) (lf 3375457) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 14027432133) (lf 7449894987)) (node (node (lf 10404369013426501156891) (lf 12885426181) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614182553) (lf 120960574849172) (lf 16712130791)) (node (node (lf 123708011454623) (lf 17046839422) (lf 123708011454623) (lf 123708011454623)) (lf 1564735) (lf 121510733455517) (lf 141304359002305))) (node (node (node (lf 9739988966106397196292) (lf 3359031) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3959775267) (lf 14295867589) (lf 15906709669)) (node (node (lf 83417800140907063963435012) (lf 3375473) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 797232803100295312) (lf 7449862223) (lf 16980484269)) (node (node (lf 4093911069) (lf 1187975) (lf 4093911069) (lf 4093911069)) (lf 103916399583387) (lf 8120967193) (lf 16980598971)) (node (node (lf 6644097059) (lf 119858042454056) (lf 6644097059) (lf 6644097059)) (lf 8523341855) (lf 1826911) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 3440961) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234853) (lf 15638077637) (lf 13208364209916567142438)) (node (node (lf 2080579607) (lf 3473785) (lf 2080579607) (lf 2080579607)) (lf 12148170899) (lf 12396644407632502292496) (lf 8523735087)) (node (node (lf 2214846491) (lf 15033491552) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 121510733439131) (lf 141304224522429)) (node (node (lf 99517413531813) (lf 116560715481146) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779502624) (lf 140202833862863) (lf 3244301))) (node (node (node (lf 927837191354318982) (lf 3211601) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 120410416455883) (lf 8121032745)) (node (node (lf 101715631349909) (lf 3539327) (lf 101715631349909) (lf 101715631349909)) (lf 3422871575) (lf 14295916739) (lf 1657384043480219696)) (node (node (lf 14966579355) (lf 12483436602) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 51133398294557) (lf 141304358953151)) (node (node (lf 127005338443943) (lf 126458065109076) (lf 127005338443943) (lf 127005338443943)) (lf 141300197695665) (lf 123710025212065) (lf 3424537))))) (node (node (node (node (node (lf 1335429) (lf 3178785) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 126458467762266) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602264933595480224) (lf 123709890896033)) (node (node (lf 1187977) (lf 3408215) (lf 1187977) (lf 1187977)) (lf 7449468971) (lf 1679437) (lf 16712016103)) (node (node (lf 828750302635278484) (lf 1187845) (lf 828750302635278484) (lf 828750302635278484)) (lf 170428463366166) (lf 1744981) (lf 2023651)) (node (node (lf 1318945) (lf 14630469649) (lf 1318945) (lf 1318945)) (lf 106115557138605) (lf 68725987057693) (lf 140204578824383))) (node (node (node (lf 1351813) (lf 3309867) (lf 1351813) (lf 1351813)) (lf 101716168319113) (lf 8338874188302428700867) (lf 1859779)) (node (node (lf 14161207443) (lf 3408231) (lf 14161207443) (lf 14161207443)) (lf 1450033) (lf 15906611405) (lf 1630363545496010794)) (node (node (lf 102815008776339) (lf 14630821978) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 5570617367) (lf 141303956300009)) (node (node (lf 7084274890716363292816) (lf 116558433779736) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4362592303) (lf 123709890928797) (lf 141304224751809))) (node (node (node (lf 630801) (lf 3522871) (lf 630801) (lf 630801)) (lf 95669055742114) (lf 12027736546106338197510) (lf 127558517031076)) (node (node (lf 117110136283283) (lf 3539313) (lf 117110136283283) (lf 117110136283283)) (lf 434227) (lf 16040730831) (lf 909391)) (node (node (lf 10805813403) (lf 12080021511) (lf 10805813403) (lf 10805813403)) (lf 9224227824150620029082) (lf 52232909905995) (lf 68726792364093)) (node (node (lf 11476983971) (lf 139649252048936) (lf 11476983971) (lf 11476983971)) (lf 140200686117039) (lf 69825498701855) (lf 3350935))) (node (node (node (lf 647215) (lf 3195205) (lf 647215) (lf 647215)) (lf 12684992683) (lf 127556637982856) (lf 131407143297191)) (node (node (lf 253975) (lf 3391869) (lf 253975) (lf 253975)) (lf 1387141674136125460) (lf 1728595) (lf 139654017630382)) (node (node (lf 4228112411) (lf 16912449543) (lf 4228112411) (lf 4228112411)) (lf 68723839311925) (lf 9224371956933029675162) (lf 1139548160517701820)) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (lf 106115691421881) (lf 1144037465621381278) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3293473) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 126458870415456) (lf 57727649128485) (lf 57727649128485)) (lf 6644342851) (lf 1013431976714698912)) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (lf 91277957943850287122169894) (lf 6241787981) (lf 16712016041)) (node (node (lf 1269787) (lf 10201636888) (lf 1269787) (lf 1269787)) (lf 136902151184565) (lf 121510330785941) (lf 2056403)) (node (node (lf 53330676293661) (lf 15435874321) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472861) (lf 105181121517887267174711324) (lf 9445881521099734106302))) (node (node (node (lf 319495) (lf 3178801) (lf 319495) (lf 319495)) (lf 8560081976655523119240) (lf 14295802051) (lf 15906709731)) (node (node (lf 1220629) (lf 3178857) (lf 1220629) (lf 1220629)) (lf 3288703017) (lf 5436465223) (lf 893005)) (node (node (lf 981871590655615122) (lf 15436128358) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051498) (lf 696345) (lf 140754200477928)) (node (node (lf 8265006124671490523280) (lf 136349643374616) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823350956063) (lf 139103053717661) (lf 1157564759124410560))) (node (node (node (lf 1679505) (lf 3506491) (lf 1679505) (lf 1679505)) (lf 3020251173) (lf 127007486173379) (lf 57731273482279)) (node (node (lf 117110136348821) (lf 3473779) (lf 117110136348821) (lf 117110136348821)) (lf 483379) (lf 14966972615) (lf 7449927727)) (node (node (lf 10805813397) (lf 12885426183) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 12765561280206010400794) (lf 1711436585126035516)) (node (node (lf 29139809902627) (lf 119858847760436) (lf 29139809902627) (lf 29139809902627)) (lf 864796144299262110) (lf 69825364451407) (lf 3514795))) (node (node (node (lf 1695889) (lf 3162443) (lf 1695889) (lf 1695889)) (lf 15906250925) (lf 50032947060803) (lf 9076843046387410583718)) (node (node (lf 86871620378758) (lf 3539325) (lf 86871620378758) (lf 86871620378758)) (lf 101716973625493) (lf 5704933395) (lf 7449976881)) (node (node (lf 6375858207) (lf 10200743953) (lf 6375858207) (lf 6375858207)) (lf 68723570810909) (lf 1810525) (lf 210015244632126)) (node (node (lf 56628003282983) (lf 123158187999296) (lf 56628003282983) (lf 56628003282983)) (lf 106115691323553) (lf 53332690051153) (lf 3326223)))) (node (node (node (node (lf 873787397950718084) (lf 3162407) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920940892388331913224) (lf 136354877866086) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 13356277955) (lf 1153045214430625952)) (node (node (lf 1812127763) (lf 3178845) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 13758980293) (lf 7449976875)) (node (node (lf 50031738707987) (lf 12080685108) (lf 50031738707987) (lf 50031738707987)) (lf 106115288604825) (lf 120960574963860) (lf 1728691)) (node (node (lf 123705863954589) (lf 16912449553) (lf 123705863954589) (lf 123705863954589)) (lf 9298023808194401632412) (lf 123709890977949) (lf 9408965512754617893054))) (node (node (node (lf 1368199) (lf 3391797) (lf 1368199) (lf 1368199)) (lf 1400875) (lf 14295867589) (lf 15906660517)) (node (node (lf 29139004497941) (lf 3441003) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783085) (lf 6375989323) (lf 8389501005)) (node (node (lf 4093878299) (lf 16912523388) (lf 4093878299) (lf 4093878299)) (lf 105016045559979) (lf 8120967253) (lf 140754200363192)) (node (node (lf 6644080675) (lf 102265856147496) (lf 6644080675) (lf 6644080675)) (lf 69823216705583) (lf 9298167940976811278492) (lf 3162371))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 13356277897) (lf 13208364209916567371846)) (node (node (lf 7822230220957885309060) (lf 3408249) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840787) (lf 1712209) (lf 7449927759)) (node (node (lf 14832345237) (lf 14630469639) (lf 14832345237) (lf 14832345237)) (lf 68723839311931) (lf 138003676373211) (lf 139105067180221)) (node (node (lf 11342749859) (lf 138550545711156) (lf 11342749859) (lf 11342749859)) (lf 1144019321196232862) (lf 123710025195727) (lf 3211529))) (node (node (node (lf 1433759) (lf 3440975) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 6107553867) (lf 8121032807)) (node (node (lf 2214797333) (lf 3441023) (lf 2214797333) (lf 2214797333)) (lf 828761849185206420) (lf 6107586627) (lf 13577299093589848621104)) (node (node (lf 14966595743) (lf 12080021521) (lf 14966595743) (lf 14966595743)) (lf 106115557187757) (lf 53332555816989) (lf 141304358985967)) (node (node (lf 88859811084653856798556166) (lf 139650862661696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197728441) (lf 53332555735073) (lf 3178773)))) (node (node (node (node (lf 303109) (lf 3424553) (lf 303109) (lf 303109)) (node (lf 97318121824393) (lf 139654620758136) (lf 97318121824393) (lf 97318121824393)) (lf 13624729795) (lf 6913024035)) (node (node (lf 12013707411) (lf 3473761) (lf 12013707411) (lf 12013707411)) (lf 12819226791) (lf 14832771277) (lf 7449894955)) (node (node (lf 102815008792731) (lf 12885991488) (lf 102815008792731) (lf 102815008792731)) (lf 864792845361676440) (lf 679959) (lf 17114783975)) (node (node (lf 106113677893785) (lf 92369177608216) (lf 106113677893785) (lf 106113677893785)) (lf 4362592315) (lf 139103053766861) (lf 141304358969569))) (node (node (node (lf 11342651529) (lf 3408183) (lf 11342651529) (lf 11342651529)) (lf 10994520702001000833058) (lf 1630279) (lf 15637979301)) (node (node (lf 83418980732527781374738436) (lf 3408241) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 864788446912544912) (lf 100949364644900102929465414) (lf 138554371571884)) (node (node (lf 6241394717) (lf 10200743943) (lf 6241394717) (lf 6241394717)) (lf 105015911276699) (lf 1794139) (lf 17114816731)) (node (node (lf 3422904355) (lf 123156577386536) (lf 3422904355) (lf 3422904355)) (lf 96114251527134608856825886) (lf 6510338139) (lf 3227907))) (node (node (node (lf 253969) (lf 3473729) (lf 253969) (lf 253969)) (lf 7315365933) (lf 15637979273) (lf 13208364209366475784230)) (node (node (lf 204823) (lf 3539321) (lf 204823) (lf 204823)) (lf 12550824099) (lf 14027448525) (lf 69826438291535)) (node (node (lf 2214846487) (lf 15435874311) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 121510733373595) (lf 139104127525053)) (node (node (lf 11611218085) (lf 119859250413626) (lf 11611218085) (lf 11611218085)) (lf 1441187619047702576) (lf 140202833862815) (lf 3260685))) (node (node (node (lf 139273) (lf 3342673) (lf 139273) (lf 139273)) (lf 4228259887) (lf 120410282221763) (lf 1621361843598311464)) (node (node (lf 101715094446217) (lf 57349) (lf 101715094446217) (lf 101715094446217)) (lf 4228177943) (lf 14295916691) (lf 811059)) (node (node (lf 12819095703) (lf 12885426193) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 68725718605901) (lf 141304358887647)) (node (node (lf 127005338427555) (lf 136353669906516) (lf 127005338427555) (lf 127005338427555)) (lf 141300197630113) (lf 141302345490641) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p2476681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf825c8c1f10cb12e3e164835105c92e3636a8b02971707c44ba4b898fb2012251dc6ad14762362529c39d06891ee63dc8a52970f0d9c3a64b8581720b9a5c1c239047a152c2a48111022e11e42388a50948f291c23d486f91c221ba5c0c4fb0acd2dfe05280ea958b0e3c5624b7d894212743214b7396e62dee2d486bb0ec12dce5758b7296f3068c2d5861096e71d843b185ab15892dbe5b786bb0d7a2dca5bbc92f16eb18943234b73916601745b8c38f0ec92dbe3b08763071a22ca5b6c7390e76287c530c5c1141122ce2d08a608a8f1d4447287d31166232435185470e052dae18b8b69834a042a5b3c44d0cd12d96389851896c723743924b61819a041a5afc4310c8d2d7600f801d16692d6e303851c96b309cc02e4b5791ae1c925aac03f02152d4e296892096a310ec28e4b4f876a2c925a6c27100b92d0601f810896070eac3b74af78c32079c3354adb862a1cca40ec74910372aec47242119262084440d891501be2434440801f003a0c6c18e891d12220b1c17488370f922074581872f0e3a1c6c496893903e20eac56d4ae58c861d6428a42ff8d561be2108c9311036245410889290f561e943cf891d126a24e41d58af684230bfc40d8915042224743d089390b862a5c00f801d0e3a24b416386cb15c92ca63e988f11649084617f881b122a007c00e82c705d220d441b87d30f9223c440e885b169624e438d821116521cd217fc81b122a037c486801f003a0c6c18e87290e5a247448882c705d220d441b87d30f922324478881d10b6084449c89070756149456d876f0e06079c0f886c10c3219ac4964211803e006c159821105fe1e645a083de9697170c4834b4987560f7a580c3671565241e1d587709113236c444481b81be243440d8900910b23cc442481b903624743d5892901be243418a852b1242241c54b481b81be243418a8901103624e438d8a978d1a1cd2480c31511031a3439b481b8a420eac3b888f10fa6206c440868f16062442440c8811036147c06f890d062a03644808021003a1cd438287090e3a24b448389210a561434494856f16021e944888935007e15ec54b89249603007c00d867916012a5e08586030c16158c234846b0832132422849078e16241c00c80cd152e0bd413882f6968f1fac45d8854968b0d5c5a1c6ad0e952d061b38934967f0d5c1984b3d85b20dd417947ef80d21f1c3f74b3b89e216fc2a54b398fa623c459bc6c50ed92cd616382e8966704ac1a64b3187161d9255fcabf0e491b7e36f876c903f236c40f4b2f8d261cd2596ca390e991dce2e28772965710ec3214a39947220e2594c69312212c9e30d8658964b170c3b84b238dc21e3244ec76d15762272590c29f00f92c7e58d885a963b14344904b1b91d220da58ccabf146d2c5e552876e96172c2c392465f8daa197a58ac4370a292c4e41e88f310b12c4651b8b0f8f962362586cabd146d1ffe47087fe9617236446d885c9613060c1ea4b078e820d1a582c6db0edd1f9e034811b0fce20064718800960719d400f801b16030acc10b4aff8daa1db257ec6d10ed92bee1c0834695f30bc43244af7803e00741b382eb106a20dc41c87d30f921f2c478885b11d61dbc1ef86ef0e952bd646e88ab0cb12bce28a870f0ec12bc621e805c90430d5c3a647cd8f9a2082577c703106a23cc4644aed8d1a1cba575c6bd00b92ba63448ae786321cc2572c2e9106a1f4c478876c95c723a44734ae18aea1f24473874c95bf1eac3974add861e1cc256dc01f003a0b1c1748301149220d256cc741078a291256bc73b0acd2b563e488a695a71a4c5604ad18d261cba567c5c10ee12ac65588820959b1f4c565c8f10edd2b263498730958f1f4441d4ac5871a0172561c7a70e652b061898734957f23543e988f115412af646a8abb91e623c255cc431002d2ade46c88db11812ad638a82f2956715d43a64ab1918a2372557c32f10931f4c4244aad8f3a1d82555c2c91553007c00e82e8954f10ec2354aa591b623da551c61b0e052a8636a876e953f10fc32b4a7b94f620da54ec2c906ba0b9254dc61d09e61c0a54cc8f311492a5e38587090a2e146417a81590946017254ac71b0f3e1cca540c499150109ee13d823e951713445454a938dc6134403e4a918e3a1c62547c8e5151b23cc4594a8b854601f2544c62d002d29fe3138a7e950f09141a64a858d86283a541c213114a23cc40d4a8189361d8253fc629002d29f6314871894f723a446b4a7981ce03945394a77935602e44e84a7586021964421c843115723144554a7383e607d451fca3f000529c60e6864894df02bc1744a6d8256159a535c3c3068d29a606f830294cf07c41804a658ec61dec38c4a638f9220dc17347bd8f7a02d43dd800294c3167c02e4a5f85be0b8400b4a5d839a072a52dc7e714b301243edc7bd0fb5295e361865894ab1ee405a8a538f6e000a528c00300921edc47087d8949f23843db4a4d8602292e46a8a4991e620f2523c86f11c221ea522c2d906ea0d1a521c3b50edd29061b3874a889311242408426947f01a43dd88e30fcd28f63f3806894771d2451cc7cb11d528de33b8724946b00fc1184a33819a1462518c1e10c8d28be33b89d2945b19dc4fe4a2b944a28a621d8514944b2894513c52d0a6227ea512c9ff0a562842511c025013a0524096806b00b9) (ReplayFast.packedGroup 6 0x302a620c76f186f2af43924b0d961a1dba5fdcc37133a2624025804f131a16cc60e86750d062fec4c84c3794fe26541cc808d011230dc3e44bfb8d96023404385c10eda23dc46d88a90876118c21f8bfa94ff1a3453f4c3f8e721e3261ec8f90df62e2e46288c294ff29fc025804f0e5e1e9460e85b294ff26241cc808d0112021c025804f0e361c744ce89910d8a186c2e58a7f0c2a16cc59b88f711b622a421d846b0cea1a3c5c5865894ff1c1c025804f0eb21c9c3d28a7f0c8530ee3418642986f1e6c30a4c2b85ba1c6253fc43b0b6529e631281e10d0a191a450c3a50edd1fa600880150a091f3e54d87cb860629e418047958fd201a23c9c7930e0a1e5219dc8a3114101362b7804f0096266402685b70b721e7c4ca8a3b18550136026879f0b22302c4ca404d933201341e289810efa1d041cc856f127a013c025890b0b7613ec19d8719058a297c16c833f12f215b41b384190e9a23ac3e5883905ce02bc28c433b8e82012c02785bb09f60e64037804f151224f44858a7e809b1d041cc804f00960cec02687990e361e843cf89990f2e26042db85bb186e1c543e78346986f1ab427d856f127a242c38c82c514be0b644bc83670ea623ac3e5883905ce02bc217c42f0a311f26298898c809b0cec3a0856f0f921c2c38f8345068e264411b804d0d86186c61b89990f3630e62cd8a24986f1ab43a48b9f951e1a92026c06d00d601340258b9e8f930cec3a0839900da01ac026804b0f2e1f241a283470f9e2e7e0978011048d1f3e2ae812b0f9e1c623e4c74107321e5c19d806f00da24f4027804d12161c5438b8a5f05be0b845cf879b186e1ba435f82470692157c3e44c378e8201b4035804d009630da611c8d7146d2e7e4ca82e105be1d041cc8797067601b4035804d009626345cf8c23186f04bc613c2470691308e2cd85371309306622584268f9310c43e44b9f8e82013c02585bb0b6e0b7c49e890b14be1c5c38a806f00da013c02686e90d7e091c1a4855f086a1f263218663084d0cee3a0839900de01b449e804f009a012c485875d0f921c2c38a871714be0b7c16c833b0f2e0e6c3d185b70ada106437486bf0c92190c34281e48f931d741a78b9f0f3e26543e48c0b8a5a26123e4c999132a15bc3a688e70f92235c6154b9f8eba1d041cc806f009e012c2dd85b709f6308c38d87970e321f3c544c01302562f0a3e7c06f00da2a2437445fb848e0d121ccc39913021f3c6138995183226642b7806f00d62e7c2fd898d0bca13ec2998971181625e41b382c7186b1d34618c8eb0f9620e417380af185f10ec28c4c0b8112021c18a8c0a982f1ab437a4b9f984e265460b87d38e362bb21cccc17184e26543d0871b183226642b78399073a0f144be82cf0fa630b43a68979069e0c3c61747d391ca1f4c41e873306362e7c1814399982e309c4ca87a10e3630640458089009a012c2048407061e0c6418d834f073225e44ba897117720b1c06f86c11862239447388eb0fa61f243e5883d117e20e418282e503e20734106820b13221bd4619c6810c4a1aac3224c31869e30644cc856f0e9930be045808908021e0c2054c2d86ba1d32613cc2711ce1f2446b87cf18571c94614c6751839309e60c8999184b15bc5ff4c23931a30862988994983f1f244738b86983b02340438aa6983719d43924c198f9e01bc035859b0b4a1792527c003149e201a60bc7cf00de01ac2f385910bd12a6654c88e4982b23bc56382e4982723c4608c8f311792ce63a48b3911c9303e16c8346981b0b7c1234c0b819a0432604c81b0e99301e3a4881b0ed92c4658888ea980b19f45f9872498072cdc600c8f10fa623945ffc6ad0e912ff63618bfb8c36195a5fcc2c705c92fde06382f897eb0c84066832497e72ce446a4ad583e21c0c32c8ad511952fc61d5890717df0c045f6c8f717d7236c4204be991ee2f9e46d88a897cb1a1c3974be386a20cc25d2cba50602232c474883e97bf235416388c98fa623243814a89927a242c3158a888f9f26145e88985010e1f3c0448bdf02162f525f0c34f0e992f7e3e78985011a0224043806f127a012c485888d0bf62f7c2978971020a0354009868d0e5e1c74228846897bf0c545ea4bdd87560c1a5ecc1f117a70acc10a488d930a2116295898c8f9f26145e889850b7a2f645ea897901b22614274808d0112021c035893d01e20b1c008809b01460294086831b13022f4c42287cf111a14a421f868d08d12f4e036804d06060e741d5839f133a25f43a08bd297b30224043806b127a2f64296899501de0c540864bdb8cea11aa5ecc06b127a2f5e04d80f097ab14bc4b84bd3848e0d325e8c52d13292f3e15986f4979b15bc3094bcb8a0604b25e4c34f0ecd2f1e024847b10de1f625e2c73b0b2a1d925e1c4830ad92b3e1d28ace97831ce43b0486387c21f463e88862977f1b5432b4bbd873e2eee1678a6897731d043c74bb78d8a2ed62e1876c97670b3c1814bb1873a0ed4203837b12f92ebe36a8658975b0c0410583de975713cc3dc4ba9873e0c0a5d3c5830e912b2e1d58aca974b0b3c3814ba387562e861808b17962e21025cfc0df12e11eee47187ba94b7296c03448298e020c123e3c82908f61f1c43a4b9d84b609541f24b9b81be0c125ccc3a901ce2e5e1638302972b062c1d483e2816f02dc1734b9386a2)) (q (ReplayFast.packedGroup 6 0x255468380eb834a03ac6574d118b9627e2687c1df0c89341e49189550e4e19d46688345130a32dc683803f03fa07ec11a81df048d342665a89ff145a1c9a680c8e9116932d63d08a030f4e28043d589fb19d2339c5da88f711ea236c474883911ce32d4664c34f168532d618c87270cea25546648b2f0e1632d2673c7271a021b0468489ff145a339c686c71f1771342636083191a12280c36589fd1a171c745644d098e362ee266dccdb0805334638a870b19a1341e119803f196e1c54385866a9a0b0c5c29e89a69a0719ac33481c9024f113422581269a03330c6734cff8872192a67ec44d089601f452f8171068d33ee393867512aa261449187410f4227fc516871f0f2e1894335866903fa1134225807d14be33e60be83468fcb1f940344cf784d2091a67ac58719e70dbc3a6428d8e961d241b7836d0b0a0122145c28d05160c02093c07d14be049a46cc8d91181049e09383468fc3012444d87e099e31c5c1a34127824e005a677c6ab0c9133b62ba89f8913f230c462889e99d7297c00b834701561c62674c74313f217042ba8c0299cf1b145014ce585720aec10e866f0e2a338e31685fa8f771eec0014ce18aea2ffa66fc9fd19bb1b545014cc1862e33023edc2b500921f6c41847278e4e336e18c8ccf862e333c4d34cd980ee091a654c2290ec91c9e65489a70e4e333a433c8e310cd1c9e3938cd499531c9c66a8cd896d300fc6548b6899b300fc4918a25195232ba66bc37b0ec533563498736999f14d44ff4ca9834a04346548404994f1d0465348378d262892393c8370e4e32ba65ec3450532091a60ac265048d1c9e60a87050e1620dc38e871b0e4e1eac4fe8a0313f61b2c5da88f711ea236c474883911ce32d41ff8b550a66269a65accb3139a0b1c3d58985196a32f465b4cb599662554491803f02122d5411a814f07f6075c06a8013196907260e481c7068932d652f8cb5002d332e2ba8748998b037c4d34c15906e32bc39a88370d2632ba41bc955106e1c2c3828c1505720aec1fc8ccf19893056382870719662734163869112aa26144918ccb140233241a7837906ee017421c86430c8e29be35581cd182a1d2a41ec8db10720b9241bccb3139a1a4406c8955106e0ae415d83f9199e03b401f8a6e906f32cc4e682c70d2203644aa873513fe1c9446b88d511d223cc41b883d060a079c1198cb1007e10040b980ee99a7206c3a54a6f8e6a29bc4ff4cd194be112c3344ccf80220b8405182470685333638e87349953026c6544ccb8e7a0dec664c40118b205cc0784cc784ca0d12661c7a1198533160788179068d330e3d18a24998314d44d34cbf83e6187c32c4cbd930a248c1a7837b06f20ddc1728a0100ba073421c874b0d56192a65dc6ad140132e6271860e968f1b343678069168e0efa65bc3470352100265ac09d068d29be39282c711ae235447488f3106e20f418281e7046608c41ff81cd14de0432658c34f07f232c2659c1e1167932c617281cd045903ae0b983fb01d531661708c58995b10fc65641a982e2051c0d44b69807e2da2657c9ff144a14d44d3803f16d52ae60eb8ab8995b135c2314cab869e1d2a608c6f3114b30444524ca986ea0de406a4ca78f1e1e44269818100f9329627889f89947048c1a34ca18dea1d2c64fcae3117d327621c864299371aac37e48a991b622a432c4c99859e0ed41984c9789f6166c3b28b81192b158c13a814b15020172649c62507a7113433743d187a601dc1e84c91877a323e2ea877098bb1bfc62e876e991b26fc50a89e105660e941ef4c8b8686322614e8246990f29ec1724c858b5e16b402e42298b5216ac02e42278452089c2354c8385ee0bcc0aa80d299031cfc3a189e898ff28343a089de98fb00a43234c7b859e31e61cf83009197232c3814c7783ae1912590c037164131d601280290a3131ce4b2807c884b159c2b4842509051f9647087e498e310642414c21804a00a428d4c0b94fe30844c68591181530860268c2098df165461c4c6d85920b925ebc10b17ae0432628c7990e3630fa59cc2c714d12b2e15986fc911b0bbc323404d809a0234043893d00de1a34235846908621142441c8db11050136343871d0e5e1c7444689990d5a29fc1cc856f159626142c8898d0e6a2ce439f804d0f4225f44c083570e9e239c474885b18da314259cc98d13321ab44ce85c316712b2e44689990d5a013c025856f0a0e16ec3a4879f0f5623944ce898111e61b14565488d94fe16542cd888c8ffb236c3fe4c5d98ba23e2636c39d073e1e443d0898098d71e843994c6987563182633c19118cb0acc1f14c61858e31845c34c638c361b545c84c6191d62fac1814c5f90ca211a62ec8ab0cad316e054812c947728ec3924b7f873a1dba075c0eb16fe3166051834698af1b146204c55957a1db2629cc370ee12ec6045808917612a9636587030eda2a944664c5187c20f7c0c882b312e20c744ba4c4f8b822cda626cbe90ed9312e3438734989307ec3354c4787562e5a614c8f311e22fee362876e94ff0e6404680890096013c53f85b70c2a16e44cc856f17f626743cf87a3009a26544c0897d185231164108c1d91b223aa5fdca7f009e012c2dc89890b9630745fd86750d1a1db461b899491b3236c46c872498871a3460e4bfb983a1a0c365899094ff29fc4ca8bfb0b4a) (q (ReplayFast.packedGroup 6 0xc2c659445180721142161c08d09c9034601280d081a7009406940d5804a035215ec08b05790b0604582c084f7022c16141a78112069a0d6c089035901060198040835f02240d7424d849a09ea3dbc039151503be01a80ee81db00d40764205806e0812100c037040103c601a80f081af009406b42bf81160afa0d5c0890355080e01b8202840f00dc10341e5804e07920d4c08903511eb624b8c708e4f320463f46658c3a187c00181d30f6e238440843fd83220f8210cc1590b76047e02d839a81d7047c4ff8cc1023e27fc07583c307fa27ec29a8219034a269a1fec11f0a6227fa111cb0f044508664aa85350431088e47b8bfa823f047c38e89fd01d60f1450186cb12aa26141e083c300fa12ac1ce89831242254c3b788f711b621044668223063232ca1fcc31919a9088e4e682c70f9d08664d3803f17ad047e07583c514060e7408f83170616269c4e682c70d8a086446d88f716fd047e08f822301d50fd6423886511fa2fea10cc84114d1047e4fe811f13fe03ac1e28a030d96086208fc11f051b0c6456442258e7a335a08fc0eb07da047c111c3c5140625544c283c1078601f41ce86850c4a32cc4e682c70d8a113433781e71741087e3448734823f03ac1e28a03073a047c4ff89fd145a2afa10cc39d1619049e1ce8c40823f03ac1f68b2e81d7047c3938675130a248c146812706f20ddc02e83f901d61c743328a2509c610e4232822516e903ae09383f907ea0ae41bb898512460de402e80eb051a047c39386751592088c10c84d10dd5086621c86250cde087c10c83fc8ccf231445c43f981d60a344618ccf07f10ff632584a108c90fe6075828d11861024512892301d620ea111c0eb051a047c4aa89850dc61c7c6538cae824f03ac146811f0e4e19d44aa898512461eb433382b905760874111812707f222d43828ca907f90fe6491898512aa1c9c33a811f051a03ac3d68667024e1894111821d05760ae445a870b0e0a0fe41fe83470d761d945b7814d0b6522d664986ea824f0ae43a086e10e3e01f43c88ce502fa049c16f83468ccf26144aa811f051a03ac203866711862a6c3d646678dc6199a3d6c28d01d6230c49184050f5a20ee5b4819d11cd1eb614680eb11862892333c7410dc21c7c03e81770f2103ae3d68a2501d60de44c2892306ee01743938ce7023e0a341a783f706f628041fd843906ea273416386750f46138c50188b510ca20ec658866708c122d647788fd0e9a1db42b785bd0c1d1eb607583f7051a1c9c33a8ccc81d722d4146811f0e4e19d44aa89851246189407587110e0a1ddc39e87ad153629bc15c82bb0dd613842268c9303f6087c645846508722ae254dc31715361bac03c88e695370c5c03b88e694df22d4075873d023e1ddc3d68401033a0694473c95514dd03ae14688b50e4e189433a8955130a248c47387a9154603ac15c82bb15361c2c1fc83fd068a075c67b4aa392aa0c5c6578c5901d929be0778cae81d722d44aa80eb0801297e1dd876e91cf22d4393828d0c4a047c33a8955130a248c52f88e705722a8c3d683f90eb21bac5378709145529be3128a6f19262dd40fd843119d52a8e491898512aa1c9c33a811f051a22d452f88e705760ae43ce877b153729bc1fec62507f20ff45ba4a6f8c4a075c10c81270cdd297e4fd88b51a0a27fa473c6250802239c3d683f90d761af402e819f028e32dc1a482df1911239e31286e10ef61b8c03e8cfd02e219bc1a481fb11cd22d63938675116a0a32478c03f021922d638e83190e690a3614688b491cf33dc1fc428d8e4e0a3451689fe87f3190c3228a5f0872077c02e428d823e1e8465a82b90dcd047e1468ce70e4e19d408f870d0e0a1d0c3a089f91406239c4ff83f906ea27341638a2d0cd6079c2e5876d11ee236c420830501b232ba1fcc11f0e7a28043938675051a239c4ff874114061c143868955130a0fe415c8a2d19d219ac33489fb043a1134689840491cf1c14573411f823e0dec5008375139a0b1c1bb898512460de402e834f0e4e19d447386250872190c5378b7491cf0a3445a411f851a1c9c33a8955130a248c1fc82b9057622d46688347068a189412381fb03ae19b45ba844d087201f408f805c91871c7457448b58e4e19d451689ff0fb30c6439b43f999b60a3614688f105761c9c33a862507f21c1439e866b04322dd432283fd88721afa1fcc3fd11e21c9c14686251246255433a8cd107f20aec15c8985068e0d1451287a9048e2ae40eb843916e90ff649189550e4e19d41468cd111e20fe467d8a0305760ae44c287a70f561c7450089fb19d2338c681428d91e20fe467d8a0307fa0a9c6738727130624844fe8a2d13fe1e9c3d58cb3140227ec4e68bb5058e23dc47a88f911b623a446288cd11ce22d44618a9b0d5a186c5518bff051a1be435184f10b0a1f6426c886f08f5297e32186450862075c52f8ca3002d23c665a8ce70e4e26144918cc31a0e0dd41bd837907f60ddc4e688f100b920e646d883891e3280c50082c7069e19d43d684e308721ab43a588eb11ca236c479883911e20b943b681cd0b7a192c253860e9a0f32d44ff8cc11a0d2ae602e86bf0246190c55c86449a0719ac0fe8d029a0f342465a87270c4a330c33a8955130a100468387050e7a19ac33487ad03fa1134689c19d00f9341e65a84011a12) (ReplayFast.packedGroup 6 0x9d41a7832700962a6c1ca8b811762043c5928d3b9a760cc26aac73b0b361d943b0827509f6308464b8d5302aa0174540856b154702745514d5389f6166c28b4d5183e22fc26a7c68316e935363628a429a7720ac47e442b859234ea207c40f0855352e0e1864899fb23f43e888f717d620e41648cfc9a9313ac2b88b8289f313e43df4d47931e257c52d4d458c42350e27b8864986f30dc3b64d418c8e190c69fc27303c934f669689c29a770d64658c1d105c921be4378b88924f249c5128cb11a73285469bc52b140534d6426889317060cba658ccb118fa0b245f28d3509d214ac5528a0e9a6b27e44fe8d3389e22a925d6c2c9064e0c6c4f68a89076a0d4447b88fd10722fac3e88bac92a305642d9492798fa254449389c5144234c65f28d2f96b22862695c7d111f92d664b483b503e234a2493c927127626745ac492798fa0c9c49389b513a214cc4d0868d17ca1cdc4e9831b03e22a241da8d2997da31c267dc9d3131307c4638492798fa0b244938a0509e22a945f28a0e924f31f42998cfb124e26245acc43b0d1a1cbc38387090c8e190c4a486bb16b133ee16484f11a5234ac1d28b2511ee23f441c8beb0fe61f4430d8cfa9a5b0acc1ef4cfb86a20b24346872f0e3a0f7c6368cfb138134ae164896911ee2fac4dc83b517ca0c040f889f09a532a9434687370e5e0c6c38e89ac9a4f0c6c39b4d2591ee23d447e883910961f44691c2e706620ff41f081330126057408d80bf0ff2200a690c3b50605347e0f8865e954b186c5524d1d91ea1db268dc71d0e5d346631286810e3a19a24a8c9511a2f284c683c53114392546485895119cf287c2988a1492a3341c63e8ce712d223dc58789511a2b23a450849518a62265449986190c36285c49b843b0d062dd432186bb04e625446428d1381961472684c4fd086a109a683c9bf0a62270a673c2c919ce21942788d05940a14c45044d038c4a2caa67ec3a506a22eb65d68c6c99f7082c1804ceb87720edc52d4ce999ca25a25f2c71d17c9339e47a8b3699cb23dc16787f299c7045c5284cdb873e27da668c989001e002c006885691b70d44434c2b311b5000e215800310d1333e1648864999b0c6c3994cc3940233062958a12996f20b45468b830d4932d64f08cb38a562772658c9cd195f14ac4e84ca98a5626fa653c86511e9328e2958a049927186c43248738f7e21ca645c5bf139d32064fd85bf13f131fe4008a3c98fb31f42e185cb140931f650a85bf14192db65b68a1098e30b3c1804c59942215d450444c5898a133c2344bd7873e0d5c1ef4baf89b6136452d4b7982fa04ba5b9ca150aea28325b4c43d0c912d1e14e82a103952c3602a80510b6e308257dc18101dd2ba6267845095cf186c5d74a8992d22a2255fca1b15731b0c3514aa382fa04b254dc06f00d6179a544c90713b525b60138c7c92d30ed43b8496593c60b3c1da832e92c301dc2f3495d80ea01c42f34945886e118a49bc945126d25660c080f092ab18ac33449519266265402e49458a6214d44d548d191a225143a4494d929216dc28a49498a32055c28a49458e960d744e88575139d250629888ba927b215c2ba88ba926f284429989ae9217274429889d4920b28e43a548f3807200dc339452790ca196c293830491c3070c47048e98cfa1c92468c8d10e91238e1cf83de91c309940f248db859e0e7c0f8830111a72c4c1ef48d193c215d44ef489f8bf2227c37e48cf8f522dca466c7431511005e49180169197247c46648c5926e232a45dc92b1189228e49988ba913724ec4514895922e226a448c90f1129223e497889090f3244c4474877923621e242bc92710ed210639e884080fb242c03e40419216215a019c023006500ae0118040803701fc015801a80fb241403e400f801e01f2006c00d00f9002e005807c802f255400b48cd92a2005a465c969002d23164ae80169177259400b48a392da005a44dc949002d22564a080169123258400b488f928a005a43cc94d002d21de4ac801690af24f400b407380e6005a038c071002d00e601c8016806f00dc00b40338066005a03ac075002d00d601a80168093215c024400390ae000a034c89b00d11f0e44d87c2901f226c40747df91761f7a3e2c8bb0f891f0645d87c08f7f234c3df481391a6204a3fcc8d30ff121c64718870904b238c412482391c2208a40bc8e1102d1fce46d87f290cb23a4465409991d20262428c8e91121212e474884a905b23cc447426190ca09823f5c8650fd520ae43288508fc7228c3f147f59146225225fc8c5097d0a3e462828e8e07234438147f3919a1c0a3f8c8cf0e0512fe43c84be8fdb21dc25f428f905a0a3a130c82b04c102663f880988fd71fd404c47e38fe60262034c7ed00d11f7e3f5806880931f8c02447dd8fba01223e2c7df0091000e3e280028f871f0c00147c18f82000a3dfc7bf00052a4e3658b4694e700bc5394a658e722992544c503151128ae3918a2a8ccb007c332465f8c36197a545c73d0ec929be39c876491cf0c7466a48b9863a2b2245ac6831925211e18e8b5490830b6457d483b8f522de226ec0391525064e0408192832b02040ca40bf803a02fa15ac0830569074e00f81d283ef00bc0fb44478062111a215c021085500f604284dc8037006c01e40bd803a02f2112c7a704491f3e1878b3c89cb)))) (q (q (ReplayFast.packedGroup 6 0x268418d88809a430b3c6904da581ea249c65789cd19da23dc47a8b0f15c636942b78d909b4b27544da8749149b1aac526872499db03d44ec8b4f13a1293633a867b1a06274a4bcc67b03e2293439247e7939e27442e089688a870d5c1fe446f92f2002c007800d112903d649387e70a86271c1ae8b73185a239442482c919da28341988111022e361c41688eb17d620e4636842b05ce073c63e846f01ea0c0a237c99b12d624e405f87f70ff61ee43e284f108de15226ccc7250cea19ec5d68a1a99db361c5018b73185a23ac41c8a1505920d7417380af0a62287c6768d5b8a6626ca676cc2f0e120e7c66689f69653160c67645438fce249c2a189bf137a0ed46c945438fce0b24493835d165228141da8d5b106a2b1c4248abb11de0cc43b885431859356e1da8d5906ba31b421581cd039e3664502898b1252256c164835d064e234461686ab092616043ee8c7d0ee213c447b88f50fe6212c30c83310c8a045c34087bf0c3a283a6acca0505920d745088a251b3230b46ad8835109235626ccc8e51576361663e87709ab70d7416482e7015e31b40e6832711a230b4355856f1ab61c9433a85170e2619126adc8d711aa212c6accabb0662150c3b84bad88762dd2594c7e7124e0ed46c985311412364c4c38957124a34946c282c906ba0c9c59489a91ab21dc447b88f515c6212c4688d5b065e139c34d87f296532ca46c9898712ae24946928d5b1b321c245d687329b4303cc49b4d8585920d741da8d93124a255c4c389f90b0630b4472884915760cbc3b78771160a0a1c2e38d849b2715d42e08c2d1aab206c3b84a618b0630b44728abb0a6e29843b84c318d9627f244cc165012e046a3f3cd550fce280c27d82c9124e0d7444c88eb10720b9c0578c2f1405226650184fb11312abe50182c906ba30c444ccda114051f9e6aa853f124e364c4df83b5131624a44ad82c906ba226447588e51072212455d82e706621dbc3b88b05026a024c36e81690fcd2266164835d185a1d2c2498aaf0b1a04e40a1833105ce20e4426458d8b1a1f1444c4da393f60b241ae8c3113f636866168d9d8ade28a26c9cd55124e0ed46c98d9c9b3f003443c4d9d922225cc164835d1a4a170c3b888f711ea20e4571884b18da30b4197824f036a16146b087dc9b3700344514d939b3613ec5948d5b85920d74616856f0b86356c3b84d2585920d746924d6d965214fc164835d185a15bc2c28d931b3a1dc447b88f510722fac4258aa9066235b46c44d9d8bda30b26cdc2c906ba366c692ccf511d6239441c88491a49366e4c189210a7e0b241ae85c30ee223dc47a883917d62b8c4258303185a0cc40b285851b1135662e285c705920d746cc88eb11ca20e44248abb05ce0cc4197876f016235626ccc5c50b8e0b241ae8c2d0e9616145578a59147a1b743b788f711ea20e44258d8906612abe1648aae9b2f1b6c3f24d958876192a6c9c9831b2313ec5144d8f98da10ac6c6c1cf14a1362e21a85149b130b2421582e70f8a024c402811a9aab35546c3c52b1429360634686469aab249c1da8d811aaa0b241ae85d50ee223dc47a883915c60b9c2858c2c9aab26fc29f8d87131624a4164835d0dba35543b74d87937e262c494895b0a7e0b241ae8d85160a355647b88f510722b8c4258d5d085630b419885891aaa1ffc5c44d8585920d743ef87e5100a3614616874b0b12162c5c48aaf8856094c55788349b0b0b2447588e5107221246aa83309b070cbc34b876e9b03160c6168b29965223926bfc5c50b8e160c61688eb107214fc1ae853712c6264c51e88011aab0b246ae82e7016a046a511c8ab0fe1249e1938927144625e44eb8caf1aaa2732551c73b0b361d843b284fb154632526bec71d0ce535ee36589d29af31cec3b287630d7a22ca6b9c6250c89288e49383271446284c4c68d731aaa27ea6b9ca15064e35e44f783a506a235cc6bd876f11fa1f446464d7b95da1c745424d798e7626344958b6e89db13b427787ba9a531b2c0f88d290edd33f64fa83a519fa2c92511c52b144535de1a88d669aeb1b5450b421780fe020c10b4d738a0e28926b8c73b126626545b74a8995762a226b7c6cb13e135b60b283029ad71a343254d6989da18843f94d6781720ff458f82e69ac70e946b187709acb0d440c583e09ac723dc41c8d5d11ea212c16483a506a20cc41978c6d05ce024c0da811b1006358640981d29abf13a43f94d5d85920d6c54dc0bb05cd288e4938a9b1446341a6abc177080d34fe007800b006d349617381350661325e3238643038234fa511c3270e76288c49d899d140613ec2cd87650ec2325413a8b6f1aae0e52511ca231a49064e0c985f894471cec2cd87650ec209d427d8c21064e357459b85bd192e2e042b1804f00de288c3d6851a9abb1cec2cd8765069e13ec1648d5b9ab623da551c38f158a2a04252856b1546146a6adc83905ce02bc28b4a9b924e14fc54d8a210b8627144b482c911ee2fac69189f5076a2d641818a190e3a333406f89b09a4723f43e888f5109623dc41c82c9074a0d446914a9b864e2a6c4ce8d5514052a6e54d8d258b8634926acc2870fcd325639d87650ec232542b34d259246261439d82c90a7e2dbc4f583a506a234943b84a9b85920c9c54d8d549aaf052c0aa856b0a362ec626587ac95371cec2cd87650ec2) (ReplayFast.packedGroup 6 0x1f444da82b307c6062c1ef835306aa064447c8b8b11ee207c36287fb10c314ac4e647fb856625dc4a389150ff61bec26d8baf14b21f5c00d81ed04291fee1598977128e245433c89d306761aac1678bf10df207b45d7419183220f8a0f5c61f03d619623e0c0b312150ff61d283fc86771a0c68140b3850e02cc50a833b158e23bc616856f16e6160c6c88a028677285469b835d05920b9c0578a9d039a271c19d8a1f08e71a3421d8b650c8d0cee50a853714060cec61688eb10722c3c54e81cd1b310cee50a853714062dcc27d8aae81670a1c06e8a211a4a271c3d389f705660d446ac8a1501661e9c4fb835105920b9c0578d37153e30ba05fc2b311c502ce69b89c70f4e27dc15983511ab2271c3d389f705660d444cd896b12720b241738c6d015e073c6a98a0d16a215bc3ac88e310b62164430884b10a20cec05f818f022202cc23985f9066213dc26c83a1074628fa05fc35105920b9c283899b12d624e46b1835118da073c0e682c905ce0acc41688c90a96152430c8117082a19146c787c10cea136c24687fb113e064405f4d63815e139c6174d599636216c4714d4989d2280a697c6210f7d34961438ce69a4703943df4d1584fe0852406c6a10aa10ece1d98a3c8a4720340ca428781620374143852318b2284a683c83905cd33f601e86f8991b1adc3794523864e1e9c4f783a506a2148c6464c59876a312c5fd4c4f95c620fa625c35d185102c605883b50b860d743b88c2991ea2cfe5718b4295cb1a343224aa7947230b2433ca3905cd103e441886709da1fcc207850c953f13ec63e4a61855e1ae437a491186ba2d0a2e3c085175d12e6057856f0a2d02c614380dd0162271425c89bb0b861e9c4dc8351074a250c488897305921dc447a884b10a20cbc2e38d491379171e4dc853f05920d441d2877111ea212c19788fd0fa223dc41c8c6d1aca093c6b144b98b86141c05880dd050e27143d389b9074a250c488877111ee23d447e88390fa236ac25c89bd05920d441d2884b0662045c088832f17e20b9c0dc85c689730b241a883a511ea212c198810f09f61cec2cd856b0ace2ec428a40b1850e037405884b9140233f42e18539136234bc493c31b097d12e63d384b88e8f0e941a882b307be148e614885889732edc47e87d10fee104e29589ea8327104c22340b18592141c25c80b112ce24d450585c1032627d41d283510ee223dc47a88fd1072212c3e88c6d05ce0cc46d581cf0222045c2e34193850e12e40588a0b032626c418d85c1097e34ba0c9c747189d02c614380dd0162148c47e87d103261fde1d286db86a234b20c9c7a711ee20e45f582c913da0ed4180842b03d217044a7897f123a23d442888f709e21fcc23981928b8f02fc3fb8d450f71148e29183a51b09148e06e82870f4e148a08dc3a50ee102c606e82870f4e03cc05888fd0fa236ac4c0802b0d8a1a3447e87d11b5623e45c588f717ce046c2e386ab1a0627c421d864308ce186454f45c78de6135c553411b8cf227c421d862508d6190c23384a1016f130c16140b18f4e1b6c16487710ede2c142e085c712ae261c4f683511b56249c369885d0fbe20e440280b705ce02c408d46db8f4e0e94291cc4f13d912e61438507059214fc1da8da7164a23dc6918beb13ea12e44d8831b060207c450c84bf8e3a312a25cc2c914d111d659f8562850f12fc23a8a1106ba0b2425c83b513fe29842c18c2d11ca212455d8331065e1dbc14387708973264c4b189311422270c1ae82c90a46282462c85c11b2630b447588e5107220b455d8a9d05ce1db40e780af185e139c46485490a96105425c81170f760eda23ac4bf0a622b9436d847495cb0ed46ac46db8a0e13ec6d14287850e35fa291c3b51a4a141c1da8d6c897f1b6c47b8b0f097e34544df44bf944a170c36d8d070a62270c50e8dad1b42270c06e87b311ea214450484f108e60f6416488651326258c49888f7107210ac57284ff09fa228c0d8819288e715dc6bb419389e223ec19d88f510a223dc5f588f9076a0c0418181ed0a4603940738baf08e615cc2a48193082a293a239ca59171228f43dc86d108e612fa572c8f50592219430c868315c936b65ac8a169b570e946d4c35107f92b9621d8ae49a0f341c6d3c4fb0b3628a23a3c8f717d60b241da8a688db71b6c5a78b370e8e31f26d2c62110c91d1e19385bd0e8e284a6bbc1110a9533b636a8a18967f05f42b54193975e064a406c7df101929363d6856a9497052404e80d0924f0b241a883fd06622346425885a8fcf19ec0f88725149631c23a3c4fb0e76166c28a85171702158c0a4809d025a106424b807909051b6e5a78475942214b44fd435b8926296205bc2c906b602da07ac2c91aed037649380f513b2274406e89cf0aea11d43f388f711ea2fac6d34475995e27344da832713aa1f9c47b88f5161e2b8c52688d081bb03d449389d912ee251c48a89d1136a14fc6d28ced11ee23d45f58be715c6212c6808da70b0a161c16783b504a629645c487ff167e0c0c63880dd01b622640f481ed06621ee451e87470c421b6c23a86a2967f0b3c1da8b3f04a70d7c3a58253065d2cfe4d083b50b0e16144bb891517121ffc59f87330e6e1c7433a8c6313a52cfe167831b0606272c44c8b3e876f0ee41db8a3c9b4f2b8c4108da717770ed45dd4da79396)) (q (ReplayFast.packedGroup 6 0x94011810d021205cc0784d818012001c00287171b02379663a80169b03002400380051b02378e29688a29bc314b44914ddf8a6a22426eec5351145241648282e69bb72f944974dd995d2118a6ebc10d021205cc0d540b788ce02dc2354dd580f21ba26e9c3c50f421e426c0c7150052009c6c04dd1919223926e7c9231b9b14ac4954dcb899615aa6e4c52b1245371e0ba87909b8b05dc0d54dc383e2187469183049b830c546dfc0cd05e936d621084c308a134de2218445147d288e1c8839300b91cae38e8a1b058e1cac6da89b3063a271c0f8843b140613a430d8679144634da5a6c7630ec219140ac8b4c9b6b36d43954dbd873e336c1814db58a5e10ec5014db38a5e26ca6d8c41708a136b650684f10fe5336e432883e8e570b1c171871d14361cac382870b0e0e336c5108db5063a0c6c4e389f703e236cc1b382e5106a2924180839d073e27a43238d4103b223841a2834d02960e6a66dc2c70e3a286c39587290e0a1c1c6d689c703e236cc6d889e90c86336c3b2899d12761af46bc8c85141a280c30d84eb10ca19e436188a70cb1336e0f882c7133a24ec1a782e5106a29242158301071e336a6d8c7290e0a267449d8db10ec61d841c18229190a34e26d8c99d127636c41c2842a9b6336b4383872b0e521c143858db10ec936b639487050e161c2418c831d1b5a27da6d8c2e3133a24ec323842b11c205341a54dad858e0b8c4ce893b1366037c6d68dbd13d236fc41f8303073a36c46e04dbf936636b4171899d12762c6c173834f0ec61d946df8dc18a5e280a6dfc519190a292c134834a9b7b0b1c1cf83511b770c0c531ca63107d36d638489b31b5a037c16382e30e3a286c6da88350a5e29245018305060614644a481f1073a292c4e383191b6e36e64fb839f13d136de382870b068e0d34133839a9b6b0b1c395870705d236ce0e686469b63146428a8a4b190a36be1a38267069936b605780b90a32280a6d1c9f7138e36861ab88689b3323643794d93850606e411f4cf7981e0d2c14d8cf69b0b07843224d83856619f437d4d7f8606354c1d487e4851f1d2c3a4836b06d2123c1474d7782ee069a66bc71119ad35c64c6800d001622ea6b6c48f0bde00f259ec30d1679358e25d8d5982de28f26a9c30305120c12578c5170a3205645784d3d8d2200fc2334d379436295e30d8a569a6318f431f84a89a53003400780349a4b06940864c05804a00a428e4b8f8cea30da53dca7b05cd2dc60db81d281bb316406e4acd959a23925acc1390b192b1e3568ca09547213447b8d82901b18743f947bd9ad2188c3de474791ca20b42a441b5905623ba06ec0b301ba1d1c4e281b50b7a1e94193880d1546172c4de4815855a0f7a406c2c90d8a0ed43b788f717d60c0c3d285bd0b96037c4de899f0b2a069430841b5901a26e41a883a505921dc447a884b06620cbc47e87d111ee20e44a185eb05ce31b41f083df015e04d404981b5049e061c0ae82ad102a26ec27480b90fe606543328807102e07dc5f848158f4a169428e85170c2e1c2422e872e901b0b2419383b5166e23dc5f583030f4a037c4cf831b0e661c744e0880d154a203e27489ba8e8f0374059880f102a2b1c3a389f4958f1e9419385bd15462b1a575c3a50db61b2c5668858958f172c3a389ec9547165439d86110ec21d940a882750729205607b87ab1029295627d85910a2d20565f28a19076a34a2407c0dd0166203c40a8d3713e925b62d58764902b1e945f28d3716b227c2407c0dd016603dc3d58d3081ef1eac106868d0e5e1c1c382896d119e16ac5b840dd816617ac06e8a5513720e945fd8351059223dc47a88fd1072212c3e88b8f05ce0cbc19883e1036a093c09a815d01ee074c0ca880f1029295606e89c501661ea44e18a55122625d44e283270b9626f4551886a94ab02cc1648327101a21ae29689ba901b1ea448989750b4a2a8c4de84f1154a34f44e047e3810a020c37d47d58da61dba215c6bb15d509864068334841b08341304399804a00a449185a50a390836044808d0732185a06ecac71a4a03741068a1d0b9635c4504440f89d60b2405a81170fc50986044808d0c29083667d88e881c71f5400d40dd9a4a038c5f980dc81c72cdc47a80b3180a0c9c1648d5313fe13a44c98963126217ac58d885110ca2cdc47b88f911fa22245c58d7114121b146b48aa50c460984223869908e211dc350820d0dea1bcc155803d01c621f405d857d081d0a3e01e804910fd08362748d5d085633ac071820f041a0a3a223c5510a92045c088857914a109861ac81d1055e08e4358826081c729645c4886b147a1ee422380e30a5110ae164842b1aba0ba452a8b889aa7265449985a5154628242788aa5142e34f619d8a290d761c3c56287649a07169421d8d030a3a1aec35e80cb00b934de1d286db1a561dc2692c0b31a4a2b1e1da86c50ede23dc47e8b0f0fa22b1a692c7a901ba33ee46a8baf957635325b9c5911b212b1e47489f306a234f206ec8e9143902ce05989d913a2170c06e47fb86be1f045c485850d6e1d223e0c58706c21d3206ec0dd0ff61d143d880b30f82276456389b486bf0d7c5b2c6b90e952b1e1da877111ee2fac67d82cf097e0c6c557c30301be26823fdc0b313b2274406e89d70f821e9c2e187fa913f30f43b747fb939627441d2877111fa) (q (ReplayFast.packedGroup 6 0x24cc295852f12561de4487493d8052009c3468647125f1c1c39741038f561cda058c0b11b0200940138103122e0dd417c43f1840219ca081c3f1127600240038005020621e40148027127a353c497493d92361c9446e88ab18c5246e01480270cea19ec5bb416d877a0c0c0b6877090a70db45b247778012001c002892b0eee24f2081c1030e8a014c0148055004e1a4435f864a820700240038005118a040c6ef47d789f6146a2fdc5c10ee2152c1ce810f068d0fbe3e288528207040c09cce0b0e49040e003831701620dec39e82c71b02014c012802311aa292409c81030fae0fbc15c85fa8faf001c058837b0e7a36040298023004e08ac0f38301073a32f209cc8d514920c5c058837b0e7a0b1c6c080530046001c01380d906060c141ce81e7068a08ac148824681630fc448d81390fae30844878009000e001445188c50a5a001c00280091c1a225449d83b5059e00940118017073224ac0588317153e0c0c06c8108953f24ec5f588f712d22a7c63a4c218012001c0028ddc8faf00140038009027223141f8893b0fae24ac299890f004a008c002831b021a04240cc80f08faf246c1da82cf0fae001c00280090ef222446108865107e29a2610c7a717c3186c6ed477986361de23ebc4e9073104e648d83f10272245c3eb8e0912651f5e1f88139122e1f5c49d4baf8b121d223ebc029004e2ebc46a87250cea1f5c38986468faf36040128009000e001401382f718ea0c346e38922827324ec1da82cf1212240c00c835d0fae0b9c41a88391576292442488eb0ede25a4582830305160cc41298c2d0e9605b43f2849302722e223ebc3b5059e1f5c61688eb11ca2fac55d83030a4225a23ebc009000e00142b7850b180a005a3e0c0df017236ea3bcc025004634923bbc009000e00142c18deb09f6005a1f8cd81004a00240038005004e1ddc1f887d7118a1de41ce83c5078e0f243c4807d0f82245c1f3c2f707ce0be23e0c0050012001c2f0885709e2177449e84cf123616f41ae82cf1212240c00c8d3517d61fcc18086190c36079c339892e8ef3001400380090fae23141f887771b0201446e788a31b121e8c6f48779112a382c39288d715c61f0443b8c2116f224f45f0834698430fc4002800700121f5c46287771b9e228c6c487790f4624ac6f488951c161c9446b8ae30f8221dc6108d81004a008c2b08959068e14d41fd83f71bf13086705872511ae2b8c6104d89800a001c00487d70eee373c4518d891c1e1e3a6c4c70f0012001c00287770fae373c4518de51b1224aa6f2c0050e1e0fc44ac8c75124614bc6fe890e9b9f001400380090e361e843c7870f0e7e373c70288910a5e37926e4c71b0f1d1f5e3bb83f1000a1e7439c8009000e381c45187d70e123722703c79d0e721c6c3c783c7079201f42ee892b0a6633344874df789e2324a6e4c78f078e0f246fb43f18eee0024003800507e237b46e488c518a2381a6e4c3f1000e00140048ded1b921c6c703c7d7114537266e4892b0e8a0fc46f68793000e0014004805100aa1e3439f8e111146385c48781a51c0d385e63a853b124538463a280510052009402a85190e6616e41f586109c0b0c6c54a4dc987e237246f6c7090e1e1e326e4c5eb0e8a0fc46c489330e361e3439f8b0d1b9136260048007000a37b21f8c007000a002470288950f461e743d0892b118a228c705872511ae23545718b1b109629241f887c110ee1d043cb8709184337ac5ff47c19256002400380050a6e30b400b856f127a13ec61043f18012001c002879d118a1e8c49582c71212008c00c8027073a0f141f683f106020c0c48d81e706ba30b43e0822b066216142ba887902ca3622702cd81004a009c17b82f91bd20f9c3c943718f8a214c1b84de99b02009401382f707ee0be23bbce050eee38446f44e0b8cea00a4013867716ed37a60038009000a382c6f44e158b062ffa708ce050eee002400380051c16228c1e487a30bbe1e44707c7090fad382e1e48009000e001438d87a10f22177c0c081771256382c29988909c170094011831b02051dde38787390e7e1ddc6e7cb0d1b9d38266c08025004e38223c2cbe105f11dde39f80510f0a1ddc39c870f1c0a01540ce8e078c2231d42dc4dd580ee3752702ce0b053a1b8c14b82a11c1e38142738009000e00142748de49c0b38140048005000e223c01180271c22381c317822f10f22b5633c8ad49c0f38140048005000e223c01480271c0e192a709c72511922352708c009000a001c4478e050052009c3238e078cea381a57ac1f115ea23a2707c05300520154013870d0e721afc3244e0b80fa13442638e0a94eb07c453a4e0d9b020094013838b05f1382e014802308c5382618782f69c0b00240038005059e38141e288769c0f2b5434889129c0b36040048007000a0b3c1638877122e380e1ba83449c03186c46488d5146d2b56361861b15a937fe14b82bc9acb0e8c6b247738da21dca6fec025004606940824dfb81be224209ec3e3027a0f7a6fcc103121d37de03e85dd128137d6388870b078a1e8c6f9c5d90f2137c605a82e69bdf0eec145876e9bdb00a401285370a32005a6f5c009000e00142b785831842005a6f4c9411145379e1d583009bc3235455d8b028faf00a401285191bc1006e3eb801a9b8f14ec4484dc59b8a371c0d54173800a) (ReplayFast.packedGroup 6 0x6cc172400984fa0f7a003c09114a1001600280070012006448b8023059e21dc3bb88c51b02009401382f705f20d3c5a180b1123e00a449d83ab0032245c47588ef161e1f4409c83df12660acc18989128053008c00280070012006448b82cf10ee1ddc462807d0ade3014491858312560f742bd88570f0a0d3c02880b10bb20154451813911be1f44487802880ab1d0438d879f15b61e4430883cd034d00a600280070012006448b82cf10ee1ddc462874b0d5617643a080b1123e00a402a802707c2061c324860f0e26158c26084828f0b006448b8d81004a009c17c47779b020094013817387020be203ec019122e36040128009000e0014013874500fa005c5b282f9069e05cc3a6407d8032245c6c08025004e01f43c283dd925605ce47588ef161e1f4409c893302e60f7203ec0050012001c00c89171b020094013891b0032245c6c08025004e1e12011c019122e02c448f8d81004a00240038005004e008c1cf887700fa0be41a78381118a1ddc3a6807d0032245c0028009000e02c448f8023073e21dc6c08025004e0be41c08b65124624ac48dc2f711d62c3c09c8933062a14e4448407d8162247c01183ab12760014004800700fa1e6c462890f8d5a0024003800502e6228c09c88d715c6006448b8d81004a009c65582f880fb00240038005004605cc45180b1123e0e7c43b83ab12761d04707807c82e7001400480070162247c1cf8877075624ec3a0871b0f3e01f2011c019122e02c448f8d81004a00240038005004e008c5f58c5f10ba237c09c81731265008e0048007000a0c0c011885d161e25644518019122e36040128009000e001401382f701be243c188887912361c924acc3030032245c6c080250012001c002802705ee0c546fd493d8af61d32011c30301b2006448b80b1123e360401280230012001c002802705f20d3c1f08187020a37ea484c7390e310f7600c89170162247c6c080250012001c002802702e70bdc17c8313069e34b443c40198162247c01280230012001c00282c716ee243c00c83dd12760eac49e830301b204140c3895911fa1f440b98b93121221da4acc0b1123e0f7449d8019169624aa49ec01912560f7449d80b1123e2fac47b8b4a9213002400380050e1e1cf43a188c5161a215c54f892282e700645bb890f058e02c4028802500460c0c06c81730209240e1b18cb08fd70f2c1a2425586c60b9412a83de8d2b02d43f54173830e06ac0ba817102e50f760028009000e0f7400b801912561a5429888a28d2b00645bb890f016201440128023000a1c6c63a8b650e1e1e646e2810501e225640bf879087bb00646e641738162247c6c08009000e00141f08b93069e05ca1cccc1f10b505ce1a3887680a70a8c1ea401996ee243c1638009000e00146108173063a21e400c893b0e361e7c029873900fa0f745f0839887bb2ddc4878c210012001400c893b0f3e00a4012802312b204145f286011bb101f6058891f1b0201440048007000a0e741cf87910f1e21dc2ee85df0bb201f21ccc79f0e361cbc33a8c3f0d8229d46ed40539842006449d879f0e360b8c058805300a200240038005118a0e6c1cc80b1123e36040288009000e00141ce839f10ee1d043c883470bb22de21ccc0b1123e0d9c610801912761e7c0028b77121e0e6449184e9058e009401183dd07c2061c08280d912b231842b7861087bb009c42e885b0fe62b8c30c8a410d562b9200cc3dd0012001c0028b77121e30840b9831d10f20e6449184e9058e02c448f82e300a601441d5893d118a0e6c6c6876f0d2a00641804695907e2b8c4328695148100660048007000a2ddc4878173063a21e40f48909120602c448f83ab1b1a2c146488a3d06ce0b1c012802300320c0c58380e5020a1eec0c383e11ad221726c6c36707560b1c47b88fd10722fac3e882e5060235561058d4e953f15ec2e58d55170d24f661087a512790f760048007000a2ddc4878c2102e60c7443c82c70162247c1d382a903da0c045f5885d07ba24ec6a788c51b1a215c2ca8a9f07bd36360028007001202c448f8b77121e05cc18e8879058e07b46c4c5cb17e1353e1b383de87bb02c448f83a7058e0024003800516ee243c6108173063a21e40f6830117d62174154827907320144012802300aa1c6c3cf83dd020a03c44ac817f0c221e4439c873f0b710f763cf8d8100a601440048007000a061c0cd83dd069e0d9c1a888c510ee1ce45e2812f048e0d2a692c1d11b192a6e1b28a9a997b1cf43b34c218732248c0048007000a378a5c9c39f17252c1e16380b1123e36040048007000a03640788179060605fc1cf83ab10ee2c1c49d43998012001c00285070732231463a8c050ade02c448f8025004e3084239893298431c4c0148027170e23ac58787250cea191a5bbc009000e00145bb8ddc8ef30d9c05c85830ef101f65bc807d053a0d325bbcb770a6624aa5bbcb770a5e0e625bbc0b1123e00140038009118a014c02882e30736037c6c08029004a2ddc2b7852f002e146452a87090e1e31841ce839f075621dc49d83470f3e2de43c84b778052009428e852f12452a7e0048007000a0d3c1b38351118a21dc3d28a8a8ef30b9c41c88eb170d02c60038005001202c44998779153e005a5b2c0510052009402a8519180a13ec2db4a9f804a009c23947798162))))) (q (q (q (ReplayFast.packedGroup 6 0x46a713c31b1c4b14bc4d04e23859e3872710c2cf1391387e2748e1d9ba21d225bbc9cb13920d5c5bb4e1b80ae16ea051c0a3025938664e589a113920e7c2a14b6f8082002c5b74e17941e14e44d64e118d86274a594cb2913f615ec502445988ae11642544e0f854e08b2706c4990905382e704856d0ac6053424f85ba9c13130424a82c29683061c42341ad835606b40a78b409c0f0a8c3744e0580820034007800b118937f601f8234958b0a84373c0411589037610480dc8dcb1dac6fe428785c60a1a338c04102920172336c6710cd916d6372807b0dcd16c62d880590b69111e275844681bb1dac06e4af58cf62bd269bc0311a6d37f617180dc850f1dac1434d47925a351a5dfc61b177d1e1604287849ac700c46b14d598e7a3562395c71b0e5534263138d089bf70104006800b001e223a6fcc4cf0d0e19a26e5c041001a002c00788ca96cf2d9c4794dc580821b8426e8b210cdd23ce020800b001e00344794b2180822c82562c00d158936d62958a0095170dec5454d3f8cfa186c57a465b8c36196a53ac01103b629d2621c36717f12f5616f871897a323841a24aad80220342025c73915590106020804a8ca319445da46df86ba2412026c357017d0106020804c8b8b171436f4bb3819a0c4417b4b3186ba1d2a4ccc71f0e821c6212dc3ab1781084e12d825704252656341866a930b1c6c3d08ccc93030c7459743ef87021d9a1b9c3ef06e525c6066851a908b0e7c5d947c986220334478420d878a1e3a046c3131591022e39c879d166102261638304810f30243b7406f96360baa036c7431a7d01ae2e08906808301043e4404b930a2114020c04b130a0104026cc43132901066da808b13320224026808d0096261430785bd041a0104043806d00d601bc3d185d9130233442788bd1087e2f5423586750e4a235c46a8ae316362214294853501b225c408280af019a11bc1b38a4105d629c63558a7097ab012c21d898497a302340258985010e10ec2314a7f827e0f824cec367058e0b9a026c04b130a164453f404b809626045e8899d041a1eac026497586d604362c5874c80972f444ce804b009b37144ca404b97a226745ea808b1332141c0468089009a183c2de804b062a372a025c06d00d601bc237804b063a25d46c6890680970224043804b021a042c04d80d494470ab45114deb8d720ac437a4bd1841a1e7c5e84de98d021cc2531c0b906ce0b1c5318bc89bcb1b4c52f4ddf8d721d2c12b86f49bbb140c09587430acd376e0ed82f89bb30d5c3a54d6781a60be2605c4b1097a1bca045c20d0f4a022c4ca4bc9875629a25b1c2b307c9106e20d8718969319f45e74991884611424c6c25907bd25f63cd87648cc322ac5b1408b8f3636d2020c041132a302c045463582560d2a045c041132a0234044808b0c1e1f22045c08b011a021c235846308461984574441d8af62ffa045c41d011a021c312863115d211a2027c57b0e910106389804d008228a44c240418c52189c020804f00de120c6ec804d0e261c34046808900da01ac31a89990d5a022c4c6860f0f561e7c2de8981133a2cdc47a8ae30e921d2c2bd835719a225f4117c12b0ad5022e31a89990d1a18944c886c30c520234045808700da160c5ff88eb08d611a45f38639087e2d244ba8207045d2d2630c86790cad18d63838dd90d1a1cd43128991009a1c3430c808d010e1e9c3d28799130226344ce8bc912ea19e4159846b08d218d421f8767177e0d3c45687d116912f263148625009a1c34045808700da01ac0378313063a081c237897107560b1c1178d670c6e2f226ecc70715d9373e2788ca700f937360e482009b970224043806b1b8d19c638386709b8f042c086809b01e137163b58db5811a0224035806f0a5a14c44c2898d16e617a453f860e9b03033428b4d7988d236c42354d59870234fe16c83449a5b318c4f44d29873e0b3c47188d191a20cba64ac2f705e6055464a4d0385b20bcc658c37d06fe0172655c2db0c520bdc17986450c8e05542528c9584ea01723eac27f0fa90d863a4874d0d6e0d845c442678e0a1c2c1a3834d02b2099c02e4c8786260c540154c8580561192641c6290c9131d6253815900b913e627b84f898c30b646df4c5587061d8a610c7650ed21c3c3888c1f8a36190417c428187921e4202ac76f160a01541408a3c980b112c01c4be189f6372c5c0489192e20034007800b11212f06163830096f311ac6da846696ef26d44e989cb10d22722511c2b114b500160028a2296df0014694442b800a10aa5b2c0051a052d360028b4c95e300145784b0d800a3252583c0051af12b160028d3e80e70014039495d800a2572038c00500e100d6002803480eb001403a4037800a00da01cc005007123ce00288f2954f00146424229800a08a253ac005190525660028b6e919f0014467493b800a2b12459c00511650176002805c926705640a683489257172c3b6492384da0afa0a5c14b0259247e30d87f2923710f428d49178e220bd2489c7250d8a172c62a490f829a04ba42bc2c7190e1c923c2c4b11ab11dde3cd8bc087bb0d9c3a94289954e2a720ddc5cb166d058e3d2872e827315bc5c340b18ba61b7a03ec5cb0ee101560b081630ee10146266848280530acc1b38ca0804f1d2c012cae310b5008e0ce860e80130a2400440198376) (ReplayFast.packedGroup 6 0x25e450f4efb8bb2289277cc56502420034590829b03961c5c38885629def14b45014337866e3bd60c1817b0acb15943878568866f0034590833705361c440e5433780220034590812d053615ac38b81ca84930cdc124807900f60f5a5f0c1490259092612484fb066e01e4008873f17c204b40a4851684930cdc03d80790c5218fc12484c109962b9477a83d687e718341f9860e9deb289430687a3079d3bce4e089e313e21b6c4e94ac7942e270c4f98a1d05661b0c5634ef18212042c0a780d49ddf186c4fe4eed943a271450c8eeb8d8634fa774ce67137d092619b807900f609241eb4ed389d22772124c63f0c520cdc03d807900221cfc2f08ee70ac604b438b80570d061a441248ed29dcf1cfc2f085689b7f0c346df4ee580f601e41ea4e9386263a4a771c31305e53b8651085c314253b7e2e18a0e9dbb18b454843378d1a0cda769c20503953b065108c4d14310cde21d8ed3066e115422e86831dba3b045124edd8b6a135276dc1cb0d220812760c60d0c1e0fcc7604ed98b86284276bc8f917161b1437a4ed58ece1d841bd87b29da7175c5124ed18e421c621a0c2f305f20c4406943378bc20d0434683369d933b24767c9a70a6627ea764c52b1d8f14bc4d543418e860d0423e8e8086831d0c2b483390ecd0cde21d863f0c52178416f874300f60cdc5918691040a072c1a085690ace13346f643378c7e18a42f083c505be1d0c03d839d0cea1ed43be871909ce117434186910872183c102818703960cdc121805d029e068417c8ec71d92287450c89c51d9b0b1c4bc4ec99d92285c4e18ecb858e2b52764c72511be1f4475189eb0a762692763c9a10a6a2752762c60d14493b0e520874913d6160c4f74b238e3e2c8a760c47d1d7f1d0c3468e810f5d3af609281550695392e539830094db32c4725496d943215ec50343b38a0629b21d8c3b10765233e3d4896d119d3a860068ea09d771274251861682e70b640b94a4d89f62f845264eb980ba0d6c3294eb783aa38ca75ac71905b60b7401c4eb38e2a0bda758c6250cd219cc34282009d5f077417d4ead8c4a1a143354ce38222338a741c6251d053aae31286831c9d3aa633e89be9d4f06d4198404b80963a963b2838f0855034628c894901a108ae15c822a9d470d9c1f04ea18016003c44d4a5d846e297274fc8130fb93a7671b83449c930acc6504c0d8cfa2702570c3570a862b8442d42bf846608c413582be913b2b8c665475584d60af2141ce570a2d09660ed82f6836706cc141824f04b117e644e85f883530b7416d889a82e3129c3aa87a7181a101c2018153063601741348349068a06a40b882e10b2a04ba606c4a70eaa09bc02e814d12660d1c1488c0c9b2f0c6420184050576054c02e46dd8dba365a329c0c905e90e262bd854e86b70e241c3805c80130d9c00483df05ca0954105825983ee39240e940078756194c30e800680ab0d9c42e88eb11ee353c1f08a41170e096402a813f06b53a6e2808503111d2c7e1ef8b1f05c925f62d2873912f935de30b8d770c19001e1b382c70ede23dc47a88fd10722fac57187d106020c0c5c38a4104aa0b9c00c81430926001a74cc73d0e313a5e33e8d989d2b075c3234c4d8daa31345734e9383aa0bca748c1db0c913a3e47b88f51a021fcc19586a49d1b16943bb4e898dc61e3a5b4ce8907220e4c5b44e898e2e1c3c17c8e890a1e10ac3b34e8b869605ec0974e898e2e033c17c4e878f2e1a0c3744e8586f20ddc02e4e838d062d9a740c7671cff0e141c1805c9cfb1d943b08385085539ee2388a5a96d31c4c02e842b16d126361798bf505f1097e12f898c9cf30b440f48de698eb090c1a24041808231d2643c041190d099e0208266992b010464a4d038082340a642c041190932ae0208caa800b0104002442b808210aa5b2c04116c92d360208b4c95e301045784b0d80822c32583c041160d0036020800c80170104005400f8082003a553c041154d08a6020822892b301044ac48cf8082233a49dc041127522ce02088b289bb010426e402b808200aa3dbc0410f6d0176020805c99f3097c1b8490f86960d140bd890e99af010439e879d078a1e3c3b48cd7068a0d1c3c8829d09a633e42ac800b025d39de02086e70016003c00680390cd939d6020859d0b320172739c7390e762832738c62d0c56228a737c6270c52228a736c27305f1366e020800f1b3531ce02085e10bc631ca735c041154e1afa734c04103c2361432384a51929399e0f88a0e9ccb1c1c3848e4e9cc738fc3924cb1808232c21cbc159072d39860128dd89cbf1a1c2304d9f8082003c6cf4c9f993e1bca72ec74107960d1414e879699f3060c67c4e5b8e161c5433789551cb30a841004e578082168c2d3805c9cab0104006800b001e21da729c15705e9394618c8e4d0e0e1c2434987370f5627444308e4f808210ec51486430c8e2524253827300b9393618c8b2e843f1c7410f4c6b8e3631aa44ac2e105be22520bcc6e30f2d028e0bc80a29c9704941a54e2d830638b2724c8171021391e231843f17f939161b482b107bd390e0d286149c83364c4118b889c7f235c5718b449c7b0f241e3846e9c770c744784e3991ea290a40dc7491036241a71bc2370d4938d6450881b1bb138ce0fd82309c630ed4717c86511ea1dd2716c5d708dd38ae6ec8e299036)) (q (ReplayFast.packedGroup 6 0x1cec1f987669ecf046c6b7876c87e710ec3488439000a3e12011c02301460fca78cc5bd186d0fce341869108763d6421c863f1e320fcc1ad8f7501e203bc0528f669ef327941da8f049eeb10ec3418691144a3d641f9845f1e0e06947bc4f59943e286c77589c69e331a0c21d86910cea1ebc5128f750b7a3c643628c37158f2b1c4f28f5914393e664f389e10b0627727cbc9e3074a27c2011c0a30876008a76cced9143d3dfe4f48a21168a27da7becb4513e5008e22e8f7d004628927bec7af1efe289215bcf7d11422ed44f04277856e09da7cac5c313c1008e2ed80228147028c3bb8f93887628927c8c73f0ace15ac2f087ac9d0f26b456a899e814703f474380a296c727c45b189c09d0f178c03b80790e7e1eb42b187091d0d028e21d80a2825b0d9c4ed40a38e7e18fc31880fd144a176405187090a061e443cb87a3168e04b42b484cd0d061a446e58d9f1caa37ec6d08e04825b04b40a3845d0c1d028e51285d90e7e18fc33a86830ace2f8422f845d0d223dd430787a3028e069c0518c5b02123bb419082f9069e2b1c71fc7250a5a277471f89ea9f1f3c944dd4b478e2e2d1c7894efb8bc23bea53dcbeb1099026e53d8724806b026c01a4f8d873e27aa7c5c583141d3e2659889d09f0f13343d64f8590ee3e0e2968f5c9f030eac4ed4f7f8bb63dd2199c35d06653df64fb8bb513dd38861638e209ef7183c5124f79861a042a7bbc3b513cd3dd622e860c9e8317842f18f409e8b002c0964f3b93ce27d41cf8f449c3338644e840fd8d1a10c407e4f2785360a5413b40fd887603f277ec9d9058e3bf251dc3d50583060c79d424985b23c9a07ec2490cea1a0c34880fd058216542b7839d1e0a28ec7764f658efa28727abc17f16dd0b061ce82c11e0b287c4e18f05142d0b0639288dd11aa22ac55d8f1b0a6e3d9207ec2490d221a0c22e845508be18fc3188f570cea0f2c1e282c1079a1d0c251856f144a17642cb859500ba03f4281855b01e23dd41908ef1034e18543c08eed09aa1df47848ec49eeb32c413b8f738486378a07ec3c501fa3bb47b8ca3b0efb270c50b89f313aa1ab4361802881fb0f1416c8cb11a061c6417c83250efa03f430a4b7796ee275a4acc7a712b13dbe4ec8f6d970a26ca7b5c0b313d13da62cb805c9df701cc77d4f659eca280a1f3c3e706b6034c7b3c30d05e53d9655089fc9ec7055c0ac82f89eaf10ec7ab4f6181be268a7afc2a30f193d5e31f8631049219d434186911ead0fb61f583ed0c293d764ee8a030dca27327abcae51eae16545124f5b8e7e1e744ac4f5795ca15bc1ce8f569eb30d5c4f94e438f46390a7abceed1eab26247a9c8eb17fd3d461678ad49e9f1e8c30a8f4d834a3c1e7a58f0713fd3d2e29a852d134d3d2620c856c9e8f0d741ab89ca9e8b279c50c8a1d0fce27124c4cbeb161e1c944f289c31312285a7a1c9e713ea286443489c49e8331cc79fc00f001a002c4a04f3d8a62284a79dc07902f61eb42b64f39940214b450e4f2799620be277dc00b1dfe366a1e7c76707060e1421c805c849310ec3468248866f226c43c8f05111d0926124863f079e3bec19b8f271e6210c46f14f278e860ecc7938f358e860ecc20c85629df71d0c03d829b052a3c4c3d6822f0ad601cc19c812508663bea798c00b099608be3a18503045d3cbe00c8008879f10ec1e74f2b93ca287448889d497ef0b745fb43cf8d1a0f3a788ca1918c62712629c9e91406271c4ec8a1b05923c521f9c3d1058e1b941ebced313c62b544db43d1939227344da8f1713a50f3e1e883cf073a19d41f985bd07ae1a0c3488f2b18a63cd21ebc249079e0f441f9833707ae01ec3d68f130c7e117421c835b0bce3c4417982fb0e222f842b54d2d93c634b44db4f2b93d20b3c77e4eff944a175c007800b1d8b14b400b48f38dd623ca43bc9e50f13287c77f89c287e7289422e83f28983279c51089c501ba275a1e8c3cf049210ec1e3873f066e18c443b83d10e361e243be85630f5a13047624f1b941e3c944df487789ce14042818f1d10ee005c1678f1b0d021a3c6fd8ad51b3d3c6e2968d9a87a31cfc19b8f2b0bc23c6a1e7c3cf07a13bee13b805c879f0cdc31882490e7e3bec21a84fb149a3cbc3c48719015201cc1e74f2f8e7e3cba77dc68d1df63cc25f1c2c917c53cde21880729e6b27fc4f28a1713aa0b242748ca78c36329c5504f199e32280a555caab12313cce55089f09e63092439f8f2f0a02140c7898071079d3cbe2b3856302f61eb4796c07b079d3cae38c85670ac602a420cc7ad083201d2794c9d7143226c436a8b3917da1dd219bc079066d0fc6344871d07e13c9e2808de39bc6005a792c1f114ad3c8e5f58b969e43178478fc5631e3b140428180749e37003c00585d9002e14ac6b84f198a5a287a788c3ed1e212f8604e8be09e2f0b3c78ac4e915a93c4e280850300e53c461f586169e1f14b450042498876092219bc18302f63c3a124c249066e18a431f8f0d001a04a40c18f0f8f5a1592786c2df053e3c2e12281ca9e130f2c1e6800c9e0f14bc4d74f0595422fa46314f03944a3c063d7860c866f18c412486750c7e1a0c348868d0f5a0cda77cc7710ede1b2c76f4337873a0cdc77c85bd03060034590829b03960b1416d8efb1dfa1dc447b8b0f0e4a270c4f28eff81ba275277ec9c71436) (q (ReplayFast.packedGroup 6 0x1b1433a877d055e18643898715104a04ac6b1834d068e16f411b834f166e23dc5878725173e2872412c8251cdd358e09583b31b5e0d1c2b68e751ed2056424c85ba904b18a43138619111e2bd443c42af8cea1df422e82af02521924470856105be0d323bec6c5024e3f5a157cfd90cea11743be81e505be06c447086c5064e0d141a78fdf1326285c4e18a1d16861ab430d88eb11ca32845cf8be715760abc155823f0aa62cdc3b788251ac53f7e1a78fde9fc313ec73a85149fbf3bb433a8eea8efb238436285b500b609ac13881d91fb628743be8fd712ba0d140958717114611247eec203054a003a7edc127068a1c5c17082030e4a0a9446e88ab0892367c6318dfa8893112403a4fd988ba19227ebc39d1e093f567b48a248ac323842b081e49d730c3475c4fd38016366a499c9330b753da62c98f689fa3164428a4fcf85b213ec008812b0766031c7b8859903c609227e6cdaf1ce9120624080749f9712040074fc982560d1a70dc05b1c352a8639288d5161e2aec5504f718ada12646588f49981e0d2c14d82469e6739bc38c86490a02076c4514aa19e661dbc6bd8aa1131e257c49680551431331e50c89c5143a3b344eb4a65942e270c4f989d51b1a2a82318c2710735158613883488aa72efc50b44d5983a1d2222ec683004503f64f9836713a9008e07e8431004509de1da8db881fb1a3407e8561198e22cc22a87430aa610642af827688ab1d0c38b855d1b5d09de13b8431198e1d0c21d855301fa15b409584550e160b7c3cb807500e61ba222ac45d08aa158445983830e8618c42a984a301fa29941a284d504823f22663c2770876154c2b084a301fa19d422e84310d22331c2b78f49144a3a143a1859700ba37d43d18e43068a0c8c13184029e933dc479c42778d1a09da78ac9fb1e2a26fa31fc9d91a923ea22adccb105b2316a13bc7430c7e10ec2a98561094603f47a488b30b4216541c18b070f6609dc22a845d0b6a156c7e4c4310e8623347e44f498e86154c2b084a301fa3f2c02e812502b20d1c38b82df05c23d227e5c7430aa6158407e845508ba16d47e5855b89aa156c2af84189f9703f42b08431198e1a4402b843b0e8618fc2a984a30ade19d44668f391ee209dc7e4cfc902523d040384fc99b3600347624fbd83e226ea7c1c26d05493bee12482d904ca3ef220cc56d1e8236bc17084189763286c4e389f713d23c944218f7492bb3a141a445538d1a10c42b080fd0046128c2ac82670aae154c2de867512ba3e0c34182e105be2ec40388efa92bb15642ab8e750b223d046d782e112b93d0616f8243069925760398f4112b93f1e2eb85db001d3f1616c871884ef3a1413b805c9d131c7c7444fc39736269a7e0c35d13a93efe39288d5157630dc7dc87709f7b32c41a24277848209da2b0c4310ac13eee1d589f29f731b547404fb78e361e427c1c6310e31158634685609763228c7c1888e8ac3008c3a185610c622ec416f87190d061c8401187430ac22ec43418fb70ac617647c94fb79f22049431882df0c7e125c3d6805d00f6090c76d4bb18046158479a8bb1045e228c341888f0b7a19d47db8f839f06226a7dbc56100463cd47c885e3025610ec77d4fb582520d3276bced7166d3ece16f862d1e1607fc0064fb18486072a7d7c70b05be3dca7d6c31b1d91158634685609f533b2c4e34b9f8d5a2e7c5a14f87858e38027b9c07300ea01c44794bc791ae23745718d0117162f1a75fc85314b534be69787949d030eac4f845618d0615825e3cb4317fe1ab40a286f50d4a1a9c12b8621178d378e68086a498eb0d9c5a14a878e2e1c4c7d4456189f6008c3a184391d0228942818de308721a4438b8cc700461d0c07e86751ee631d42eb85db0ac22a1c0064c7588ba1c5c011874301fa183c3068ebf07f6068c63a4f738e2e1c243a185d90f221e5c3d18f870ad2049402e8243068a0d3c79c877d1dd71c9459f88d6998f008c3a180fd05b23dcc77584a30a2639d46588cc704913eae21e824898eb31d402e4f7380460b643a180fd1dd6128c658863f0d1a0d1460782f902563dcc3384fa9801a07e47854fa78ac20d327d2c1290bb615927d1c52d13f93bae3468eea9f433c4c1234eeb8d063baa785cf0b0019359e16c8375167a359a775c02301fa3e84117863f05b21d0c3488439196209241a28c0f0ce2090c45188791dd6223a7d0c2d90e86125c658863f068a303c124812b0ce2090c20c496180f6258223ac71108e9368e6d18a209f3f2a645ff4f9d8dca274c4da81f10d962fbe1da8bef14853e2e5f683089b4727a46d18a1a9c53284c6f9c5331361008e346802298df27f47c58a1898b70be4179831501a511d638b856b08ea316a1f9c71b0e7e1e7c6f94023804631bc1f949899eea26ea1f9c68307e5117e714882087e70fcc22f8a17143e1b2c4f286750d220ed4521898911ed117e1f9845f0045311636588a088bf128c2b7863f0cea117c21d869118893e0e3658c36988b3c3c7c18f9b188a3e141ad8f9d1e96030c18682f305b628940d280711b8d3e761ad82fb061a3c1a7cdc52d13b93e1629689ea87e70fcc7c94f7583e231ea7a7c74d1e8e27245c389da9c7f3d1c09689c8958f0b7445143f3804619d422e869107e616442ec8f4f158d0fce2c885d91e1e3d3c71f40a3983a1d32011c0a30046) (ReplayFast.packedGroup 6 0x1df602b877c9e031c2c17a4eff8792178c3c94efd93b61f9c4dc4ed793de20844f04ed582be0652768c8f71d9b2fac5e44ec589d2347229bc537139934766678d1c995b195c65686f29d871ea45e24ebd88fa11fc2284e9b8586118a115c1f9045537863658de1146d3a3e1d58054988b27d462289e69c930d0475e82f89c83164c271860c9c6f0b7c7d84d578306355a6cfc29b068d2f2e16488c88ad3158c5e585689b3709041a2406f80de235a6b8c00f1ae1359e17d82071ac700440694d3f89f6145268ac9e10592274267dc37d03ba0b641794cf1862e06942054cc793c620844f84a6d85b229b402e4c57800a1d923e3cdaf0f8d30ae1708d629817002c6cf4ad7800a1d9a53fc8df0fa2235c571836b14fe1d32086c36f0219299627d8fd08aa71d0c2a9408f8d223d6404787430cea299456b4b3f91ea3a3c59f4a65811e1a4433a874314c92efe36a89e2811f023c3488f58957f277445089ea811f023c33a8abf15af1a447bc4abf811e2afa157c0790bb61092047c691055e023c21583850b42049436286bb0d5619d456b8bbe978f199c47c4bbf942e186c4e18f051e4a0e7441288a712ba340471b4ad78e4a235455d86c5186e2fec2de839d19e22b5a157c691055e3d625c7c58b0b122e225abc3571c910abe3488b570cea0abc7bc4b7f944a28cc49b4b57855e2afe33a869114c92a8606482fa94e3187432b4a658d8a296c67d8724946713ec51944bb981612ec4608be7177d296e4f18d3f136d21ce58d8ae3166229c454e486f9d3630ac447477d89f6033c7f4463d86ba0b2419741ef83de3452317c18d14b517be27d85911b01008e31d802287cf1dc47dc876c855f0abc047863d0c7618bc33a869107ce1df44128f0487cf0b641f386bf00b2126c253822f0bde359a1f3c37505b2016c02b826906ee12241ce83e707860f0427d82051f620cdc224800e8efb0b643be86bf094e12842f78f590d8a3c64781477d85b20df41348345073a315c7ac45ef89f63b42157c08f0c7618bc33a82af0d2217ba1bbc3770c6b09a41a245ef8b6a1aac7ac877d0d8a17bc35f84870936129c7f086350ac616f459b88f717ce2c3c3928a171e4a270a31aceed0a7e139c38b8635142e270c76589d48c6b1b143928c3711ae21cc5718d010e960d3c0a28b530ba60d1411b863512ee2f1a31ac36d0d4e1a9420a861b08f6263c43745ef80b60ddc137826909120d144ae871705be04a422482031fb60a947e942af811e18ec31786910d560c9c33a82af0d8a18d435f84a709423f847b28c370b7a3c043928c3711ae2b8c7708d9917fe3b0c2f789d08c6b09bc13482750c690abe50f8a21138e0abc39246358b6a3d6431a877d0d8a20941a4834502520b7c7ed487391ae237457188ab0e923c42412cfbb143d1f1e73a8b808c6b3bf46638aa114c90ece1e683cb00160eca2b0c483045d12a6092839a87670e741e583cd076512062408f20876737ec6cd8d9f1d9a11ba135c00d048d049e1c188b2811f1a447ac808f0cea09ac38a81271cde1a440958a17095216541f783b289533b544598fd71b5d0ece4ea85611385049e348826b011e19d41d98ed511660e0c36281270e2a3f2441243b38d8a16543b087a9076616f47df43b387662092135c6910952285c047845d0c9210442da867511c218d476a88b304e2076458384890f6609ac4514635938610444ea85618b2a1d843d4855f13e512a6348808f08ba192420886c50b6a19d4470856103b2070445987611daa1d9c3d4838504f6017439284e311aa12a455d847d16fe154a2b0c6490822238436285b503ca09c43b38b07091216543d98fe504d723840f2827109121404224826b07860f04007455f83e2318c16388431bcd154e16f834d054a04a4006448985c218d2208c3ef03c622ca135c1e504d623842b081291fb906e66588346811f19d40478a1f144206e4313862911362d5c50d861b0d5a2b8c6808bff157e15bc236822e83730c9c50f81b913b2117432481e11eb10abe50d86c30c361ab449c899b11ae23745718d01171622ac5ff8b43157e1a945308659028a122c72041b994361b0c30d86ad1272266c33a81b915c634045ff8b4310a62afc352814509161f844138d930cc2295a0dcc67516ad023e33a853f0d8a0abc2af86190f8e16f459b88f711ea23e45f38d0117162e3c4988963142e28747378553189a1ab404786a30d4a1bcc2568489082211ec0dc8872971f16f43628b8e8f8f1c4c16c86c50f8e287473786ad1ac60ecc1ce856f103b20743b747c785b21b1433a86910e261c9446a8abb0ede0e746b188248abf0abc362832708ba19d429f864903c2157c2de8b3711ee23d447c8be71a022e2c7628a17138628742a981eb0d5a186c76b86a30d4a1bcc12684ad091210443e34ec588ba19240ed8ec50a0213ec2818f1300e23bfa762c2d91da1157e157845d0c92076c0f182d90cea3b1450e86ad0abe1c242818f328abf28747f388a31fbe3f9c45182d90ade3dc42af8749084e23ac21f8be70aa53b160ed81e31faa140427d85031d893f567f38fd49fd339d428d4fe785b204ac7b883b29fab3f542b38563024a017423f8495007200cc2314fe590f234fc4474fd59cea3f52157c691055d3f667ec86a29fc714047efc5670ac6049423f805c9fb315bc2368562855f)))) (q (q (ReplayFast.packedGroup 6 0x2854356861b1c3d0f5e15b80230e361e84398828d1c420f4470c835d07ad386618d8e1909d23f7e2978e869c333ccc6278b429c1727f46ddc52b141d2d664f08ed313d22b062e18aa4856f008c15b8b5913ce28644fa8dbb1ffe28847eb88a111ee2fac5de8f751362271418a85438a862b026ddcb59056e27d44f389d706a20b2450084e91432259c7ff839f1b76288462280dd11ee23f441c87f30fa231b412a866496b30adc7ff8b5913c6277476989e91a77276c1d586cb0ede23d457189751a0223dc5f3894b12f624645ff85890d5a2d0c649861b0d4a0da416982d10fc22e2441387b91b26110c32f4b59856e3ffc5ac89f113d627dc6b784e9198f0b3c5514b59856e3ffc5ac45438e0e150a5acca8916b22a2464c86c5114223dc48fc2cf123d32667bf82cf1c3130e618a873696b3352435686c31c692a8e2688a429513286c3628ffa94f727f45018cdd1ff51de618e8736856f330c15b8c6f13e2331c47787d111d62fac7ef871b13c61de45de882b13591de64f889e30ef22a5c18e8c388a871c2c73444d1992623d21cbce19170d0ade01184d1056e150c78b802309a20adc2a18ec9062a1cd438387090e161c147348397021e14ac4f78a15137e0d5c64c8a7b1ee90e5e1cb85668a8727744fd89eb14060e9459288f717d6150c18a89898e6a1c1c3858e691311150e2a189dc856f134415b89e11f3227a47a785c31512239215bc4d1004602cc5ac831d0e6a1c243828d3b1c423d1c15b874b1e9e160c27489ef142a0e7c30d87f315450ade47588e515760adc6a4891e9a7727ec7f2856f1a752d666d58e0b0a5634547a3892912b6262c4f789d116b22852705c9ab134a26cc2c18fe09b5727ec4f58a03139a269c1d28dab1a562c92415c315152d134665a873f0e36008c77f8a971c161344643882b063a40262958da0a00f1ab470f4e0b8e7e382c3898b7d0586131c80244d188d211ac6d884d1200b296c3cb4fd18c4e190a415cf471056139c7108b431c33247c475482b9e8e1cfc41590051c422d0c7e888eb10b620e45c28e18a00b0e7c4d2482b905638847a38331021e4012415c84d10562fac4778f4f0b0627bc5de89aaa00b38842b3856f1e9e23ac801c4e9123d3bfe77f89810a873e344fd89eb134e150c800cb1317793ffe0118ff69ffb1eac6934ffb8d5a38d27fccbeb17793fde38d879f0e5d394e38d872e96b30e947f7449984a62d6419840f593ea284c4f3835101ea26c418e8f4281eb0e7c07a43978ada386c24c83971ca616ea7fac52f13491de64f189fd141e27c44e987791359336e1678cdb1ee93fce6af88f68dbf0b2436f4ce599ca1db27f8c7f300a93fbe05c8d079a0e01527efcc6f1fbd3fb6274811b199e23d269dc567021e160c50189eb1f1a0b3c5a583571a753fae5c289aa9fd302740a480d28ef30b243bc4fe59402280c4f58fe18b86117a7efc9e31432286c76f845f13e10146009850300a215b27eec73b160e0ca40024fdb8166278a011c68d0045234e4698bc09fb32dbc0058ef09faf1b2c5104fb19f6226c27c7cdb314052f0e038807500e62f0a7bcc30f18d53d6e01c80751d3536864df8da113dd3d5677f89dc94eb0b6c53a4c9f993e1d227a6c8f71e5b2f9c5c84f178a56278277fc9bb1b4227aa77ecc01176d3bce0e08036856f1b5415b4eed876a27725cdcd7b13b115a603c80590b2611f42b443298d76167c3b0408f9baa3bfa011c6910652023c01186751386285c4f28b9b1386285c77689e4973707c479282cf114e22b45718c5f1e5628cc5cd89ae9ddb3c5c4ff408f8d220ca44e1808f1eb627cc4f28675142e3de44218f249b77039405a8dba9dd70f1c1e48fd29c3f160c70f4ea7859e0d5c6ec839f1d4d28ae35e81d90c910ca60478a2b09f60ca40a58a2498730e7c7794a2b8652023c61c814b145530e604783291872052e39f879b0b2a0f6c6ea8eed0e12140c5e2879102963bac7034eed8b2a1e6c5864eeb899a159260dc1470355296e03c8f2c90e714b44e643eb888a2ff21edc5950f3637b458643298d223bb460d808f0d220fac7c78b7306521e8c46b8ae3184a3d34308432994b61b0433a8eeb09ce1c9446b88dd10e62b8c5c58c1716860f6c1948e0113e10fae7c78691011e1cfc33a8a5b07d61c246f687970f460e74392887391ae2b8c3568dd91dfa27c21f5c08f1f1e1a44439873f0cea3f5c3d187930f1a3bfc1ce83eb0ade3d521f5c5670c222f841f483eb1e013f5e04786911dd7296c39f86750e4a235c5718d0117fe15bc2b1846d0d5a376455c89f090e719d452d8b7300463bac383872511ae21cc1e84eeb8e7e1e343d18f471dd53f56404819485031e8c1404fd19a022b8c5ff856f18de158c3568fd09f1f3e3c3488eec9fa311b455c4f8f8cea3f44348872511ae237457188ab17fe3c6c63785831f1d296e52d86c313c53f4633a872511ae2b8c27d8c2514512ae630d8ab89f9b3f643a44fc9828e15a27e1c60b1b8d3efe0ba817f02153eee7108c929f730aec2004fb18a5e28027bccf75142d3dc639f83cd00e230ae2818c2a9ecb11f402e4f59893215b27a2c9dd1f7a31c2799c9fd1f7a3f0a72ac46f06ba3952293c8d51492237445588d703e20b3c2934f218ab23f325e1cf45001e2f0a78ccfcb09053c162ec85970346184a781cf470e95) (ReplayFast.packedGroup 6 0x333c47a898f125a257c5988d1d0e9a0434429877109261b446754985823627c224cc4bd01ea17642de84991da62612577c8f715830b1c3f9498593d20b8c4b2c6cb0eda1f664b288f68e072b8c63a4499897a03d42ec85bd093225643d2873b0b2a1d843b28275069e0b8c1ca815102aa1f642748702925f261439747038fb20b24464870310ca20d462f88f5158224bc5774b17863e1cda577c9f71eea271a560c2c91c763db4497c2770d961dd23ecc9eb14060e94365877511ee23f45f587d10fee26ec71d8fda89330b2425e80f50bb216f41718499125e1f6451084e910ca23d47eb8f770ee91f6617185d90b7a1264497868d0f563ff43ec835d05920b8c3728d4915de3dba497cf5d0d1e3ff458b44998bd614fc4978498930b1cac39b492f89d20b241718da1119223943568f0289330b244f589831242280c500835108be0e94715811b092623d4571884b093103d607a861b1c1503d670584bd01ea24bc560892f1d920b8c0bb80b2925f261476448db8a5e2242450c00b001e3b1207accb5097a236c07a88a082ef00fc34984c50bce06040bb88469143361c365892e81eb12f446d88a11d921c6c07a89f514f71e6457640f586a21c6c17180f50f32239c4348ca881eb03d45978f4291b716f417189eb11b6280c1d28f671b5623dc47e87d11681236e4508a0114f61e6446d4ec5801a005a46dc9eb11ce236c4dd4ac193d20b8c7108ac09b4327d47f68a2094f70b8c7c68ffa91431d147ad874505c636843d880b314f6239c4504a7b94f627aa6d0c71b1dfe22842748ec5152e0c746d04eff8e363bfa7f5c4a105853d6e76989db1f320b1c1cb48a189d20b8c7a382c911923b1441a8fea897b0adc50b861b097a3d6c450873b119d228615b89e5059227fc27488c911ca22827f1c2bb03be37f2450c2e31e5512f615b8a170c363d6c25e82b713e6279416489ff09d2279450b86c302961fcc50f88f711413f860cd8610897b0adc50b861b1fc112c625e84b10df137c65c48df10f713f8615b89f3056e27fc4f28a1d059213a47d7c8c911ca31d27adc2b714493d3e3658d1c9e930d9c7f74b3f8d5a2cfa6e1c61f1b850d861af83608f830b1c3e04f0b85c23c2a0b8c17104492d963418b649e8b1d0c7f14f258e8630aa5bdc6791e490e26275838889df0b3427748cf8f52233c5bd893a9c970c0c07380e51c950a3e042828e9c4f0c3c71345278cf6149a003c02f000d3c860198f5a88331d0c20c4f0b8e2a3eba3afc2d91e9105c63af817099ef0b6467b40dd85c603722abc5571e41112678e84489df7016c77d4e5b85be3c2a6e2c0151cb5335e38f8dc48d2b0dec66b44ef89de1a52782c7a31e090a062ef828094db1d0c53644818e7e1202199c2c906653cc67988ddc9d270b6c74949958c4a2652735c4a71cd505e638f817884ef0c9c13b4a2b8c5228aa1edc5d907b50ca639d832889131d0c24449598e7625625a3c713168d096616d825887df1cf41f7489585b22252020c27500813b1616485831ba230b26fec3171bf9331e040808307c92e4e3668a3c8db31b640fa8b26956b3d3c47589659c421fca497c2c91fe627bc2e18ec4856f0adc49787a51c16008c15b8fe1125e1e9c3d2901112ca2e4c3628315156a2a5c383870b1cd2331c4f089b70b8607c48064cc7948623d468083150e762a5c38387090ac611b455c86ab193a2b5a4c4cbeb062a26244f54b9397620c545c94bb194362ec433c89c69727331c0d44965856e24bc3d28fe11c4234e45608fe1125e0adc3d387a51a721b1413b8a4311ee23d441c8beb10962e4c4f889d306a203745e08bf9036625925c9c92f056e1e9c3d290111fc234e413b86c5148623dc47e87d11c42400c5a0cbeb1c4227ac4e68f4517522e4c06c8b40a02714ac4f74cff8eb633fc0024fdb93d62ef44d34ac193c627847698ac0956b0adc497802311661d743ac8fdb20220c540f18ab50c893fce7f988a09fb70adc459892f0eb21e943d38fe1004640448098f6b01663f6c4ed89c9136e157e33c855ea0270c740ef8cc70c89404615b892f201f1e94764500d8cf23132497c2b7125e2c343848aec925f0adc39d80230b3e1684215892f1699402e4e88fff8a6626827fdc9fb13d627344d38da916262ce27f2c2e7179620d27f0c2b700461c6c770c7990e5d394e5f68d2081eb280407a89d698a732ac0f0823504620ae410343d79eea271215bc023056e0f5c187810318a5386624d864298a7314c6614cdd8cf226fa629c023056e0f5c3988c531e2d331e3838a9698a7008c15b83d70e6236ec01182b707ae1cc462984e90ff71b2c6634731861e1cc450189fd0d9627ec2e1876d11ea34045718953130624844ee87fb1dde1ab4352823d167e2eae27a8baa9957076c65543098caa0c22629c023056e0f5c1878731143627a450182cf1c3106a60f08e690c8e10c40d44b598946190a398c71b0f421cc21ebc2b716b20f5a625c52f13612c5e4fe8a03139a3bb44d386cb162e2ce25acc0231ffa2d64625802318a6008c3d58e210fb23e72629c7ab0fb2314a625c0230f56394a5acc9dd154714bc4d143d79c420adc1eb8a19140213a45518a211dc22a92551c71b0f420a3456a89c487af0f5c7108aa316b2278a551ce0b154627ec50189cd19ba312c5da4aa389d238643628aa29c33)) (q (ReplayFast.packedGroup 6 0x3ca2774cddd048a09047a2807294c7372c70288a11d422244531846e93131d0c3d289890ec93b8e139864309360172769cfa913b1156e0f1855a84e7191c139864296071b14581449582521d0c24a8fa49ccf0b1c3e744958c1e125415741278f4a16545e281271cfe12843064e2b878a1e4270fc4a70d7d3836103823282e31e9c0b843d793ce0f5c4fa4bd58c522f526cfcd9f069536ee2c189f498df11a4233849d0585317e1818d211f01317634783130235232e5cb89cc913715b4706856681af055406b489585c20b7c44a88791136232c2af888e92b322945bd45a18b4222cc2158d0e917730241f348ad84ea0e6a3e7c8670e9911fe1638e1e877b0f143d0817182e22a2a118c5391365023611883bd061e31ac11883bd0e460234272847f1c5627f223fc23112b21c8c04683bd09ca1f3c0ed81e306ea1d0c3af812b198638ec637852b1252256c4c58a15150a26fc45d86ad1cce19e478a840d0c4e140423f8433189a0b4c16887bf084e175425d8795087e0eec62e43bd84620ef438d87a1051a36ec4fe89cd13760b1c5bd8c85115a317c7994dbb9b7608c41de87a10e360a3476989d1058e3c52769c23112b20ef438d87a11da60a3430d85830d5a2ffc70f88eb058e2f9c5bd89b49da713a41468ebf93ae3b2c4e243bd84622564391808d18de0ef40758e2b93f626ec50186790b863ef46264c6f941e286c50c8c6f1df90ef611889590a562744494895b1316285450986ad0c3613a41638ca7154a1fcc70e83bd0776174c47585890b163afa660c2c71549321618d8a969593078477149018e8633023c1c2d30f7d17de7158a1a89970c4c34982be8823178c7b8423192023b4c774868d0c52189c3898723011a17dc20882310f062b2418a82ed00b6386c1178ddd0996120a564c6290c4e1c4c391808d05b21d0c75982f31a06030c1be8fe708722ba432584a119091e0e095871b05b21d0c771831315920df47f385e10bc61e0c005834d05220a6411642318c52189c01980371c4e0c4c1184ee99da618a43898723011a17dc480841103c23ba4713c6290c4e231443c88cb1c4e223a774c1e30e361c8c04682d90e8604ac7f3875f0bc60bc4056882b01dd3b4e391808d0bee2404208871b05b21d0c55a87190a0621bc0ed868d1d892bee02c8afa9d8b191432384a50ab62bee02b86be90df140c28088c510f221bc71388ca85db0b643a18fe702562bec3af82ed015938ee658874300ba04943af49018e4602342fb8411120138ae4fb8a21138e389e3568dab8d86368633c8b7b114a2f3a480c9011d9133965bd899e92031ec44804b9b862a29b255ac68f062639a2536c2d91962340c17a81e301920172208c2d90e863f741c08ab514da1d642cf85a11166104462d8d030a0604ac244872d1082090451dca3b0c9529b61c0874307de10ac35d86bd024a29b44208cf7048a0f540c1807908492596324845d0c8917de5cd8dbb12c90bfe2b783df07c60d3c2fb82ff0ecd2e6e5cd8ce515092e6e4b28723011a2e6c47588f71b4227bc6d58e1513e936ae4f78ab5176e27da6d0cb9b11ee23ac67289d10e4602345818a15156a31d45094d3b9b5e091a675c3a7055a0f8a5cdcb9b12c929c62218a7099d303940444b9b995e2e6c4b24ce58a562592667c1250699001e16380070a8533062f183cd0f2132ee4d58c99858e2e125cdc4e9158f186c56049658e4602344b288eb11ee27ac4fd89cd176e280c55a8c75140125964fe86c30e4602344fe89eb12ca27ec5018bb711ea2fac50189cd1dde0b1c1d588650a3e0c0a4b2c9cd0e362b1c33c896513752b1e55a8cbb13d62804563802913752b1e38d8964956b1e645838989865239fa4b2c9811d911f6615686f4824f1d0c3b081270ec51cc64738ec88a870b1c1d58ff0897b22842958d7087a30adc3d583f907a10ade15b85d9097a278c4e48ed313ba27a42a18d3b13cd12f615b85d90e62150c25e89f1151228622a1c7a51fb912f630d82b70b7a1f647b388f717d612f45008fdb1eaa0c5434785428fb30adc2ec8d4919311cc64e9861b13960adc2ec89d9074a273427485bd17361f643ba44bd89d233a20bbc1e10d22191c6558e6908622b1a08dc1e11956046a046c08d1449046e11a82310526081a046ce0b011a126430d811b141e27f44f1895914320b3c803411b823632d44ac8cc31ef20adc2de817709d234e43658ce482ef1a34398411b856e16f44e684e9023625944ec411b939a389c635408d9c16186c7058cb50932046c04682b70b7a05dc25e8a1513de3ba41678bf0930b2dec4dc417789320adc08d808d02ee3b2225ec52b0235023638d84bd0f3214ac4e882cf011a3c5225ec71b198240242748ad313a2160c55a411b856e16f424c89eb139a12f4501811b11ee1a345f589891fb512f677f8a010f323f7224cc4bd01ea27fc50b89e50932186c50b85d9143e13a42de8f4e8933289407ac4bd01ea12644c2861b13c526162ec89850c36286c3d583f90dc932a6346892e930b1bfc2ec85bd130a1e945e2834f0c3627f450d8f670dca23dc41c8b851683239c4d649858bb216f430d8a1b13e228647cb8e2b0ee223d4425869b0c79001e0038de6893312f407a85d90b7a12644fe89e3143613a466788f5130a2d044ac8a18968327f427489e306ba286c16488c911ca) (q (ReplayFast.packedGroup 6 0x3b607681af030912a601b80390cdd0fb616f8edc85371d0c06b829b02e2154c1f6855b095115762268e5e8ab701ec70d871d0d020f4c70f86450c86070425182471265154e31280d689530fb406b84a90d0e0b7c06b87430e3a0bf4375829d069a157476e44a981ae0a6c0b88f250e3a3dcc343871d08960fc224bc2d9152110363d388c287db0a6c3a180d70e3a37741f68497081a3dcc3a1840d1bba035c38e868107a63bcc0e4864708723a1224bc0d7092e140438e8ddd1ee60a6c23287170e861a0415282fd190a1b04375829d068a0d3c69c84a913f628046148bb48953312c5a188eb11ca20e455d8b370b8632ec65744979bba1d0c06b871d0ac6125c7858edd1ee5125e38e841f0d020fc2232c7a7151510fe3d8872e881b01ec03c85011f96158a1f8c66f0cd20a8437543ed81ae18b431587130e8637742b18f350072382472f43d1889637121e7c6eb07e10cde3628a1485fb1d0c33581ff038e3ed473b42ed8e8637742b18f35007200cc7048464857f19bc5628668854b1a04312871d1d8a076c7b9429b85361ec45f280d68537035c34086250e861c7414d807900f60f4c15b844d1d06131c17682a51cbe377421c82bf1cfe0722176c6250b4207ec78f42b7899a132433442a58e86167c73f8dcc8537035c34086250e3a0a6c459827308aa10c47858e9885371d0c13d812508560f3c321427b8aca109424b8e1881af035c046826d8e361e7c576426b862a2a52117c4c908c1081601f831d1de103d616f87430aa60d141a6826d0951035e046872301ae03d415b83d1032f1eac10240d7811a035c3d58197040b0c3c4404197811a035c0cb83c107860e743d583f9110208142eb8e2d1d42302c6fd82c70ad508161e083c3073a0fb4270800f001a002c6058dfb0cf20cda101c7431665065e04680d70f560fe43a1868d1ffa1cbc015870b032e175c2ed8d7909c618047428407068a0a44131826a832f1eac346872f0e161c1c1fc87431c823a141338345024a238402e837715c9035e06b8203032e02344c4827b15f6081465886bf0ab609a42444205811a035c0cb820304f61aac4c485f703f21a341ce8743090e164c271843909362254230822f07aa10fc102807b0e1211442b1840d0b7a0a6a13dc9890d1a0b643a1827b0e0e1c4c3148e2710562a5c09582ed06fa078c6cf8a3a85372fec47b88f517d622245f38ae319a61d240a286091a3e203c294865f05fa324a101c19701ae1d0c046868d131216d40fc829b0e0e09ec15284e3087211ac01582030bed0a9616c8cb10c6a1afa13dc6450c86076c0f184391c75080e14d87090e0e1a343a1808d17360c5402c805b090e164c2718439195609ec771864308c2080c2b186ab087e2ba42de840d1f8e0a9411b86c50eda23d4571874b0e92051468088f711122fac3018609925a257c4c789fd13e2270427483691cf214a469187dc8c07186c35245ff8cf22f3a14dc68d05b21d0c4158a97040a0044281812b1b5e0bb2102c08d13120b643a18e270e3221bc0ed8ec483f3286451089f5138a2c0c5f48b7a832f035c16c8ad30e0e2ad206bc197073a0234346898901ae03bc0fc877917f615bc47a889515c60f5403d829b0d5a1d2c1a784891c4e180c00a8f0d08a218240ec812500ba138c21c846083f3286c4fb89d9138e0d9c15981f111a503be50c8a2113ae27147eb82c703e22e8206bc08d13121a340cb839d040a3ec43e087790ade22541ea80ef053617fc0fc82e10256122406b80ac912b176c0ba84948f83280c4fb89d913660d9c3e0477998022fea304c7431b3e122416f80728bff01dc03d8f1303ae2a1a102c03f063a3efc1ea807b040908d6361867900510816349803f0ef20c747e18d78832f02343468989046a18240158b17032e01ec6bc86050bfe377449141978c1208d404689890d1a08140cb889514c5182611a808d13121a343a1860900ee03bc0fc850305c204ac05680d71b3d07e60fc88ad8c4e18a403941f980ee01ec456807303f2075c72d48ad8bd614fc218864304e61aac7b48f450d7e16f42438f8f07ce3bfc47a8ae30e961d240a288ad1242260c4f583690b1922b67fa8a411c491826046823513121a343a1819714c6175c792860b057e18240eb8afb067a191c0e484391c6e0172305c6270c5201d2304cc77057d0cf657d88ac857f11242188074832f262434687430bb604a479280ed030a065c6db872f0c12182c1578fa508723af42304235811a26243468743046a0afc03d892300260b840958d9f1b5e0d341cd80591ed2120c19e49238e86389c30182df048a0d141a68923024a22b43224b3385c22cca301cf371a810afe3468989057e081430149898b2a2622301c603112b175c79287431c4e3ca444a8f15086210e43208ccf00e93c563238d4111c23c5244ac6430c8a10c4470889506893ca679486470c862bec3184f29886210e444a807512461914667ce370d7d248e3a188e1199e18c2301c46f1d4237ec605855f1b9515ae0f884198d962e8215fc5db0252066c79284951c4e3da422a841904e508d63468743011a00fc3bc831d0f4a08d403b8dc70c063c940788ef0846b0afc10381d70392248c11a433d8e86091419e8fa10ad53c5616f834499a7334c3b84f039ed23d12133c7090e86099c2b3472b8e56276277fc9f50756) (ReplayFast.packedGroup 6 0x270c23686910ada09cc0958e6e8767116c2ab873f087634fc73a84fb0a320ecc0ec812b018a15b470484c908c2118c348802a876710ec22d8d3f0ab21ab427d845b087e1cfc21d8d3f045e15642ab85991cea15bc224870b1cca155433a86910e4a0ecc46b8ae30ea60d3c1a282450482182e0078f20889313ec22d843f0e7e10ec69f85590b3239d42b78bd51e42189c139867509a9076603d843b0c16112413981d904860b7c76d45598aae166c73a843b1432186c361855915ea27122acc1df0d2209cc32586290c4e010413484891189155e21d873f0e3e1a0c53145558e7e0f340948dae88b708bc21d8b7f08b5149e3488ab9138622dc5f38b7a88b708bc293845b13ca13ec4ea82c91b2215bc2cd8a1d06ba30d222dc22f08762dfc117852718e60f2c21d84fb0e7e364473a85990ab2155c12082e112ba116c0684527845e24dc2aa8d910b3616642b7843b09f63aac28c80c5101e22b472786750d221c9446b8ae317fe149a407c5e30bc2203c0068f208aab36442ac85991cea10ec39f8555078a25742ab826504d21c543244555845e24dc6c885e30bc23cfc22dc43b09f6146406285550bc608bc1e588ad1246393c684869108b62fd40a74527943227144f3861b0a4d2666312899896071c7c34182b69247156473a873f1e82248a330c6610cad2ba639288dd11562ff21fdcb4313ad0fde1fb83fb1b8d2b961af80251c8929ce1d48a72958b10ac02e876704e21912122c2df001a0914784834495230c4473447ad8e3e1cfc43742b78c4a0adc3d6864315f63b8a479c71f00f223ca31dc9c5179e27d222ec63b08b92a1e7c489e092470f2c49180729477189421a8bd514761c6210cc71f0c560862531c4fb0c4a2f5432182730e3239ac7a28a3b85c212a24c4c367013525860fe8eac9167284c4e289e7116626c24aac533134908be11784fb1d5524ce0c783e092470b842ab48f38e7e1e5c0bd889b0ada107c4aa48cd873e22ce8008c6690df1b84802414f829e371a433cdb118dd203e2f085e3001d1f4e1b38e6687bb0d9c1ee82c710cd08be43787d30f3e13ec39f868d0876393c40785e10c1604ac2b68e09045d22562998a0e835722942ff414f8356053c0a9851690df21bc01187d30f3e0dfc38d84fb0e7e28a421d880f1c9e166428c807914b6182c5f080510f2d21be3e9879f0bc21a34407c4fb145210ec727859913220b0c230466d8a66268a2ebc31319f5125e1818b131d45104639f85e116450fce1e38e8886ff1e843e942fd863231aa14dc7a10e7e178c1e48fb684072ef44d8411f9fea27aa01bc039006e01cc375866c81db035c38e8743024e047c03c85e3079a04a44808dd307e61e64615820305be0d1c2eb837f0c1203b2101c129079a178c03b80790e8610442ed850105b2159c2eb8e1b184d047e08f81270e86035c38e87a1078a374c74483f30bc212f208fc0d70d0e049c14d85e104061d0c06b871d05fa125c00982e10256002c6cf83cb1d121e6408f86359d92182618a84be85fb18b416f800d1e121b8c17e4497824e0a6c2f0874301ae1c7431284a90b420afc24b800f09ba105c33581fd1a810fc637180730896255214dc203024e1d0c06b856105361a1c1f8429b81ae1d0c09385610022140c0958ddd001615b4370847d18a20a6a2b0c3cb02f10fc606b83f10c5a049c38e800d0dc22d9a1f8c1270e86035c38e862507e1113e24f82c287e312a410c855b02f2003a10cc6e1089e19a2101c0d70d0e049c06b879f1a35047e08f82190ac1049e06b8625024d06be604876c824f049c101818301ae06bc03b80790dd61c7416f83f08407035c34381270e86035c38e845511e6156c0e482030e2e3e9a101c0d70e860fb406b871d024e115410144cf875627d222ac4cf09a619a21f8c68705f906be06b868708aa06bc09380d70e3a0fc44b080d70e8606bc093871d11e604a40c1844b1e16176e69d834c88ab035c38e81af024e176c101c55b057e23cc0e482031809072614c829d0cd506be06b871d024e134c6fc412781ae189406b81af024e1a1c0e442a588aa3da20e4c7ab1a36035a093c0d70d0e18d400a801101ae06bc304807b00f2049c3a1871d07a607041ea81c9054a0cf432247c1820200aa2aec4e10ab918d631a87b78d0e035a31ac0d70e86182478e807b0e3a0f4c15b856d025601d42278669098e080438e846904421cd2304c1af01ae1824318c7ab17c9182606b86870c120b7c3a180d70e3a18c431a8fb300ee04a4375834b038e19aa31ac2df0382070c33583cf068918c606b871d0c120fc40d780150022049c06b82a5067a191432181d90c62114c7b481510c1d182606b868701ae1c742d083f1180a10fe3a1812b087e37722ebc219084a047e02c811e8b6b2f044e845539b1a1dba14dce1b0b76091c0ac8488835f06bc06b89271d9106be14d8ee50aa606ba21fcf59119906be06b8687053606bc06b871d0ab60f0c21f45a18a02140c254455b857e2c843db866a835f035c31280d70d0e0a6c06b83cf0e3a19ac5908129035d0f3e15186ea835f035c14d81af05be1d0c0e3834b1cfe167c13d433f8d462f1c3b741af8e3a156c0d785011ee506be38e855b035e1d0c74c833f0ada3dcc20f83cf05460a7c6be455b8a060b8474c41af8e861c7425485011d320cfc2b6841f07e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b43a28b02884b04a405285d90e7e2d0c5ff834f0ade178c38b8566867307641ed429b884a0ce414d445b9ed2158c2f08566889302942ec873f079a04a4480826784ce1c242c9856687b714b4450433981ea14b4224427b814a176439f827b0f2216541ed84cd1dce0ce45e24449814a1764157859507b6076445084c70c190abe05285d90e7e09ec3c8859502f63bd454082ae884b0764052879b1e1d0d8605285d90e3e1e6c39f8425056e0a942b642bf856607b429183e28543219457b8300853b186c05285d90e7e0d1474283750b2627542b182c708da1fcc45b8ab881eb1cfc05285d901ea0d840ec82bf053a0a844ff8a1709322794274861b13aa0b3c46488e5059e1ab456a8b431bb2270c1a789f305720c2c1e38402854303d405285d90bd61cfc1b082bf0e8a076414e81cb078e1e4c150829700463e8c29681d90892186c3608af513760c2c119803f1e0d11263568e21087e155c611443f93ba27345888b30853b076415f873f014a176407a836107961e443c987090e160a741a2834f087e27fc50b84e90d5a2d0c30d88ed11ca232433382c7157227542368cb10b26158a21fc0f5057e02942ec83cb0f260a7439f87910e160d141b08329069e0fae5888b42865307647d142bf83b20afc1948f3886c31c7c371878c865302942ec83db0dc6052a15fc0f5014a176439f83cb0f2209ec50e829b83b23c3a13dc709014a17642ca8b0c82f327745168e6281eb05e40ec80a50f361e8c13d89ff142e28744f984e90c361ab407a89e5059e37446ec40f582f209ec50b80a50d861e6c50e86ad0c361e8c4f981d913fe176439f83cb185603d43bd82990536397447588ed17ce357c3338b7b058e1a8c4e189d508da32c41be85931e06158c03981d5168d0a6650b861b058a0b646af89d5048323ac63a40f587961cfc05285d90f2e1c2c384879b185603d414c834504820a7c02082750d7e126c2b1429f8e0e2592120c0a50bb21cfc779829f1e0503d61e5873f014a17643cb870b0f3630ac3d1807b04820a7c7818f6900e63ba40ed80f4853f09c4224429b814a17645ff8b430ade0d3c21f424187961cfc05285d90f2e1c2c383807700f6396c0398f03089209047c1427b83b202942f587a30f3605e40e5c52d124228044fe89eb145a1ab439286c311ae23746cc8ae311560fac1474179814a176439f871f0dc605e414f899482430d842ed40a583b2116c06b86250d0203b4194873f014a1c6c230877d057e0a6c09087170b42072c26e856f04f6043c3a989eb1b7627ba3a9cf990c4a1d4c3568ea689bb076422d80d70652029434084610efa0afc09087170c4a1c6c2d081cb053603b426e87d70d5a1d4a26ec0a508b6076406b84610efa0afc14d84dd0faf404c4f544dd83b2116c06b8329014a1a04230877d057e048438b86250e3616840e581b101da193426e87530e9223ac477883917d61f4478b87d710563b223ebce21073e01344da800917811d4e4f38753138a0b3c1cf86090566275c1a888d3163e34a40f38a5c89bb28044ee89bb004b0d5c02680250e9d072e31281fb03ae091432281cb094a09a435f42bf8c4a1a0438d8b6709ba0afa090c1d908b6035c38d83290d020adc31280a50e7e158c2b68e1b1c3e04845ac805c8efb1c6c0ec80ed01ae1cfc20887a110dd1d4e4f3839f1165198e7b18c5a8653076422d80d7014a1cfc3cc8fb71646198c0bd86810c4a2c1c194827b00822d32331c66303b2116c06b80a50e7e1e64591871b057d198e0ec845b01ae029462887990e36198c3974361802a226a1afc35f171e0d820e3c1c7040108560f882148ce319dc59342079bfa0704103445d84e6387a212c56704f61594212871708ba126c2ed8d4b0699182e323860b1f8918b616489f3179631e41cf86230011182e0ed8f1c8bc71cfc09483cd068d17860928f648ab3078418882f28aaf13a4649455586a20b241d0823b11a21b6a293c1b3065d132638f868b11e61c4c62485a0897b18b45b3446183b2116c06b86e3014a1cfc0bc829f0e36265222bc9e1073e27ba054c0a9141d0fc61a98a58814b07642f085e3014a12f215fc6810c4a0afa052c1d90e7e029422d80d70f420fca054ce151431029622d81d901ae1b8c38d85e30bc21cfc34086251a3211842ad866b1d1207f40ff87991a823c4c22b871907e210e425f80a50152027c18f8f91020a054c2dd446183b2035c371871b08c111f627a870114e6392a230c5e30bc21cfc31289950d0607fc15f8f1308963ad222dc1d914490bb6176856c8767010473642458d223a520eccb730876116c39f8d3f0b3239d40ec841f004609cc314859d09f6189c5e182450765107e341862504e50ece2b682ed1c121182176c4c9083e226a122c09d0a3108be18b8b5483b3116c11784fb0e7e0ecc21d8fcf0aae1df42ac81d90ac60bb42368e6f142e287435685271dc5076621d82d90e7e39d42cc837d0aaa11240ec82450c150bb622d83b30876155c39f8fcf05b213ec2b185670fae04a4176805b06fa11240ec8f1885db04a4338847d09360bb40ed8c8285db3d14039888f05da186c361869115ea302a2acc59b08560fba224c3cb1b3510fe39f8ee90fd50ece22d822f09f61cfc21d8d3f0ade39d42cd85570766287450b86ad17fe186c36188eb11da2f9c3338b7b0d46) (ReplayFast.packedGroup 6 0x10fe21d8a290a3a1c4c0578647084b073417544119072326450143ff893e0fde3898a2887b72ca45058a130ae228021c1c73d0ec61d841c1822886fb188c432432986ce341a154cdc1019a1d7400284370a3908ce5e78c13148508ae1ef83e1055218ba103c05d085632720ccc317007e081c11940e981d20c5c01f810916d603341948199106e31ba0ccc0e9007e0c5c08480cd16d620dc074822f007e0c5c08480c30652066411580390896314a194c37d065200fc345844d08d2137c02e81dd057637f21bec07b01d208bc0cc8317007e0df434988e707ee0ffc7498e0c86fb03a401f8317021203345b58a2484570754115800c86c3179402885e68683129c2d94329862e03240cf88f081d31a440748317007e314a074c317007e1a2c1a080e916de113419480c301e103a63458317007e3adc074817f033201c4478844b019211a4233849d06b63ee402e434183fa0ae41194329862e00fc478846908ce067c24e835b1d5e0172176c01301e105063128c3a812b02540a08a5085831a3473242af83e22a0c5c8429f89d6283214ec7a50ec61d842d4800483531a4c18981a885371c744ca429986ce0acc1cc83de84f70d9c1d58b8700aa23bc41c8beb0fa20b946aa8de684cf0eac5e4821997d601520ecc9df1662273a0c2c9e50dbe27520afc77f0f0206120aec97d0eee0554215414b87563102090c16102be0c0a07ac2b3027a0a92052c1b31781014607a80a51fee014207ac05103b21eda06ac1e30c89023e3428d8480a3076402889ff09d2023c0908411029628743568a170d86186c05285d901ea279416787f31c3a22dc475856f07b603546f640f583b201444ff84e9011e0484208814b143a1ab450b86c3014a176439f80f513e60f146fa87910f261c242668563053a15bc11b8bff151e180a07ac051011e04840a58a1d0d5a104450b86c304ce0144498899303b227fc0478121029628742088a1702ba0b1c4ea82d105a60a6435686c3014a176407a88ed0cce180c0f082370432390465840f583b2023c090814b00a227fc50e841105320c9c50b80791326258c49880f48297104405285d904f6052a0d8c2370c05048602880a50242285c361879b143a1ab43d189f30362099e6d089c283630144498899303b227fc04780a50f4627cc3cd8a1d0242285c0ae82c713aa0b3c4f282c50d861ab439f81b111da199c30182370d22078410c837d1962116c21c87130e12182a10cc1d90e7e122472441cb904e08fa0d8c0511262264c0ec89ff011e02943d189f30f3628740908a1702ba0b1c4ea82cf13ca0b4416982c500f2258c07ac0f517fe2d0c24a89750ade0d3c1b48f311712120441187b903aa110c0d886751cde0d020d8c6c30d5a2ff44538be71a022304301824d182d0576361861b09d21ab425580a50bd6324c3f98e1d117e22dc475858b0b12180c5a18dd907b60a3c1b48f1d0df22e240d88823049904ce0ae81330a45048638f808f0dc201e407a8683097a023c10c80a50f461c7c39f85d90dc21e5c52d805101ea3c74451812b05da3ac2047c05101ea3f4c090844913ca0b3c15781d913fe13a40e58a170c361fcc4758a1d011e3df20e5c1d900a227fc27480f51fa6048422489e5059e0abc50e80a50bb21cfc326871f0f1a1e4414086c113e60d5c356874b11d6239447781cb10722fac3f987d1177a186431680bf135e27544e18a9114f21c5c160412180a202943cd8a1d0d5a07643d189f313fe13a409089e51bb223ac133891f142d099e028812113ca193402880a50f4627cc3cd8a1d0d5a07646ec88ef0fa223944758beb107227fc274862d059e2ef402689d50fe626bc4e183110c3205da090c26701ea01447e983cd025202943cd8a1d03b21e8c4f989ff0bb21cfc37482990f2e1c24090426780a202943cd8a1d01ea3f4c212873f0bb20f3461581290d5a1e8c4f9871f1ce21e5c3608361039723b45c58675179e1a2c4e1405181ea0a6c133829f00a2072c20883290a5a186c052873f0bb21044011856903b21ab4361843f15ea0d6c4dd84e106163c1402e82bb03ba33c46b3822c8397029413380510822118414d40d5898e133403c80a50bb21cfc7738fc90c25014606a80f504ce01440ec8f850a5a076404788a081ab014439f81d9014a03d438f852d11420a044f54051853601440ec80a50bd61d141ec81ca80a303d414d8267053e14b439f80a50bb21c7c3c6879103b22774450817b02fe05d47318f4b0cfa390430889bb007e01442cb810b020a0c4406a445b814a176439f845a853f03d414d8267053d0f6e05285d90e7e3f3214fc49b0e7e02942ec84490bd607641ed84c9078a37d43c887930e1213342b185931ed23a141bb834504ca0a7a264c7450395126e22481d908220f6a133c26703b202943d18f8484cf099c05287a303b20a6c3a280f50bd6072c24d80a50f4617643d6449b8d5a02942ec81d91e9614b44ee88a11bb2066c4758beb161e28dc47489fd137613243c082cf1d4e2ea408780d90309126614786f8892b1adc5d7426784ce0a6c05287a308c31d142f581d903950d061a08afb1b09099e13380f50dc21c7c03c8e8286730a3c56542a5832a0f8a133c0a503b203d42ec873f054a1ba41ed83cd0252099c3cb42a5814a076414d80f50bb21cfc19c83cd02523d2c0cd8495054a)) (q (ReplayFast.packedGroup 6 0x114450182c115a511463d28d86835b00fc3498ef1108e004c0d6807908a231ba398c7a5125d03ae764831d097e03b42d887310eba1e64075873d13021c2c3bd477d86960d140bd83d48ef70c74349803f089e01e403d83d51b8e306c1a3444f889e35e23a9c6cb125513462698dd506c10f2e1e683cb001503ae07680eb194603b42d8807301d61e9c4618225094e0dec6cb839d078a1d4c275877b142a274436582c718fa13443ba477b81d614e407584eb01da16c403987a711860894253837b1b2e0f143a9877b134226cc16385c115491dee07685b10f4e239a3a9ca0f0a722d021bbc5c1180d05361a38377029a0172230c59108c11cfe3128b750c8a129464a472d8aea1d1c66547298c3a350a122c4ff09fa01c4389843b04891ba63418f071d561b9e27f84fd00e2076c5d646638d0a198a36fc5c113f51b5e0c08dc687870f0c1a245b38786002a281c05d0b660aec67843d38cd60f4c37545018a06140403846638c4a39a231bca030af62832302c9ff0af628222f2c5cb1415175e3d4893b080914962478aca8a0b15e45c443f38f460fca131c2630579132e4728abb037512a655d8a4912d2149469040d180260342237c4eb1c39118e4fb805113d9108e41688e482370c4401f869103c22a44655811b16ea1c2c16e843109511086016802f0111106e3488b2a870b1cf41c1842b0b560e143b24103861e040a133c68d027210ec1608aed190e11ac3028a290a3a1c4c44642438ec2190c102c4a3169905ce4b7897311ce264a069c6ef07c901d652d878f09a61e42039c07500e60e0427f80c717ee078c553851680eb01d480782048193356c50a407381a601cc1f786bd07020b6406480ed040a01d439e8fe90ebe005453a87290a0a29f2069c07507020b64564802b00e60fbc102873d05ea05cc396872903b6190431b80710e32108423340c980e60fbc21580cf02e6190428e4073840a1e643d387a500ea0b641c0873d0eb2032448780d3154e16bc2eb85ad04ca090c01582f305f2176403887290a1e01cc74c807908463a6a069c6630386099403880d302ae0bd4313872d0e52106c32140d380e2034c02e82f509461cb47e840c98b36049a03ac2d907021cf418a8c6105e60bd407680c90186099c132805d00ea1d8c253876480eb0b641c0831505ea030c1798c6101da032413381c304ca1cf43d3879919b201ce16c812f1b3e0f54607407180ea01cc038800a84cf0b641c0873d04cd0fde1a583299b3e09ae0e18c1484cf3a2c6ac420585b20e0439e87630eca10ac35e814d1ec6076c3af41ef87221d8a0d0c6c30bfd038e46a8a4903e22374455867b0cb21bfc182830102d6187432e81eb0f9a037c0728d370f72038c0f7403983e21dbc5d0803791ee1bfc79640338e362b4200bc2c704cd003e0578472801b0eac16383288017005c01b800d001e002c01c803303420814396843b08cd08161028aed006d081600b82c1006d068601b801702730b0454b4017806e0034007800b00662dbc37380170a5614bc6b888910272042c7ec8187034a132c3048dcb01ae09ac60582b319a23a842e583ab120e34ac1f14139806e1a3401b800d001e002c00b852f11220c5423782c7063a302c18d8dcb007214ac6b885e501ae37ec66881f11b123a843cf8ca8806f04e4006800b001e3f4c01b803316de25042968535002e224427d8cd1034208144898ea08343032c0d08104840b3f4c006800b001e04e438789410a5a005c29a8891006600e410284fb0e2e00dc5b7812f00ba10ec23183f71c0a1b5c5ad81048daf02bc066846f058e026c4c4834f1caa372c1e2834687ef25f42d282750eed0816271894482733f4c006800b001e00dc01c80330a5a14d400b889107ee11bc09c8725040a237460588ab0876119c3418b7b1bf50fde0668c2e8273372c7e9800d001e002c2968017006e1c9446b8ae3001e003400583f7145204e47024205801e0034005803316de250429a8b6b112100de01b8dfb040a19dc7e94205806e37ec33a800d001e002c01c803316de19e443c84670876317400b820511b500de006800f00161b5c451871d0cea003c005800d00721cbc01980370f3e31ba36bc00b001a003c01c8675006614b4233843b002d0fde21d803900e201d4039803307ee2dcc2d2862f19a2119c231851d0e1e19d4341869109ae05744678dfb18163a846e582b30d17172c3658c3d0ed90fde21d868b07ee01d403880730dae016402d82070d1a25047e946d788763c82345c5ad1e4118be2d28a288c5b13cc6d2434982b216e21a1c3490e220d0a305c5a31971179e7308bd68bcb1c743128d190bc7396433745e18e161c240678c1e8bb3128c17c8f630a2616ca2dbc2cf0b6e14bc4dd8d5113f916de4d68d51133d06e6382870b037116866bc8079098a069e306861502a6069a2cbc4770dae1a8a1fcc7ab07f115b627e84350a3615a602086488ac7261c028899a8aaf1d047154523894616da26fc0570b6d0fc611d832e86ab0d541f844dd93de26ac5de89e0899b1c7456944c98a6626a2263cd4900a2126a029c34b068a05ec02944bd873a0d1413bcdb904ee3e0224ec3ab13d9126e2748ca4891327d42bd89ea825b1b7c09689048903241c1d58f2311ed11863a18b8088b727dc4ec899d144111265218f810edd110e4e88c4713dd) (q (ReplayFast.packedGroup 6 0x16f42df8a110f460694308861509c613842dc83491dd6015c3c98dff080d0e8e1ae852f05921ab43a488ef0fa2239441688eb107213c44988963132627cc15982990aaa240c54d83e50746243c1c485490b7e1724099435393862c347838177143e1ce450e86ad161a0144302874911de1f445818353009a27ca1a9c177143e1ce43828675056e0fc45868711061a32ac39f81e31d7210e40a08e1f06a50fc6387870d086230621a9c30d06a6245c1ad84a1144a0d7e3d188c486a7030c7834333905a212419986a10a9d0a8616787bf0f761e541d883f084c3282427886051c4505de58689ff0ed619d4581870d02ee270c150835f0e76035450482070d8a13ac02c8131059e0ed452188f711ea1fcc6b4884b10a2188c13086c5148623f43e888f510a223dc5f5893112c6264c38885cb0a5e26bc75c89f3017e31ec1a981ed121e111a25bc1e308723ae21afca1d161a27fc581893112c6264c36282cf148623dc47a8beb1ad22b8c1af84e9167e188c3dc80e51a410a863c48b0282ef2c344ff86750542285c3658b030e1a186c25b81771b0a0c2c35589f3148638d416788f7143a1fcc39d84eb141112de50b861b0d962c0c193893112c6264c4ea82c90ba2287479586ad06ba23ac47688e5173e1fcc3338abb047a13b455c8b3717f612dc1db45d18e76282427585cb1a390a8633a8b030e0a1c34150866f0cd2079c36082cf17dd0a863268209161a27fc33a8b030d8a19fc45784e9102e113410482cf076a290c47b88f517d61fcc31182a084c3174408a8260854319343b5870505422e84375827903ed2c3633a870f0e1a393a28bc517025e0312581cb0d16061c3c7554b0d93ca1d0c5048741143e06ec47b8be716061c3c3868a1716f6270c3488e4e960f2ae42a08748960727943a18a090e82287c39e8a1d0c0a132e2658bfe95ef1e6439c8dc889e7031c38c447d89e611f224bc2c7092d165e37f8dc2812b007404a44ff8c36165a27ecbe5144905762d2815c825f13f46c540c789fa04ba038c0c700e1048e09180708183030403840c5818a01c2061c0c300e104ae0958070813f027c03840ab815601c2050c0a100e104be27f8070813b027403840a7814e01c2009c013025d0046008812e81e300440784aef937a2b862bd89ba959f2ffc4b6835713be15ec4ee496d891227b2497c2451451169e06585a716a118ee2e58c068ad726f42b58a06899f133c51043d7938227c405f89e2860f0e7c570429b8536288450d8a03141a271c4d980df03e215ec1838c4f0e910a6e14d86cb0ede23d447c8ae317160f5c33c85ff0c7627b402789ea87af27144dd804f13790a6e50c89f113fa25b4468881a84670c3c13b8da307ae24bc541829b0af626f433c823285373ef414d4233937a277c4f686cb04652a0e4b689fc925f1d2440e88ef1ade1f4436589e3009a270214ac40b052a10121ebca1907ae2fb44974a638cf226f232ec21f14c62f9220cc051083212be5418be48833014443b42e1895e197214dc9dd140624044fe82cf083107fe0ff829a85bf0b7c1704425869e1092564c1a50c1d1d563aa87629587015c467842b03be1a4438686448eab129c202840302a609bc02e4295852a1d521bbc57506ed086610c8bc095430cec21d87591a2610aa547c5210ee12a0e49387b095030eac54f4a7d8e3a37a253dcb2d05c920f602a83671079060e0c1855a94eb14cc4d64a7393960eac4ec4a6386321ec252dc31d097d08c61188a14824f369c06b8a3b14b6369c06b871d00a2049c30489811eba02cc78b4a5d8f4e2f9252dcda71d92035c51dc7a517c90e560aa827105e20e524bec31d1a1500ce3cc803292cb0d2c6cf824692bb244c55386bd18a903ae1c280eb122525463d28384928b272c1638ad5137125063658ba2807319344e589b513b235ec1d5803884f70b1c13d44238846152a497cc451431248e76589be923f26ec56a89fc92271cf473e490f88ee39ea36fc6df13f124067768a0291e727b41d289de815b02b403848db8f1e060c61f48d38792101a14fc29f140523462e58a06840b08143b0420d8e821c6c3d0820c829b129c020814c918b069430b45e38bc619a20c8c3a5159e34ac0c847f5866a1fd42a748c387161d963d4876886831d941a087629167322c2e1805113b122b638d8a7a87271a3441587070e16035442383930ca51d6e31281e1011e10ac3ad8aa0853b1e9414e8837072610aa451c76112a21d8a450c62903c90b7616d82dd00e11dde4508391072610ac3bb48a18e721e6c41b477784521dda157c2b3055d17662ec8766906f1d8c3b286bd0451035635e80d48bbb177441b489b8fd22f52448c739119d223e39c879909a33edc268878e911b172c3ba48798f4e0a32437c7070e162ad2433ced10edd194e18a8652909f101420582950579211e3468206906f177c00547f58fea213a170c2e100e1203e31c851a8fd728ec6a047b78a5603dc50a47478e8e1d223d6c9cf139627644e685cb0af6206a3bfc2d906951dee1678ba48ebb2bbc48341598196056428b4451863604e20a7c31b15850326349845113b21cc43ae8a03125e1e9c3bd84bf0e6a1c24064803f029e01e422788670a290326349845113b21cc4064477b88a227643498731063a03223aec5070d2611444ec87311a71114634983130e6e) (ReplayFast.packedGroup 6 0x1aac02084a7085601744fa8269069604b21cdc7070eb227cc31386290e261464062809d0a2a15bc4a489cb0e2a1c340e686330e6a0c7c0ef8aa713ea0e6c1448965002d1d6631486270e2610ec28c80c50a6a26922b6c2fb03c62bc428c82f5086a0b7217dc2f70ada0bea231c5bf0b86118a325c43b0d1a11ac23384c30c95178606b85e114ca27bc51989548bc310ec06b456d8e2a15b416e4391954e0e442f0473f8c521cfa2f0c5af154e10ac0f185e105f21c5416e84350c91178655381e30b5e10ac289880e8bb31cf44ae82d90bc22a9c2cd875903c6176417c880f8c9228ac39f45e185b21cf44ae83ad07de10ac35d87b3019e1784124880f1211234e3a0834c914b14d44d048439086299a01cc9d3136a1dac33c80388bef17dc362877915de25b454182b3182e229463147798ef23a041d58f9f130900e601c89d281df133c07748d19a02151455c42358d5a08d2367c6cf172522be1a7835d068a005a450c2a31ead218e4558b7a8f3f1ab40d0478994321d145418bfe882f105c6a04773935202e44fc404f81da273402789ce8e5b1b944e541b5836a30b2368cbcf0d53304c49546a18aea13c4396869d1c3919be3a18a4c8cdb1604679408786d61dbc04388fd027e218a2f8c0b3002d0df6168837c8b0b17743c941bf8e3a035c24d871b0e0a1c2c5718d010e961d241a781450daa186c3018c93059e0b1c16986a3046e09440df80170916161449289870fc20dc441383d9047e09e43be4585891615ec23c898312a6248452845098e3a035c38d8a1b14322a0c36288d1180d111e0ce88d284f70b1c0b6403786ce24f200bc0370d0e005c4ee8aa3006e09ec30489c884f7005c4ee80370e3a09ec4f381631e2d09ee01b8927002e27744ed80370e3a26044db827b1e2d01ae1228e4e802f111c4ed806b134616144e48037123225ec4a585f10d1214244f3866d1fee005c4f4466d80d61a82284c0370be21a2403589a30e3a058c28445f180d616142238037063e12fa223c037088e00dc38e868115be01ac2c2802b0d0210ec233846b089a192a035c0370b0a27240358e21124e276c2f889e70fa638fc0578a7b08e7073423945f1806e161e5508be484f701ac01b891912f6252c13d89e90f3e2f922c2c0370c12099c35045098a662782035c06b0a12277401b891912f6252c2c287a50f3e1eac4f389e904ee276c2c389c9001a02bc02a8a5517d6277c5cb807d1ec2363452d89b68b0f14244ee826700d516165f2803680d727842f889e90b0e01ac2c285730cd9161e2c385770cdb1aa44f345f193c200dc02889df0aea279c26cc79917c901ae01b806b13b6136452e89e689b3278428489dd0aea277c27d85091b3a2772223c319097d01ae3b589e1006e1c741ec86870e5e1ec433680370a1227741ec876b14b618244db89c91c4209dc159866f00d61364368877311f22e2c37c86ab067501ae01b850914b626dc1598745123225ec4a5806b07c60f7c2f8836314b228f40f68bf080d7217442c8beb1576379c03581ed088d19be5ca885d17d62e6231ec1c103c9142628385090bd615c43548f988a1300dc28486091545142601b868713c200dc284863113b5142601b871d02c614244f345d18ba62bf2284c57b13be01444f483d9139200dc38e891912f6252c13b8e21001a086402a883d1e9214240f387f3039a268c30c866b0d821dbc6c689b7063a28d21d7c67914ce1bfc5c840378ba21a3401b8ffd0cde278201bc68d0f12035c4ef80370c7a3fdc1d7463d8f1232d201bc78913ba3c5c4ed863d136e278c0f886790d1a3fdc4f486cb120e00dc4a045d193461e242e848178d1a2caa325c43b1fd60b0c595864b00b622823c4c789102e04e421d868d190e0ffe235846709863fac16183ff1655205e133878993c61e244db86791392205c4f486cb0abe276c228802b10ce10ec34687a708d634b44f384d70d5a304244bc7ab10cd205e4e48e2100a2277c43387990f421e7c4f389db13c238fc40b486785822bb240bc57514f61f4c007c1cd001d1e2609c83131c420c744d1831913b6278c347853313c23fdc4f482770d96219a39fc62700e11aa609389de8d4319b44f0466f88a232ca31ec63d13c20c7409c8cb28c7b18f44ef89e30d4219bc4f387a511cd19be18e860513ba15ec33746a1863a2a52337c9e90d962cbc13b886f1c7e021a31ec0d70c0b0c7409c45d18a5e27722c7c42b169915567108e00888f1f9444b858e87e30b7417c43af8b9627a21d6cb6903b6031a1d1c3af191d0d4e36983ad0edd0d2640c81f6836b06d431e43338d86180a130c6a70d521b243638d2e82ef05dc50f8739143a1ab40288a09160624c44b1899309e22c34302874911d623b4472866704c2285c361861b09fe2ae430187f3196e11e411e823b05ae173451f426182ee287c39c8a1d0d5a2c3402886050e922394416884913fe28242788675160624c44b189930e221c341a482610c42188c1a985c90b9a0ccc4ea8a911e0d0cce311862110920d74199811705410d4e278893112c6264c388870d0a5e152c2a489af022a045c23b8a911f820a821a4c177143e1ce450e86ad161a0144302874911ca20b4475883913fe28242788b031262258c4c989c306a62754297835d135e0e8c1a4854b0a92045c088847908e2363a1a4c0511412)))) (q (q (ReplayFast.packedGroup 6 0xf3e13680ef0ade1cdc39783378ef21caa0ffc73704da07fc235802b190e040430b856f0b522f9407787790e562bb20ffc0590e6e128c75d860d1aee04040fcc4c5037f2f946bc40a980f601dc2f4405380a6141c05481bf00a602a406481f90a0e1a344938ffd01ae2ca477e8a0483f3032402985070152062c0fc81ff0c121ab419b80ed002e38d439643378d5a27b420c87ac83ff035c2fb8a63140d07e64c0871d10de035c4e7841913d906fe50580d701da1c7430489810981014e064818b0d1a07e419b8ffd00a627d42678a0104ce04e421d876f13ae0c7447e89c501de1f4419d8eab03822dd42ae87f7079d014e34681f9066e3ff406481bf02720c743468ffd0d5a10ec13380c903161a3420886e5002e10641cd8e4f1656350432384e70e1e1c5c19e81c3128a1df402981ff13e110661d58acd18e9104621d82670192062c34689cb007238d419d8eab03822dd42ae83cf802e0cf43878717079e2f420dfc18b13d61ab41d58e350ede005c47a8ae31482013c41581bf0a110cde0d489fa83f303240c585eb03520cdc500837713f102a606484eb03f217ac2e08571015212bc6018cc1143107e606481f904ab15ec26541f983f2032428384eb031614fc3468a13126a259c4cb89d71ffa0b1c4fa84cf0ede2e8447b88f511fa079c41c8beb1ad21fcc571885119261f4412a8a9b172e186431187890e3a0f4c4c082791732039437287b90a0a1d620fcc0c90d1a20ac304831510de22042088a131ffa07e2208c5070d5a15ec5ff85090ef223ac3d58be716f626fa054c18b0b8202a44eb83778d5a0dda054c5eb105618244378b3711ee23d45f38ae31c2a02a44e286791e210cde39180d701da182432e8418853f049c14f87a70a5603cc064818b1252256c4f782b3058e0eac5d0876f03d223dc47e8c7d107235a43e8848115360f8c76a80e5149d0a7e10481270a5628142758be5041b248c50740c981922764106868d0e620a7a106c337019227643db847f066e17ac06489d91442083447787d111d62fac41c89f706ce104431f89c705660f9422d82c7173204ec2f38fd48c7f11fc10688eb019227644fb8a2106ce10444d9847f098e03244ec8a210d5a083447589811582186c284447f866e03244ec8a210d5a083447588390f6e27dc1b382c717f2003c482433783520cdc4e3847f13023e3a23fca03142a288435680c913b2142430d847e866f032451086ad041206a419b863f0a110cde0d483370f622bb219bcc851f1d06a61608867066e32143d840c9835220ac335850704ce032419b466b940606a44158db2853f361c06441a9841a23ac5f387070e3a286c5bd81a9138d08361068a03053e19ac3d288668cd70a7c510866b13b231d44fb87b78f5632a2335c20d1406099c14fc20d1406032414f833790ce04e43d8830f063200ac325429f841a032450188670d1a0b044a587b0819303244e383371436049c506820909e20a7a19bca0314ba032450a8a33097e161c18f420d841a361a14fc9c71da63d440398016841b141c10689e114420a7c33583368d43061c30b466b8f6e19ac34386931da6286a335c0730d0e1a4c5d843378f6e28ec39880c913b201cc5d8420d8d5a1d1428387490af6283406b80ed0c623dfa0c5c20104da1b145288a030d821a340c586c90d8e083419b89f70cd627643048db28cd709b4356899b127225ac38e8c7506ce0b1c475890517d602bc5cc8a3d0bce29546d686190c42188c33587bb03ce33a22f3c93912d6131c50187bd0fe50cde100863103150836362820104da062c51d8a20840308040c5868d0e3a2604106423195a62742106c6c114990806118818b04021ab410683370bce27ba106c18b0d8a1a34360820d0382014469c420d846208040c586c50d1a083450689ed0bcf1e845f2456193f214bc4d4420d8d8207042df86c10d420b3c00b8413041a34e2100c23103161b1410089c7137e01444de85bf0d5a14cc4cf8609136a0b1c35042018462062c38e868d0d820acc51a80510d5a179c00b899503821d042b0889b040129460c5868d0d820702526cec903831c740e089948ac31d0403d807706c2158251ac23107b21d140c5868d0f62346a118c6c5046227860288127144108c611889e0946718246ad423183161c74362868d0d82189468c8995089a112c0e08a331406032411882e31ed6325c39e889b05be10e438c80ab040239fc6cf42318e3a08c441589d894671c74628818315ed2786360868d03161c744ca8cc303833aac21d80c703822dd24c7c6251b09252e18d873487af1ab4012418b8d8a25240c588ad1281062e362894904da2a143618a750d861b144a4868d03161e84693418b8d8a25241368a8514ea1b144a4871b0d1a0f5c0c5831d0e690f5e36289490e361a3470883150e69062e4e086c70d92257c4c7894b0d8a25241368a8500a2278438d86c106ce2e1c14c88eb11ca23bc1ce8839105a1f445b1818f03161e544e0895f131e24b40288a0707ae0b1c5fc87411206073c3cb890f09f216f42a449e1950a15d43618a0692cb186c70e494b8d8627c24a4c6c3143525063618a18922f3f5c50c490987160a54179480f861a2d823acc90f0a9e152408c85cf18fd18ce5f58bba8737272c163875913e618a431387130a2a14644a480af013a0e6c6b587150e1a) (ReplayFast.packedGroup 6 0x17c030804500c6010c02380271a8e01fe041807f0429009e1e98993011603e4388871504120204042818b040607143408d4103ca190402d8057004e265c0938205158a090c4c387a50ade266c4c585c10bf1009e0c8897f011625dc356802684871e64102420387a6264c0c8897f011625dc07c87110e2e1c541048465118e1a043e88cc706a225ec1f683d105bd06462088209124e00ac04586310c960bba045c19108aa03e416c897b0106020420b808b12fe0e7c58583e281170644186841701f20b644bd87110406265c1c58243073a0ed44cd808b0f3a1d52121c711010602141c582430ec61aac46c86fc84871e744cd86c517f6304c3f1419181f20b644bd896f048611fc4cb86e90106049c3d387990f4a261c4bf899b0322262a23fc24301f20b644bd8083010a11fc0c586ad0df222f424c8abb12fe290c3d0899a88ff080c4c942438486264c23f8203132d11fe12180f905ba1c5c4c9896f08fe362c783441781f20824251424381f21c4438a8209010602140c5841712fe090c24c86f7094719d40d3449981f20b644bd896f1ff22302121c6ab0d5a265c3408242882f1a1c20b447f8a7a14ec4c585a5130511a64bf836712ed03e610480f913060bbc296899285df260c056821784da0706295898a81f31a0c07c86250106021421d833b04e61aac73582171326062c5f284bf038228a428e870f09f6031c37c82ef130e070c46088bd12ee20e455d843f1256266c3cc8781115e265a10bc33b0d5603e40e68083010a19f410b881f11821bf222dc52b1305080e04180850cfa1ab410140f981f210464c983d38d06189420840f981f2265c09389870e3a119445e8abb0d0206ec770899a81f303e4343897707a6262c2958bad13050f4e61980270c6225fa17bc52f1305009e1b38027198d03e61e9899301f20bdc17c830f069e25fc663885f1716119207cc3d3132602bc22d896f08ca23043fe807f0102037c07c44658316020c04286f90fc61aac33a8d7288b70f4c22ac60913250f4e1e9867d08aa265c17c834f071625fc5858cc688ab1c9446b8ae319920be2208c083010a19f420888e9039a23743228b8b1935105e38e8adc8407080c47444118cfa23a4558821687a714d42968983019a25ba1e8c4171b890ad63ea82b4879f0aec02e41598a32056429143af92c624c451f43438f1e1e341e385dc866f139c514425d84ba3a7c5b8418388aa060a17fce5312d10a7e0e68c6c8537126c649427195c62442080c43b0a321474389856f02021922119c05b00ae16e2112c1df1b2904a63a1812914d5080e55b86fc83ff190c13986be83f30eb41c88970838f1da461080cf085506fe1d6843b0722146c39f80cf08562be43b44187937a273c06e89de818b031428c417d84e2055402e41038eda061c3b740ad8d1a01e407b8053015a040c76440ad81ee05f406b80ed015a005a0bec07900a603dc064817d1f6218c463e83db180505f603c805301921b147d8817d139a273c356857b0c7505f624d82c71fbe247a056c0ad17c903de07b807901921b140be80ed002e290c47b88f517d62b8c08f8b45040505f603c80f71f6203dc0648ec90bd61b140be8d11030e1dbc47a88f915c62e2c20e89bd124a174c35689ed056612620c3c5cb093905f6064807901ee1a3459b88f515c6047c5ff8aef0ade23f43e888f9171600ac76486c505661ab45a185ff0df20d3c567850915060eac26b862507c611a40c3844d0c1e17a40c1817d00ee0d0c0e383d28373138c21c846a81ef014c03cc0791d92049c03c8c7d019206e407b873d0d8a06fc59b88f911fa2e2c3e881f903fe08944f589bb07560acc17f42258ae226f414f89ce83ff26fc11289fa83f301e40df81b9024e31f40648b3711fa1f4447a885111ee2fac41c81ff03f226fc112c29f13a107fe093807918fa06fc0dc80c9166e23dc47a88fd10722fac42887d10a5607e624d89eb130624844a989bb139a27e41d582c717822e641598549120607b409e890e837f03dc03c87a7044a0dec23286bd0856054c7d6884e81ef06e400b80b300f31a343d280f700f106e6346839303721c140b18ec883730a7476441a787a20b72091c0cd0ad904063558750815b1eac059407980f2138c080872f0e0e1c145a68be5015a219c06b40ad84da03243628be500f2135c05689ed137a281c24e82b30cf2227a056cbe500f2135c05689f5138a28641598679034d02b63978be5020201e427084e30e6e06fc01c8267062a172c08f83150e0a1c2c38487070b6e005c65886450c86076c0f182ef0862017409181b91b3e3d5c05641bf84da1cbc382870b0e0e2f94080886705c6172c49588f717d62f9c0df896d137227c432288bb075e23841a784bc837f0d9c6c68aef0b9606ba0d3c6a90df504060808737187209b45f2872f0e5609b4029803912a21b9400b41018d5601e4271873704da04045f2872f162e1c2c3828c5710ce035c35f8233053609a413a8a52820301e43978b170e0a2f9414e84e310ce035c57d85b880f3040401581f9034e01e40df410184da014c39b81010c1a185c3e081f88203058c3828101008220da080c73704da07fc080860d0c2a15bc3e08be50e5e1c1c38285a118722d3419b80ee82031cdc0fc802b190e040430b8be50e6e09b41e7816307061cac00b86e50071)) (q (ReplayFast.packedGroup 6 0x202078c06d01061c8c0788a248253030c17a41098522098a078c08301d20c340d287a3030203c446b834f06b62b8c271835f0ade1d3478740f180a2213c14a8081080a08cc79385dd0c21020e066830d010603c41ad406d80da04241c38083144d04260368723144a0c3406680311d7203c621b8519014f0964063406d81d20694036802f0212016c24384e302e62b242de80a9057a03c401880a681e30c3417183d9030223540788abb064e0dd40c8840102520e743b886368323060446a8abb141606ec51041298302235c4288ae3025105ce0178109090e01b407482e307b21c8c2b785a30302235c0788ae310a20c9c79c8129825204de296817282533bdc013849b01461d2429689211a2227e467c81370a9500be3d4802e82130d6c041806d01d20c340c08a6d01e3235455d8ef70a5a240403e89f880db0694084806d01d217bc078835b1d8604a400584e10c1e060446b8ae3184a3c3a094c35b02b6064416c81288323060446a88d71f36009c0168a491576212c29f82cf1dee34846f783b50322290a036c109034a03c42f780e91dee009c016830d06b601b413c818111aa292455d88d7109614fc7cd82cf1a420ed4521816d03232c143ef84a9100a232434f832f066a04dc44c41098b7a17bc074810917e60606296872502e719f44dd406d878201b41488400821317bc77b4083806236fa017c38b01d20c340d2802f0e22020a078c4e30b26183a053c1a5019a36fc407838703020bb414180f1014d020e3b18081881609bc427403185ba1c5c066842e805f0694074830d0f522422016c02d11aa2924017808312be189421d86831d56191c06381db03b900b60168963010602044af402f92a600b42968962805b0424442802d006200bc4b5805112ae13c40c88528805f05cc4ad8109110a2924017802d0062170c414852882e70424524808312be1a1c38e802f005a09b44b58adf17ba253a084c08312be1a1c38e8109129e2b7c084894f12b6020c4af86870e3a252c299893e82132394041895f005e00b4084895b0a6624fc3048947058e0c145f588f717ca05cc5a5896a82e701443cc89571602259a084c08312be1a1c38e85eb04da058c4b589670212251c56982670159042601383ab106a2164472802d11fe12045c38a41058e0d9c24b85cb027e097c24982e70a161632062cbd30f9a23744744083805a00c4084895709e2020c0b9896b03820644136871b0a52256c4438ae3018a1e643d08967129e15d433c8b8712862b4c4a340c5838205cc4b5871b018a1cba0eec421128d0706041867712c506be6ca81df154d05ce084895709e200bc01680310b9605cc29440838212255c278802f005a00c40418963032214a444588ab0cb506462e585bf019209b44ad41098212258c0c8853112b50646084896316e614b44a941098c9a035c27d81090b2228a2084c05112d600bc018810902e7222c455865e821301444b5895b0b86193406b802d006214a43808533127e11444b5802f005a253c48383ab1f150316062868d12c5040e06687c900fe00fc188819b05ba0bb408440c58cea020a042c6290c4e0312041c03115d1020629689531d560914474894280c70b443c14061841a274202fc52b13f1011e45989d0808b19d4321404380ee1df2019c10301da1122013c1dd13260204013898701ae2dcc0e08082804f020c0e08033132e009c4b980430ade15ec4978982808702144c181dd132609b44cd8033132e017c030804500c6010c02380811a8e009c4b9875302e6064447a831312fe2b8c5c38976810b14bc041c033132e017c030804500c6010c02380811a8e07744c9802712e625bc18e80851306035c4c3857b042e266c2e5821f13161b2c04181af0cea2cbc4378ffd08d1087e4b7808508b5085e4b780851306077410b899282e7077409c8992810b07744c980270c0a25ca019c1dd132600cc0938986806707744c9802712e60214019899a810b02144b7817303ba264c01389730b96020c33a8e651c9a2b4c06f897f090225da042c17303ba264c0138973063a02144cd80830cea0b0439a408583ba264c01389730e361e6445c408380be018402280630086011c0408d470106021434541c18a66262a0c8c1dd1326009c1fc897282e7260c17b81c103ba264c01387a502e50206013897303ba264c10f8191004e25cc0ee899301060204189831d063225dc4b7897f07560b1c1f18ecd10b90646013897303ba264c4cd826d131606444cb879912fa14cc4b74191870625fc4cd81dd132609b44c585630aea0f440ee8993004e25cc1898977073206421e8c1dd097e264a1c1c99b03ba264c3d081dd13261c740138ad112e50856028835f0b56140a0eec05f00c201140318043008e08540ee8d4685df19dc3618d9884870e4428d843d086a00141f842058e721e6c1028140842b009c4b9852d1306080e1228eaa83bb19dc51b88dd17161b0c3f141d58d2207841798715029b2d7c16e40f986f61c143858a8b029a1d8a045c79b070501fe03f8bb303aa031a03fc0cd1766077414140278116264c02f8061008a018c0218047004e351c33d872511ba1f3402f8061008a018c0218047004e351c04589930cf601fa045c05f00c201140318043008e009c6a3867901f2022c460419186ce331a07cc083010a062c37d408b903e) (q (ReplayFast.packedGroup 6 0x2caa1fac00704da223c3cc83611c0e236a0d7c6910b5e10ac0d743d5818e146a091c05b09bd029e06680a702450e563d3831e86db26ac06f844286c3001c1b0800b1ebe3eda190c51d0a322a9c51580c6861318ac60c42fb87ea2f22160c87104dd0a16066831103c20bea13ec0ff0055089e21d84a7093e089c6ca426587e20cd212cc7131d22031a110c1e10d22365207cc3950c91000633b80010c361b2c25d876d11ee23d45f38d010cae12d455c40018cee1b2c1108265166e00043338d0111da22fc3a48d6d0de5000633b80f9163205bc12c887504de1b2c55c8603183a1d2c3a4814504a2122c2a081ef000211ea132c67711ea23e45718d0117161d2455c86f3091617cc01e42218cee03e4365887b186e175412f40f98c361b2c11088f917f61f5414280f9182d08863658b8b11561bd413e8ae68187189c31480c2840307441b6885682e714d44d64159828a0d6a083c107020a0884190411f94223b642df8051141103e66f188be81d315442a683d10aee083205ec1db1679013e3ce83c501f1001e027811f097a03a402781730e36032438e80bd1252281450789ef09e20eac003815905362742003c71b02e6013c63e811f01d2032405e89ef120e23d44288ae311ee2fac50284f10e3a283c49484c10e0a1c2c384870707b616c440d80071dae1d342a585490d5627441a7810f08da0c5432983471b3e0d2c78082f307aa09940e180c31f7e01742168459084d02f607480bd0582104a05ec71b01922d2c47a8ae3017a05641848575170e0802184c1590e3605cc0648709124a273c5c384b900190566260811f009e05cc385870902b102f638d80c9169623d4571804f023e05cc63e83db08be206c3a68b8706d20dac02f804f0e36047c074817311ea2b8c1ed874d069e005c24d885111ee220c26080f318fa1c14385854b0a92043c24683471b3e0f540ad83090232200c40287f9043e02f40108b1c8613013c0b9811f07b6126c47a871d05a60394432852b061227f2260c04f05823b220accdc1019a05646c044bd94260b046da430989e21c6c0b9804f18fa0324184888711ea1944294430989e21c6c0b9804f18fa0324382870b15c621443a6854b069e043c2fd834711ee0e745f58889061112be55280c881d30b04027871d1c1603a438d80c902e6013c25784f1058e31f455244af81d20b1c38d8173009e31f4064871d140e0b0424d8aa481d3080438d804f05823b2407480ac895306a405644a393a206a4430411f823e0b3c00b8073058e080602789d10582218208fc71b02e6013c38e82010582047c1f3cec9035b032463e83e711ee2fac24c80d9035a03da24cc4430a5627ac1d588ca835b0c740d6411f80e60e4c00b81730e36013c63e80c90e3a1c2c383811f156a16da184c3090a5111fe53381dc87f30d94499420182e61e9c100847f0935080624c804f04020fe224cc7a70e3603241ce83b501f2005a1fcc71b02e6013c63e80c91c5e126429783f889331e9c38e8eef08ff11a4382847d8b5a2a9c49d86bd0ec50fe63d383f908d31c14752876087f3141c3d38173009e1c1438383f91146016402d884687f31e9c38e842b0d7a054c1fc831906363a1a1fcc04119aa213a14ec68d1ff9013e02782c10e360fe4056404f82e60b0424d871b01921c2c383847d009e24844f583ab053a280414d846913990a7638d80c9058205cc02789eb1a2211f43d2829d139a157c24089bb11ce331214dc05517d6001a027c47d058205cc38d80c9009e0eac13b829b0a5e014c4d2429b8756126c3d28073128a239c08f404f8e360b04385870708d211fc23e82c10e360324365876f11ea2b8c14d82c71c42275c356804e85371c6c06486cb0ede23d40b9829a892f0a0c0ef447f8e36032423e81730582126c14e86cb0ede25447dd88f4853b1c1414e447d85821c6c064871d13fa27c4740852f135a11f43d288e701ed11f638d80c90e3a05cc50389fd0e161c1c50c8a9f13a611a655a80ac875f097c0ef406391ee1bfc454402d805a018a013c027075d0976013825c88cb00b40138e8e88c700b401386ce854300b401382a084c3009c016826088b7009c016890e843300b4013821888ab009c016883c86ab009c1aa4451804e00b469240e3805a009c0714095805a009c04a400d805a009c006422b805a009c1154133805a009c099442f804e11f215fc027005a0afa210c02d1755105e01680271be1000e01680028823009c3ed440b804e00b42a14007805a009c0034405805a009c5114371804e0dc2200c02d004e1f2a1d8c027005a0ec21f8c02d004e338a02ac027005a01521e9c02d004e1b721b9c02706e50f4601684f8876f00b43c2438b805a165a1c3c027005a35fa1c1c02d09d90d7e0168027076d0d6e013858c868300b42e342f7805a1f0a176c02d0f750a56013802d1a690a4601687be850700b43dc426f805a009c51e4263805a009c3ca425f804e00b43f24259805a009c3f74069805a009c034421f804e1f1210bc0270fc101260138048841b009c3ee41ef804e29620efc027171107760168664838300b40138a92833f00b40138b828323118c4f741738e3a0b0406b4129859e2792078c30b03a9020e16e812880db0e2c484884f01021c440f7402f81d20c340368051010603c41c5802f0e721e741a08763033e) (ReplayFast.packedGroup 6 0x1a0415b862501da263c55a8a7915f60b7421985bb08e90346048802318fa03b400b8c590191008e0488023000e16f402887a10aae2ca4640801717fe23ac41c8133008e0d741648b8501a20c6c22f40918e8a06a404881339ef2008a048c023012231f43d0886681a3008c00385bd0f42155c00b82fd038609c44538a7d16f60d22048c023000e393402884fb0166005c3a1809107da001c31286810fd502460e1804700a202cc00b82c7004613ec3a180c9000e16f476f86d503e22e841ce8bd5012213cc16f843502720c6c06840918e861c541ff4023804604cc475819118ea011a011c02302761d14594856f0122029c015868d087628a4389827282773d4c099c02303162fac41c80910386003c0c886ad026615bc59485750a8215fc2c0813b008e0d9c0148675087d04ee3a280230122070c49480a70056117c09d86750cf20d2421d862504e504ee04881c30322008c00785c90b9a1ab4159818b179e328445f83691a02077c351825f01be1bfc6a9413382aa02440e181910d5a2ffc4768b8b03420d2415984b111de1f44472882d1072008c007892909e2173412780f30c12011c1b38299058e1f4c1f283a7120604ec099845b0a9d093e04881c303221ab45ff88ed171606841a486250d1a1d140158ec9087609ca048c00701222b4c02342418d5a22dc4758b068123064412080910692008c00784f1158d0246266818b0d1219341048191008e1ab41b38c7511d623b441c8beb0cce310c4ce82c715520e1c35186a703661884311824f060a074c048828310210e1e0e680230316003c0c8874508ee150423c85470c32188c5ba864515f6129402e824b03a620441418091070d100605a80bb092d008e011874500a21ec21ffc62702561f1a1a4c155141d070e0aa89be83570bdc1a4402380460ffa0aac5c30b7e0324028800e8047008c0aa85c30191055601180510b7e003a011c19100461d140aa8c7d035203b20aac6870cea001c2de87410f1a1b04356869302a7283c4df81ab1e35008e2de815318fa1a1c01141538322005c028800f09e21a04507815502a6274468a8fae82ab186c50741538cea064400386ad0d862d5c56989be8293235c46a87291492100206ec08501ba0554317842b02ba1c4c27d80c7075a144455686430cea1c9403788d5139e276455d8b651af624aa06ec0850b4a03740a4870f0ece14d421580cb125e267a0a4c62f0109037604280dd0c5e02140ae87130e1e13ec28886490c8e233c29a86ab085619d406589a9134a26cc36286d081bb02140ae85a50c5e1c3c38b80c7075a1d9c29a81c30856032c0a489a113660d2c06e89a2810b1c8c51289370a621274485815304123aa421d843706421c9446b88d516362aec042406f864202bc389870f0a1e19243b381cd069e01bc39240859b4e281421d80af019610ac19d8a0f0ea6285439c80850e26143c32484250ecd021621d80850c92073459a44378e462894298815304123aa424e890b126e3cf4163843b086e02bc39288d716360ba40e6844f14521c4c27386470d063804507444f8ade143c26a808519dd10de39288d715c6309428e41998e2602120a9c5310e4628944df892f0e46289449b8153062e06640d7853113de15bc391849d12163cf40918051170e339c47283ab18d22aec54741998e4612744858531126e054c163831713de15bc5128e75154e281479e84f106ce2e1c05188eb0cea1fcc30c806a82a71c8c49b803f144a054c0cc805d086e127c348846a833312cc3918a25126e0aec1018691007e113c03d819889671c8c49b803f144a054c6eb85130966016c34880b689671c8c24e890b0a6227bc2b78a25154e017479e849f06ce2f6c05141538196054c478449d8e46289449b80cd16a21c8c49b8a25019a00c424e85190e26031c0ed856905f112763918f9288ab2b2c259828e87ff001c3974393800e21e20eac319000e2cba031c0071301003e003800f13da393425c800f13da017c3d080ac80bf12e400789ed0f561e9c3d081a8801f001c03180c904da003c4e7868d1056017c01581d508760ffa139c2730c8611ac5be86be83ab018c064826d140a001c00789cf105626a429c89f880bf001c0078ad3139d003e03180c904da281402f84b900c603243cc8a0b06ce003c25c806301921e6463a8a0a801f23ac41c899d001e2fe2031c18b07b20e4c0318455072626f40ea8a0b07b218244e7849d0aa511561c983d90ed600ac22a80f708e71a3422c4063940e1b2c4de8679093a07c42b580630edd11561c9876b015a130425f839307b2099c18f439383aa282c1ec8007124a260418989cf093a0b1c0068455015e11cc3b94313800e2b4a0eac4b9097a0e4c347831303c233fc0ea439389720f6425e807311e61e945028b2511fa1f444de8c67072626a225ec007097a260425c87a50983132450244bd897a281c3b584b90f4a0f6407b864b0b0e00aa25ec9cf097a157c4de44bd89721e9450280070a6626044d444bb8ba6097a25cc00715d912d616c8e02894f1c7c3718994891b2eec5f68d4c88db24ec3b24467847608e422d445f935216fc4d544598876119c23584c313222de4727442d93a638444ac8c16862b001c26840a7862a029a213c84316f50aa60038adb00620aa213ec43b027228a43468b790a3a091413e44138e26))))) (q (q (q (ReplayFast.packedGroup 6 0x17435e8768843b135c0078a0905861ea40fd82bb0452086c10a8769050211a4355821d1d5a0bbc50342c3830a061e0c382a38e7a233a140c7a91276175c20181a3079d088e3d485a50b5608a42d4838d0a05080e1018a0683f7003c50481fb141a0e7458c8a070446080e0078a090e4a23a433a89bd02ea080c7f18f0684e701642d4842b0ed1086e271893a842b16a4250876883ff0f042d941fb873a06144e783c507920f1c16389df001607ec39c817d140e109c4de84e10f4607fc2d282290b5227e4297838d042a26a20ffc3c70bba1e8c30983e914dd07ee0c289cf141609c441f88d70602079c0dcc00f141223a451b89bd140e1c7c75640ff940e032c07f4185801e2824017817f8a6a26a20bec71f0f460fcc14083430dc2002a0bdc9f90a7626a208dc1e105fa046a0bac00f141214b404289f91cae24ba0afc3a904dd05662ee87b4820f003c5048a3711ae2b8c33b89250d961d246cc848f02b101ae30c869100d503fe29689f8818301440078a090ed6186c36180c115ea273c2728320818301440078a090d5a19dc163852d09aa38044fc856f066d028650d8051140d027e065809f01fe032c764409f813e1c7c4c086830c4a335c02881830f021e1c0bf8175007e02840658a248143032c34186251fc206e408281570b1e16e204fc6250d061c7c0658ead0cd2258474181fb089605fc0ba83c9013e1c5c05080c102be260408340c18c4a030204fc71f0d061894334844b013e0b74060c11b156a1ba204fc71f12c23a0c1e4817502fe1a0c312866908963ab40fd80cb030601440af8981013e05ec21c8453020e03042dc8f7a82f71c7c756868312c23a0c0bf81750196057c01f8b750436042a04fc71f1302112c0fd86250e721c6404f810682bf3b2407fc26d1e0d032e34186250196393a07dca4b02fa0d2a065c43b083e1a0c3128b2b019639ac28e40cb8e12091421d868316ea1b9c47087170e1e189459580fb01961aec1a4802b149602dc0af834d02ba037443b40fb815e0914341843b16ea1b9c27d8709039a189407d8273005603fc54b817a81f7061413680fa830b091434186e709f6031c0c280fb8e12091421d841f0d062dd4373863d132a22d427d80c70c4a2cac3758afb03fe02a455681b901f6182a0c2c0af0d0610ec5ba841f0c7a07343128b2b094e2bec0ff8aad16fa11ac07d817b0bba182a0bdcd17010a282450889d519c20b1c51c82e882bf143c05782450876107c3418b750dce18f44ca88b50e1e189459586ab0306156c151817502be11ac307802b01961bac1e68d17010a06120afc17502f6228436088e10d56135c5be82c302fa18441a5815f10ee3a5c4e382d7136d0536185814c83af075c3428e3285af1b944da413390ca0b5c099439b9d1217721cbc07507e90e560158472870f1d14077864b08760e441d68514869312fc1ca8be48127152c2a4809308f211c4228433b91d62394424882d0a96152408a811708f211dc3f98623054107e621e81f8852b1fcc14a4321937a01444e341f583ea0e9c180431f91be1f4446a8a49075204841f041618dde118c1ef816107c90c6e6b0820c860f14ec4fc43058d6e1492109c6b904261d2a0a6c1e1029a39a217ec0c31d650b6e1d582db0bda241a16dc8fd0fa217d41f0416382c603ba15bc2b705ab27f409188ad14310ade16a82b713590b5645680d18d1a034215bc26d11290a6e38587110685093e1638d52825f01a441940cb8856032c190412d88e215e42a440d78e8a048c4f582e304fa10ec346839b08ba205a02fc163058e035c13680c90d5a093c02f8a55025e02bc096424f9ade27c42e586ad166e2a9460388d111e9058e13680c90d8a1062097c0070b2229943a184fb0cde04bc5ea812a81af048c06b816313f909061d5821882c7048c4f5826d0192048c49083ab09360a6a091c7450a0e058c13680c9000e02b409189810482093c00780ed002e1b1401988f711ea2fac13889cb177a2682127c00702c609b406487450a0e02b40918241130238942978a81134909060038ad3015908e65f3824083db267c18389b88387001c4c082c7072e251209ac093026a04620d0c5391341058e2958507000e1d14494816313a2068406480ad130229dc006812313dd06860b189d10a0e001c0288b2903420bf44c089ef14ee1f4a0d0c6ad137e014400784eb0a0e2ca40b189d112520b1c763813b13de0f741b38299004602ec53d83a707521d1c0e8845a82a7283c4df867903161ab40a94163800e20ac763413b800e3212078c34f01e104ce54688c90d461a9416a847908e208e424b40ef80a6001c346816281231b4c0f68ba0811b00f4024887e80a702340298007015a26047d840538122023425f8203024606a41338053063d02460468007012226044158c8501dd0246046809102471a3406f80071c9a12a206fc00715bd02464d880df011a28844fa8e291f62099c5b989d70bca1202046c00704da284c04689811be50236136808d0d1a001c714882b012203460038a9704da014421d845904fa03fc09185191cd6104a048c051001e2804275808d1d7e2862046c0d1000e260404880d10c1209b404640d184da38a2048c26d19850236003833b08762a5c325841f005603fc70f851c808f0b6c6ed40238e8a02440118c7d01a2011c0568007011a) (ReplayFast.packedGroup 6 0x3240198007053a065c4e989cd15be394433a89b503e231342de85cb001e2954525846080e700b40198007027227c44e589ef00e6014c3568ad30bc22614068800e8273001c09c807313a2053c7ff413982a6128c029802302a6032459b88f515c604e40cec12301da07444fc4139861e04e20a9c0330e821e841e2831481d714cc4c089a081a32274453402d80661c8c01681fb056e1c8c01681fb00a209b4075819d01a21a3c019827d027210ec122822712990346391802d03f609b4075819d00a600cc0a9853301a20e5415986790e4600b40fd80eb033a014c01980a7046a10b2068c03301a2267a0cec7410f322572075c723005a07ec0758123115a014a075c0330e4600b40fd82d504da001c0ce8073111e1e644e6839d01d60b1c21389ba833b014413689fb001e001c029818f041d00b61ec80330ed60eac016805301de049c0398ef911ee2fac0ce8499035a086470b8cc4833b0f64016805301de086c093876b18fa003c193872309e208440ce421b80e600cc01c81af04f900b635683ab17f623d4571812307561dac01987490e9605141b4821b01da337c4fc89211dde0cfc2bf84791b9e00b4106421b91ea2b8c3a482118ade00cc13e41d199c227ea0d0c1d90a91063e6708a9916f501e645680788067032c0c7812300a603bc0e8818f0246014c03c80c9031e048c029818b00e603bc076800f09d610340198c7d11ee23d40d08beb042208742bc857d0ae224a44e8844301ca0df416383631ad2125a0c7c0ed046627ac0c7805301de01cc4e6824301921b7c24080ad000e086a121c18f00a603bc0e8c79909f9063e11989eb01da003c003818f03a209b44fd818b0d5a33844768b8b179e083e4dd85331302269a0e8c0c9046627ac1d5818f03161dbc356841911f227345c584cd179e26ea0c7c1d1139a063c4dd86750e8a08cc4f58723031631d420c88eb03f620e462181cd0c4a19143238afb067a129402e82690e82027c21882df068907460c784cd1375063e11980070412063c4e680f7105609b4767418f846627ac1b382c70cea1d1449080ed0e46189412181fb04da27ec1ed8b8714f623b447781cd03a2083c5c587d10c8a2e541f283df0d56063c1d3818b06821be2121c3ab1b1a2fea119c007190a18c476742258fe6153c0db8223882a0a4210ec0c9001e084448388fd0fa223dc5f58839075608744e8836d0b6a2fe40d6831d03ce07341ef86891c1d087600780c90422241c47b8beb0932001c2b8821b93023312108c9eb0ae227ba0d0c0ed0936003c19380070e461f5c0ce89cd13a226040d0419d858e241c240875d17e223dc47a8211037a20e4428854b0a92025c0b284150522200c09a819d0231086632683e6842b007400f82ea809717ac489804b03f617040078127023d012e025879913e5080e00b89e483fb1cfc0c341fb8192287a0ecc47908e2125a0dcc6c90fb106761b282e6830f146c121843d0c822b5a0c2c73f0c723eaa0bfc2cd052105ee39c879d08fa012e39c879d0095041e26d8c8c80d7218c46e400f80d6003c68241038e06235a035c00f141214b403540a9996210f432481db05e20f52035c9f9020e281c361800f141228dc49280a900d6038c4de40a9801e282433b80a913da28dc46e88ab11aa292446b89250cc22e4432c89bd088a10bc43282c7020505d63488224820f032c4fc4103939e040c0bf40ff86ce08641638f2e81830eb431740a981fe06e406084d301521baa07fc00f141205fc0dc80c10bba1b8c503861b001e282414b878b0f461b040d28409062e2bd44de40c1801e28240c289cf020e281c51b88d701fe28344488a0b04e2277c07f8a0d1122282c08380c1140d041e07f8a0d0f4606e40078a09030a273c37086e302fa002c3878e730e4e067450582c904e20d74356890511ae02bc47489bd0c2230bc119817481ff041c50586ad01fd041e083800f14121ea40bd81a51352061c236853b13f21d843878b14830f003c504817b034a26a42d2830682f706140c3800f141207642d2822302f507663d4810708da138c309412f825e0ad2083c6ab01fe282c41d842a81ff003c50481b90d8206144e783d90bd6041c33b80fe820f003c50484d50e4a235c46e88d515c62e2c55d88530e960dbc08341b98372282c15189df0372282c0c289cf03b21b940fe41d9801e28240ec831702fd07661048185139e06e450587a903f60a040ec81b9141607f64488a0c83b3277c164800f14121b141da8d4d17422c6413988f711ea0d3c41c884b0a4e0b92083c00f141224943b6876f020e07bc0ec887d00ce1f5467e41078b1227e408380cb140d06e60dc820311ae2b8c5ff856f03f907660b781df03de097c41883b709623a5c15a41b98d5a07ec0c289cf141a1e8c14d85850372235c5718d0104e22d0c0ec8727069e34341a28a07046e0cca0fec6ad001e28240fe8203000223545038abb166e16f430781a5019615820fec1fd0407003c5048a37040507f610a81fd141a003c5048a0b09ae06144e783d911ae237446a8ae317162aec42986c50d5a2fec59b86f91d2e05bc13f82b5097620ba0fec00f1412085450584d703f606144e787a30b0a06e446b827113be343450386ad05dd06e60078a09146e06e44748a0703fa26f210ac89103f6283410e821b0f52085420381a30c0e)) (q (ReplayFast.packedGroup 6 0x17741e387a300e610240d288a484cf13ac6e8893c84bb0b247f242538dea124437d4187875a061a000c6ad0001090e39e895c846b14fc2f442338a7e16e2008c53f0021004e29f8012846314fc3f4422d8a7e1212007c567001d04ae095800e8457166400742278b3a003a092c125001d08762cd800e8437167c00742198b2a003a10ac591001d0846280800e841f13ec00741ed8e76003a0eac743001d024e00e809281230eec04841d18dfe11fa0e3c671014d061e1c88186825b13ac09641c3803a10020e0c0cb08b1010e1e1804282e30e040b8402186221d6a001c0210005007e00f825c835b1e8c223404f809e1a5208dc311023505ce0b9805e811f189404741a99f0a03420cecf0f014d065e5a980d6832328b403a418f945e01ca0c5c4311a7905de2b2800e800f001c6ba411f800e047a094c0070251009e003802682e3001c2ec416b800e05da0b1c0070dd10566003882481fb001c07e4155800e3cea0a9c0071e0d053e003898c8277001c43b4139800e242a093c007126d048e0038b6c81db001c19240eb800e1eba074c0071385037e0038a1081af001c49840d1800e27ca064c0070f6502b60038322814f001c50e4079800e289203ac00713fd01ce00389d480c7001c4d74061800e1c8202fc007142d014e2788e1c80a315ec26a404d82d60702016c007177205643cb4023859e36f200bc391038d001e026837f00a20324056802d002e013434680df000e321443c80530246008c66282fe80a3017c026802d00a218c45f284bf0f420c6418785f080a301340318319061e01cc028800f04da13c40304073809a018c016830f1c420c6400b8f9d0191018e0038a9680bf017c09d804c80bf017c01585eb08e60134016801717ca12fc3d0830f0165017e0ea804d809a017c031895480bf0344016801700be2fac02680a70e46035c0fd8051001e0e7c03982091c42001c59c84f10606039403a8063135a1a4c77080530aea2b9414481dd0fe501d639180d703f601cc344802d002e034402f8051001e13c4026815506a220e410a800700f23b84029405f809a029c016801700be1c8c06b81fb00a2003c0688351073e01cc7108007109a217444988eb065e36a46b283f907be0ac41568ab300a61e6439c807506c2055427888db0d8203ac4be890d033e116c11e83410ae603a420284410fd903ae39180d703f600b402680d1002e0d44028800f11d62acc093406380c601ca06bc04d01a200b400b8351073e01cc0538e2100be05545a788f711ea23f45f8883904e21f440f3805307be0a9c06b8ec9035e24ba06bc68f005a005c18e829f045903460538073009a001c0754073827201cc06582b7014e00b4028800f009a1934068805316ee15d406b84f1038603b2039c14f00e604e20a7c139029e1364029414f827201440a9800e80e701cc09c8051001e029c016805316ee053c06b4153824627ac0a7c02d002e0e7c053804d024615d44e68299137503a61f880e8827300b400b805f0166029e003882b014d03de028800e814f0c4c09c802b014e053c1c3807301ed053e026802d002e014c0a78051001e063c0f6414f80be06a407b4139814e0134016801713e226b446689c081d303a42b9854c81df1a9423386a281db014c0268575005a005c1eb81ec814f032c02f863480f30b3c1ab86ad0aea0cec3a7404d80be00b400b89ef00f203cc07689bf09ba2fac42e804d00a6029c3cc8be500e503b6076805f00f203cc016845709ba2fac47b80ef1df20322077c07901e600b402f84dd107e03b4077812780e6014a077c02d002e001c138823081db001c05380ed0f322b42076c05f00a601e4079802d0d5a137441f8ae3099a2a1a053c05f019200b400b89ef074a01e40798bfb11ee2fac26e407980be001c4d5898101da01e405340ed814e017c4d582a900be26fc05389ef005a005c39189d101da283c57580d103f503b602f80a7005a005c00386811dc202ca053c05f13de014c07680a710b626fc016804d002d03b602f80631355029e02f89ab024627ec016801704e2029c4e840d18c9a01ca02fc0ef0246017c06880ed06262732076c0ef0246017c0b189ea81a303bc091805f005a005c4f589bb01a2273413680c904e2216c3fb40d180be03bc09189bb00be03bc091826d005a005c4f5835701920344434860913f9034616789eb06ae0e944908fdb134e20fc5f58ae31096217447b8dd91042094c58283a301a1017e02f800715a6017c13680c901de00b400b8007130209dc7108b73001e01f447b88f517d609c455740d1892608aa02fc0ef04da032413380cb00be00e2039c02d000e1ce43cc83968067283c66e8f1a805b03440198053005a054c0648023166e23d457181a9033900ce01680ed01a201cc1638033000e049c3d383bd02e2062c00780c918fa0e743ba88f717d613c459c8ccd1d0d00b607680d100e60b1c0168033000e27c406b89ef1372014c4c2842711560e7447c888f176e0322076c0d1005a03b4029839313de04e418e89548273049c007802d072613c401989f101a2064403982c7000e1ccc3cc84ae81db01cc016803303aa035a068c0730066001c077805f0f560a3401980ef00e6017c44b80ef024600cc03982c701da126c48f4073805a034403980ef024627ac13389ca81a301cc077812304da) (q (ReplayFast.packedGroup 6 0x6e207dc0db00ae00ac065843b038219d40b9872511ba22ac5c5861b0d8632b202bc2e30876015c07d8059024d03ee0cc851c80af10ec0938059033228a438980c7155a2bec02b864880b318bc38788ce80af036c470805900ae055c0f281c5027603ec3878a2881b7091407080db0c5e049a06dc245145205d408a80db0332038408881b98a6a26c20bac11501b602140cc4111822a036c0cc856f1cae05d435584d50cee04420ccc56f014e07ec0918c030b960852091c0a7023e300a08ac691048a10ec1108a310e2a1cfc28d83b31c3d036e07b811109e2036a088c0cb01c205ca06dc0db1f0e01aa06dc0cb00d6036c07b82450032017c30d84f1058e367470e40e18d22032c01f845881b703dc0538a1909e23e1a047c1a502a5003e0ea812b001d010e02d80570465007e05c825c8033010c047801f03aa006446782688033036c03982c7003e03dc0ac80d103f6023c09180750086035c3558019014e08640dc86c517f61ac43578ba111ee20e46b48a9b03c1006603982c701a2035c35a86b301fa0154120800d107235a400c80bb082d036e00f808f00861aac04582688187208c13c823e811708641f7401f811e048c03a80430bd6035c35584eb0d5a029c08880d1011607ec0ac8bfb11ee220c00f807307de15bc11485a903c60924057850d085219240618152803f2fec47e87d109d623d41be88f717d620e435786b1058e096c5cb88651a8a2a6c0e180bd03de0ba41418809003e082c07080db0549044604786ad014e1cf402186ab06f61ea43b1408f811e04a4101812300ea010c06b86ab0d5a029c35886af119e22440f681fb0d8a0ed408888c30ade045447b888c8223080c04780430d5a029c44881fb076a048c03a88cf03da13ac3d486af0d6204a406b8073033220d4088419990922f2c31086230d360992088c3b50d5e1ac43558d5d017a04441a787690ade045447b8d4c822b13ac6b487f30c461a6c34c83f10fe9044627582e7016a04446b481990fe5044642688f70221023e0948203024601d402180d70d5603441cf808f00e60d4435680a70d621abc08a81fb0d8a2fec5d088f7107235a46ae81e18032105a08ac20300e60d441cf807501ae03dc27580b700be186c66d8bcb04ba1dec41a80bb03e60c6c5fc411186620cbc08a81110d2e08ec0ef87750b9e097a047c20301a20e7c094812300ea010c2f586ab0d5a029c35886af0eee07ec5fd88f711fa2fac6b487d103c2023c801805e83c3080c068839f0252035c07482b31cf2317c471813d07c60d540ef88090506036c76a41998c460a0a099c51d0a2a02bc389870f075a19243b3842500e5048e02186ab019610ec02f86ad0c36029c36185a50c5e2bcc38987a903c20342021c6ab008607ec091805f0c361ab405386c300f205ec068843b03c2066409941e18876017c20d8649008a03a40e682ae835f0bd417c81e101d9048e0658078809f013c03a404380f2010c13440b384e238e2021c12301be1aac021837b197a08742e080cb166e23dc5f381af00be2dec0744043839602cc09186ab0086083c0f68767162a24ea021c04301be170469940b384060e443b581af016504e631286851a1d048e06b80d10d5a029c065805f171a23d4121870f024607b439e8203074a28a42b78391154e01cc12583510d5e04e2121c0a70ed609b410180c9048509b6053826d072201cc0d7828684db029c3b586ab01921d820e5c0cb00bd06e61a78367197a029a099c0df0a66018a021c13300ea010c09482c700e605c413440bd8d621abc0ef404f8a56037a021c129024e0b1435582c700e62cf41ba830d017a29b4041805904d21cf40278767008606e40e542698d5a029a10dcd63008d0816313871883cf0b1c03941cb86521dfa021c07704d6010a0dcc0130435063e0948e3082730b244258851065e2f8c0cf823d09ee0fc2099c50700f104c63cd871f07361e4205bc6830c4a0812035c073029200ee4e9806b139601cc48a818f1c2200ec4eb81310d5a186c05b8a3705de13541b5836911ae23742478d01171622ac10b86a5037232fc0e541318076275c0358f47016f275c03983eb13a500ee708803b13a2063c4e980f70f360e144e480b70d5610ac09884f10c3601cc48a8725018b235c09988d4816f274407b879b070a01cc74689cd09d6155201dc0b7031e01cc03589cb027226d401d89d303e2031209cc5eb007e402a05bc18f00e604e405b8725031e274c46e8b8b1156079c26b8e4683cf26d4039806b139638446c140b780e617ac34880b708d6127c4978872827301cc21d853680d704e40358073031e0526065887280d703dc27887a3122a09b446b88d504d201ac5718a4913ae0e741e383c51c7a17744e48e21095631c44328a690292079c30c89a113a6069438f86e10ce62ffc2618bcc84db1c940394269912227440bd886080d722443d183d901ee01ac10482690f261b0413689d3031e275c46e88ab1716235c6808ae3122a1ab41fd8bff0db2180c60b814504a215fc208426d93ae235c57180f717fe15ec06589cc80d7275c46e8b8b11ae2b8c3d18073122a26d433e806b0f261b0407189d30dc61b841fd800b182e0d3c15381ac80d726d446b8ae30f4601cc2ee85351342069403589d307f60d3c2038293094d09a62ee8073057209a418b88a484d3) (ReplayFast.packedGroup 6 0x172c120840b075620e448381bd1a5600220c4c1891399067e4f5892108c9067629a80f8831f032c0a9406b9d02015400688390a160e64035418d8a5a03ba0c4c0ef04e227720c3c8d515763e545df876c82d305a42a441838aea2cea021c3d314be097a002c0050085048e002812282af00140ab402d800a00b20bfc005122d05ee002894082ef00142674171800a12220b2c005038d05760028e1e82ab00147604151800a2bea0a5c00519d904f60028154826700147bf4131800a3dda096c0050d7d0486002893481d7001407540a7800a029a088c00513e9042e00289d681f300144d840ef800a280205dc005143102de0028a20815b00144e2409b800a279a04bcaff189a23d46c98de280d306cc0fb86a7103211dc03440818d6e15fc26a406b875603fa00ac1a3002901661b7858b01761f3a025c36f0146050c04d4039800a067200fc53b135900561bc8096800b001402587a9002a06fc0354015800a012c02c80050096233c0f687a9070a224401c807303f6080c362801f0ade08a412583b500ea13ac16480d70b9603bc3ba862311ee23d447d883910a200546ae81a0803f00e4039801f010210ac002804b119e1d5c35e889101f207b2040c04b000a00e405b80e9119e1ea41c28203059207b403a84eb15aa042c02f401f807201cc02580b7000a02b400f842b0346001402588cf0f5202dc3ab80808217042c3b4401f80ea018c002804b119e07b427587a9070a080c3b4834f003e186c02f810b800a0e3402588cf0e1a1a0c088406b816e01aa07cc0050f5202dc46284e1107608d403b82bd1aad023e04786168097001403c817b010a07ec03c80df016e03a400283d90d8a03e459b804b0b82087207cc8f717ce2dec0e540f58c3607ac0ec86a2816f001401c80b703f622440bd8078816f00e400280db00ea13a436280b700be01e405ec03502a502de01c80050c3602dc3d488cf070a07b42e5818e816f186c08f818f154a13940f3409783fe101a01cc039000a2244042406d99ca26b201cc085007201b477b403980da001446781ed007206ec55e81808073025c0028317034a1ea4561803f0071025e0a9806d80b20012035c0050f52054c18681a500d900d618b803480470a0c05e82ed05220b3c150826307620d64127823b066a076404b401581ca103a002c00500f203e4068810b04060e7c05b805f002a001403a80f500d603dc30d802281f3001403c80f9016f005439c879b106e1c7c3128131016e10ac02081510c221a0c0c1410b802a1e6c1c2402386a20b1c27580d700460974290850b052903e607a801500d61dac00284c70a5a03e2022c04518f503e67c389fc81eb0054002877700f103566d5805e817f27f44dd8eef0d862bd2022c2cf008a02fc19881170355005600a800500f1022e3628abe807308a408540218d8a1dbc47b8b0f0e4a064429d8b19135900562f58005004203440fd807502b20054101812909d2035c5fd803911ee23d447e807317d635a41be87d1108a2ef407380e500c60a0c08d880701ea03a200ac32702b2001403a81fb01a2035c2f5874500321b145fd88f711ea23f45f588511a021f4401c8073002a172c096852f00c6046c07482b3027a0f7c1f1837304a21a9435386ff08ee362409082be80732fec47e87d109d223d41be88f717d620e41638b99172e096c59c862d0fe62a6c072828305ee186c403881901f2065463281f6804300147c285eb000a008477b800504ee14b436289dd17f62c640a588f7026619f45f589bb02363f6a010c0051dee0014010852d0d8a06440a5401584321cf416c83810072022c1a38d9f002a33da010c3850bd6001432680d5037623dc587818102a600840ae40d58d06189406a864d0bd600140aec6c50a5a04ce49089cd058e0eac0a58ba10ede19f447b88f511fa2fac31687d116722e5c072851f06fa06ac148880b01f1035610c873d05b20e0406a8039011621043af8d9f002b1aec5848ee5002a120c0bb40f9855a33ac09e8ed4811b094c04640dd82b21dba046c08d0df5025e04b816504c100e601c808a801f08440074005800a0344065805f0032036c6d580e88193208c0ef406f859605fa022c3a1102900160028084807304942154005800a16940ae8b50800b00140fd8159019216945fd88f7107210ec2d3842b02650016064800500722764317843b0b4e10ac389804500dd00e606480050c5e032c21d80e10b4e10ac389804500de00e2064c005019203440ac81fb00e60b1c17d80628193169421d80dd0a3903061ef83e103120632002c0c1010a001200bc3cd0025001600b800503f5005e1c883ad0e721ddc0c381fd02e2033c2158ad70ece10f407c4005875a03441d58bfb11fa1f44317876b01a2037c0b880c90406005c1a7800507fa07e4031418d831a10120afc3a702bd03be03a84eb0032035c3f887f31c5e199c44983b90d4a03bc2be819e831f063c10141d78af611ba0abc0f7007e06943d188f10216371c0ab82330bbe138c72141c587a2203414841b99bca1db41db876e806b069401a402781ce0394013418b89de0bb201ac03f11e208bc0eb80350896062a025cd4d0eda012c10141998dc625820bac2bb04ea33c2085c10b0dae1842088c38f040d03ee33c867701d1015e09380fb00ae01640884115842a083c51441118d5a)))) (q (q (ReplayFast.packedGroup 6 0x2442d88f507561dbc3788d4e801300dc01480350046009c3268ae316362e1c52088530d6e1bb401d857b001100ee5ae83670756267416d80870a160d6a01bc72511ae2b8c63a80358046009c06581a88053032c013c023004e03dc01d804b014e035c06880fd00be0b1c01a8075006e15ec133805911d623b447787d314f6187430f8beb17161f4405a80b9038a0a0c176880b1022013401486790c9e07740448b9d0a563b52014c61f00d6074c0e88057005101ae7228deb00af1b340af404d8d6e1ae40e140358096017c01a80270076012c163805f0046034405380f709e20134475883917d61fcc62181cd0c322e6416381f501ae029c21d86470c921a4435580e900520e2c3668262809b012c013803b014e008c63a80d08097009c02580bb0cee03dc02680ef09d6015c51b404b809a012c7d1404d804e00ec02680bb033e28da026c04b00d619f406d89c08097009c01d804d009501ae013803b058e012c1b387251312215c46b80af039a2b8c080404b804604444f88677146e235c6808027007609c446e88ab15c6214c48e82c7009603dc04081df10461b0c35686030db232fc11f405791ba22ac05d8027007605ec5fe81650caa2f7a026c103146d009e0118027014e01cc068805f03f61b2c20c403581b603ea013c023004e02dc4ec8a1b127227dc33b8a3706ce0b1c46b88dd11aa237c18f80a310ae012c5718b8b115629243e88853148207d435b8057041a07bc65f881304de074c0f882e11b05009e011804d1f0a01340118035004e3784496806b13f9013601a8027009a37844968465161e036c0dd404d8046013401a405781a6058409f81ee809b00044f84035804605dc0d140278046274c5398b18804700d403980a7004e03dc026806f0f4605f435682c70e1a1d04101835d00ae01d42bd874f11d620e454e82e7039a02e403180230d0a02c43228b75094a04b2011c035004e0134037817d00ae01d403982c7014e1d04101835d0d5a03dc2bd874f11d620e417380b51aba2a74472882d109223b433384eb04e220fc06b80e90126073c2e485cd1ad2008a037c07900af032c026c03500be009c07b807300ae13c41638ad501d2013406d815280af009c07b8035014e037c2ba805f00e613c435682c712c9009e01a81fb014e009c02b806784aa01d2024c0c70a2d009e01a805700ea012407481fb0d8a019c1938073014e01bc2ea85d3058e024402c802680df00d402b807509d207ec3628067064e01cc06b80a7166e300c47b88f50b1616245f58ae310a6077c10687ff058e0df46b4850b0522039404c830302ce047202bc0cb00ad01260248057019602f2013c4e9058e035c053826f1002043408e88eb11de35a43f98623004e062a033c03500ce07ea02bc03500e607ec02b8075014e1ab402f861b09d2035c05382c700b2324c6af8e1d154a23d447585890baa174c021885303bd019e03980a70166080a02bc03503f60124039806701b6015c01a805f01f603a4365807301ae029c0dc875309e223dc47a8be715c63404429866d0d5a324c16680f480cf036c09d4049806a037c0fd80a7009201d42c181228093032c01a80df03f601cc06b80a700be1b2c02480e901f62ed447b88f511f22f9c5718b8b03d629c467a8853020e077c106842100de324a024c03501be01cc295807501c2015a01ac0a100920234042817d0e8203dc033815301ce235c01a818081cf2b8c20e8188816305d409c408d811a02860338038811b02340a48048811b023402480cb1ded023604680490196060446b88dd11aa2b8c58d8b8b157629244298b5d058e09ec6f285d104de04344dd867d009607bc35b84d5091e1b14379408d811a063c024408d809200d4042406781960126024819d0092019c0dd88dd115602b45bd80ba80cf02140268049017619dc085812102fe02dc51b8b19186e0b1c46e816f0776174c455826314e232fc14884f51c0101960988b18809b0c5c06d8156809302840268327010a17ac1ec816d125a069427880b114361e8c1e282c7035606ec4e088d711ba235433e820110a221945c58a49110a0204025804903de21b4089806500ce17240464067925a01244368065043e2154402820d13820b1c27880e700ce0efc5cb830101ca07a408c82230aa1039e49681ef138219f4046406589e201942e680e7032614a2089c92d03be1b0414587930b7a1b1c31186210d3a351c14181130aa102c60d2816d0b961b140588c0d186d06960b681a5010906ae0b680b0834b14b408a89fc82db05b43618a3711ae2b8c4298677010219b458d8b5d041a237445582c7197e06aa046c26f055602320b6c0f7000204be0d98ef6821b214c24a810d03dd013602680a193a600ec00089d8809b0f6405081bb11ae235458d827114922aac4f189b71c4207c44bc80e3009a0222050c0a1016314b406d89fc8143028451b88d715c62ffc06d857b0311028610483d90162278c62c80a08163388407b8677146e012c46b88dd11aa2b8c58d827117162aec5248853155627a4058816d034a1b2c6f2812f04a506ee4748a371381069633b86cb1bca06920dcc0f7041e08540ea851700c22f520d9c115010906ae1e88e00834b07bc20881b90df5068e58c80ba834315ec2118748833f03dc05d88d7058e37da004c4f1139a27ac490819f058e) (ReplayFast.packedGroup 6 0x1fc1e28057011600ac08480111fd2011c022806f04d6322403d8077001e1e8c00a84070f26004c02e86010bfa08b46988d788023003402b80010e820f14045810900fe00fc07b800f0f4606b420381470022004c063807100de395c48d805c801f003402b800100fe043c07b872511ae237442888ab030600ca000c01d000203e401780cb000202dc05d800f02ee2c62007c001001a015c05680bb016e003c0f885cb02a9003e018800c800300740c7872511aa2aec46e88ab003a0034020803b17f62cdc1ce80010b7a018401f80570b86172c01981d500960494007801f04220814095400f842a003a01dc72511ba22ac5c588d71a022b8c00683271272286c356894909aa1d2c52b86031572377c0a28d9309160322000c0011d01003e0ea820f01422f54313800e806f016c01d80648063083c03080a10136021c036851a805f14ec0774027833a0076018800d00820134017801d0cea008c356862500e6060446b8ae30e9219f4570401d805e02142f5801d001a0104356802700a2065c4f5872511ae23745718b8b0e960d3c04c89bb08aa2d22017c085005e00dc09b8085003a00dc04684d5005e060446b8ae30e9617ac46e8b8b032e14b40a289eb13760c141b4835a811b007407b8085005e00dc0c0852d0d721adc0cb88d5157627ac50183ab06a617441d18a7f075d00de026800d008200da026c0850bd6007404686ad0122013405189eb124226ec4fe818111ae23745718b8b01c61b3419c40a38146023435680508147013407b8091030221ac29680a31405013604680278d5a003402684d50ade009c28e843d00d1028e0cb89fd1862038a046c091005100de01b808c80db08ac113806d00760172050c04103aa083c38c4009835e002204dc185001102662ac8008812702a4004409182360022046c6630011022e25a8008808f011c004408994da0022041c0830011021e39f80088103069c004407f95b20022038c071001101f616e800880e72a44004400b80160dc2037cefb001101b6124800880d7053c004406999620022032cd0300110166655800880af1394004405594f20022027c0cf00110136066800880972914004404985e60022022c2f90011010616c8008807f0dd4004403b83c6002201cc1db001100de1888008806b0c34004403180460632017c009042a083c6c040298cee3032010c62500121a140a6400d804200340658038804f00240668047009100860068021019600a407b80270302235c5718bff0af605c45a289dc805300340658021004e060446a8abb11ae2b8c099852d0115009e004800d0236058a010c009001a00bc0b1401f8436002200dc0090d06050425b8644801b00340ce800d00720024042800d003a00c4004807f0279003600680f7004e00a400d80210af62ffc4758b0f146e007a010c17913d5006e004811b01e600a4013800d01ee06ec46b8ae30036107401089fc803700a40dd88dd0f9a235c571802713c624644ed89dd136e19dc4ba849517b207c410981ef003500a60068027003a03dc0148677003e0642014c72511ae2b8c20e8009017e03c45a14027804e003407b80db004610ec01581bb11ae2b8c6128a2916f219d40148009087628a412c86ab11ae2b8c6ec89f10012235c571843b1452139c12c86ab09aa37642c0891d0d86186c0624029804e036c0dd88dd1716278c4ed879f136d009e004802f01b600ac01386750381009e00480db005e1c9446e88ab0a6a01b2011c00908760334617851d018e09640208046804326ec7c687e6801b0024010800d004603bc09e853b023603e2011c009004202dc006809b027a0a140a580f9089218cc47b4021801a008450d8a3711ae2b8c0994021801a00044f18a8913e1003600680b700ca02ea006c00d13d2008450d8a3711ae340457186770d5a25243a4874b0c062ae430d832b0a8a384a010c12f001b0024006802100461c94017867702e500860068085022a002401783b50041008e46a8abb076a01f200ec02f0011003600687251f36278c46a8abb030e1d4c08a400d8cee278a005c2e300130024053802301fa034403980d7001607ec07b82c7001a0c9c014807509d624f42bd805911d6239447787d314f62fac41687d1017202d400e85eb1732009c07482b307ca0654403880b0ffe04d411240278012029c00581fb01ee00a403a802301fa01cc163893d11d608246b4800900e60b1c053802301fa002c0fd80f7005201d42bd8a7b04ce06dc068893d11d62fac5cc801d0bd61f4c05a80b911de1f4402c80d705da0a0c4048811032a2e740e9401d801200a4027400d8012009c00581fb01ee008c0688073014e19341018271073e20fc42d86db005201d42bd8289014a06d2005c0090ed6008c068807301ae029c013864d02b2003402a883917d603fc5cc885b10b22b8c55d8a41170e214c2e883530d6e050c1d74009801205240134009801200a40c640098046009c326803506ce00a400484c7006e19f477b80f70e3e1c0c41f88d70302054c03c8199013e00fc16386ad1686241447588ed015e20e43f986671886188c00e8741005a1b04370800b02b6066c08280d90112093c034401d806a0d9c01480091dee03dc381883f10b60b1c3568905003a2d0c4728849098e23ac3f986210c463e6c013864d073e0112004c035006e)) (q (ReplayFast.packedGroup 5 0x2406881fb0d8a056406e88f515c62d0c1b58369103a004403a858903be208c71a84e906fa160c47c8b8b1a02305c379824d051e12b435340098032000400b804103aa004401f81fb0d8a002447688e50cce2aec3b7839d068a08dc35386a50c4200742438153006a0222004c001001a003c00c801100ea005c19383d903f61b145a18bff1c2a12540a2800b04a2095c00486a70d4a188400e88f917161be42568a470079007600081fb1bca174464882c108f50026000801903f61b143338d0111f222fc2e88c910086002200bc00d0002000c0fd82031a9a23d45718b43069e005c31286830102123403180350036012402c81510c8208440418ee30611005e01080028023032c00140078c9a000e000800d001e007403a801101a2017c35680170c3603a40488063000e03dc275857b03ae1d2416982d111d623b447788830cce1f4427f8ab908f211c4176800302be143472280950181001e006800100be1b0c30d86ad003a01d400880d103f6056400380dd103a080c47b857b03aa007c3808d5e803b00040148017801a0004356801101aa0342009c00d0af613ac0b483888023000402f8011001a000430d86ad01ee005c07480fb09e20004361861b15aa2e4409488a70e820f140458d0103610046000800d00be07ec36580130c36005c07480fb18c608e4008401780020034356805701b604a401340138002003400b805f03f61b2c08a807509d2006430d87fb0406015c07480fb18c6229c4558be715c623e446084950e9237945308012802f0034000805f03f61b2c06f83770002037c02f81fb0046003400086cb0d5a186c00b8203007e075400e40238046049a014c0db01d100660008018804f075c03a401f80020034007861b01a201d4020832703f6056406e881d194e23d42c4858b05a22b8c680874b0d4a0d3c1b4823703be030c3be401d8002003402080750b062e9c40e88ed073a199c74e40178002003c006861b00ea160c5d3881d11da23943338abb0d4a171411e832d06be0e0c70e4013801a003c2c58015042e209c0098096802b003400785890b1607ba009c5d50ba609ba003c001001a07ec00c80071c6900467a6876c801f000406b400d814e0006000801d031d002643d8cfc800300740a9800101b600a2000c01d031e009c00e8153001e00740068041010a0004389809b010e002428d85a300d10006042800d001e1c9446b8ae30022036c0004011869e01a43a585a30d56024a000c00d0002007407680370e8203dc020800900d6013c01c801107ee005c04e40118e8203dc0208345068e091c04e80770025003e00680010e8203dc00e8041007e) (q (ReplayFast.packedGroup 4 0x5ac0068041133208c400785e3089a112c1e580ab0bb60724469400f800602440c7400d8012000c00680190002032c03a857b17fe23ac5f58203001e03440128010801f000c0038001000a05ac065817d00f100160068009003200040058003000e032c03a857b17fe23b45c5800f000a01043a089990462004c0688bcf01d2066402a809f0bb610c40554013800e000c0008009003200343a080cb00ea13ac03f817d021e047c0d040058012000c00c800d0002003c06580750af62ffc4758beb040600140688b5700232ef4074809100c5001600c80030002003400480cb00ea15ec0078c9f09ae001c00180090d06008404080cb0c4a01e43d18153011e006c002815c801f000400480070006002c06580750d0618943608669089a112c03e800f0e82266400883cb046202ac01681c90699003e0018001001a00640078009019601d42bd8bff11ca20b44768667040604a402986230d3a1a7c0098389022e0982008c00b000e002400c800d0e8213ac03f83c5021e1e5c2de81a08017001c38f8002801303dc003c001001a07ec003801100cd001e00680070002006400480d103f61b140ac80dd11ea2b8c5a18369103a004403a80151162160c06f88fd0fa223e45c5856f01d6002c33f82b30df20f8c26b86a080170004006800f0032) (ReplayFast.packedGroup 0 0x2002400380030016189434180cb000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476681 : (runProg 6 (evenMask 217) (s2476681,get4 s2476681 0) p2476681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2541 114)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476681 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3443,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z945 u91 91),Z4121,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1634,Z2470⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3707,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1120 7),Z1889,(R u114 Z2675 114)⟩,⟨⟨Z570,Z3896,Z570,Z570⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u121 Z2107 121),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z730 71),Z3990,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,Z2339,Z3246⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3512,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z985,Z4167,Z985,Z985⟩,(R u65 Z1681 65),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u65 Z403 65),Z3762,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1155 71),(R u70 Z1947 70),(R u53 Z2719 53)⟩,⟨⟨Z610,Z3917,Z610,Z610⟩,(R Z1423 u91 91),(R u44 (R u43 Z2177 43) 44),(R (R Z3050 u91 91) u107 107)⟩,⟨⟨Z778,Z4016,Z778,Z778⟩,Z1536,Z2365,Z3297⟩⟩,⟨⟨⟨Z188,Z3575,Z188,Z188⟩,Z1032,(R u43 Z1757 43),(R u114 Z2586 114)⟩,⟨⟨Z448,Z3828,Z448,Z448⟩,(R Z1214 u120 120),(R u71 Z1988 71),Z2806⟩,⟨⟨(R u6 Z650 6),Z3944,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1468,Z2278,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z821 65),Z4042,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1562,Z2385,Z3323⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3618,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1079,(R (R u100 Z1846 100) u108 108),Z2623⟩,⟨⟨(R u27 Z486 27),Z3866,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u121 Z1261 121),(R u100 Z2042 100),Z2849⟩,⟨⟨(R u7 Z694 7),Z3968,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,Z2315,(R Z3205 u122 122)⟩,⟨⟨(R u114 Z886 114),Z4082,(R u114 Z886 114),(R u114 Z886 114)⟩,(R (R Z1610 u28 28) u64 64),Z2422,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z4137,Z951,Z951⟩,Z1638,Z2477⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3719,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1127 7),(R u6 Z1909 6),Z2682⟩,⟨⟨(R Z577 u108 108),Z3901,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R u27 Z1348 27) u59 59),Z2124,(R u121 Z2937 121)⟩,⟨⟨Z745,Z3998,Z745,Z745⟩,Z1519,Z2346,Z3256⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3525,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z992,Z1693,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u65 Z411 65),Z3787,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1168,Z1952,(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z622,Z3923,Z622,Z622⟩,Z1429,(R (R u43 Z2196 43) u59 59),Z3085⟩,⟨⟨Z787,Z4023,Z787,Z787⟩,(R u27 Z1540 27),Z2369,Z3306⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3589,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1054 u69 69) u117 117),(R u100 Z1773 100),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z459,Z3833,Z459,Z459⟩,(R u57 Z1223 57),(R u71 Z1997 71),(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨(R u70 Z664 70),Z3948,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1478,(R Z2297 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4049,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1570,(R u43 Z2393 43),Z3331⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3641,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1093 70),(R (R u100 Z1850 100) u108 108),Z2641⟩,⟨⟨Z501,Z3875,Z501,Z501⟩,(R (R Z1293 u28 28) u58 58),(R u57 (R u43 Z2067 43) 57),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u7 Z701 7),Z3976,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1496,Z2326,(R Z3210 u122 122)⟩,⟨⟨(R u27 Z900 27),Z4089,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1616,(R Z2434 u107 107),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z972 u28 28),Z4144,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u1 Z1653 1),(R Z2484 u108 108)⟩,⟨⟨(R u1 Z370 1),Z3735,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1139 71),(R u6 Z1921 6),(R u114 (R u100 Z2689 100) 114)⟩,⟨⟨Z590,Z3905,Z590,Z590⟩,Z1415,Z2152,(R u121 Z2941 121)⟩,⟨⟨Z758,Z4004,Z758,Z758⟩,Z1525,Z2356,Z3260⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3546,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1001,(R u114 (R u100 Z1722 100) 114),(R u114 Z2570 114)⟩,⟨⟨Z424,Z3794,Z424,Z424⟩,(R u56 Z1178 56),(R u7 Z1967 7),(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨Z633,Z3933,Z633,Z633⟩,(R Z1451 u61 61),(R u44 (R u43 Z2229 43) 44),(R Z3100 u122 122)⟩,⟨⟨Z792,Z4030,Z792,Z792⟩,(R u27 Z1545 27),Z2376,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3596,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1065 6),(R Z1798 u107 107),Z2606⟩,⟨⟨Z468,Z3841,Z468,Z468⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2003 71),(R u56 Z2814 56)⟩,⟨⟨(R u70 Z673 70),Z3954,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1482,(R Z2302 u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z856,Z4055,Z856,Z856⟩,(R Z1582 u91 91),Z2398,Z3339⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3663,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),(R u53 Z1860 53),Z2645⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3880,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1312,(R u57 (R u43 Z2076 43) 57),(R u56 Z2866 56)⟩,⟨⟨(R u71 Z714 71),Z3980,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1502,Z2330,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u27 Z907 27),Z4096,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1622,Z2439,Z3403⟩⟩⟩,⟨⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨Z978,Z4156,Z978,Z978⟩,(R u65 Z1673 65),Z2488⟩,⟨⟨Z391,Z3746,Z391,Z391⟩,(R u71 Z1148 71),(R u70 Z1940 70),(R u53 Z2706 53)⟩,⟨⟨(R Z601 u5 5),Z3911,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1419,(R (R Z2167 u108 108) u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z771,Z4012,Z771,Z771⟩,Z1532,Z2360,Z3291⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3566,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u53 Z1013 53),(R u114 (R u100 Z1731 100) 114),(R u114 Z2577 114)⟩,⟨⟨Z437,Z3806,Z437,Z437⟩,Z1194,(R u7 Z1974 7),(R u56 Z2768 56)⟩,⟨⟨(R u6 Z642 6),Z3937,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1457,(R u44 Z2236 44),(R u121 Z3132 121)⟩,⟨⟨(R u1 Z804 1),Z4035,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1550,Z2380,Z3318⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3614,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),(R u100 Z1832 100),(R Z2616 u59 59)⟩,⟨⟨Z474,Z3860,Z474,Z474⟩,(R u121 Z1249 121),(R u56 Z2019 56),(R u53 Z2819 53)⟩,⟨⟨(R u70 Z679 70),Z3962,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1486,Z2306,Z3198⟩,⟨⟨(R u114 Z878 114),Z4062,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1587,Z2411,Z3372⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3684,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,(R u53 Z1869 53),(R u56 Z2654 56)⟩,⟨⟨(R Z548 u28 28),Z3884,(R Z548 u28 28),(R Z548 u28 28)⟩,(R Z1320 u122 122),(R u57 Z2083 57),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3984,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,Z2334,Z3240⟩,⟨⟨Z925,Z4114,Z925,Z925⟩,Z1628,(R Z2459 u64 64),Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3445,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z948 u91 91),Z4122,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1635,Z2471⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3710,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1122 7),(R (R Z1901 u69 69) u117 117),(R u114 (R u100 Z2676 100) 114)⟩,⟨⟨Z574,Z3897,Z574,Z574⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u121 Z2109 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z732 71),Z3993,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,Z2341,Z3247⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3517,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z988,(R u65 Z1682 65),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u65 Z405 65),Z3763,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1156 71),(R u70 Z1949 70),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z612,Z3918,Z612,Z612⟩,(R Z1425 u91 91),(R u44 (R u43 Z2179 43) 44),Z3052⟩,⟨⟨Z781,Z4018,Z781,Z781⟩,Z1537,Z2366,Z3300⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3577,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1035,(R u43 Z1760 43),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z450,Z3829,Z450,Z450⟩,(R Z1215 u120 120),(R u71 Z1991 71),(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨(R u6 Z651 6),Z3945,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1475,Z2280,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z824 65),Z4045,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1563,(R u43 Z2388 43),Z3325⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3619,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1086 70),(R (R u100 Z1847 100) u108 108),Z2626⟩,⟨⟨(R u43 Z487 43),Z3868,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1269,(R u100 Z2048 100),Z2850⟩,⟨⟨(R u7 Z695 7),Z3973,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1492,Z2323,(R Z3206 u122 122)⟩,⟨⟨(R u114 Z889 114),Z4084,(R u114 Z889 114),(R u114 Z889 114)⟩,(R (R Z1612 u28 28) u64 64),Z2424,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3471,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,Z4138,Z952,Z952⟩,Z1639,Z2481⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3721,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1129 7),(R u6 Z1914 6),(R u100 Z2683 100)⟩,⟨⟨(R Z578 u108 108),Z3902,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1412,(R u44 Z2130 44),(R u121 Z2938 121)⟩,⟨⟨Z749,Z3999,Z749,Z749⟩,Z1520,Z2348,Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3534,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z998,(R (R Z1716 u36 36) u50 50),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z412 65),Z3789,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u56 Z1170 56),Z1958,Z2753⟩,⟨⟨Z625,Z3924,Z625,Z625⟩,Z1433,(R u44 (R u43 Z2224 43) 44),Z3087⟩,⟨⟨Z789,Z4024,Z789,Z789⟩,(R u27 Z1541 27),Z2371,Z3309⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3591,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1057,(R u100 Z1775 100),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z460,Z3835,Z460,Z460⟩,(R u57 Z1225 57),(R u71 Z1999 71),(R u56 Z2811 56)⟩,⟨⟨(R u70 Z667 70),Z3951,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1479,(R Z2299 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z840,Z4050,Z840,Z840⟩,Z1575,(R u43 Z2394 43),Z3333⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3644,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1095 70),(R (R u100 Z1851 100) u108 108),Z2642⟩,⟨⟨(R Z521 u91 91),Z3876,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R Z1295 u28 28) u58 58),(R u57 Z2070 57),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u7 Z703 7),Z3977,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1497,Z2327,Z3211⟩,⟨⟨Z902,Z4091,Z902,Z902⟩,Z1619,Z2435,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3491,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z973 u28 28),Z4145,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u1 Z1656 1),Z2485⟩,⟨⟨(R u1 Z373 1),Z3737,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1142 71),(R u6 Z1925 6),(R u100 Z2693 100)⟩,⟨⟨Z593,Z3906,Z593,Z593⟩,Z1416,Z2161,(R u121 Z2942 121)⟩,⟨⟨Z760,Z4009,Z760,Z760⟩,Z1526,Z2357,Z3261⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3550,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1002,(R u114 Z1725 114),(R u114 Z2571 114)⟩,⟨⟨Z427,Z3801,Z427,Z427⟩,(R u56 Z1181 56),(R u7 Z1968 7),(R u53 Z2761 53)⟩,⟨⟨(R u6 Z635 6),Z3934,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1453 u61 61),(R u44 (R u43 Z2230 43) 44),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R u1 Z795 1),Z4031,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1546 27),Z2377,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3602,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1067 6),(R u100 Z1826 100),Z2607⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2004 71),(R u56 Z2815 56)⟩,⟨⟨(R u70 Z674 70),Z3957,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1483,Z2303,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z868 u50 50),Z4057,(R Z868 u50 50),(R Z868 u50 50)⟩,(R Z1583 u91 91),(R u43 Z2399 43),Z3341⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3665,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),Z1863,Z2646⟩,⟨⟨Z527,Z3881,Z527,Z527⟩,(R Z1317 u122 122),(R u57 (R u43 Z2078 43) 57),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3981,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1506,Z2331,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u27 Z913 27),Z4099,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1623,(R u44 Z2446 44),Z3408⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3508,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z979,Z4157,Z979,Z979⟩,(R u65 Z1675 65),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u65 Z396 65),Z3756,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1150 71),(R u70 Z1941 70),(R u53 Z2707 53)⟩,⟨⟨(R Z602 u5 5),Z3912,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1420,(R Z2168 u122 122),(R u121 Z3026 121)⟩,⟨⟨Z772,Z4013,Z772,Z772⟩,Z1533,Z2361,Z3293⟩⟩,⟨⟨⟨Z141,Z3570,Z141,Z141⟩,(R u53 Z1019 53),(R u114 (R u100 Z1733 100) 114),(R u114 Z2579 114)⟩,⟨⟨Z440,Z3823,Z440,Z440⟩,Z1200,(R u7 Z1976 7),(R u114 Z2796 114)⟩,⟨⟨(R u6 Z644 6),Z3938,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1460,(R u44 Z2239 44),(R u121 Z3137 121)⟩,⟨⟨(R u1 Z806 1),Z4037,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u27 Z1552 27),Z2381,Z3319⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3615,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),(R u100 Z1835 100),(R Z2618 u59 59)⟩,⟨⟨(R u27 Z477 27),Z3861,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u121 Z1251 121),(R u56 Z2025 56),(R u53 Z2820 53)⟩,⟨⟨Z686,Z3963,Z686,Z686⟩,Z1487,Z2307,Z3199⟩,⟨⟨(R u114 Z880 114),Z4077,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1589,Z2412,Z3373⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3689,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),(R Z1874 u5 5),Z2656⟩,⟨⟨Z564,Z3885,Z564,Z564⟩,(R Z1321 u122 122),(R u121 Z2096 121),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3987,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1511,Z2335,Z3242⟩,⟨⟨Z928,Z4115,Z928,Z928⟩,Z1629,Z2464,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z949 u91 91),Z4132,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1636,Z2475⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3716,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1124 7),(R (R Z1904 u69 69) u117 117),(R u114 Z2677 114)⟩,⟨⟨(R Z575 u108 108),Z3898,(R Z575 u108 108),(R Z575 u108 108)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z2112 u107 107),(R u121 Z2935 121)⟩,⟨⟨Z735,Z3994,Z735,Z735⟩,Z1517,Z2343,Z3251⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3519,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z989,(R u65 Z1684 65),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u65 Z408 65),Z3784,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1158,(R u70 Z1950 70),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z616,Z3921,Z616,Z616⟩,(R Z1426 u91 91),(R u43 Z2183 43),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z784,Z4019,Z784,Z784⟩,Z1538,Z2367,Z3302⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3578,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1041,(R u43 Z1763 43),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z451,Z3830,Z451,Z451⟩,Z1216,(R u71 Z1993 71),(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨(R u6 Z653 6),Z3946,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1476,Z2281,Z3158⟩,⟨⟨(R u65 Z826 65),Z4046,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1564,Z2390,Z3327⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3620,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1089 70),(R u100 Z1848 100),Z2637⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3873,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R (R Z1291 u28 28) u58 58),(R Z2061 u120 120),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u7 Z697 7),Z3974,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1493,Z2324,(R Z3207 u122 122)⟩,⟨⟨Z892,Z4087,Z892,Z892⟩,(R (R Z1613 u28 28) u64 64),(R Z2430 u107 107),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z955,Z4139,Z955,Z955⟩,Z1640,(R Z2482 u108 108)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3722,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1130 7),(R u6 Z1915 6),(R u114 (R u100 Z2687 100) 114)⟩,⟨⟨(R Z579 u108 108),Z3903,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1413,(R Z2142 u58 58),(R u121 Z2939 121)⟩,⟨⟨Z751,Z4000,Z751,Z751⟩,Z1522,Z2351,Z3258⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3540,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z999,(R u100 Z1720 100),(R u121 Z2529 121)⟩,⟨⟨Z417,Z3792,Z417,Z417⟩,(R u56 Z1172 56),(R u7 Z1962 7),(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨(R Z627 u69 69),Z3927,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1439,(R u44 (R u43 Z2226 43) 44),Z3096⟩,⟨⟨Z790,Z4026,Z790,Z790⟩,Z1543,Z2372,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3593,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1060 6),(R u100 Z1778 100),Z2594⟩,⟨⟨Z463,Z3837,Z463,Z463⟩,(R u57 Z1226 57),(R u71 Z2000 71),(R u56 Z2812 56)⟩,⟨⟨(R u70 Z668 70),Z3952,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1480,(R Z2300 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z845,Z4052,Z845,Z845⟩,Z1576,(R u43 Z2395 43),Z3335⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3651,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1097 70),Z1852,Z2643⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3877,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1307,(R u57 Z2072 57),(R u56 Z2860 56)⟩,⟨⟨(R u7 Z704 7),Z3978,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1499,Z2328,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u27 Z903 27),Z4093,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1620,(R u44 Z2436 44),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3495,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z976 u28 28),Z4146,(R Z976 u28 28),(R Z976 u28 28)⟩,(R u1 Z1659 1),(R Z2486 u108 108)⟩,⟨⟨(R u1 Z376 1),Z3739,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1144 71),(R u70 Z1935 70),(R u53 Z2701 53)⟩,⟨⟨Z596,Z3907,Z596,Z596⟩,Z1417,(R (R Z2164 u108 108) u122 122),(R u121 Z2943 121)⟩,⟨⟨Z761,Z4010,Z761,Z761⟩,Z1528,Z2358,Z3262⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3563,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1003,(R u114 Z1727 114),(R u114 Z2573 114)⟩,⟨⟨Z431,Z3803,Z431,Z431⟩,Z1184,(R u7 Z1971 7),(R u53 Z2762 53)⟩,⟨⟨(R u6 Z638 6),Z3935,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1454 u61 61),(R u44 (R u43 Z2233 43) 44),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R u1 Z798 1),Z4032,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1547 27),Z2378,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3610,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1069 6),(R u100 Z1828 100),Z2610⟩,⟨⟨Z472,Z3858,Z472,Z472⟩,(R u57 Z1234 57),Z2005,(R u53 Z2817 53)⟩,⟨⟨(R u70 Z676 70),Z3958,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1484,Z2304,Z3192⟩,⟨⟨Z873,Z4060,Z873,Z873⟩,(R Z1585 u91 91),(R u43 Z2401 43),Z3351⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3670,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1103 70),(R u53 Z1864 53),Z2647⟩,⟨⟨(R u44 Z531 44),Z3882,(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1318 u122 122),(R u57 (R u43 Z2080 43) 57),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3982,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1508,Z2332,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u27 Z916 27),Z4100,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1624,(R u44 Z2448 44),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3509,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z982,Z4165,Z982,Z982⟩,(R u65 Z1676 65),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z399 65),Z3758,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1152 71),(R u70 Z1944 70),(R u53 Z2712 53)⟩,⟨⟨(R Z604 u5 5),Z3913,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1421,(R (R Z2169 u108 108) u122 122),(R u121 Z3027 121)⟩,⟨⟨Z775,Z4014,Z775,Z775⟩,Z1534,Z2362,Z3294⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3572,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u53 Z1022 53),(R u114 Z1736 114),(R u114 Z2580 114)⟩,⟨⟨Z442,Z3826,Z442,Z442⟩,(R Z1212 u120 120),(R u7 Z1978 7),(R u114 Z2797 114)⟩,⟨⟨(R u6 Z647 6),Z3942,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1462,(R u44 Z2242 44),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z808 1),Z4039,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u27 Z1553 27),Z2382,Z3320⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3616,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1076 6),(R u100 Z1837 100),(R Z2619 u59 59)⟩,⟨⟨(R u27 Z480 27),Z3862,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u121 Z1252 121),(R Z2033 u36 36),(R u53 Z2821 53)⟩,⟨⟨(R u7 Z688 7),Z3964,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,Z2309,Z3200⟩,⟨⟨Z882,Z4079,Z882,Z882⟩,(R Z1608 u28 28),Z2416,Z3375⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3690,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),Z1880,(R u56 Z2665 56)⟩,⟨⟨Z565,Z3886,Z565,Z565⟩,(R u27 Z1336 27),(R u121 Z2098 121),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3988,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,Z2336,Z3244⟩,⟨⟨Z931,Z4117,Z931,Z931⟩,Z1631,Z2465,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z950 u91 91),Z4134,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1637,Z2476⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3718,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1126 7),Z1905,(R u100 Z2681 100)⟩,⟨⟨(R Z576 u108 108),Z3900,(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2117,(R u121 Z2936 121)⟩,⟨⟨Z739,Z3997,Z739,Z739⟩,Z1518,Z2345,Z3252⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3524,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z991,Z1687,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R u65 Z409 65),Z3786,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1163,(R u70 Z1951 70),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z618,Z3922,Z618,Z618⟩,Z1428,(R u43 Z2185 43),Z3083⟩,⟨⟨Z786,Z4021,Z786,Z786⟩,(R u27 Z1539 27),Z2368,Z3303⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3579,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1053 u69 69) u117 117),(R Z1769 u36 36),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z457,Z3832,Z457,Z457⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1994 71),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R u70 Z661 70),Z3947,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1477,Z2287,Z3178⟩,⟨⟨(R u65 Z830 65),Z4047,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1569,Z2392,Z3328⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3633,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1091 70),(R (R u100 Z1849 100) u108 108),Z2639⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3874,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R (R Z1292 u28 28) u58 58),Z2064,(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R u7 Z700 7),Z3975,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1494,Z2325,(R Z3209 u122 122)⟩,⟨⟨Z898,Z4088,Z898,Z898⟩,Z1614,(R Z2433 u107 107),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3473,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z964,Z4141,Z964,Z964⟩,(R u1 Z1650 1),(R Z2483 u108 108)⟩,⟨⟨Z368,Z3733,Z368,Z368⟩,Z1132,(R u6 Z1920 6),(R u114 Z2688 114)⟩,⟨⟨Z580,Z3904,Z580,Z580⟩,Z1414,Z2150,(R u121 Z2940 121)⟩,⟨⟨Z755,Z4003,Z755,Z755⟩,Z1523,Z2354,Z3259⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3545,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1000,(R u100 Z1721 100),(R u114 Z2568 114)⟩,⟨⟨Z421,Z3793,Z421,Z421⟩,(R u56 Z1176 56),(R u7 Z1965 7),(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨(R Z628 u69 69),Z3928,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1450 u61 61),(R u44 (R u43 Z2227 43) 44),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z791,Z4029,Z791,Z791⟩,Z1544,Z2374,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3595,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1063 6),Z1784,Z2598⟩,⟨⟨Z466,Z3839,Z466,Z466⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2002 71),(R u56 Z2813 56)⟩,⟨⟨(R u70 Z670 70),Z3953,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,(R Z2301 u61 61),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z847,Z4054,Z847,Z847⟩,(R Z1581 u91 91),Z2396,Z3337⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3661,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1099 70),Z1857,Z2644⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3879,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1309,(R u57 Z2074 57),(R u56 Z2863 56)⟩,⟨⟨(R u7 Z706 7),Z3979,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1500,Z2329,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z905,Z4094,Z905,Z905⟩,Z1621,Z2437,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3498,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z977 u28 28),Z4155,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u65 Z1670 65),(R Z2487 u108 108)⟩,⟨⟨(R u1 Z379 1),Z3742,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1146 71),(R u70 Z1938 70),(R u53 Z2704 53)⟩,⟨⟨Z599,Z3908,Z599,Z599⟩,Z1418,(R (R Z2166 u108 108) u122 122),(R u121 Z2944 121)⟩,⟨⟨Z769,Z4011,Z769,Z769⟩,Z1531,Z2359,Z3263⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3564,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1004,(R u100 Z1730 100),(R u114 Z2574 114)⟩,⟨⟨Z433,Z3805,Z433,Z433⟩,Z1191,(R u7 Z1973 7),(R u56 Z2767 56)⟩,⟨⟨(R u6 Z641 6),Z3936,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1456,(R u44 Z2235 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u1 Z802 1),Z4034,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1549,Z2379,Z3317⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3613,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),(R u100 Z1829 100),(R Z2615 u59 59)⟩,⟨⟨Z473,Z3859,Z473,Z473⟩,(R u57 Z1235 57),Z2011,(R u53 Z2818 53)⟩,⟨⟨(R u70 Z677 70),Z3961,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1485,Z2305,Z3193⟩,⟨⟨(R u114 Z875 114),Z4061,(R u114 Z875 114),(R u114 Z875 114)⟩,(R Z1586 u91 91),Z2410,Z3352⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3683,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,(R u53 Z1866 53),(R u56 Z2652 56)⟩,⟨⟨(R u44 Z540 44),Z3883,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1319 u122 122),(R u57 Z2081 57),(R u56 Z2882 56)⟩,⟨⟨(R u71 Z721 71),Z3983,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1509,Z2333,Z3239⟩,⟨⟨Z921,Z4101,Z921,Z921⟩,Z1626,Z2450,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3510,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z983,Z4166,Z983,Z983⟩,(R u65 Z1679 65),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z402 65),Z3761,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1153 71),(R u70 Z1946 70),(R u53 Z2713 53)⟩,⟨⟨Z609,Z3914,Z609,Z609⟩,(R Z1422 u91 91),(R u44 (R u43 Z2174 43) 44),(R u121 Z3036 121)⟩,⟨⟨Z777,Z4015,Z777,Z777⟩,(R u27 Z1535 27),Z2363,Z3296⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3574,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1025 u5 5),Z1746,(R u114 Z2583 114)⟩,⟨⟨Z443,Z3827,Z443,Z443⟩,(R Z1213 u120 120),Z1979,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u6 Z648 6),Z3943,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1466,Z2276,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z809 1),Z4040,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1558,(R u43 Z2383 43),Z3321⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3617,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1077 6),(R u100 Z1841 100),(R Z2620 u59 59)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3864,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u121 Z1260 121),(R u100 Z2038 100),Z2823⟩,⟨⟨(R u7 Z691 7),Z3967,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,Z2311,Z3204⟩,⟨⟨(R u114 Z884 114),Z4081,(R u114 Z884 114),(R u114 Z884 114)⟩,(R (R Z1609 u28 28) u64 64),Z2418,Z3376⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3696,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1118 7),Z1883,(R (R Z2671 u36 36) u50 50)⟩,⟨⟨Z567,Z3895,Z567,Z567⟩,(R u27 Z1339 27),(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z729 71),Z3989,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,Z2337,Z3245⟩,⟨⟨Z937,Z4120,Z937,Z937⟩,Z1633,Z2469,Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476681 ok2476681)
